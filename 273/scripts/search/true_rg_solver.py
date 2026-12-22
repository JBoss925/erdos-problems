"""True Affine Change-of-Variables Renormalization-Group BLS Solver for Erdős #273!

Maintains an exact surviving affine sublattice x = A + B * y (initially A=1, B=2 for System E
after (2, 0); A=0, B=1 for System O).

Each Renormalization Round:
  1. Work on y mod M_y (always <= ~1M, so BLS runs at blazing L2/L3 cache speed!).
  2. Gather unused moduli q from the allowed pool whose reduced modulus q' = q // gcd(B, q) divides M_y!
     (Any q with q' == 1 IMMEDIATELY kills 100% of A + B*y in ONE congruence!)
  3. First check if unweighted BLS on (U_y, M_y) hits EXACT ZERO (or tiny |U_y| that sparse lifts kill!).
  4. Otherwise, pick a lock step_B (e.g. step_B = 2 or 3 or 6):
     - Run weighted BLS on y putting high weight on ALL residues mod step_B EXCEPT r_keep!
     - If a few stragglers remain outside (r_keep mod step_B), kill ONLY those stragglers with a tiny
       targeted sparse BLS (pruning unused moduli)!
     - Now 100% of surviving y satisfy y == r_keep (mod step_B)!
     - Perform EXACT affine renormalization:
         A <- A + B * r_keep
         B <- B * step_B
         (And map every already-placed congruence into the new y-lattice, shrinking M_y by step_B!)
  5. Repeat until |U_y| == 0!!
"""
import ctypes
import json
import math
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import numpy as np

from hierarchical_bls import is_prime, get_divisors, build_sparse_csr
from cascade_solver import lib_sparse as lib_sparse_w
from solve_complete_273 import build_adaptive_cover_tree


def max_prime_factor(n: int) -> int:
    mp = 1
    d = 2
    while d * d <= n:
        if n % d == 0:
            mp = d
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        mp = n
    return mp


def make_pool_E_pred(give_8_to_E: bool = True):
    """@theory-273's Winning Split #1 Pool E predicate (excluding q=2)."""
    E_primes = {7, 13, 19, 29, 37, 43, 53, 61, 71, 79, 89, 101, 107, 113}
    def pred(q: int) -> bool:
        if q <= 2:
            return False
        if not is_prime(2 * q + 1):
            return False
        mp = max_prime_factor(q)
        if mp <= 3:
            if q == 8:
                return give_8_to_E
            return (q % 2 == 0)
        return mp in E_primes
    return pred


def make_pool_O_pred(used_E: set[int]):
    """All valid q in Q \ {2} NOT used by System E (recycles ALL unused Pool E moduli!!)."""
    def pred(q: int) -> bool:
        if q <= 2 or q in used_E:
            return False
        return is_prime(2 * q + 1)
    return pred


def get_reduced_moduli(B: int, pp_y: dict, used_q: set[int], pool_pred):
    """
    Find all unused q satisfying pool_pred(q) such that q' = q // gcd(B, q) divides M_y = prod pp_y.
    Since q = g * q' where g | B and q' | M_y, every such q divides B * M_y!
    """
    # Factor B into prime powers
    pp_tot = dict(pp_y)
    tmp = B
    d = 2
    while d * d <= tmp:
        while tmp % d == 0:
            pp_tot[d] = pp_tot.get(d, 0) + 1
            tmp //= d
        d += 1 if d == 2 else 2
    if tmp > 1:
        pp_tot[tmp] = pp_tot.get(tmp, 0) + 1

    M_y = 1
    for p, e in pp_y.items():
        M_y *= p ** e

    divs = get_divisors(pp_tot)
    res = []
    for q in divs:
        if q <= 2 or q in used_q:
            continue
        g = math.gcd(B, q)
        q_eff = q // g
        if M_y % q_eff != 0:
            continue
        if pool_pred(q):
            res.append((q_eff, q))
    res.sort()
    return res


def run_sparse_bls_weighted(U_list: list[int], eff_mods: list[tuple[int, int]], base_wt: np.ndarray,
                            n_workers: int = 12, max_sweeps: int = 200, tag: str = ""):
    """Run weighted CSR sparse BLS on U_list with eff_mods = [(q_eff, orig_q)]."""
    N = len(U_list)
    nq = len(eff_mods)
    if N == 0 or nq == 0:
        return U_list, []
    qs_py = [m for m, _ in eff_mods]
    t0 = time.time()

    if N * nq > 85_000_000:
        # Vectorized weighted greedy fallback
        U_arr = np.array(U_list, dtype=np.int64)
        bw_arr = base_wt.astype(np.int64)
        chosen = []
        for q_eff, orig_q in eff_mods:
            if len(U_arr) == 0:
                break
            rems = U_arr % q_eff
            uniq, inv = np.unique(rems, return_inverse=True)
            wsc = np.bincount(inv, weights=bw_arr)
            best_a = int(uniq[int(np.argmax(wsc))])
            chosen.append((q_eff, best_a, orig_q))
            mask = (rems != best_a)
            U_arr = U_arr[mask]
            bw_arr = bw_arr[mask]
        print(f"  [W-Greedy {tag}] {time.time()-t0:.2f}s | N={N:7,d} | Q={nq:4d} (used {len(chosen):4d}) -> unc={len(U_arr):6,d}", flush=True)
        return U_arr.tolist(), chosen

    elem_bucket, nbuckets, mod_bucket_base, bucket_offsets, bucket_elems, bucket_vals = build_sparse_csr(U_list, qs_py)
    max_nb = int(np.max(nbuckets))
    nw = n_workers if N <= 120_000 else 8
    sw = max_sweeps if N <= 50_000 else (100 if N <= 160_000 else 40)

    def worker(idx):
        choice_io = np.zeros(nq, dtype=np.uint32)
        cov = np.zeros(N, dtype=np.uint8)
        wt = np.zeros(N, dtype=np.uint32)
        unc_list = np.zeros(N, dtype=np.uint32)
        unc_pos = np.zeros(N, dtype=np.int32)
        scores = np.zeros(max_nb + 1, dtype=np.uint64)
        touched = np.zeros(max_nb + 1, dtype=np.uint32)
        order = np.zeros(nq, dtype=np.int32)
        best_choice = np.zeros(nq, dtype=np.uint32)
        lib_sparse_w.bls_sparse_weighted(
            N, nq,
            nbuckets.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            mod_bucket_base.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            bucket_offsets.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            bucket_elems.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            elem_bucket.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            choice_io.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            0, sw, 81000 + idx * 43 + nq * 17,
            25 if idx % 2 == 0 else 50, 0 if idx % 3 == 0 else 2,
            base_wt.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            cov.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            wt.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            unc_list.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            unc_pos.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            scores.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
            touched.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            order.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            best_choice.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
        )
        cov2 = np.zeros(N, dtype=np.uint8)
        for i, b in enumerate(choice_io.tolist()):
            if b == 0xFFFFFFFF:
                continue
            base_off = int(mod_bucket_base[i])
            s = int(bucket_offsets[base_off + b])
            e = int(bucket_offsets[base_off + b + 1])
            cov2[bucket_elems[s:e]] = 1
        rem_idx = np.nonzero(cov2 == 0)[0]
        wsum = int(np.sum(base_wt[rem_idx]))
        return wsum, int(len(rem_idx)), choice_io

    with ThreadPoolExecutor(max_workers=nw) as ex:
        results = list(ex.map(worker, range(nw)))
    results.sort(key=lambda x: (x[0], x[1]))
    wsum, best_unc, best_choice = results[0]

    covered = np.zeros(N, dtype=np.uint8)
    chosen = []
    for i, b in enumerate(best_choice.tolist()):
        if b == 0xFFFFFFFF:
            continue
        q_eff, orig_q = eff_mods[i]
        a = int(bucket_vals[i][b])
        chosen.append((q_eff, a, orig_q))
        base_off = int(mod_bucket_base[i])
        s = int(bucket_offsets[base_off + b])
        e = int(bucket_offsets[base_off + b + 1])
        covered[bucket_elems[s:e]] = 1
    U_next = [U_list[k] for k in np.nonzero(covered == 0)[0].tolist()]
    print(f"  [W-BLS    {tag}] {time.time()-t0:.2f}s | N={N:7,d} | Q={nq:4d} (used {len(chosen):4d}) | wsum={wsum:,} | unc={len(U_next):6,d}", flush=True)
    return U_next, chosen


def filter_U_by_congs(U_y: list[int], A: int, B: int, all_orig_congs: list[tuple[int, int]], M_y: int) -> list[int]:
    """Filter U_y (mod M_y) by any already-placed original congruence (q, r) whose reduced q' divides M_y."""
    if not U_y:
        return []
    use_i64 = (M_y < (1 << 62))
    U_arr = np.array(U_y, dtype=np.int64) if use_i64 else None
    for q, r in all_orig_congs:
        g = math.gcd(B, q)
        if (r - A) % g != 0:
            continue
        q_eff = q // g
        if M_y % q_eff != 0:
            continue
        if q_eff == 1:
            return []
        B_p = B // g
        rhs = (r - A) // g
        a_eff = (rhs * pow(B_p, -1, q_eff)) % q_eff
        if use_i64:
            U_arr = U_arr[(U_arr % q_eff) != a_eff]
            if len(U_arr) == 0:
                return []
        else:
            U_y = [y for y in U_y if y % q_eff != a_eff]
            if not U_y:
                return []
    return U_arr.tolist() if use_i64 else U_y


def solve_by_affine_rg(name: str, A_init: int, B_init: int, init_congs: list[tuple[int, int]],
                       pool_pred, round_configs: list[dict]):
    """
    Execute multi-round Affine Change-of-Variables Renormalization!
    Each entry in round_configs specifies:
      - 'pp_y': prime powers of working modulus M_y for this round
      - 'lock_mod': modulus step_B to lock (e.g. 2 or 3 or None for final kill!)
      - 'keep_r': which residue mod step_B to keep (e.g. 0)
      - 'kill_straggler_primes': list of primes to lift stragglers if any survive outside keep_r mod step_B
      - 'sweeps': max_sweeps for main round
    """
    print(f"\n======================================================================", flush=True)
    print(f"AFFINE RENORMALIZATION SOLVER: {name} (start x = {A_init} + {B_init}*y)", flush=True)
    print(f"======================================================================", flush=True)

    A, B = A_init, B_init
    all_congs = list(init_congs)
    used_q = {q for q, _ in init_congs}

    for r_idx, cfg in enumerate(round_configs):
        pp_y = dict(cfg["pp_y"])
        M_y = 1
        for p, e in pp_y.items():
            M_y *= p ** e
        lock_mod = cfg.get("lock_mod")
        keep_r = cfg.get("keep_r", 0)
        sweeps = cfg.get("sweeps", 250)

        # Build surviving U_y mod M_y after all previously placed congruences!
        # Fast numpy construction!
        cov = np.zeros(M_y, dtype=np.uint8)
        for q, r in all_congs:
            g = math.gcd(B, q)
            if (r - A) % g != 0:
                continue
            q_eff = q // g
            if M_y % q_eff != 0:
                continue
            if q_eff == 1:
                print(f"  [Round {r_idx}] ALREADY 100% COVERED by ({q}, {r})!!", flush=True)
                return all_congs
            a_eff = (((r - A) // g) * pow(B // g, -1, q_eff)) % q_eff
            cov[a_eff::q_eff] = 1
        U_y = np.nonzero(cov == 0)[0].tolist()

        eff_mods = get_reduced_moduli(B, pp_y, used_q, pool_pred)
        # Check for instant 1-modulus kill (q_eff == 1)!
        for q_eff, orig_q in eff_mods:
            if q_eff == 1:
                r_orig = A % orig_q
                all_congs.append((orig_q, r_orig))
                used_q.add(orig_q)
                print(f"  [Round {r_idx}] INSTANT KILL of x == {A} mod {B} by single modulus q={orig_q}!!", flush=True)
                return all_congs

        S_eff = sum(1.0 / m for m, _ in eff_mods)
        print(f"\n--- Round {r_idx}: x = {A} + {B}*y | M_y={M_y:,} ({pp_y}) | pre_unc={len(U_y):,}/{M_y:,} ({len(U_y)/M_y:.4f}) | avail_Q={len(eff_mods)} (S_eff={S_eff:.4f}) ---", flush=True)

        if not U_y:
            print(f"  [Round {r_idx}] ALREADY 0 UNCOVERED!!", flush=True)
            return all_congs

        # Assign weights for locking (or uniform if final round!)
        N = len(U_y)
        U_arr = np.array(U_y, dtype=np.int64)
        bw = np.ones(N, dtype=np.uint32)
        if lock_mod is not None:
            bw[(U_arr % lock_mod) != keep_r] = cfg.get("lock_wt", 600)

        U_rem, chosen = run_sparse_bls_weighted(
            U_y, eff_mods, bw, n_workers=14, max_sweeps=sweeps,
            tag=f"R{r_idx}-lock({keep_r}%{lock_mod})" if lock_mod else f"R{r_idx}-FINAL"
        )
        # Map chosen back to original x = A + B * y congruences!
        for q_eff, a_eff, orig_q in chosen:
            r_orig = (A + B * a_eff) % orig_q
            all_congs.append((orig_q, r_orig))
            used_q.add(orig_q)

        if not U_rem:
            print(f"*** {name} COMPLETELY SOLVED AT ROUND {r_idx}!! total_congs={len(all_congs)} ***", flush=True)
            return all_congs

        # If lock_mod is None, run final sparse extension primes until 0!
        if lock_mod is None:
            U_cur = U_rem
            M_cur = M_y
            pp_cur = dict(pp_y)
            for p_ext in cfg.get("final_ext", [2, 3, 2, 7, 17, 19, 23, 29]):
                if not U_cur:
                    break
                if len(U_cur) * p_ext > 600_000:
                    print(f"  [Final ext] Stopping before *{p_ext}: N={len(U_cur)*p_ext:,}", flush=True)
                    break
                U_lifted = [u + j * M_cur for u in U_cur for j in range(p_ext)]
                M_cur *= p_ext
                pp_cur[p_ext] = pp_cur.get(p_ext, 0) + 1
                new_eff = get_reduced_moduli(B, pp_cur, used_q, pool_pred)
                # Filter U_lifted by any already-placed congs whose q_eff now divides M_cur? (none new)
                bw_f = np.ones(len(U_lifted), dtype=np.uint32)
                U_cur, ch_f = run_sparse_bls_weighted(
                    U_lifted, new_eff, bw_f, n_workers=14, max_sweeps=220, tag=f"R{r_idx}-ext*{p_ext}^{pp_cur[p_ext]}"
                )
                for q_eff, a_eff, orig_q in ch_f:
                    all_congs.append((orig_q, (A + B * a_eff) % orig_q))
                    used_q.add(orig_q)
            if not U_cur:
                print(f"*** {name} COMPLETELY SOLVED IN FINAL EXT!! total_congs={len(all_congs)} ***", flush=True)
                return all_congs
            else:
                print(f"  [{name}] Final round left {len(U_cur):,} uncovered!", flush=True)
                return None

        # Check stragglers outside (keep_r mod lock_mod)!
        stragglers = [y for y in U_rem if y % lock_mod != keep_r]
        keepers = [y for y in U_rem if y % lock_mod == keep_r]
        print(f"  After Round {r_idx}: stragglers (!={keep_r} mod {lock_mod}) = {len(stragglers):,}, keepers = {len(keepers):,}", flush=True)

        # Kill stragglers ONLY (never lifting keepers!) using kill_straggler_primes!
        if stragglers:
            U_st = stragglers
            M_st = M_y
            pp_st = dict(pp_y)
            for p_st in cfg.get("kill_straggler_primes", [2, 3, 2, 11, 17, 19, 23, 29]):
                if not U_st:
                    break
                if len(U_st) * p_st > 400_000:
                    print(f"  [Stragglers] Stopping before *{p_st}: N={len(U_st)*p_st:,}", flush=True)
                    break
                U_lifted = [u + j * M_st for u in U_st for j in range(p_st)]
                M_st *= p_st
                pp_st[p_st] = pp_st.get(p_st, 0) + 1
                new_eff = get_reduced_moduli(B, pp_st, used_q, pool_pred)
                bw_s = np.ones(len(U_lifted), dtype=np.uint32)
                U_st, ch_s = run_sparse_bls_weighted(
                    U_lifted, new_eff, bw_s, n_workers=14, max_sweeps=200, tag=f"R{r_idx}-strag*{p_st}^{pp_st[p_st]}"
                )
                for q_eff, a_eff, orig_q in ch_s:
                    all_congs.append((orig_q, (A + B * a_eff) % orig_q))
                    used_q.add(orig_q)
            if U_st:
                print(f"  [{name}] FAILED to kill stragglers in Round {r_idx} ({len(U_st):,} left)!", flush=True)
                return None

        # EXACT AFFINE RENORMALIZATION: y = keep_r + lock_mod * y_next!
        A = A + B * keep_r
        B = B * lock_mod
        print(f"  >>> LOCKED!! Renormalized lattice: x = {A} + {B} * y_next (used_q={len(used_q)}) <<<", flush=True)

    return None


def main():
    # TEST 1: Solve System E inside @theory-273's Pool E (give_8_to_E=True -> eta_E = 1.417!)
    # Round 0: M_y = 75,600 (2^4*3^3*5^2*7) or 982,800 (2^4*3^3*5^2*7*13) -> lock y == 0 (mod 2) [so x == 1 mod 4!]
    # Round 1: Now B = 4 (4x boost on 4|q!!). Work on M_y = 2^3*3^3*5^2*7*13 = 491,400 -> lock y == 0 (mod 3) [so B = 12, 12x boost!!]
    # Round 2: Now B = 12 (12x boost on 12|q!!). Work on M_y = 2^3*3^2*5^2*7*13*19? Or 2^4*3^2*5^2*7*13 -> FINAL KILL!!
    for give_8 in [True, False]:
        pred_E = make_pool_E_pred(give_8_to_E=give_8)
        rounds_E = [
            {
                # Round 0: M_y = 2^3 * 3^2 * 5 * 7 * 13 = 32,760 (TINY! Runs in 0.5s!)
                # Wait: check 2^4 * 3^3 * 5^2 * 7 = 75,600 vs 2^4 * 3^3 * 5 * 7 * 13 = 196,560!
                # 196,560 is ONLY 196K elements -> 2 seconds!!
                "pp_y": {2: 4, 3: 3, 5: 1, 7: 1, 13: 1},
                "lock_mod": 2,
                "keep_r": 0,
                "lock_wt": 600,
                "sweeps": 200,
                "kill_straggler_primes": [5, 2, 3, 11, 7, 19, 2, 29],
            },
            {
                # Round 1 (B = 4!): M_y = 2^3 * 3^3 * 5^2 * 7 * 13 = 491,400 -> lock mod 3!
                "pp_y": {2: 3, 3: 3, 5: 2, 7: 1, 13: 1},
                "lock_mod": 3,
                "keep_r": 0,
                "lock_wt": 600,
                "sweeps": 160,
                "kill_straggler_primes": [2, 3, 11, 7, 19, 2, 17, 29],
            },
            {
                # Round 2 (B = 12!): M_y = 2^3 * 3^2 * 5^2 * 7 * 13 = 163,800 -> FINAL KILL with 19, 29, 37!
                "pp_y": {2: 3, 3: 2, 5: 2, 7: 1, 13: 1},
                "lock_mod": None,
                "sweeps": 250,
                "final_ext": [2, 3, 11, 7, 19, 2, 5, 17, 29, 23, 37],
            },
        ]
        congs_E = solve_by_affine_rg(
            f"System E (Pool E, give_8={give_8})", 1, 2, [(2, 0)], pred_E, rounds_E
        )
        if congs_E is not None:
            tree_E, pruned_E, nc_E, lc_E = build_adaptive_cover_tree(congs_E)
            used_E = {q for q, _ in pruned_E}
            S_cost = sum(1.0 / q for q, _ in pruned_E if q != 2)
            print(f"\n*** SYSTEM E SOLVED (give_8={give_8})!! pruned={len(pruned_E)}, tree={nc_E:,}, cost_to_O={S_cost:.4f}, max_p={max(2*q+1 for q,_ in pruned_E):,} ***", flush=True)
            with open(rf"C:\Users\jagge\.t3\projects\erdos-558\273\data\system_E_rg_g8_{int(give_8)}.json", "w") as f:
                json.dump({"congs": pruned_E, "tree_nodes": nc_E}, f)

            # NOW IMMEDIATELY SOLVE SYSTEM O WITH ALL UNUSED POOL E MODULI RECYCLED!!
            pred_O = make_pool_O_pred(used_E)
            rounds_O = [
                {
                    # Round 0 (B = 1): M_y = 2^4 * 3^3 * 5^2 * 7 * 11 = 831,600? Use 166,320 = 2^4*3^3*5*7*11!
                    "pp_y": {2: 4, 3: 3, 5: 1, 7: 1, 11: 1},
                    "lock_mod": 2,
                    "keep_r": 0,
                    "lock_wt": 600,
                    "sweeps": 200,
                    "kill_straggler_primes": [5, 2, 3, 13, 7, 17, 23],
                },
                {
                    # Round 1 (B = 2!): lock mod 3 -> B = 6!
                    "pp_y": {2: 3, 3: 3, 5: 2, 7: 1, 11: 1},
                    "lock_mod": 3,
                    "keep_r": 0,
                    "lock_wt": 600,
                    "sweeps": 160,
                    "kill_straggler_primes": [2, 3, 13, 7, 17, 23, 19, 29],
                },
                {
                    # Round 2 (B = 6!): FINAL KILL!
                    "pp_y": {2: 3, 3: 2, 5: 2, 7: 1, 11: 1},
                    "lock_mod": None,
                    "sweeps": 250,
                    "final_ext": [2, 3, 13, 2, 7, 17, 5, 23, 19, 29, 31],
                },
            ]
            congs_O = solve_by_affine_rg(
                f"System O (Recycled Q \\ Q_E, give_8={give_8})", 0, 1, [], pred_O, rounds_O
            )
            if congs_O is not None:
                tree_O, pruned_O, nc_O, lc_O = build_adaptive_cover_tree(congs_O)
                print(f"\n======================================================================")
                print(f"JACKPOT!! FULL ERDŐS #273 SOLVED!! E={len(pruned_E)} ({nc_E:,} nodes), O={len(pruned_O)} ({nc_O:,} nodes)")
                print(f"======================================================================", flush=True)
                with open(r"C:\Users\jagge\.t3\projects\erdos-558\273\data\full_pair_raw.json", "w") as f:
                    json.dump({"even_congs": pruned_E, "odd_congs": pruned_O}, f)
                return


if __name__ == "__main__":
    main()
