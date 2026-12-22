r"""Zero-Weight Single-Survivor Funneling (Owens/Nielsen Cascade) Solver for Erdős #273!

At each funnel stage on surviving sublattice x = A + B * y:
  1. Check instant 1-modulus kill (unused q | B) or Composite Leaf-Killing (K = 2, 3, 4, 5, 6, 7, ...).
  2. Check direct fast BLS kill of the entire surviving sublattice (on small M_y).
  3. Otherwise pick prime r in {2, 3, 5, 7} and keep_r = heaviest residue mod r (under already-placed congs).
  4. For each kill_r != keep_r, kill the sub-sublattice x = (A + B*kill_r) + (B*r)*w using:
       (a) 1-modulus kill, or
       (b) Composite Leaf-Killing, or
       (c) Minimal-M BLS ONLY on w (ZERO weight on keep_r!), followed by SMALLEST-FIRST PRUNING
           so every unneeded small modulus returns to the global pool!
  5. Renormalize A <- A + B*keep_r, B <- B*r, and repeat!

Order of attack:
  1. Solve System E inside @theory-273's Pool E (Split #1, give_8=True and give_8=False).
  2. Recycle ALL unused Pool E moduli back into Pool O and solve System O!
  3. Verify & export 273/data/solution_273.json!
"""
import ctypes
import json
import math
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import numpy as np

from hierarchical_bls import is_prime, get_divisors, build_sparse_csr
from true_rg_solver import max_prime_factor, make_pool_E_pred, make_pool_O_pred, get_reduced_moduli, run_sparse_bls_weighted
from solve_complete_273 import build_adaptive_cover_tree
from verify_273 import build_base_primes_and_certs, factorize, find_lucas_witness, verify_solution_json


def factor_dict(n: int) -> dict[int, int]:
    res = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            res[d] = res.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        res[n] = res.get(n, 0) + 1
    return res


def try_composite_leaf_kill(A: int, B: int, used_q: set[int], pool_pred, max_K: int = 30):
    """
    Generalized Composite Leaf-Killing Theorem (#100 Section 5):
    Try K = 1, 2, 3, ..., max_K to kill x == A (mod B) using K distinct unused moduli q
    with q_eff = q // gcd(B, q) == K (Wait: actually q | K*B and q // gcd(B, q) == K!).
    Even more general: ANY K unused moduli q_0..q_{K-1} dividing K*B whose reduced moduli
    q_eff_j = q_j // gcd(B, q_j) ALL divide K (actually we just need K distinct unused q | K*B
    that cover all K residues j = 0..K-1 mod K on y, i.e. q_eff_j | K!).
    Wait: for q_eff_j == K, each q_j covers 1 residue mod K. If q_eff_j < K divides K, it covers K/q_eff_j residues!
    """
    pp_B = factor_dict(B)
    # K = 1: single unused modulus q | B!
    divs_B = get_divisors(pp_B)
    for q in divs_B:
        if q >= 3 and q not in used_q and pool_pred(q):
            return [(q, A % q)]

    # K = 2 .. max_K (prefer smallest K!)
    for K in range(2, max_K + 1):
        pp_K = factor_dict(K)
        # Build M_K = prod_{p|K} p^{v_p(B)}, M'_K = B / M_K, L_K = K * M_K
        pp_other = {p: e for p, e in pp_B.items() if p not in pp_K}
        M_K = 1
        for p in pp_K:
            M_K *= p ** pp_B.get(p, 0)
        L_K = K * M_K
        other_divs = get_divisors(pp_other)
        # Collect unused q = L_K * d (d | M'_K) -> every such q has q // gcd(B, q) == K!
        cands = []
        for d in other_divs:
            q = L_K * d
            if q >= 3 and q not in used_q and pool_pred(q):
                cands.append(q)
                if len(cands) >= K:
                    break
        if len(cands) >= K:
            congs = []
            for j in range(K):
                q = cands[j]
                r = (A + B * j) % q
                congs.append((q, r))
            return congs
    return None


def prune_sublattice_congs(A: int, B: int, fixed_congs: list[tuple[int, int]],
                           new_congs: list[tuple[int, int]], max_test: int = 80) -> list[tuple[int, int]]:
    """
    Prune redundant congruences from `new_congs` (keeping `fixed_congs` fixed) for covering
    the sublattice x == A (mod B), testing SMALLEST q FIRST so valuable small moduli return to the pool!
    """
    if not new_congs:
        return []
    # Pre-factor all reduced moduli on y (where x = A + B*y)
    fixed_eff = []
    for q, r in fixed_congs:
        g = math.gcd(B, q)
        if (r - A) % g != 0:
            continue
        qe = q // g
        if qe == 1:
            return []
        ae = (((r - A) // g) * pow(B // g, -1, qe)) % qe
        fixed_eff.append((qe, ae))

    new_eff = []
    for q, r in sorted(new_congs, key=lambda x: x[0]):
        g = math.gcd(B, q)
        if (r - A) % g != 0:
            continue
        qe = q // g
        ae = 0 if qe == 1 else (((r - A) // g) * pow(B // g, -1, qe)) % qe
        new_eff.append((qe, ae, q, r))

    all_p = {}
    for qe, _ in fixed_eff:
        if qe not in all_p:
            all_p[qe] = list(factor_dict(qe).keys())
    for qe, _, _, _ in new_eff:
        if qe not in all_p:
            all_p[qe] = list(factor_dict(qe).keys())

    def covers_y(eff_list):
        active = [(qe, ae, qe) for qe, ae in fixed_eff] + [(qe, ae, qe) for qe, ae, _, _ in eff_list]
        stack = [(1, 0, active)]
        nodes = 0
        while stack:
            Mc, rem, act = stack.pop()
            nodes += 1
            if nodes > 250_000:
                return False
            if any(qrem == 1 for _, _, qrem in act):
                continue
            if not act:
                return False
            scores = {}
            imm = {}
            for q, _, qrem in act:
                inv = 1.0 / qrem
                for p in all_p[q]:
                    if qrem % p == 0:
                        scores[p] = scores.get(p, 0.0) + inv
                        if qrem == p:
                            imm[p] = imm.get(p, 0) + 1
            best_p = max(scores.keys(), key=lambda p: (imm.get(p, 0) / p + scores[p]) / (p ** 0.5))
            next_M = Mc * best_p
            for j in range(best_p):
                crem = rem + j * Mc
                cact = []
                for q, r, qrem in act:
                    if qrem % best_p == 0:
                        g_new = q // (qrem // best_p)
                        if (crem - r) % g_new == 0:
                            cact.append((q, r, qrem // best_p))
                    else:
                        cact.append((q, r, qrem))
                stack.append((next_M, crem, cact))
        return True

    cur = list(new_eff)
    i = 0
    tested = 0
    while i < len(cur) and tested < max_test:
        tested += 1
        trial = cur[:i] + cur[i+1:]
        if covers_y(trial):
            cur = trial
        else:
            i += 1
    return [(q, r) for _, _, q, r in cur]


def kill_sublattice(A: int, B: int, all_congs: list[tuple[int, int]], used_q: set[int],
                    pool_pred, cand_pp_stages: list[dict], ext_primes: list[int],
                    label: str = "Sub", max_N: int = 250_000):
    """
    Attempt to COMPLETELY kill x == A (mod B) using:
      1. Composite Leaf-Killing (K <= 30) -> instant!
      2. Minimal-M sparse BLS on progressively larger working moduli in cand_pp_stages
         (pre-filtered by all_congs!), plus sparse ext_primes if |U| is tiny (< 5,000)!
      3. Smallest-first pruning so ONLY strictly needed congruences are consumed!
    Returns (success, pruned_new_congs)
    """
    # 0. Check if already covered by all_congs!
    for q, r in all_congs:
        if B % q == 0 and A % q == r % q:
            return True, []

    # 1. Try Composite Leaf-Killing first (zero BLS needed, super clean!)
    lk = try_composite_leaf_kill(A, B, used_q, pool_pred, max_K=25)
    if lk is not None:
        print(f"    [{label}] COMPOSITE LEAF-KILL (K={len(lk)}, max_q={max(q for q,_ in lk):,})!", flush=True)
        return True, lk

    # 2. Try minimal working moduli M_w!
    for pp_w in cand_pp_stages:
        M_w = 1
        for p, e in pp_w.items():
            M_w *= p ** e
        # Build surviving U_w mod M_w after all_congs!
        cov = np.zeros(M_w, dtype=np.uint8)
        for q, r in all_congs:
            g = math.gcd(B, q)
            if (r - A) % g != 0:
                continue
            qe = q // g
            if M_w % qe != 0:
                continue
            if qe == 1:
                return True, []
            ae = (((r - A) // g) * pow(B // g, -1, qe)) % qe
            cov[ae::qe] = 1
        U_w = np.nonzero(cov == 0)[0].tolist()
        if not U_w:
            return True, []
        if len(U_w) > max_N:
            continue

        eff_mods = get_reduced_moduli(B, pp_w, used_q, pool_pred)
        if not eff_mods:
            continue
        # Check instant 1-modulus kill
        for qe, oq in eff_mods:
            if qe == 1:
                return True, [(oq, A % oq)]

        S_eff = sum(1.0 / qe for qe, _ in eff_mods)
        dens_w = len(U_w) / M_w
        # Skip if S_eff is way below dens_w (impossible to cover!)
        if S_eff < dens_w * 0.95:
            continue

        bw = np.ones(len(U_w), dtype=np.uint32)
        U_rem, ch = run_sparse_bls_weighted(
            U_w, eff_mods, bw, n_workers=14, max_sweeps=220, tag=f"{label}-M{M_w}"
        )
        local_congs = [(oq, (A + B * ae) % oq) for _, ae, oq in ch]
        local_used = set(used_q) | {oq for _, _, oq in ch}

        # If U_rem is empty -> WIN!
        # If U_rem is small (< 4000), try extending with ext_primes!
        if U_rem and len(U_rem) <= 6000:
            U_cur = U_rem
            M_cur = M_w
            pp_cur = dict(pp_w)
            for p_ext in ext_primes:
                if not U_cur:
                    break
                if len(U_cur) * p_ext > 120_000:
                    break
                U_lifted = [u + j * M_cur for u in U_cur for j in range(p_ext)]
                M_cur *= p_ext
                pp_cur[p_ext] = pp_cur.get(p_ext, 0) + 1
                new_eff = get_reduced_moduli(B, pp_cur, local_used, pool_pred)
                if not new_eff:
                    U_cur = U_lifted
                    continue
                bw_e = np.ones(len(U_lifted), dtype=np.uint32)
                U_cur, ch_e = run_sparse_bls_weighted(
                    U_lifted, new_eff, bw_e, n_workers=14, max_sweeps=200, tag=f"{label}*{p_ext}^{pp_cur[p_ext]}"
                )
                for _, ae, oq in ch_e:
                    local_congs.append((oq, (A + B * ae) % oq))
                    local_used.add(oq)
            U_rem = U_cur

        if not U_rem:
            # Prune smallest-first so we return unused small moduli!
            pruned = prune_sublattice_congs(A, B, all_congs, local_congs, max_test=100)
            S_spent = sum(1.0 / q for q, _ in pruned)
            print(f"    [{label}] KILLED!! raw={len(local_congs)} -> pruned={len(pruned)} (S_raw={S_spent:.4f}, smallest={sorted(q for q,_ in pruned)[:6]})", flush=True)
            return True, pruned

    return False, []


def run_funnel_cascade(name: str, A_init: int, B_init: int, init_congs: list[tuple[int, int]],
                       pool_pred, funnel_primes: list[int],
                       cand_pp_stages: list[dict], ext_primes: list[int]):
    """
    Execute Zero-Weight Single-Survivor Funneling along `funnel_primes = [r_1, r_2, ...]`:
    At each step r:
      - Check if current leaf (A, B) dies immediately (composite leaf kill or full kill!).
      - Pick keep_r mod r maximizing uncovered count (measured mod 2520) so kill branches are easiest!
      - Kill each kill_r != keep_r one by one (with smallest-first pruning after EVERY branch!).
      - Renormalize A <- A + B*keep_r, B <- B*r!
    """
    print(f"\n======================================================================", flush=True)
    print(f"ZERO-WEIGHT FUNNEL CASCADE: {name} (start x = {A_init} + {B_init}*y)", flush=True)
    print(f"======================================================================", flush=True)

    A, B = A_init, B_init
    all_congs = list(init_congs)
    used_q = {q for q, _ in init_congs}

    for step, r in enumerate(funnel_primes):
        # 1. Check if current leaf (A, B) can be killed outright!
        lk = try_composite_leaf_kill(A, B, used_q, pool_pred, max_K=30)
        if lk is not None:
            all_congs.extend(lk)
            used_q |= {q for q, _ in lk}
            print(f"\n*** [{name}] STEP {step}: FINAL LEAF x=={A} (mod {B}) KILLED BY COMPOSITE LEAF-KILL (K={len(lk)})!! total={len(all_congs)} ***", flush=True)
            return all_congs

        # Measure current density & per-residue mod r counts on probe M_probe = 2520 * r (or lcm(2520, r))
        M_probe = math.lcm(2520, r)
        cov_p = np.zeros(M_probe, dtype=np.uint8)
        for q, rem_q in all_congs:
            g = math.gcd(B, q)
            if (rem_q - A) % g != 0:
                continue
            qe = q // g
            if M_probe % qe == 0:
                if qe == 1:
                    print(f"\n*** [{name}] STEP {step}: ALREADY 100% COVERED!! ***", flush=True)
                    return all_congs
                ae = (((rem_q - A) // g) * pow(B // g, -1, qe)) % qe
                cov_p[ae::qe] = 1
        rem_by_r = [int(np.sum(cov_p[j::r] == 0)) for j in range(r)]
        tot_rem = sum(rem_by_r)
        if tot_rem == 0:
            print(f"\n*** [{name}] STEP {step}: ALREADY 100% COVERED!! ***", flush=True)
            return all_congs

        # Pick keep_r = residue mod r with MAXIMUM surviving uncovered count (hardest to kill -> keep it!)
        keep_r = int(np.argmax(rem_by_r))
        D_B = 1
        for e in factor_dict(B).values():
            D_B *= (e + 1)
        print(f"\n--- Step {step}: x = {A} + {B}*y (D(B)={D_B}, used={len(used_q)}, S_raw={sum(1/q for q,_ in all_congs if q!=2):.4f}) | funnel r={r}, keep={keep_r} | rem_mod_{r}={rem_by_r} ---", flush=True)

        # Order kill_r from SMALLEST rem_by_r to LARGEST (kill easiest first!)
        kill_order = sorted([j for j in range(r) if j != keep_r], key=lambda j: rem_by_r[j])
        for kr in kill_order:
            A_sub = A + B * kr
            B_sub = B * r
            ok, new_c = kill_sublattice(
                A_sub, B_sub, all_congs, used_q, pool_pred,
                cand_pp_stages, ext_primes, label=f"S{step}-{kr}%{r}"
            )
            if not ok:
                print(f"  [{name}] FAILED to kill sub-branch {kr} mod {r} (x == {A_sub} mod {B_sub})!", flush=True)
                return None
            all_congs.extend(new_c)
            used_q |= {q for q, _ in new_c}

        # Renormalize to surviving sublattice!
        A = A + B * keep_r
        B = B * r
        print(f"  >>> FUNNELLED!! New surviving sublattice: x = {A} + {B}*y (total_congs={len(all_congs)}) <<<", flush=True)

    # Final kill attempt at end of funnel_primes!
    ok, final_c = kill_sublattice(A, B, all_congs, used_q, pool_pred, cand_pp_stages, ext_primes, label="FINAL")
    if ok:
        all_congs.extend(final_c)
        print(f"\n*** [{name}] COMPLETELY SOLVED!! total_congs={len(all_congs)} ***", flush=True)
        return all_congs
    return None


def main():
    # Candidate working moduli M_w (from tiny to medium!) so each kill_sublattice uses MINIMUM moduli!
    cand_pp_E = [
        {2: 3, 3: 2, 5: 1, 7: 1},           # 2,520
        {2: 4, 3: 3, 5: 2, 7: 1},           # 75,600
        {2: 4, 3: 3, 5: 1, 7: 1, 13: 1},    # 196,560
        {2: 3, 3: 2, 5: 1, 7: 1, 13: 1, 19: 1}, # 622,440 (only if pre-filtered U_w <= 250k)
    ]
    ext_E = [2, 3, 7, 13, 2, 5, 19, 3, 29, 11, 37]

    # Funnel sequence: small primes first so B grows 2 -> 4 -> 12 -> 24 -> 72 -> 360 -> 720 -> 2520...
    funnel_E = [2, 3, 2, 3, 2, 5, 2, 7, 3, 2, 5, 13]

    for give_8 in [True, False]:
        pred_E = make_pool_E_pred(give_8_to_E=give_8)
        congs_E = run_funnel_cascade(
            f"System E (Pool E, give_8={give_8})", 1, 2, [(2, 0)],
            pred_E, funnel_E, cand_pp_E, ext_E
        )
        if congs_E is None:
            continue
        tree_E, pruned_E, nc_E, lc_E = build_adaptive_cover_tree(congs_E)
        used_E = {q for q, _ in pruned_E}
        S_cost = sum(1.0 / q for q, _ in pruned_E if q != 2)
        print(f"\n*** BOOM!! SYSTEM E SOLVED BY FUNNELING (give_8={give_8})!! pruned={len(pruned_E)} congs, tree={nc_E:,} nodes, cost_to_O={S_cost:.4f}, max_p={max(2*q+1 for q,_ in pruned_E):,} ***", flush=True)
        with open(rf"C:\Users\jagge\.t3\projects\erdos-558\273\data\system_E_funnel_g8_{int(give_8)}.json", "w") as f:
            json.dump({"congs": pruned_E, "tree_nodes": nc_E}, f)

        # NOW RECYCLE ALL UNUSED POOL E MODULI INTO SYSTEM O AND RUN FUNNEL CASCADE ON SYSTEM O!!
        pred_O = make_pool_O_pred(used_E)
        cand_pp_O = [
            {2: 3, 3: 2, 5: 1, 7: 1},           # 2,520
            {2: 4, 3: 3, 5: 2, 7: 1},           # 75,600
            {2: 4, 3: 3, 5: 1, 7: 1, 11: 1},    # 166,320
            {2: 4, 3: 3, 5: 2, 7: 1, 11: 1},    # 831,600 (if pre-filtered U_w <= 250k)
        ]
        ext_O = [2, 3, 5, 11, 2, 7, 13, 3, 17, 23, 19, 29]
        funnel_O = [3, 2, 3, 2, 5, 2, 3, 7, 2, 5, 11, 13]
        congs_O = run_funnel_cascade(
            f"System O (Recycled Q \\ Q_E, give_8={give_8})", 0, 1, [],
            pred_O, funnel_O, cand_pp_O, ext_O
        )
        if congs_O is not None:
            tree_O, pruned_O, nc_O, lc_O = build_adaptive_cover_tree(congs_O)
            used_O = {q for q, _ in pruned_O}
            assert used_E.isdisjoint(used_O)
            print(f"\n======================================================================", flush=True)
            print(f"COMPLETE SOLUTION TO ERDŐS PROBLEM #273 FOUND!!", flush=True)
            print(f"  System E: {len(pruned_E)} congs ({nc_E:,} nodes)", flush=True)
            print(f"  System O: {len(pruned_O)} congs ({nc_O:,} nodes)", flush=True)
            print(f"======================================================================", flush=True)
            all_primes = [2 * q + 1 for q, _ in pruned_O] + [2 * q + 1 for q, _ in pruned_E]
            base_primes = build_base_primes_and_certs(all_primes)
            def fmt(clist):
                out = []
                for q, r in sorted(clist, key=lambda x: x[0]):
                    p = 2 * q + 1
                    facs = factorize(p - 1)
                    a = find_lucas_witness(p, facs)
                    out.append({"q": q, "r": r % q, "a": a, "factors": [[pr, ex] for pr, ex in facs]})
                return out
            sol = {
                "problem": "Erdos #273",
                "mode": "EvenOddCert",
                "summary": {
                    "total_congruences": len(pruned_E) + len(pruned_O),
                    "even_congruences": len(pruned_E),
                    "odd_congruences": len(pruned_O),
                    "even_tree_nodes": nc_E,
                    "odd_tree_nodes": nc_O,
                    "max_prime": max(all_primes),
                    "min_prime": min(all_primes),
                    "base_primes_count": len(base_primes),
                },
                "base_primes": base_primes,
                "even_congs": fmt(pruned_E),
                "odd_congs": fmt(pruned_O),
                "even_tree": tree_E,
                "odd_tree": tree_O,
            }
            out_path = r"C:\Users\jagge\.t3\projects\erdos-558\273\data\solution_273.json"
            with open(out_path, "w") as f:
                json.dump(sol, f)
            print(f"Saved {out_path}!", flush=True)
            verify_solution_json(out_path, stress_count=500_000)
            return


if __name__ == "__main__":
    main()
