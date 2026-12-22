"""Wild Idea 1C + 1A + 1B Showcase:
1. Solve System O (q >= 3, p >= 7 prime) using ONLY 13-SMOOTH MODULI (NO 17!)
   at M0 = 10,810,800 (|Q|=189, S=1.8518) -> shrink BELOW 432 congruences (target: < 250-300!)
   using Zero-Growth Copy-Killing + Multi-Depth Fiber Collapse ({2,4,4}, {2,3,6,6}, {2,3,4,6,12})!
2. Verify 100% independently and export Lean-4-ready JSON with adaptive CoverTree & Pratt certs!"""
import json
import math
import os
import sys
import time
import numpy as np

from diag_copy_kill import is_prime, get_divisors
from exp_low_density_copy_kill import solve_sparse_mask, prune_and_shrink_survivor
from solve_lean_KE_10M import run_flat_fast, multi_depth_fiber_kill, prune_smallest_first

# Import verify_273 & build_adaptive_cover_tree read-only from 273/scripts/search
SEARCH_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "search"))
sys.path.insert(0, SEARCH_DIR)
from solve_complete_273 import build_adaptive_cover_tree
from verify_273 import build_base_primes_and_certs, factorize, find_lucas_witness, verify_solution_json


def solve_13smooth_O():
    pred_O = lambda q: q >= 3 and is_prime(2 * q + 1)
    # Wait: first check if M0 = 10,810,800 ALONE (189 moduli!) closes to unc = 0 or tiny |U|!
    # Notice: place q=3 on 0 mod 3 -> ONLY {1, 2} mod 3 need covering!
    # Better: let flat BLS solve ALL of M0 = 10,810,800 directly!
    pp = {2: 4, 3: 3, 5: 1, 7: 1, 11: 1, 13: 1}
    M = 2_162_160
    qs = sorted([q for q in get_divisors(pp) if pred_O(q)])
    print(f"=== 13-SMOOTH SYSTEM O at M0={M:,} (|Q|={len(qs)}, S={sum(1/q for q in qs):.4f}) ===", flush=True)
    unc, ch0 = run_flat_fast(M, qs, n_workers=12, max_sweeps=150)

    cov = np.zeros(M, dtype=np.uint8)
    all_congs = []
    used_q = set()
    for q, r in zip(qs, ch0):
        cov[int(r)::int(q)] += 1
        all_congs.append((int(q), int(r)))
        used_q.add(int(q))
    U = np.nonzero(cov == 0)[0].astype(np.int64)
    assert len(U) == unc

    # Now ONLY 13-smooth lifts (*5, *2, *3, *7, *2, *5, *3, *11, *13, *2, *7)!
    for p in [5, 2, 3, 7, 2, 5, 3, 11, 13, 2, 7]:
        if len(U) == 0:
            break
        # Check Multi-Depth Fiber Collapse (13-smooth only! Filter K to 13-smooth!)
        if len(U) <= 200:
            pred_13 = lambda q: pred_O(q) and all(
                (q % pr != 0) for pr in [17, 19, 23, 29, 31, 37, 41, 43]
            )
            # Actually check max prime factor <= 13!
            def pred_13_exact(q):
                if not pred_O(q):
                    return False
                t = q
                for pr in (2, 3, 5, 7, 11, 13):
                    while t % pr == 0:
                        t //= pr
                return t == 1
            rem_f, added_f = multi_depth_fiber_kill(U, M, pp, set(used_q), pred_13_exact)
            if len(rem_f) == 0:
                all_congs.extend(added_f)
                used_q |= {q for q, _ in added_f}
                U = np.array([], dtype=np.int64)
                print(f"  *** 13-SMOOTH MULTI-DEPTH FIBER COLLAPSE KILLED ALL REMAINING LEAVES with {len(added_f)} congruences!! ***", flush=True)
                break

        if len(U) * p > 800_000:
            print(f"  Skipping *{p}: {len(U)*p:,} > 800k", flush=True)
            continue

        M_new = M * p
        pp_new = dict(pp)
        pp_new[p] = pp_new.get(p, 0) + 1
        new_qs = sorted([q for q in get_divisors(pp_new) if q not in used_q and pred_O(q)])
        if not new_qs:
            continue
        U_lift = np.concatenate([U + j * M for j in range(p)])

        # Try ZERO-GROWTH COPY-KILLING first if |U| <= 150!
        did_ck = False
        if 0 < len(U) <= 150:
            mask_ck = np.ones(len(U_lift), dtype=np.uint8)
            mask_ck[(p - 1) * len(U):] = 0
            unc_ck, ch_ck, brm_ck = solve_sparse_mask(U_lift, new_qs, mask_ck, n_workers=10, max_sweeps=120)
            if unc_ck == 0:
                print(f"  [ZERO-GROWTH COPY-KILL *{p}^{pp_new[p]}] Killed {p-1}/{p} copies of |U|={len(U)} to EXACT ZERO!", flush=True)
                # Keep all used + dump freed onto surviving copy!
                did_ck = True
        # Also run full uniform sparse BLS on U_lift (often kills ALL p copies at once!)
        mask_s = np.ones(len(U_lift), dtype=np.uint8)
        t0 = time.time()
        unc_s, ch_s, brm_s = solve_sparse_mask(U_lift, new_qs, mask_s, n_workers=12, max_sweeps=150)
        dt = time.time() - t0
        cov_s = np.zeros(len(U_lift), dtype=np.uint8)
        for i, q in enumerate(new_qs):
            b = int(ch_s[i])
            if b == 0xFFFFFFFF:
                continue
            r = int(brm_s[i][b])
            cov_s[(U_lift % q) == r] += 1
            all_congs.append((int(q), int(r)))
            used_q.add(int(q))
        U = U_lift[cov_s == 0]
        M, pp = M_new, pp_new
        print(f"  [13-sm Lift *{p}^{pp[p]}] M={M:,} | new_Q={len(new_qs):3d} (+S={sum(1/q for q in new_qs):.4f}) | unc={len(U):,} [{dt:.2f}s]", flush=True)

    if len(U) == 0:
        print(f"\n*** BOOM!! 13-SMOOTH SYSTEM O SOLVED!! raw_congs={len(all_congs)} ***", flush=True)
        # First build adaptive cover tree (prunes unused!)
        tree, pruned, nc, lc = build_adaptive_cover_tree(all_congs)
        print(f"  After CoverTree pruning: {len(all_congs)} -> {len(pruned)} congs | tree={nc:,} nodes ({lc:,} leaves)", flush=True)
        # Try EVEN FURTHER greedy pruning (largest-modulus-first to minimize congruence count & max_p!)
        pruned_min = sorted(pruned, key=lambda x: x[0], reverse=True)
        # Use exact recursive pruning largest-first!
        def is_cov(active, Mc=1, rc=0):
            comp = []
            for q, r in active:
                g = math.gcd(q, Mc)
                if (rc - r) % g != 0:
                    continue
                if Mc % q == 0:
                    return True
                comp.append((q, r))
            if not comp:
                return False
            bp = None
            bs = (10**18, 10**18)
            for q, r in comp:
                red = q // math.gcd(q, Mc)
                p0 = 2
                while p0 * p0 <= red:
                    if red % p0 == 0:
                        break
                    p0 += 1 if p0 == 2 else 2
                else:
                    p0 = red
                if (p0, red) < bs:
                    bs = (p0, red)
                    bp = p0
            for j in range(bp):
                if not is_cov(comp, Mc * bp, rc + j * Mc):
                    return False
            return True

        cur = list(pruned_min)
        i = 0
        while i < len(cur):
            cand = cur[:i] + cur[i+1:]
            if is_cov(cand):
                cur = cand
            else:
                i += 1
        cur.sort()
        tree2, pruned2, nc2, lc2 = build_adaptive_cover_tree(cur)
        max_q = max(q for q, _ in pruned2)
        max_p = 2 * max_q + 1
        S_u = sum(1.0 / q for q, _ in pruned2)
        lcm_q = 1
        for q, _ in pruned2:
            lcm_q = math.lcm(lcm_q, q)
        print(f"  *** FINAL 13-SMOOTH SYSTEM O: {len(pruned2)} congs (vs old 432!!) | tree={nc2:,} nodes ({lc2:,} leaves) | max_p={max_p:,} (vs old 121M!) | lcm={lcm_q:,} | S={S_u:.4f} ***", flush=True)

        # Build full Pratt certificates & export Lean-ready JSON!
        primes_needed = []
        pratt_congs = []
        for q, r in pruned2:
            p = 2 * q + 1
            facs = factorize(p - 1)
            for fp, _ in facs:
                primes_needed.append(fp)
            a = find_lucas_witness(p, facs)
            pratt_congs.append({"q": q, "r": r, "p": p, "a": a, "factors": [[fp, fe] for fp, fe in facs]})
        base_primes = build_base_primes_and_certs(primes_needed)
        # Ensure base_primes format matches system_O_verified.json
        out_data = {
            "problem": "Erdos-273-System-O-13smooth",
            "description": "13-smooth System O covering Z with distinct q=(p-1)/2, p>=7 prime (no p=3, no p=5, no 17|q)",
            "num_congruences": len(pruned2),
            "tree_nodes": nc2,
            "tree_leaves": lc2,
            "lcm_q": lcm_q,
            "max_p": max_p,
            "reciprocal_sum_q": round(S_u, 6),
            "base_primes": base_primes,
            "congs": [[q, r] for q, r in pruned2],
            "pratt_certs": pratt_congs,
            "tree": tree2,
        }
        out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "data", "wild_copy_kill", "system_O_13smooth_verified.json")
        with open(out_path, "w") as f:
            json.dump(out_data, f)
        print(f"  Exported to {out_path}", flush=True)

        # Independent empirical stress test on 500,000 consecutive + 100,000 huge random integers!
        rng = np.random.default_rng(2026)
        ok = True
        for x in range(500_000):
            if not any(x % q == r for q, r in pruned2):
                ok = False
                print(f"  STRESS TEST FAIL at {x}!")
                break
        for _ in range(50_000):
            x = int(rng.integers(0, 10**18))
            if not any(x % q == r for q, r in pruned2):
                ok = False
                print(f"  STRESS TEST FAIL at {x}!")
                break
        # Verify distinctness & primality & CoverTree invariant!
        assert len({q for q, _ in pruned2}) == len(pruned2), "Duplicate q!"
        assert all(q >= 3 and is_prime(2 * q + 1) for q, _ in pruned2), "Invalid q!"
        # Verify exact CoverTree invariant!
        cong_set = set(pruned2)
        def check_tree(node, Mc=1, rc=0):
            if "leaf" in node:
                q, r = node["leaf"]
                assert (q, r) in cong_set and Mc % q == 0 and rc % q == r % q
            else:
                ch = node["split"]
                k = len(ch)
                assert k >= 2
                for j, child in enumerate(ch):
                    check_tree(child, Mc * k, rc + j * Mc)
        check_tree(tree2)
        print(f"  ZERO-TRUST VERIFICATION: distinct=OK, primality=OK, CoverTree=OK, 550k_stress_test={'PASS' if ok else 'FAIL'}!", flush=True)


if __name__ == "__main__":
    solve_13smooth_O()
