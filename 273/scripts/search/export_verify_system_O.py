"""Prune, certify (Pratt + CoverTree), export, and independently verify our complete System O solution!

Produces `273/data/system_O_verified.json`:
- Complete finite covering system of Z using strictly distinct moduli q = (p - 1)/2 with p >= 7 prime
  (i.e. System O of Erdős Problem #273 — NO q = 1 (p = 3) and NO q = 2 (p = 5)!).
- Together with the single congruence x == 0 (mod 2) (p = 3), this immediately gives a complete
  covering system of Z with distinct moduli p - 1 avoiding p = 5 (m = 4)!
- Compatible 1-to-1 with @lean-273's CoverTree + PrimeBST + PrattStep Lean 4 verifier.
"""
import json
import random
import time
from collections import Counter

from solve_complete_273 import build_adaptive_cover_tree
from solve_E_high_margin import prune_smallest_first
from verify_273 import (
    build_base_primes_and_certs, factorize, find_lucas_witness,
    verify_pratt_step, verify_tree, is_prime_mr
)


def main():
    t0 = time.time()
    raw_path = r"C:\Users\jagge\.t3\projects\erdos-558\273\data\system_O_raw.json"
    with open(raw_path, "r") as f:
        raw = json.load(f)
    congs_raw = [(int(q), int(a) % int(q)) for q, a in raw["congs"]]
    print(f"Loaded System O raw: {len(congs_raw)} congs", flush=True)

    # 1. Build adaptive CoverTree first (already drops unused congs from 554 -> 465)
    tree0, pruned0, nc0, lc0 = build_adaptive_cover_tree(congs_raw)
    print(f"After adaptive CoverTree: {len(pruned0)} congs, {nc0:,} tree nodes, {lc0:,} leaves", flush=True)

    # 2. Prune smallest-modulus-first AND largest-modulus-first? Let's prune largest-first to minimize count & max_p!
    # Actually test pruning ALL redundant congruences (largest q first -> shrinks max_p AND count!)
    all_p = {q: [p for p, _ in factorize(q)] for q, _ in pruned0}

    def covers_Z(clist):
        active = [(q, r % q, q) for q, r in clist]
        stack = [(1, 0, active)]
        nodes = 0
        while stack:
            Mc, rem, act = stack.pop()
            nodes += 1
            if nodes > 400_000:
                return False
            if any(qe == 1 for _, _, qe in act):
                continue
            if not act:
                return False
            scores = {}
            imm = {}
            for q, _, qe in act:
                inv = 1.0 / qe
                for p in all_p[q]:
                    if qe % p == 0:
                        scores[p] = scores.get(p, 0.0) + inv
                        if qe == p:
                            imm[p] = imm.get(p, 0) + 1
            best_p = max(scores.keys(), key=lambda p: (imm.get(p, 0) / p + scores[p]) / (p ** 0.5))
            next_M = Mc * best_p
            for j in range(best_p):
                crem = rem + j * Mc
                cact = []
                for q, r, qe in act:
                    if qe % best_p == 0:
                        g_new = q // (qe // best_p)
                        if (crem - r) % g_new == 0:
                            cact.append((q, r, qe // best_p))
                    else:
                        cact.append((q, r, qe))
                stack.append((next_M, crem, cact))
        return True

    # Prune largest q first to minimize max prime and total congruences!
    cur = sorted(pruned0, key=lambda x: x[0], reverse=True)
    i = 0
    dropped = 0
    while i < len(cur):
        trial = cur[:i] + cur[i+1:]
        if covers_Z(trial):
            cur = trial
            dropped += 1
        else:
            i += 1
    cur.sort(key=lambda x: x[0])
    tree, pruned, nc, lc = build_adaptive_cover_tree(cur)
    print(f"After full pruning (dropped {dropped}): {len(pruned)} congs, {nc:,} tree nodes, {lc:,} leaves", flush=True)

    # Build Pratt certificates!
    all_primes = [2 * q + 1 for q, _ in pruned]
    base_primes = build_base_primes_and_certs(all_primes)

    odd_congs_json = []
    for q, r in sorted(pruned, key=lambda x: x[0]):
        p = 2 * q + 1
        facs = factorize(p - 1)
        a = find_lucas_witness(p, facs)
        odd_congs_json.append({
            "q": q,
            "r": r % q,
            "a": a,
            "factors": [[pr, ex] for pr, ex in facs],
        })

    # Compute exact lcm
    import math
    lcm_q = 1
    for q, _ in pruned:
        lcm_q = math.lcm(lcm_q, q)

    out = {
        "problem": "Erdos #273 (System O — Complete Harder Half, p >= 7)",
        "summary": {
            "congruences": len(odd_congs_json),
            "tree_nodes": nc,
            "tree_leaves": lc,
            "min_q": min(q for q, _ in pruned),
            "max_q": max(q for q, _ in pruned),
            "min_prime": min(all_primes),
            "max_prime": max(all_primes),
            "lcm_q": lcm_q,
            "lcm_q_factors": factorize(lcm_q),
            "reciprocal_sum_q": round(sum(1.0 / q for q, _ in pruned), 6),
            "base_primes_count": len(base_primes),
        },
        "base_primes": base_primes,
        "odd_congs": odd_congs_json,
        "odd_tree": tree,
    }

    out_path = r"C:\Users\jagge\.t3\projects\erdos-558\273\data\system_O_verified.json"
    with open(out_path, "w") as f:
        json.dump(out, f)
    print(f"Exported {out_path} in {time.time()-t0:.2f}s!", flush=True)
    print("Summary:", json.dumps(out["summary"], indent=2), flush=True)

    # INDEPENDENT ZERO-TRUST VERIFICATION!
    print("\n=== INDEPENDENT ZERO-TRUST VERIFICATION ===", flush=True)
    with open(out_path, "r") as f:
        data = json.load(f)
    certified = {2}
    for entry in data["base_primes"]:
        verify_pratt_step(entry["p"], entry["a"], entry["factors"], certified)
        certified.add(entry["p"])
    print(f"[OK] Verified {len(data['base_primes'])} base_primes Pratt certificates.")

    cong_set = set()
    prev_q = 2  # strictly > 2 -> all p = 2q+1 >= 7!
    for entry in data["odd_congs"]:
        q, r = entry["q"], entry["r"]
        assert q > prev_q, f"Not strictly increasing / > 2 at q={q}"
        prev_q = q
        assert 0 <= r < q
        p = 2 * q + 1
        assert p >= 7
        verify_pratt_step(p, entry["a"], entry["factors"], certified)
        cong_set.add((q, r))
    print(f"[OK] Verified all {len(cong_set)} moduli q >= 3 strictly distinct and every p = 2q+1 >= 7 rigorously prime!")

    vn, vl = verify_tree(data["odd_tree"], cong_set)
    print(f"[OK] Verified CoverTree ({vn:,} nodes, {vl:,} leaves) covers 100% of Z!")

    # Empirical stress test: 100,000 consecutive + 500,000 random huge integers!
    clist = sorted(cong_set)
    for x in range(-50_000, 50_000):
        if not any((x - r) % q == 0 for q, r in clist):
            raise AssertionError(f"UNCOVERED x={x}")
    rng = random.Random(273273)
    for _ in range(500_000):
        x = rng.randint(-10**30, 10**30)
        if not any((x - r) % q == 0 for q, r in clist):
            raise AssertionError(f"UNCOVERED RANDOM x={x}")
    print("[OK] Stress-tested 100,000 consecutive + 500,000 random huge integers up to 10^30: 100% COVERED!")


if __name__ == "__main__":
    main()
