"""HIGH-PRIME LOW-POWER BASE + POWER-LIFT SPARSE BLS SOLVER!

Breakthrough architecture:
1. Start flat BLS at a HIGH-PRIME, LOW-POWER modulus M0 (e.g., 2^3 * 3^2 * 5 * 7 * 11 * 13 * 17 = 6,126,120
   or 2^3 * 3^2 * 5 * 7 * 11 * 13 * 23 = 8,288,280) so all big primes co-adapt together in L3 cache!
2. Then EVERY sparse lift is a SMALL-MULTIPLIER POWER LIFT (*2, *3, *5, *2, *3, *2, *7, *2, *5, *3, ...)
   which unlocks HUNDREDS of new moduli while multiplying |U| by only 2, 3, 5, or 7!
3. Solve BOTH System O (reserving System E seed + high-power/prime room) AND System E (disjoint!)!
"""
import time
import json
import numpy as np
from hierarchical_bls import is_prime, get_divisors
from test_KE_and_order import solve_flat_custom, solve_sparse_custom
from solve_complete_273 import build_adaptive_cover_tree


def check_bases():
    candidates = [
        ("2^3*3^2*5*7*11*13*17", {2:3, 3:2, 5:1, 7:1, 11:1, 13:1, 17:1}),
        ("2^3*3^2*5*7*11*13*23", {2:3, 3:2, 5:1, 7:1, 11:1, 13:1, 23:1}),
        ("2^3*3^2*5*7*11*17*23", {2:3, 3:2, 5:1, 7:1, 11:1, 17:1, 23:1}),
        ("2^3*3^2*5*7*13*17*23", {2:3, 3:2, 5:1, 7:1, 13:1, 17:1, 23:1}),
        ("2^2*3^2*5*7*11*13*17*23", {2:2, 3:2, 5:1, 7:1, 11:1, 13:1, 17:1, 23:1}),
    ]
    for label, pp in candidates:
        M = 1
        for p, e in pp.items():
            M *= p**e
        divs = get_divisors(pp)
        qs_O = [q for q in divs if q >= 3 and is_prime(2*q+1)]
        qs_O_no6 = [q for q in qs_O if q != 6]
        qs_O_no68 = [q for q in qs_O if q not in (6, 8)]
        qs_O_no614 = [q for q in qs_O if q not in (6, 14)]
        ks_E = [k for k in divs if k >= 2 and is_prime(4*k+1)]
        print(f"{label:26s} M={M:10,d} D={len(divs):4d} | S_O={sum(1/q for q in qs_O):.4f} | -6:{sum(1/q for q in qs_O_no6):.4f} | -6,14:{sum(1/q for q in qs_O_no614):.4f} | -6,8:{sum(1/q for q in qs_O_no68):.4f} | K_E:{sum(1/k for k in ks_E):.4f}", flush=True)


def run_low_power_solve(name, pp0, ext_powers, prime_pred, forbid, flat_sweeps=100, n_workers=8):
    M = 1
    for p, e in pp0.items():
        M *= p**e
    pp = dict(pp0)
    qs = sorted([q for q in get_divisors(pp) if q >= 2 and q not in forbid and prime_pred(q)])
    print(f"\n================ {name}: M0={M:,} (|Q|={len(qs)}, S={sum(1/q for q in qs):.4f}) ================", flush=True)
    U, congs = solve_flat_custom(M, qs, n_workers=n_workers, max_sweeps=flat_sweeps)
    used = set(qs) | set(forbid)

    for p in ext_powers:
        if not U:
            break
        if len(U) * p > 800_000:
            print(f"  Stopping before *{p}: N={len(U)*p:,}", flush=True)
            break
        pp_try = dict(pp)
        pp_try[p] = pp_try.get(p, 0) + 1
        pe = p ** pp_try[p]
        new_qs = sorted([q for q in get_divisors(pp_try) if q % pe == 0 and q >= 2 and q not in used and prime_pred(q)])
        U, M, pp, new_c = solve_sparse_custom(U, M, pp, p, new_qs, n_workers=12, max_sweeps=200)
        congs.extend(new_c)
        used |= {q for q, _ in new_c}
    if not U:
        tree, pruned, nc, lc = build_adaptive_cover_tree(congs)
        S_u = sum(1.0 / q for q, _ in pruned)
        print(f"*** {name} SOLVED!! pruned={len(pruned)} (from {len(congs)}), tree={nc:,} nodes, S={S_u:.4f}, max_q={max(q for q,_ in pruned):,} ***", flush=True)
        return tree, pruned, nc, lc
    return None


if __name__ == "__main__":
    check_bases()
    # Test System O without {2, 6, 14} on M0 = 2^3 * 3^2 * 5 * 7 * 11 * 13 * 17 = 6,126,120!
    # Look at the power lifts AFTER M0: *2 (2^4), *3 (3^3), *2 (2^5), *5 (5^2), *3 (3^4), *2 (2^6), *7 (7^2), *2 (2^7), *5 (5^3), *3 (3^5)!
    pp_17 = {2:3, 3:2, 5:1, 7:1, 11:1, 13:1, 17:1}
    ext_small = [2, 3, 2, 5, 2, 3, 7, 2, 5, 3, 2, 11, 19, 23]
    res_O = run_low_power_solve(
        "System O (forbid {2, 6, 14})", pp_17, ext_small,
        lambda q: is_prime(2 * q + 1), {2, 6, 14}, flat_sweeps=100, n_workers=10
    )
    if res_O is None:
        # Try with M0 = 2^3 * 3^2 * 5 * 7 * 11 * 13 * 23 = 8,288,280 (has Sophie Germain 23!)
        pp_23 = {2:3, 3:2, 5:1, 7:1, 11:1, 13:1, 23:1}
        res_O = run_low_power_solve(
            "System O (forbid {2, 6, 14}, M0_23)", pp_23, [2, 3, 2, 5, 2, 3, 7, 2, 17, 5, 3],
            lambda q: is_prime(2 * q + 1), {2, 6, 14}, flat_sweeps=100, n_workers=8
        )
    if res_O is not None:
        tree_O, pruned_O, nc_O, lc_O = res_O
        with open(r"C:\Users\jagge\.t3\projects\erdos-558\273\data\system_O_no614.json", "w") as f:
            json.dump({"congs": pruned_O}, f)
        print("Saved system_O_no614.json!!", flush=True)
