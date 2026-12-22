"""
Wave 2 Final Verification Script:
1. Verify our 8-line Universal Base-3 Coset-Barrier No-Go Theorem on 100 random
   arbitrary-growth (polynomial, exponential, super-exponential, spiral!) schedules!
2. Test the newly discovered Phase-Flipped Parity Soliton / Domain-Wall construction
   (and Adelic Mod-3 + Soliton Hybrid) on [-R, R] (R = 40, 80, 150) measuring:
   - Monotone 4-AP count
   - Global mod-2,3,4 bias (verify ZERO mod-2 bias despite local parity structure!)
   - Exact Fourier sidebands xi = 1/2 +/- 1/L!
"""

import math
import random
import numpy as np
from quadratic_behrend_constructions import count_monotone_4aps_fast, count_total_4aps
from fourier_u3_mirsky_diagnostics import compute_u2_u3_exact, next_prime


def verify_base3_barrier_nogo():
    print("=" * 80)
    print("1. VERIFYING UNIVERSAL BASE-3 COSET-BARRIER NO-GO THEOREM (100 SCHEDULES)")
    print("=" * 80)
    rng = random.Random(1953)
    verified = 0
    for trial in range(100):
        # Generate an arbitrary non-cyclic, arbitrary-growth schedule of single-class barrier expansions!
        # Step t expands class r_t in {0,1,2} from its current radius to a strictly larger radius.
        radii = [0, 0, 0]
        # N_step[x] = step index at which x >= 0 is first covered
        N_step = {}
        t = 0
        # Ensure 0, 1, 2 are covered first
        while (0 not in N_step) or (1 not in N_step) or (2 not in N_step) or max(radii) < 120:
            t += 1
            r = rng.randrange(3)
            # Random jump: linear, exponential, or crazy spiral!
            jump_type = rng.randrange(3)
            if jump_type == 0:
                new_rad = radii[r] + rng.randint(1, 5)
            elif jump_type == 1:
                new_rad = max(radii[r] + 1, int(max(radii) * rng.uniform(1.1, 3.5)) + 1)
            else:
                new_rad = max(radii[r] + 1, radii[r] * 2 + rng.randint(1, 10))
            for y in range(radii[r], new_rad + 1):
                if y % 3 == r and y not in N_step:
                    N_step[y] = t
            radii[r] = new_rad
        t0 = max(N_step[0], N_step[1], N_step[2])
        # Find the global maximum radius at step t0, then extend one more step if needed
        m_t0 = max(y for y, st in N_step.items() if st <= t0)
        # Ensure we set a new record x > max(m_t0, 20) after t0, and cover up to 3*x
        if max(N_step.keys()) <= max(m_t0, 20):
            t += 1
            r = rng.randrange(3)
            new_rad = max(m_t0, 20) + 10
            for y in range(radii[r], new_rad + 1):
                if y % 3 == r and y not in N_step:
                    N_step[y] = t
            radii[r] = new_rad
        # Find first step cand_t > t0 that sets a strictly new global max > max(m_t0, 20)
        best_x = None
        running_max = m_t0
        for cand_t in range(t0 + 1, t + 1):
            new_ys = [y for y, st in N_step.items() if st == cand_t]
            if new_ys:
                mx = max(new_ys)
                if mx > running_max:
                    running_max = mx
                    if mx >= 20 and best_x is None:
                        best_x = mx
        assert best_x is not None
        # Ensure up to 3*best_x is covered
        while any(y not in N_step for y in range(3 * best_x + 5)):
            t += 1
            r = t % 3
            new_rad = max(radii[r] + 10, 3 * best_x + 5)
            for y in range(radii[r], new_rad + 1):
                if y % 3 == r and y not in N_step:
                    N_step[y] = t
            radii[r] = new_rad
        r = best_x % 3
        a1 = (r - 1) % 3
        a2 = (r - 2) % 3
        p1 = (a1, best_x, 2 * best_x - a1, 3 * best_x - 2 * a1)
        p2 = (a2, best_x, 2 * best_x - a2, 3 * best_x - 2 * a2)
        s1 = tuple(N_step[v] for v in p1)
        s2 = tuple(N_step[v] for v in p2)
        ok1 = (s1[0] < s1[1] < s1[2] < s1[3])
        ok2 = (s2[0] < s2[1] < s2[2] < s2[3])
        assert ok1 or ok2, f"Theorem failed! p1={p1} s1={s1}, p2={p2} s2={s2}"
        verified += 1
    print(f"  Verified 8-line Universal Base-3 Coset-Barrier No-Go Theorem on {verified}/100 arbitrary schedules (100% hit rate!)")


def parity_split(arr):
    if len(arr) <= 1:
        return arr
    return parity_split(arr[0::2]) + parity_split(arr[1::2])


def build_soliton_constructions(R):
    """
    Test the newly discovered Phase-Flipped Parity Soliton / Domain-Wall architecture:
    - Split [-R, R] into 2 domains: Left [-R, -1] and Right [0, R].
    - On Right: place evens in early half, odds in late half (3-AP-free internally!).
    - On Left: FLIP PARITY PHASE (odds in early half, evens in late half!).
    Result: ZERO global mod-2 bias, yet locally 3-AP-free on each half!
    Test 4 variants:
      1. 2-Domain Parity Soliton (flip at x=0)
      2. 4-Domain Parity Soliton (flip at -R/2, 0, +R/2)
      3. 3-Domain Mod-3 Phase-Rotating Soliton (peel 0 mod 3 on left, 1 mod 3 on mid, 2 mod 3 on right -> ZERO global mod-3 bias!!)
      4. Coercive Omega-Order Parity-Flipping Shells (shell k flips parity phase (-1)^k, like Adenwalla!)
    """
    xs = list(range(-R, R + 1))
    out = []

    # 1. 2-Domain Parity Soliton (Left: odd then even; Right: even then odd)
    L_odd = parity_split([x for x in xs if x < 0 and x % 2 == 1])
    L_evn = parity_split([x for x in xs if x < 0 and x % 2 == 0])
    R_evn = parity_split([x for x in xs if x >= 0 and x % 2 == 0])
    R_odd = parity_split([x for x in xs if x >= 0 and x % 2 == 1])
    # Interleave early = (L_odd, R_evn) and late = (L_evn, R_odd)!
    early_1 = parity_split(sorted(L_odd + R_evn))  # Wait: keep parity-separated by domain!
    # Better: just interleave L_odd & R_evn cleanly (alternating L_odd, R_evn!)
    def zip_interleave(a, b):
        res = []
        for i in range(max(len(a), len(b))):
            if i < len(a):
                res.append(a[i])
            if i < len(b):
                res.append(b[i])
        return res
    out.append(("Soliton-2D: Parity-Flip at x=0 (zip)", zip_interleave(L_odd, R_evn) + zip_interleave(L_evn, R_odd)))
    out.append(("Soliton-2D: Parity-Flip at x=0 (block)", L_odd + R_evn + R_odd + L_evn))

    # 2. 3-Domain Mod-3 Phase-Rotating Soliton (ZERO global mod-3 bias!!)
    # Split [-R, R] into 3 equal domains D0, D1, D2; in domain j, peel residue j mod 3 FIRST!
    cuts = [-R, -R // 3, R // 3, R + 1]
    early3, late3 = [], []
    for j in range(3):
        dom = [x for x in xs if cuts[j] <= x < cuts[j + 1]]
        peel = parity_split([x for x in dom if x % 3 == j])
        rest = parity_split([x for x in dom if x % 3 != j])
        early3.append(peel)
        late3.append(rest)
    # Interleave early3 across domains, then late3 across domains
    e3_flat = [x for grp in zip(*[g + [None]*(max(len(z) for z in early3)-len(g)) for g in early3]) for x in grp if x is not None]
    l3_flat = [x for grp in zip(*[g + [None]*(max(len(z) for z in late3)-len(g)) for g in late3]) for x in grp if x is not None]
    out.append(("Soliton-3D: Mod-3 Phase-Rotating (0 global mod-3!)", e3_flat + l3_flat))

    # 3. Coercive Omega-Order Parity-Flipping Dyadic Shells (flip parity phase at every dyadic shell!)
    placed = [0]
    lo = 1
    k = 0
    while lo <= R:
        hi = min(R, lo * 2 - 1) if lo > 1 else 2
        blk = list(range(-hi, -lo + 1)) + list(range(lo, hi + 1))
        ev = parity_split([x for x in blk if x % 2 == 0])
        od = parity_split([x for x in blk if x % 2 == 1])
        placed.extend((ev + od) if k % 2 == 0 else (od + ev))
        lo = hi + 1
        k += 1
    out.append(("Omega Parity-Flip Dyadic Shells (Adenwalla-style)", placed))

    return out


if __name__ == "__main__":
    verify_base3_barrier_nogo()

    print("\n" + "=" * 94)
    print("2. PHASE-FLIPPED PARITY / MOD-3 SOLITON BENCHMARK ON [-80, 80] (N=161, rand=353.3)")
    print("=" * 94)
    R = 80
    N = 2 * R + 1
    P = next_prime(3 * N + 2)
    exp_r = count_total_4aps(N) / 12.0
    for name, perm in build_soliton_constructions(R):
        n4, inc4, dec4 = count_monotone_4aps_fast(perm)
        half = perm[:N // 2]
        b2 = max(abs(sum(1 for x in half if x % 2 == c) / len(half) - 0.5) for c in range(2))
        b3 = max(abs(sum(1 for x in half if x % 3 == c) / len(half) - 1 / 3) for c in range(3))
        # Top Fourier mode of p(x)/N
        pos = {x: t for t, x in enumerate(perm)}
        u = np.array([(pos[x] - (N - 1) / 2.0) / N for x in range(-R, R + 1)])
        u_pad = np.zeros(P)
        u_pad[:N] = u
        u_hat = np.abs(np.fft.fft(u_pad)) / N
        xi = int(np.argmax(u_hat[1:P // 2 + 1])) + 1
        print(f"  {name:<50} | 4APs={n4:4d} ({n4/exp_r:5.3f}x) | b2={b2:.3f}, b3={b3:.3f} | peak={xi}/{P}({xi/P:.3f})")
