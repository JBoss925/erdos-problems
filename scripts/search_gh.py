"""Search for symmetric Generalized Hadamard matrix GH(k, L) of order m = k * L!
A symmetric m x m matrix F over Z_k such that for every 0 <= i < j < m and every d in Z_k,
  |{u in [m] : (F[i, u] - F[j, u]) % k == d}| <= L
IMMEDIATELY yields a K_{2, L+1}-free k-coloring of K_{k*m} via:
  c((x, y), (x', y')) = (F[x, x'] + y + y') % k !
Specifically:
  - GH(3, 4) of order 12 -> K_{2,5}-free 3-coloring of K_36 -> R_3(K_{2,5}) >= 37!!
  - Also check if adding a 13th row or infinity works (for K_37 -> R_3(K_{2,5}) >= 38)!
  - Also check quasi-GH over Z_3 of order 10 (for R_3(K_{2,4}) on K_30?) or Z_4 of order 9 (for R_4(K_{2,3}) on K_36?).
"""
import numpy as np
from verify import save_coloring_certificate, verify_k2t_coloring


def expand_gh_to_coloring(F, k):
    """Expand symmetric m x m matrix F over Z_k to k-coloring of K_{k*m}."""
    m = F.shape[0]
    n = k * m
    col = np.zeros((n, n), dtype=int)
    for x1 in range(m):
        for y1 in range(k):
            u = x1 * k + y1
            for x2 in range(m):
                for y2 in range(k):
                    v = x2 * k + y2
                    if u != v:
                        col[u, v] = (int(F[x1, x2]) + y1 + y2) % k
    return col


def search_sym_gh(m, k, L, max_steps=500_000, restarts=40):
    """Fast SA search for symmetric m x m matrix F over Z_k with max diff multiplicity <= L."""
    rng = np.random.default_rng(2026)
    best_global_e = 10**9
    best_global_F = None

    for r in range(restarts):
        F = rng.integers(0, k, size=(m, m), dtype=np.int32)
        F = np.triu(F) + np.triu(F, 1).T
        # Precompute diff counts: cnt[i, j, d] for i < j
        cnt = np.zeros((m, m, k), dtype=np.int32)
        energy = 0
        for i in range(m):
            for j in range(i + 1, m):
                diffs = (F[i] - F[j]) % k
                for d in range(k):
                    c = int(np.sum(diffs == d))
                    cnt[i, j, d] = c
                    if c > L:
                        energy += (c - L)

        if energy < best_global_e:
            best_global_e = energy
            best_global_F = F.copy()
        if energy == 0:
            return 0, F

        temp = 1.5
        decay = (0.02 / 1.5) ** (1.0 / (max_steps / 256))
        for step in range(max_steps):
            if (step & 255) == 0 and step > 0:
                temp *= decay
            a = int(rng.integers(0, m))
            b = int(rng.integers(0, m))
            if a > b:
                a, b = b, a
            old_v = int(F[a, b])
            new_v = (old_v + int(rng.integers(1, k))) % k

            # Changing F[a, b] (and F[b, a] if a != b) changes row a at col b, and (if a!=b) row b at col a!
            # Compute delta energy cleanly:
            delta = 0
            # Pairs (i, j) affected:
            # 1. At col b: all pairs (a, x) with x != a (and if a != b, wait: pair (a, b) is affected at BOTH col b and col a!)
            # Let's compute exact delta carefully:
            affected = []
            # Row a changed at col b: affects all (min(a, x), max(a, x)) for x != a
            # Row b changed at col a (if a != b): affects all (min(b, x), max(b, x)) for x != b
            if a == b:
                for x in range(m):
                    if x == a:
                        continue
                    i, j = (a, x) if a < x else (x, a)
                    od = (int(F[i, b]) - int(F[j, b])) % k
                    nd = ((new_v if i == a else int(F[i, b])) - (new_v if j == a else int(F[j, b]))) % k
                    if od != nd:
                        if cnt[i, j, od] > L:
                            delta -= 1
                        if cnt[i, j, nd] >= L:
                            delta += 1
                        affected.append((i, j, od, nd))
            else:
                # 1. Pairs (a, x) with x != a, x != b (affected only at col b)
                for x in range(m):
                    if x == a or x == b:
                        continue
                    i, j = (a, x) if a < x else (x, a)
                    od = (int(F[i, b]) - int(F[j, b])) % k
                    nd = ((new_v if i == a else int(F[i, b])) - (new_v if j == a else int(F[j, b]))) % k
                    if cnt[i, j, od] > L:
                        delta -= 1
                    if cnt[i, j, nd] >= L:
                        delta += 1
                    affected.append((i, j, od, nd))
                # 2. Pairs (b, x) with x != a, x != b (affected only at col a)
                for x in range(m):
                    if x == a or x == b:
                        continue
                    i, j = (b, x) if b < x else (x, b)
                    od = (int(F[i, a]) - int(F[j, a])) % k
                    nd = ((new_v if i == b else int(F[i, a])) - (new_v if j == b else int(F[j, a]))) % k
                    if cnt[i, j, od] > L:
                        delta -= 1
                    if cnt[i, j, nd] >= L:
                        delta += 1
                    affected.append((i, j, od, nd))
                # 3. Pair (a, b) affected at BOTH col b and col a!
                # At col b: old diff = (F[a,b] - F[b,b])%k, new diff = (new_v - F[b,b])%k
                # At col a: old diff = (F[a,a] - F[b,a])%k, new diff = (F[a,a] - new_v)%k
                od1 = (old_v - int(F[b, b])) % k
                nd1 = (new_v - int(F[b, b])) % k
                od2 = (int(F[a, a]) - old_v) % k
                nd2 = (int(F[a, a]) - new_v) % k
                # Compute exact change on cnt[a, b, :]
                tmp = cnt[a, b].copy()
                old_pen = int(np.sum(np.maximum(0, tmp - L)))
                tmp[od1] -= 1; tmp[nd1] += 1
                tmp[od2] -= 1; tmp[nd2] += 1
                new_pen = int(np.sum(np.maximum(0, tmp - L)))
                delta += (new_pen - old_pen)

            accept = (delta <= 0) or (rng.random() < np.exp(-delta / temp))
            if accept:
                F[a, b] = F[b, a] = new_v
                for i, j, od, nd in affected:
                    cnt[i, j, od] -= 1
                    cnt[i, j, nd] += 1
                if a != b:
                    cnt[a, b, od1] -= 1; cnt[a, b, nd1] += 1
                    cnt[a, b, od2] -= 1; cnt[a, b, nd2] += 1
                energy += delta
                if energy < best_global_e:
                    best_global_e = energy
                    best_global_F = F.copy()
                    if energy == 0:
                        print(f"  FOUND SYMMETRIC GH({k}, {L}) of order {m} on restart {r}, step {step}!!")
                        return 0, F
    print(f"  GH({k}, {L}) order {m}: best_E={best_global_e}")
    return best_global_e, best_global_F


if __name__ == "__main__":
    print("=== Searching for Symmetric GH(3, 4) of order 12 -> R_3(K_{2,5}) >= 37!! ===")
    e, F = search_sym_gh(12, 3, 4, max_steps=150_000, restarts=20)
    if e == 0:
        print("Matrix F (12 x 12 over Z_3):")
        print(F)
        col36 = expand_gh_to_coloring(F, 3)
        vi = verify_k2t_coloring(col36, 3, 5)
        print("INDEPENDENT BRUTE-FORCE VERIFICATION ON K_36:", vi)
        assert vi["valid"]
        save_coloring_certificate(
            "data/FOUND_R3_K25_K36_GH34.json", col36, 3, 2, 5,
            f"Symmetric GH(3,4) order 12 matrix F -> K_36 3-coloring (R_3(K_{{2,5}}) >= 37!)"
        )
        np.savetxt("data/GH_3_4_order12.txt", F, fmt="%d")
        print(">>> SAVED data/FOUND_R3_K25_K36_GH34.json AND data/GH_3_4_order12.txt!!")
