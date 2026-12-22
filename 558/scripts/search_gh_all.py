"""Search for symmetric Generalized Hadamard matrices GH(G, L) of order m = |G| * L
for abelian groups G, giving NEW frontier lower bounds R_{|G|}(K_{2, L+1}) >= |G|^2 * L + 1
even when |G| and L are coprime (where Lazebnik-Mubayi 2002 cannot apply!):
  1. G = Z_4 or Z_2 x Z_2, L = 3, m = 12 -> R_4(K_{2,4}) >= 49  (upper bound 53 -> gap of 4!)
  2. G = Z_5,              L = 2, m = 10 -> R_5(K_{2,3}) >= 51  (upper bound 56 -> gap of 5!)
  3. G = Z_3,              L = 5, m = 15 -> R_3(K_{2,6}) >= 46  (upper bound 49 -> gap of 3!)
  4. G = Z_6,              L = 2, m = 12 -> R_6(K_{2,3}) >= 73  (upper bound 79!)
"""
import time
from concurrent.futures import ThreadPoolExecutor
import numpy as np
from verify import save_coloring_certificate, verify_k2t_coloring


def make_group_ops(group_name):
    if group_name.startswith("Z_"):
        k = int(group_name[2:])
        add = [[(a + b) % k for b in range(k)] for a in range(k)]
        sub = [[(a - b) % k for b in range(k)] for a in range(k)]
        return k, np.array(add, dtype=np.int32), np.array(sub, dtype=np.int32)
    elif group_name == "Z2xZ2":
        k = 4
        add = [[a ^ b for b in range(4)] for a in range(4)]
        sub = [[a ^ b for b in range(4)] for a in range(4)]
        return k, np.array(add, dtype=np.int32), np.array(sub, dtype=np.int32)
    raise ValueError(group_name)


def expand_gh_group(F, add_tab):
    m = F.shape[0]
    k = add_tab.shape[0]
    n = k * m
    col = np.zeros((n, n), dtype=int)
    for x1 in range(m):
        for y1 in range(k):
            u = x1 * k + y1
            for x2 in range(m):
                f = int(F[x1, x2])
                for y2 in range(k):
                    v = x2 * k + y2
                    if u != v:
                        col[u, v] = int(add_tab[add_tab[f, y1], y2])
    return col


def search_sym_gh_worker(args):
    m, group_name, L, max_steps, seed, t_start, t_end = args
    k, add_tab, sub_tab = make_group_ops(group_name)
    rng = np.random.default_rng(seed)
    F = rng.integers(0, k, size=(m, m), dtype=np.int32)
    F = np.triu(F) + np.triu(F, 1).T

    cnt = np.zeros((m, m, k), dtype=np.int32)
    energy = 0
    for i in range(m):
        for j in range(i + 1, m):
            for u in range(m):
                d = sub_tab[F[i, u], F[j, u]]
                cnt[i, j, d] += 1
            for d in range(k):
                if cnt[i, j, d] > L:
                    energy += int(cnt[i, j, d] - L)

    best_e = energy
    best_F = F.copy()
    if energy == 0:
        return 0, best_F

    temp = t_start
    decay = (t_end / t_start) ** (1.0 / max(1, max_steps // 256))

    for step in range(max_steps):
        if (step & 255) == 0 and step > 0:
            temp *= decay
        a = int(rng.integers(0, m))
        b = int(rng.integers(0, m))
        if a > b:
            a, b = b, a
        old_v = int(F[a, b])
        new_v = (old_v + int(rng.integers(1, k))) % k

        delta = 0
        if a == b:
            for x in range(m):
                if x == a:
                    continue
                if a < x:
                    od = sub_tab[old_v, F[x, a]]
                    nd = sub_tab[new_v, F[x, a]]
                    c_od = cnt[a, x, od]
                    c_nd = cnt[a, x, nd]
                else:
                    od = sub_tab[F[x, a], old_v]
                    nd = sub_tab[F[x, a], new_v]
                    c_od = cnt[x, a, od]
                    c_nd = cnt[x, a, nd]
                if od != nd:
                    if c_od > L: delta -= 1
                    if c_nd >= L: delta += 1
        else:
            for x in range(m):
                if x == a or x == b:
                    continue
                # col b: pair (a, x)
                if a < x:
                    od = sub_tab[old_v, F[x, b]]
                    nd = sub_tab[new_v, F[x, b]]
                    if cnt[a, x, od] > L: delta -= 1
                    if cnt[a, x, nd] >= L: delta += 1
                else:
                    od = sub_tab[F[x, b], old_v]
                    nd = sub_tab[F[x, b], new_v]
                    if cnt[x, a, od] > L: delta -= 1
                    if cnt[x, a, nd] >= L: delta += 1
                # col a: pair (b, x)
                if b < x:
                    od = sub_tab[old_v, F[x, a]]
                    nd = sub_tab[new_v, F[x, a]]
                    if cnt[b, x, od] > L: delta -= 1
                    if cnt[b, x, nd] >= L: delta += 1
                else:
                    od = sub_tab[F[x, a], old_v]
                    nd = sub_tab[F[x, a], new_v]
                    if cnt[x, b, od] > L: delta -= 1
                    if cnt[x, b, nd] >= L: delta += 1
            # pair (a, b) at cols b and a
            od1 = sub_tab[old_v, F[b, b]]
            nd1 = sub_tab[new_v, F[b, b]]
            od2 = sub_tab[F[a, a], old_v]
            nd2 = sub_tab[F[a, a], new_v]
            old_pen = 0
            new_pen = 0
            for d in range(k):
                c0 = cnt[a, b, d]
                if c0 > L: old_pen += (c0 - L)
                c1 = c0 - (1 if d == od1 else 0) + (1 if d == nd1 else 0) - (1 if d == od2 else 0) + (1 if d == nd2 else 0)
                if c1 > L: new_pen += (c1 - L)
            delta += (new_pen - old_pen)

        if delta <= 0 or rng.random() < np.exp(-delta / temp):
            F[a, b] = F[b, a] = new_v
            if a == b:
                for x in range(m):
                    if x == a: continue
                    if a < x:
                        cnt[a, x, sub_tab[old_v, F[x, a]]] -= 1
                        cnt[a, x, sub_tab[new_v, F[x, a]]] += 1
                    else:
                        cnt[x, a, sub_tab[F[x, a], old_v]] -= 1
                        cnt[x, a, sub_tab[F[x, a], new_v]] += 1
            else:
                for x in range(m):
                    if x == a or x == b: continue
                    if a < x:
                        cnt[a, x, sub_tab[old_v, F[x, b]]] -= 1
                        cnt[a, x, sub_tab[new_v, F[x, b]]] += 1
                    else:
                        cnt[x, a, sub_tab[F[x, b], old_v]] -= 1
                        cnt[x, a, sub_tab[F[x, b], new_v]] += 1
                    if b < x:
                        cnt[b, x, sub_tab[old_v, F[x, a]]] -= 1
                        cnt[b, x, sub_tab[new_v, F[x, a]]] += 1
                    else:
                        cnt[x, b, sub_tab[F[x, a], old_v]] -= 1
                        cnt[x, b, sub_tab[F[x, a], new_v]] += 1
                cnt[a, b, od1] -= 1; cnt[a, b, nd1] += 1
                cnt[a, b, od2] -= 1; cnt[a, b, nd2] += 1
            energy += delta
            if energy < best_e:
                best_e = energy
                best_F = F.copy()
                if energy == 0:
                    return 0, best_F
    return best_e, best_F


def run_gh_target(name, m, group_name, L, n_workers=16, max_steps=150_000, save_stem=None):
    t0 = time.time()
    args_list = [(m, group_name, L, max_steps, 5000 + w * 997 + m * 17, 1.5, 0.02) for w in range(n_workers)]
    # Note: Python ThreadPoolExecutor has GIL, so use ProcessPoolExecutor for pure-Python parallel!
    from concurrent.futures import ProcessPoolExecutor
    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        results = list(ex.map(search_sym_gh_worker, args_list))
    results.sort(key=lambda x: x[0])
    best_e, best_F = results[0]
    dt = time.time() - t0
    k, add_tab, _ = make_group_ops(group_name)
    print(f"[SymGH] {name:22s} ({group_name}, m={m}, L={L} -> K_{k*m}): best_E={best_e:3d} top5={[r[0] for r in results[:5]]} ({dt:.2f}s)", flush=True)
    if best_e == 0:
        col = expand_gh_group(best_F, add_tab)
        vi = verify_k2t_coloring(col, k, L + 1)
        print(f"  >>> BREAKTHROUGH VERIFIED!! R_{k}(K_{{2,{L+1}}}) >= {k*m+1}!! valid={vi['valid']} max_cd={vi['max_codegree']} edges={vi['edge_counts']}", flush=True)
        assert vi["valid"]
        if save_stem:
            np.savetxt(f"data/{save_stem}_matrix.txt", best_F, fmt="%d")
            save_coloring_certificate(
                f"data/{save_stem}.json", col, k, 2, L + 1,
                f"Symmetric GH({group_name}, {L}) order {m} -> R_{k}(K_{{2,{L+1}}}) >= {k*m+1}"
            )
            print(f"  >>> SAVED data/{save_stem}.json & data/{save_stem}_matrix.txt!!", flush=True)
    return best_e, best_F


if __name__ == "__main__":
    # 1. R_4(K_{2,4}) >= 49 (upper bound 53 -> gap of 4!)
    e1, _ = run_gh_target("R_4(K_{2,4})_Z2xZ2", 12, "Z2xZ2", 3, n_workers=16, max_steps=120_000, save_stem="FOUND_R4_K24_K48_GH_Z2xZ2")
    if e1 > 0:
        run_gh_target("R_4(K_{2,4})_Z4", 12, "Z_4", 3, n_workers=16, max_steps=120_000, save_stem="FOUND_R4_K24_K48_GH_Z4")

    # 2. R_5(K_{2,3}) >= 51 (upper bound 56 -> gap of 5!)
    run_gh_target("R_5(K_{2,3})_Z5", 10, "Z_5", 2, n_workers=16, max_steps=150_000, save_stem="FOUND_R5_K23_K50_GH_Z5")

    # 3. R_3(K_{2,6}) >= 46 (upper bound 49 -> gap of 3!)
    run_gh_target("R_3(K_{2,6})_Z3", 15, "Z_3", 5, n_workers=16, max_steps=150_000, save_stem="FOUND_R3_K26_K45_GH_Z3")
