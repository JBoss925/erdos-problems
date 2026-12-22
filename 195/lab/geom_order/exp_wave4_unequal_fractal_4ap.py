import random

def make_unequal_map(weights0, perm0, weights1, perm1, tol=1e-13):
    def make_tables(weights, perm):
        m = len(weights)
        in_lo = [0.0] * m; in_hi = [0.0] * m
        acc = 0.0
        for i in range(m):
            in_lo[i] = acc; acc += weights[i]; in_hi[i] = acc
        in_hi[-1] = 1.0
        order = sorted(range(m), key=lambda i: perm[i])
        out_lo = [0.0] * m
        acc = 0.0
        for i in order:
            out_lo[i] = acc; acc += weights[i]
        return in_lo, in_hi, out_lo

    t0 = make_tables(weights0, perm0)
    t1 = make_tables(weights1, perm1)

    def eval_pt(u):
        out = 0.0; scale = 1.0; rem = u; lvl = 0
        while scale > tol and lvl < 200:
            in_lo, in_hi, out_lo = t0 if (lvl % 2 == 0) else t1
            w = weights0 if (lvl % 2 == 0) else weights1
            m = len(w); idx = m - 1
            for i in range(m):
                if rem < in_hi[i]:
                    idx = i; break
            out += scale * out_lo[idx]
            scale *= w[idx]
            rem = (rem - in_lo[idx]) / w[idx]
            if rem < 0.0: rem = 0.0
            elif rem >= 1.0: rem = 1.0 - 1e-15
            lvl += 1
        return out + scale * rem
    return eval_pt

def search_4ap(fn, n_trials=40000, seed=42):
    rng = random.Random(seed)
    max_k = 0; best_ex = None
    for _ in range(n_trials):
        x0 = rng.random() * 0.9
        scale = 2.0 ** (-rng.uniform(0, 8))
        d = rng.random() * scale
        if x0 + 3 * d >= 1.0 or d < 1e-7:
            continue
        v0 = fn(x0); v1 = fn(x0 + d)
        if v1 == v0: continue
        inc = v1 > v0
        k = 2; prev = v1; cur = x0 + 2 * d
        while cur < 1.0 and k < 15:
            vc = fn(cur)
            if (inc and vc > prev) or ((not inc) and vc < prev):
                prev = vc; cur += d; k += 1
            else:
                break
        if k > max_k:
            max_k = k
            best_ex = (round(x0, 6), round(d, 6), 'inc' if inc else 'dec')
    return max_k, best_ex

print("=== Adaptive-Depth (scale < 1e-13) Unequal-Length Self-Similar Maps on [0, 1) ===")
tests = [
    ("m=2 alt (1/3, 2/3) (0,1)/(1,0)", [1/3, 2/3], (0, 1), [1/3, 2/3], (1, 0)),
    ("m=2 alt (1/5, 4/5) (0,1)/(1,0)", [0.2, 0.8], (0, 1), [0.2, 0.8], (1, 0)),
    ("m=2 alt asym (0.2,0.8)/(0.8,0.2)", [0.2, 0.8], (0, 1), [0.8, 0.2], (1, 0)),
    ("m=2 alt (phi^-2, phi^-1)", [0.381966, 0.618034], (0, 1), [0.381966, 0.618034], (1, 0)),
    ("m=4 unequal (1,0,3,2) [0.1,0.4,0.4,0.1]", [0.1, 0.4, 0.4, 0.1], (1, 0, 3, 2), [0.1, 0.4, 0.4, 0.1], (1, 0, 3, 2)),
    ("m=4 unequal (1,0,3,2) [0.4,0.1,0.1,0.4]", [0.4, 0.1, 0.1, 0.4], (1, 0, 3, 2), [0.4, 0.1, 0.1, 0.4], (1, 0, 3, 2)),
    ("m=4 unequal (1,3,0,2) [0.1,0.4,0.1,0.4]", [0.1, 0.4, 0.1, 0.4], (1, 3, 0, 2), [0.1, 0.4, 0.1, 0.4], (1, 3, 0, 2)),
    ("m=5 3AP-free (1,4,0,3,2) unequal!", [0.3417, 0.3774, 0.1509, 0.0368, 0.0932], (1, 4, 0, 3, 2),
                                          [0.3417, 0.3774, 0.1509, 0.0368, 0.0932], (1, 4, 0, 3, 2)),
    ("m=5 3AP-free (1,4,0,3,2) alt-rev!", [0.3417, 0.3774, 0.1509, 0.0368, 0.0932], (1, 4, 0, 3, 2),
                                          [0.0932, 0.0368, 0.1509, 0.3774, 0.3417], (3, 0, 4, 1, 2)),
]
for name, w0, p0, w1, p1 in tests:
    fn = make_unequal_map(w0, p0, w1, p1)
    mk, ex = search_4ap(fn, n_trials=40000)
    print(f"  {name:42s}: max observed AP = {mk}, witness = {ex}")
