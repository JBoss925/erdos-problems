"""Verify and export small exact certificates for SmallValues.lean and baseline lower bounds."""
import numpy as np
from verify import save_coloring_certificate, verify_k2t_coloring


def build_c5():
    n = 5
    col = np.zeros((n, n), dtype=int)
    for i in range(n):
        for j in range(i + 1, n):
            d = min((j - i) % n, (i - j) % n)
            col[i, j] = col[j, i] = 0 if d == 1 else 1
    return col


def build_lw_fq(q):
    """Lazebnik-Woldar / Ling coloring on F_q^2 U {inf} (prime q) for R_q(C_4) >= q^2 + 2."""
    n = q * q + 1
    col = np.zeros((n, n), dtype=int)
    for i in range(q * q):
        x1, y1 = divmod(i, q)
        col[i, q * q] = col[q * q, i] = x1
        for j in range(i + 1, q * q):
            x2, y2 = divmod(j, q)
            c = (x1 * x2 + y1 + y2) % q
            col[i, j] = col[j, i] = c
    return col


def build_paley9():
    """K_3 x K_3 (Rook's graph / Paley(9)) 2-coloring of K_9 for R_2(K_{2,3}) >= 10."""
    n = 9
    col = np.zeros((n, n), dtype=int)
    for i in range(n):
        r1, c1 = divmod(i, 3)
        for j in range(i + 1, n):
            r2, c2 = divmod(j, 3)
            c = 0 if (r1 == r2 or c1 == c2) else 1
            col[i, j] = col[j, i] = c
    return col


def build_cubic_residues(p):
    for g in range(2, p):
        if len(set(pow(g, i, p) for i in range(1, p))) == p - 1:
            break
    cosets = [set(pow(g, 3 * i + c, p) for i in range((p - 1) // 3)) for c in range(3)]
    col = np.zeros((p, p), dtype=int)
    for i in range(p):
        for j in range(i + 1, p):
            d = (j - i) % p
            c = next(ci for ci, S in enumerate(cosets) if d in S)
            col[i, j] = col[j, i] = c
    return col, [sorted(S) for S in cosets]


def build_lm_f9_f3():
    """Lazebnik-Mubayi F_9 x F_3 3-coloring of K_27 for R_3(K_{2,4}) >= 28.
    F_9 = F_3[x]/(x^2 + 1). pi(a + b*x) = a."""
    # elements of F_9: (a, b) with a, b in {0,1,2}
    def mul_f9(u, v):
        return ((u[0] * v[0] - u[1] * v[1]) % 3, (u[0] * v[1] + u[1] * v[0]) % 3)
    verts = [(a, b, y) for a in range(3) for b in range(3) for y in range(3)]
    n = 27
    col = np.zeros((n, n), dtype=int)
    for i in range(n):
        a1, b1, y1 = verts[i]
        for j in range(i + 1, n):
            a2, b2, y2 = verts[j]
            p0, _ = mul_f9((a1, b1), (a2, b2))
            c = (p0 + y1 + y2) % 3
            col[i, j] = col[j, i] = c
    return col


def build_lm_f8_f4():
    """Lazebnik-Mubayi F_8 x F_4 4-coloring of K_32 for R_4(K_{2,3}) >= 33.
    F_8 = F_2[x]/(x^3 + x + 1). pi(a0 + a1*x + a2*x^2) = (a0, a1) in F_2^2."""
    def mul_f8(u, v):
        # u, v are 3-bit ints
        res = 0
        for i in range(3):
            if (u >> i) & 1:
                res ^= (v << i)
        # reduce mod x^3 + x + 1 (0b1011)
        for bit in range(4, 2, -1):
            if (res >> bit) & 1:
                res ^= (0b1011 << (bit - 3))
        return res
    verts = [(x, y) for x in range(8) for y in range(4)]
    n = 32
    col = np.zeros((n, n), dtype=int)
    for i in range(n):
        x1, y1 = verts[i]
        for j in range(i + 1, n):
            x2, y2 = verts[j]
            prod = mul_f8(x1, x2)
            pi_prod = prod & 0b11
            c = pi_prod ^ y1 ^ y2
            col[i, j] = col[j, i] = c
    return col


if __name__ == "__main__":
    cases = [
        ("data/cert_R2_C4_K5.json", build_c5(), 2, 2, 2, "C_5 2-coloring of K_5 (R_2(C_4) >= 6)"),
        ("data/cert_R3_C4_K10.json", build_lw_fq(3), 3, 2, 2, "Lazebnik-Woldar F_3^2 U {inf} 3-coloring of K_10 (R_3(C_4) >= 11)"),
        ("data/cert_R2_K23_K9.json", build_paley9(), 2, 2, 3, "K_3 x K_3 (Paley(9)) 2-coloring of K_9 (R_2(K_{2,3}) >= 10)"),
        ("data/cert_R3_K24_K27_LM.json", build_lm_f9_f3(), 3, 2, 4, "Lazebnik-Mubayi F_9 x F_3 3-coloring of K_27 (R_3(K_{2,4}) >= 28)"),
        ("data/cert_R4_K23_K32_LM.json", build_lm_f8_f4(), 4, 2, 3, "Lazebnik-Mubayi F_8 x F_4 4-coloring of K_32 (R_4(K_{2,3}) >= 33)"),
    ]
    col19, cosets19 = build_cubic_residues(19)
    cases.append(("data/cert_R3_K23_K19.json", col19, 3, 2, 3, f"Z_19 cubic residues {cosets19} (R_3(K_{{2,3}}) >= 20)"))
    col31, cosets31 = build_cubic_residues(31)
    cases.append(("data/cert_R3_K25_K31.json", col31, 3, 2, 5, f"Z_31 cubic residues {cosets31} (R_3(K_{{2,5}}) >= 32)"))

    for path, col, k, s, t, desc in cases:
        p = save_coloring_certificate(path, col, k, s, t, desc)
        v = p["verification"]
        print(f"OK {path}: {p['proves']} | valid={v['valid']} max_cd={v['max_codegree']} edges={v['edge_counts']} degs={v['deg_ranges']}")
