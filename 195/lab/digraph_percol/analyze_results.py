"""
analyze_results.py
Independent Python verification, power-law fitting, spectral/residue diagnostics,
and Closed-3-AP legality audit for Track 1 (Corridor I: D(P_n) & sqrt(R) Percolation).
"""
import os
import sys
import csv
import math
from collections import Counter
import numpy as np

LAB_DIR = os.path.dirname(os.path.abspath(__file__))


def verify_4ap_and_closed3ap(seq):
    """Exact independent check of:
    1. All entries distinct
    2. Zero monotone 4-APs inside seq
    3. Closed-3-AP Prefix Law: for every monotone 3-AP a < b < c in seq,
       2c - b is ALSO in seq and precedes c!
    """
    pos = {}
    for i, x in enumerate(seq):
        if x in pos:
            return False, f"duplicate {x} at {pos[x]} and {i}", 0, 0
        pos[x] = i
    n = len(seq)
    n_4ap = 0
    n_open_3ap = 0
    first_4ap = None
    first_open = None
    for i in range(n):
        a = seq[i]
        for j in range(i + 1, n):
            b = seq[j]
            c = 2 * b - a
            pc = pos.get(c, -1)
            if pc > j:
                d = 3 * b - 2 * a
                pd = pos.get(d, -1)
                if pd == -1:
                    n_open_3ap += 1
                    if first_open is None:
                        first_open = (a, b, c, d, i, j, pc)
                elif pd > pc:
                    n_4ap += 1
                    if first_4ap is None:
                        first_4ap = (a, b, c, d, i, j, pc, pd)
    ok = (n_4ap == 0 and n_open_3ap == 0)
    info = f"4APs={n_4ap} (first={first_4ap}), open3APs={n_open_3ap} (first={first_open})"
    return ok, info, n_4ap, n_open_3ap


def analyze_percolation_csv():
    path = os.path.join(LAB_DIR, "percolation_results.csv")
    if not os.path.exists(path):
        print("No percolation_results.csv yet.")
        return
    rows = []
    with open(path, "rb") as fb:
        raw = fb.read(2)
    enc = "utf-16" if raw in (b"\xff\xfe", b"\xfe\xff") else "utf-8"
    with open(path, "r", encoding=enc) as f:
        reader = csv.DictReader(f)
        for r in reader:
            rows.append(r)

    print("=== POWER-LAW FIT: n_cyc(R) = c * R^alpha ===")
    by_mode = {}
    for r in rows:
        by_mode.setdefault(r["mode"], []).append(r)

    for mode in ["random_raw", "random_source", "random_acyclic_source"]:
        if mode not in by_mode:
            continue
        Rs = []
        Ys = []
        for r in by_mode[mode]:
            R = float(r["R"])
            if mode == "random_acyclic_source":
                y = float(r["mean_deadlock"])
            else:
                y = float(r["mean_n_cyc"])
            if y > 0:
                Rs.append(R)
                Ys.append(y)
        if len(Rs) >= 2:
            logR = np.log(Rs)
            logY = np.log(Ys)
            alpha, logc = np.polyfit(logR, logY, 1)
            c = math.exp(logc)
            # Also fit exact R^0.5 coefficient on R >= 200
            ratios = [y / math.sqrt(R) for R, y in zip(Rs, Ys)]
            print(f"  {mode:24s}: Y ~ {c:.3f} * R^{alpha:.4f}  | Y/sqrt(R) = {[round(x, 3) for x in ratios]}")


def audit_adic_orders():
    """Check Closed-3-AP and 4-AP legality of 2adic_full, 2adic_shell, 3adic_full, 3adic_shell."""
    print("\n=== ADIC ORDER LEGALITY AUDIT (R=50) ===")
    R = 50
    vals = list(range(-R, R + 1))

    def key2(x, bits=16):
        u = x & ((1 << bits) - 1)
        r = 0
        for _ in range(bits):
            r = (r << 1) | (u & 1)
            u >>= 1
        return r

    def key3(x, trits=10):
        p3 = 3 ** trits
        u = x % p3
        r = 0
        for _ in range(trits):
            r = r * 3 + (u % 3)
            u //= 3
        return r

    def shell(v):
        av = abs(v)
        sh = 0
        p = 1
        while av >= p:
            sh += 1
            p <<= 1
        return sh

    orders = {
        "2adic_full": sorted(vals, key=lambda v: key2(v)),
        "3adic_full": sorted(vals, key=lambda v: key3(v)),
        "2adic_shell": sorted(vals, key=lambda v: (shell(v), key2(v))),
        "3adic_shell": sorted(vals, key=lambda v: (shell(v), key3(v))),
    }
    for name, seq in orders.items():
        ok, info, n4, nopen = verify_4ap_and_closed3ap(seq)
        print(f"  {name:14s}: legal_prefix={ok} | {info}")


def analyze_sequence_file(path):
    if not os.path.exists(path):
        return
    with open(path, "r") as f:
        seq = [int(line.strip()) for line in f if line.strip()]
    n = len(seq)
    if n == 0:
        return
    print(f"\n=== SEQUENCE DIAGNOSTICS: {os.path.basename(path)} (n={n}) ===")
    if n <= 4000:
        ok, info, n4, nopen = verify_4ap_and_closed3ap(seq)
        print(f"  Independent verify: closed3ap_and_4ap_free={ok} | {info}")
    # Compute exact cover time T(r) for r = 1..max_covered
    pos = {x: i for i, x in enumerate(seq)}
    max_r = 0
    T = {}
    cur_max = 0
    for r in range(0, 2000):
        if r in pos and (-r) in pos:
            cur_max = max(cur_max, pos[r], pos[-r])
            T[r] = cur_max + 1
            max_r = r
        else:
            break
    print(f"  Covered [-{max_r}, {max_r}] in n={n} steps; max|x|={max(abs(x) for x in seq)}")
    checkpoints = [r for r in [5, 10, 20, 30, 50, 75, 100, 150, 200, 300, 500] if r <= max_r]
    print("  T(r)/r profile:", ", ".join(f"r={r}:{T[r]/r:.3f}" for r in checkpoints))

    # Residue distribution of first half vs second half and overall
    for mod in [2, 3, 4, 6, 8]:
        cnt = Counter(x % mod for x in seq)
        dist = [round(cnt[k] / n, 3) for k in range(mod)]
        print(f"  mod {mod}: {dist}")

    # 2-adic and 3-adic valuation distribution
    def val_p(x, p):
        if x == 0:
            return -1
        x = abs(x)
        v = 0
        while x % p == 0:
            v += 1
            x //= p
        return v

    v2_cnt = Counter(val_p(x, 2) for x in seq[:min(n, 500)])
    v3_cnt = Counter(val_p(x, 3) for x in seq[:min(n, 500)])
    print(f"  v2 (first 500): {dict(sorted(v2_cnt.items()))}")
    print(f"  v3 (first 500): {dict(sorted(v3_cnt.items()))}")

    # Sign balance and early prefix
    pos_frac = sum(1 for x in seq if x > 0) / n
    print(f"  pos_frac={pos_frac:.3f}, first 30: {seq[:30]}")


if __name__ == "__main__":
    analyze_percolation_csv()
    audit_adic_orders()
    for arg in sys.argv[1:]:
        analyze_sequence_file(arg)
