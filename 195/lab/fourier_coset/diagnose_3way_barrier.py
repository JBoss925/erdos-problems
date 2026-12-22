"""
Surgical Diagnosis of the 3-Way Base-3 Superlinear Barrier Construction:
Inspect EVERY surviving 3∤d 4-AP in barrier_3way_superlinear (mults = (M0, M1, M2))
and test whether ANY barrier ratio (M0, M1, M2) + growth factor `ratio` eliminates
100% of 3∤d 4-APs, OR exposes an exact unavoidable cross-stage 3∤d obstruction!
"""

import numpy as np


def test_3way_barriers(R_max, mults, ratio, internal="lex3_alt"):
    """
    At stage k = 1, 2, ... (with R_k = ratio^(k-1)):
      Place unplaced 0 mod 3 in [-M0*R_k, M0*R_k]
      Place unplaced 1 mod 3 in [-M1*R_k, M1*R_k]
      Place unplaced 2 mod 3 in [-M2*R_k, M2*R_k]
    Wait: ALSO test putting EACH residue class's internal order in:
      - "parity_split": 3-AP-free internal order on each newly added slice (kills 3-APs inside a single slice!)
      - "recursive_4ap": recursive order from already-placed x//3!
      - "alt_order": alternating ascending/descending order on even/odd stages!
    """
    placed = []
    seen = set()
    rank_map = {}
    stage_of = {}

    def add_elems(elems, st_tag):
        for x in elems:
            if x not in seen:
                seen.add(x)
                rank_map[x] = len(placed)
                stage_of[x] = st_tag
                placed.append(x)

    add_elems([0], (0, 0))
    R_k = 1
    k = 0
    while any(x not in seen for x in range(-R_max, R_max + 1)):
        k += 1
        for rem, mult in zip((0, 1, 2), mults):
            rad = int(round(mult * R_k))
            blk = [x for x in range(-rad, rad + 1) if x % 3 == rem and x not in seen]
            if internal == "parity_split":
                def ps(arr):
                    if len(arr) <= 1:
                        return arr
                    return ps(arr[0::2]) + ps(arr[1::2])
                blk = ps(sorted(blk))
            elif internal == "rev_mag":
                blk.sort(key=lambda x: (-abs(x), x))
            elif internal == "recursive":
                blk.sort(key=lambda x, r=rem: (0, rank_map[(x - r) // 3]) if ((x - r) // 3) in rank_map else (1, abs(x)))
            add_elems(blk, (k, rem))
        R_k = int(round(R_k * ratio))

    win = [x for x in placed if -R_max <= x <= R_max]
    pos = {x: i for i, x in enumerate(win)}
    ndiv3_list = []
    div3_cnt = 0
    for d in range(1, (2 * R_max) // 3 + 1):
        for a in range(-R_max, R_max + 1 - 3 * d):
            p0, p1, p2, p3 = pos[a], pos[a + d], pos[a + 2 * d], pos[a + 3 * d]
            if (p0 < p1 < p2 < p3) or (p0 > p1 > p2 > p3):
                if d % 3 == 0:
                    div3_cnt += 1
                else:
                    seq = (a, a + d, a + 2 * d, a + 3 * d) if p0 < p1 else (a + 3 * d, a + 2 * d, a + d, a)
                    stags = tuple(stage_of[v] for v in seq)
                    ndiv3_list.append((seq, d, stags))
    return len(ndiv3_list), div3_cnt, ndiv3_list


if __name__ == "__main__":
    print("=" * 88)
    print("SURGICAL DIAGNOSIS OF 3-WAY BASE-3 BARRIERS ON [-80, 80]")
    print("=" * 88)
    for mults, ratio, intern in [
        ((9, 3, 1), 3, "recursive"),
        ((9, 3, 1), 3, "parity_split"),
        ((9, 3, 1), 3, "rev_mag"),
        ((15, 5, 1), 3, "parity_split"),
        ((25, 5, 1), 5, "parity_split"),
        ((27, 9, 1), 3, "parity_split"),
        ((81, 9, 1), 3, "parity_split"),
        ((10, 4, 1), 4, "parity_split"),
        ((20, 5, 1), 5, "rev_mag"),
    ]:
        n_nd, n_d, exs = test_3way_barriers(80, mults, ratio, intern)
        print(f"mults={str(mults):<12} ratio={ratio} intern={intern:<12} | 3∤d={n_nd:4d} | 3|d={n_d:4d}")
        # Show residue/stage signature breakdown of 3∤d 4-APs!
        if exs:
            sig_counts = {}
            for seq, d, stags in exs:
                # Relative stage pattern: (k1-k0, r0), (k2-k0, r1), ...
                k0 = stags[0][0]
                sig = tuple((k - k0, r) for k, r in stags)
                sig_counts[sig] = sig_counts.get(sig, 0) + 1
            top_sigs = sorted(sig_counts.items(), key=lambda kv: -kv[1])[:3]
            print(f"    top 3∤d (dk, mod3) sigs: {top_sigs}")
            print(f"    example: {exs[0]}")
