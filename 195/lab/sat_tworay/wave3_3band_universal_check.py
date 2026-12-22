"""
Check whether Contiguous 3-Band Twin Ray [0..2] < [3..b] < [b+1..N] is UNSAT for ALL b >= 3
(once N is large enough, e.g. 5b+5), and extract the minimal core at b=12!
"""

from wave3_interleaved_shells import solve_partial_order_twin
from wave3_contiguous_twin_nogo_mus import extract_mus_3band


if __name__ == "__main__":
    print("=== Universal Check: [0..2] < [3..b] < [b+1..N] for b = 3..18 ===")
    for b in range(3, 19):
        hit = None
        for mult in [2, 3, 4, 5, 6]:
            N = mult * b + 5
            if N > 120:
                N = 120
            forced = []
            for u in range(0, 3):
                for v in range(3, N + 1):
                    forced.append((u, v))
            for u in range(3, b + 1):
                for v in range(b + 1, N + 1):
                    forced.append((u, v))
            sat, nv, nc, dt = solve_partial_order_twin(N, forced)
            if not sat:
                hit = (N, dt)
                break
            if N == 120:
                break
        print(f"  b={b:2d}: {'UNSAT at N<=' + str(hit[0]) + f' ({hit[1]:.2f}s)' if hit else 'SAT through N=120'}", flush=True)

    # Extract MUS for b=12 at N=65 if UNSAT!
    print("\n=== Checking b=12 at N=65 ===")
    forced = [(u, v) for u in range(3) for v in range(3, 66)] + [(u, v) for u in range(3, 13) for v in range(13, 66)]
    sat, _, _, dt = solve_partial_order_twin(65, forced)
    print(f"  b=12, N=65: {'SAT' if sat else 'UNSAT'} ({dt:.2f}s)")
    if not sat:
        extract_mus_3band(a=2, b=12, N=65)
