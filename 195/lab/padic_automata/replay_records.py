"""Replay the case splits of Record60.lean and Record65.lean independently.

The rank order is strict. Each trial assumes
a < b in rank order and closes under transitivity and the 4-AP rule.
A contradiction establishes b < a for all subsequent trials.
"""
from collections import deque

R = 390
TRIALS60 = [
    (24, 60), (38, 60), (-46, 60), (-51, 60), (60, -21), (60, -22),
    (-49, 60), (60, -26), (-70, 60), (22, 60), (-42, 60), (21, 60),
    (20, 60), (23, 60), (31, 55), (29, 53), (68, 55), (19, 60),
    (68, 53), (68, 48), (18, 60), (-36, 60), (64, 51), (64, 46),
    (17, 60), (60, 47), (16, 60), (60, 44),
]


TRIALS65 = [(41, 65), (28, 65), (27, 65), (29, 62), (28, 60), (29, 61), (27, 59), (80, -21), (-73, 65),
 (-81, 65), (-67, 65), (-84, 65), (82, -21), (82, -32), (-71, 65), (80, -31), (95, -29),
 (93, -29), (93, -43), (93, -44), (89, -35), (93, -45), (95, -33), (95, -45), (71, -19),
 (95, -51), (95, -66), (26, 14), (25, -7), (25, -15), (7, 16), (87, -32), (85, -32),
 (-16, 16), (65, -23), (65, -24), (-47, 65), (-66, 65), (37, 62), (24, 62), (-62, 65),
 (-65, 65), (23, 62), (62, -25), (-45, 62), (115, -48), (115, -71), (115, -72), (115, -73),
 (115, -109), (69, -29), (33, 60), (77, 60), (34, 53), (70, -29), (22, 53), (21, 53),
 (-41, 53), (78, 61), (78, 47), (79, 62), (79, 47), (30, 52), (80, 52), (80, 48), (81, 48),
 (83, 49), (49, -17), (49, -16), (47, -17), (97, 111), (101, 113), (77, 113), (106, 114),
 (91, 116), (116, 66), (122, 114), (42, -12), (96, 111), (94, 111), (92, 111), (83, 111)]


def bit(x):
    return 1 << (x + R)


def members(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1 - R
        mask ^= low


def conflict(after, before, seeds, values):
    queue = deque(seeds)
    while queue:
        a, b = queue.popleft()
        if after[a] & bit(b):
            continue
        if a == b or after[b] & bit(a):
            return True
        after[a] |= bit(b)
        before[b] |= bit(a)
        queue.extend((a, c) for c in members(after[b] & ~after[a]))
        queue.extend((c, b) for c in members(before[a] & ~before[b]))
        # Place a -> b in each of the three slots of a progression.
        d = b - a
        for slot in range(3):
            x = a - slot * d
            if x not in values or x + 3*d not in values:
                continue
            i = x + ((slot + 1) % 3) * d
            j = x + ((slot + 2) % 3) * d
            if after[i] & bit(i + d):
                queue.append((j + d, j))
            if after[j] & bit(j + d):
                queue.append((i + d, i))
    return False


def replay(n, p, q, trials):
    values = range(-6*n, 6*n+1)
    after = {x: 0 for x in values}
    before = after.copy()
    # Seed the radial subset directly. Omitting any deductions among
    # these initial edges can only make a contradiction harder to find.
    for a in values:
        for b in values:
            if b and p * abs(a) <= q * abs(b):
                after[a] |= bit(b)
                before[b] |= bit(a)
    seeds = [(n, b) for b in range(n + 1, 6*n + 1)]
    for i, (a, b) in enumerate(trials, 1):
        if conflict(after, before, seeds, values):
            raise RuntimeError(f"Unexpected early conflict before trial {i}")
        if not conflict(after.copy(), before.copy(), [(a, b)], values):
            raise RuntimeError(f"Trial {i} failed")
        seeds = [(b, a)]
    if not conflict(after, before, seeds, values):
        raise RuntimeError("Final contradiction missing")
    print(f"Verified {len(trials)} splits and the final contradiction.")


if __name__ == "__main__":
    replay(60, 4, 1, TRIALS60)
    replay(65, 389, 97, TRIALS65)
