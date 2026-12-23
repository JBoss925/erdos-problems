"""Replay the 28 case splits of Erdos195/Record60.lean independently.

Use integers in [-360,360]. The rank order is strict. Each trial assumes
a < b in rank order and closes under transitivity and the 4-AP rule.
A contradiction establishes b < a for all subsequent trials.
"""
from collections import deque

R = 360
VALUES = range(-R, R + 1)
TRIALS = [
    (24, 60), (38, 60), (-46, 60), (-51, 60), (60, -21), (60, -22),
    (-49, 60), (60, -26), (-70, 60), (22, 60), (-42, 60), (21, 60),
    (20, 60), (23, 60), (31, 55), (29, 53), (68, 55), (19, 60),
    (68, 53), (68, 48), (18, 60), (-36, 60), (64, 51), (64, 46),
    (17, 60), (60, 47), (16, 60), (60, 44),
]


def bit(x):
    return 1 << (x + R)


def members(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1 - R
        mask ^= low


def conflict(after, before, seeds):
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
            if x not in VALUES or x + 3*d not in VALUES:
                continue
            i = x + ((slot + 1) % 3) * d
            j = x + ((slot + 2) % 3) * d
            if after[i] & bit(i + d):
                queue.append((j + d, j))
            if after[j] & bit(j + d):
                queue.append((i + d, i))
    return False


def main():
    after = {x: 0 for x in VALUES}
    before = after.copy()
    # Seed the radial subset directly. Omitting any deductions among
    # these initial edges can only make a contradiction harder to find.
    for a in VALUES:
        for b in VALUES:
            if b and 4 * abs(a) <= abs(b):
                after[a] |= bit(b)
                before[b] |= bit(a)
    seeds = [(60, b) for b in range(61, R + 1)]
    for i, (a, b) in enumerate(TRIALS, 1):
        if conflict(after, before, seeds):
            raise RuntimeError(f"Unexpected early conflict before trial {i}")
        if not conflict(after.copy(), before.copy(), [(a, b)]):
            raise RuntimeError(f"Trial {i} failed")
        seeds = [(b, a)]
    if not conflict(after, before, seeds):
        raise RuntimeError("Final contradiction missing")
    print(f"Verified {len(TRIALS)} splits and the final contradiction.")


if __name__ == "__main__":
    main()
