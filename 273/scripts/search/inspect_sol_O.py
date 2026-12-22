import json
from collections import Counter

with open(r"C:\Users\jagge\.t3\projects\erdos-558\273\data\system_O_raw.json") as f:
    raw = json.load(f)

congs = [(int(q), int(a)) for q, a in raw["congs"]]
# Check the first 98 congruences (those dividing 831,600)!
M0 = 831600
c0 = [(q, a) for q, a in congs if M0 % q == 0]
print(f"Total congs: {len(congs)}, dividing 831,600: {len(c0)}")
# Find uncovered mod 831,600 after c0!
import numpy as np
cov = np.zeros(M0, dtype=np.uint8)
for q, a in c0:
    cov[a::q] = 1
U0 = np.nonzero(cov == 0)[0]
print(f"Uncovered mod 831,600: {len(U0)} (dens={len(U0)/M0:.5f})")
for m in [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 20, 24, 30, 36]:
    cnt = Counter((U0 % m).tolist())
    print(f"  mod {m:2d}: {len(cnt):2d}/{m:2d} active -> {dict(sorted(cnt.items()))}")

print("\nFirst 20 small congruences of System O:")
for q, a in sorted(c0)[:20]:
    print(f"  q={q:4d} (p={2*q+1:4d}): x == {a:3d} (mod {q}) | a%2={a%2}, a%3={a%3}, a%6={a%6}")
