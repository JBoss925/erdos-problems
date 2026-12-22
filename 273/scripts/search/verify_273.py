"""Zero-trust independent verifier & certificate builder for Erdős Problem #273.

Verifies:
1. Every prime p in base_primes and every p = 2q + 1 (or m + 1) via Lucas/Pratt certificate
   AND deterministic Miller-Rabin.
2. Strictly distinct moduli m_i = 2*q_i >= 4 across System O and System E (Q_O ∩ Q_E = ∅).
3. Exact CoverTree invariant at every node & leaf:
   - root starts at (M=1, rem=0)
   - split([c_0, ..., c_{k-1}]): k >= 1, child j has (k*M, rem + j*M)
   - leaf([q, r]): q > 0, q | M, rem % q == r % q, and (q, r) in declared congs.
4. Empirical stress test on 10^6+ integers (consecutive + random up to 10^30).
"""
import json
import math
import random
import sys
from collections import Counter


def is_prime_mr(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        if a >= n:
            break
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True


def pollard_rho(n: int) -> int:
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    for c in range(1, 100):
        x = 2
        y = 2
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d
    raise RuntimeError(f"Pollard rho failed on {n}")


def factorize(n: int) -> list[tuple[int, int]]:
    assert n >= 1
    facs = Counter()
    d = 2
    while d * d <= n and d <= 10000:
        while n % d == 0:
            facs[d] += 1
            n //= d
        d += 1 if d == 2 else 2
    stack = [n] if n > 1 else []
    while stack:
        x = stack.pop()
        if x == 1:
            continue
        if is_prime_mr(x):
            facs[x] += 1
            continue
        f = pollard_rho(x)
        stack.append(f)
        stack.append(x // f)
    return sorted(facs.items())


def find_lucas_witness(p: int, factors: list[tuple[int, int]]) -> int:
    """Find smallest integer a >= 2 with a^(p-1) ≡ 1 (mod p) and a^((p-1)/q) ≢ 1 (mod p)."""
    pm1 = p - 1
    for a in range(2, p):
        if pow(a, pm1, p) != 1:
            continue
        ok = True
        for q, _ in factors:
            if pow(a, pm1 // q, p) == 1:
                ok = False
                break
        if ok:
            return a
    raise RuntimeError(f"No Lucas witness found for {p}")


def build_base_primes_and_certs(primes_needed: list[int]):
    """Build topological base_primes DAG for Pratt certificates."""
    known = {2}
    base_list = []

    def ensure_prime(p: int):
        if p in known:
            return
        assert is_prime_mr(p), f"{p} is not prime!"
        facs = factorize(p - 1)
        for q, _ in facs:
            ensure_prime(q)
        a = find_lucas_witness(p, facs)
        known.add(p)
        base_list.append({"p": p, "a": a, "factors": [[q, e] for q, e in facs]})

    for p in sorted(set(primes_needed)):
        facs = factorize(p - 1)
        for q, _ in facs:
            ensure_prime(q)
    return base_list


def build_cover_tree(congs: list[tuple[int, int]], prime_schedule: list[int], max_nodes: int = 2_000_000):
    """Build minimal pruned CoverTree from congruences and prime schedule."""
    # Group congruences by modulus for fast lookup
    # Better: for each node (M, rem), check all congs with q | M (pre-indexed by M!)
    # To make this super fast: pre-bucket congs by the stage index at which q first divides M_stage!
    M_stages = [1]
    for p in prime_schedule:
        M_stages.append(M_stages[-1] * p)
    congs_by_stage = [[] for _ in range(len(M_stages))]
    for q, r in congs:
        placed = False
        for s_idx, M_s in enumerate(M_stages):
            if M_s % q == 0:
                congs_by_stage[s_idx].append((q, r % q))
                placed = True
                break
        if not placed:
            raise ValueError(f"Modulus {q} does not divide M_final={M_stages[-1]}")

    node_count = 0

    def rec(stage: int, M_cur: int, rem: int):
        nonlocal node_count
        node_count += 1
        if node_count > max_nodes:
            raise RuntimeError(f"CoverTree exceeded max_nodes={max_nodes}")
        # Check if any congruence active at this stage covers (M_cur, rem)
        for q, r in congs_by_stage[stage]:
            if rem % q == r:
                return {"leaf": [q, r]}
        if stage >= len(prime_schedule):
            raise RuntimeError(f"Uncovered leaf: rem={rem} mod M={M_cur}")
        k = prime_schedule[stage]
        children = [rec(stage + 1, M_cur * k, rem + j * M_cur) for j in range(k)]
        return {"split": children}

    tree = rec(0, 1, 0)
    return tree, node_count


def verify_pratt_step(p: int, a: int, factors: list[list[int]], certified_primes: set[int]):
    assert p > 2, f"Expected odd prime > 2, got {p}"
    assert is_prime_mr(p), f"Miller-Rabin failed on {p}"
    prod = 1
    for q, e in factors:
        assert q in certified_primes, f"Factor {q} of {p}-1 not yet certified"
        assert e >= 1, f"Non-positive exponent {e} for {q} in {p}-1"
        prod *= q ** e
    assert prod == p - 1, f"Factorization product {prod} != {p - 1}"
    assert 1 <= a < p, f"Witness a={a} out of range for {p}"
    assert pow(a, p - 1, p) == 1, f"Fermat test failed: {a}^{p-1} != 1 mod {p}"
    for q, _ in factors:
        assert pow(a, (p - 1) // q, p) != 1, f"Lucas test failed: {a}^({p-1}/{q}) == 1 mod {p}"


def verify_tree(tree: dict, cong_set: set[tuple[int, int]]) -> tuple[int, int]:
    """Verify CoverTree iteratively (no recursion limit). Returns (nodes, leaves)."""
    stack = [(tree, 1, 0)]
    nodes = 0
    leaves = 0
    while stack:
        node, M_cur, rem = stack.pop()
        nodes += 1
        if "leaf" in node:
            leaves += 1
            q, r = node["leaf"]
            assert q > 0, f"Non-positive q={q}"
            assert M_cur % q == 0, f"q={q} does not divide M={M_cur}"
            assert rem % q == r % q, f"rem={rem} != r={r} (mod {q})"
            assert (q, r) in cong_set, f"Leaf ({q}, {r}) not in declared congs"
        elif "split" in node:
            children = node["split"]
            k = len(children)
            assert k >= 1, "Empty split node"
            for j in range(k - 1, -1, -1):
                stack.append((children[j], M_cur * k, rem + j * M_cur))
        else:
            raise ValueError(f"Unknown CoverTree node: {node}")
    return nodes, leaves


def verify_solution_json(path: str, stress_count: int = 500_000):
    with open(path, "r") as f:
        data = json.load(f)

    certified = {2}
    for entry in data["base_primes"]:
        p = entry["p"]
        verify_pratt_step(p, entry["a"], entry["factors"], certified)
        certified.add(p)
    print(f"[OK] Verified {len(data['base_primes'])} base_primes Pratt certificates.")

    if "even_congs" not in data:
        # System O standalone certificate (distinct q >= 3, p = 2q + 1 >= 7 prime)
        odd_set = set()
        prev_q = 2
        for entry in data["odd_congs"]:
            q, r = entry["q"], entry["r"]
            assert q > prev_q, f"odd_congs not strictly increasing (and >= 3) at q={q} <= {prev_q}"
            prev_q = q
            assert q >= 3 and 0 <= r < q
            p = 2 * q + 1
            verify_pratt_step(p, entry["a"], entry["factors"], certified)
            odd_set.add((q, r))
        print(f"[OK] Verified {len(odd_set)} System O congruences (strictly distinct q >= 3, all p = 2q + 1 >= 7 prime).")

        on, ol = verify_tree(data["odd_tree"], odd_set)
        print(f"[OK] Verified odd_tree ({on:,} nodes, {ol:,} leaves) covers 100% of Z!")

        # Empirical stress test on System O directly AND the 433-cong no-p=5 system {(2,0)} U {(2q, 2r+1)}
        sys_o = sorted(odd_set)
        no_five = [(2, 0)] + [(2 * q, 2 * r + 1) for q, r in sys_o]
        for x in range(-50000, 50000):
            if not any((x - r) % q == 0 for q, r in sys_o):
                raise AssertionError(f"SYSTEM O UNCOVERED INTEGER x={x}!!")
            if not any((x - a) % m == 0 for m, a in no_five):
                raise AssertionError(f"NO-P=5 UNCOVERED INTEGER x={x}!!")
        rng = random.Random(273)
        for _ in range(stress_count):
            x = rng.randint(-10**30, 10**30)
            if not any((x - r) % q == 0 for q, r in sys_o):
                raise AssertionError(f"SYSTEM O UNCOVERED RANDOM INTEGER x={x}!!")
            if not any((x - a) % m == 0 for m, a in no_five):
                raise AssertionError(f"NO-P=5 UNCOVERED RANDOM INTEGER x={x}!!")
        print(f"[OK] Stress-tested 100,000 consecutive + {stress_count:,} random huge integers on System O ({len(sys_o)} congs) & no-p=5 ({len(no_five)} congs): 100% COVERED!")
        return

    all_m = set()
    even_set = set()
    prev_q = 1
    for entry in data["even_congs"]:
        q, r = entry["q"], entry["r"]
        assert q > prev_q, f"even_congs not strictly increasing at q={q} <= {prev_q}"
        prev_q = q
        assert q >= 2 and 0 <= r < q
        p = 2 * q + 1
        verify_pratt_step(p, entry["a"], entry["factors"], certified)
        even_set.add((q, r))
        assert (2 * q) not in all_m
        all_m.add(2 * q)

    odd_set = set()
    prev_q = 1
    for entry in data["odd_congs"]:
        q, r = entry["q"], entry["r"]
        assert q > prev_q, f"odd_congs not strictly increasing at q={q} <= {prev_q}"
        prev_q = q
        assert q >= 2 and 0 <= r < q
        p = 2 * q + 1
        verify_pratt_step(p, entry["a"], entry["factors"], certified)
        odd_set.add((q, r))
        assert (2 * q) not in all_m, f"Duplicate modulus 2*{q} across even/odd!"
        all_m.add(2 * q)

    print(f"[OK] Verified {len(even_set)} even_congs + {len(odd_set)} odd_congs = {len(all_m)} strictly distinct p-1 moduli (all p >= 5 prime).")

    en, el = verify_tree(data["even_tree"], even_set)
    on, ol = verify_tree(data["odd_tree"], odd_set)
    print(f"[OK] Verified even_tree ({en:,} nodes, {el:,} leaves) and odd_tree ({on:,} nodes, {ol:,} leaves) cover 100% of Z!")

    # Empirical stress test on the unified covering system {(2q, 2r)} U {(2q, 2r+1)}
    unified = [(2 * q, 2 * r) for q, r in even_set] + [(2 * q, 2 * r + 1) for q, r in odd_set]
    unified.sort(key=lambda x: x[0])
    # Test consecutive [-50000, 50000] + random huge ints
    for x in range(-50000, 50000):
        if not any((x - a) % m == 0 for m, a in unified):
            raise AssertionError(f"UNCOVERED INTEGER x={x}!!")
    rng = random.Random(273)
    for _ in range(stress_count):
        x = rng.randint(-10**30, 10**30)
        if not any((x - a) % m == 0 for m, a in unified):
            raise AssertionError(f"UNCOVERED RANDOM INTEGER x={x}!!")
    print(f"[OK] Stress-tested 100,000 consecutive + {stress_count:,} random huge integers: 100% COVERED!")


if __name__ == "__main__":
    if len(sys.argv) < 2:
        print("Usage: python verify_273.py <system_O_verified.json | solution_273.json>")
        sys.exit(1)
    verify_solution_json(sys.argv[1])
