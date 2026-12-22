import ctypes
import time
import json
from concurrent.futures import ThreadPoolExecutor
import numpy as np

lib_flat = ctypes.CDLL(r"C:\Users\jagge\.t3\projects\erdos-558\273\scripts\search\cover_engine.dll")
lib_flat.bls_cover_solve.argtypes = [
    ctypes.c_uint32, ctypes.c_int32,
    ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_uint32),
    ctypes.c_int32, ctypes.c_int32, ctypes.c_uint64, ctypes.c_int32, ctypes.c_int32,
    ctypes.POINTER(ctypes.c_uint8), ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_int32),
    ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_uint32),
]
lib_flat.bls_cover_solve.restype = ctypes.c_uint32

lib_sparse = ctypes.CDLL(r"C:\Users\jagge\.t3\projects\erdos-558\273\scripts\search\sparse_engine.dll")
lib_sparse.bls_sparse_solve.argtypes = [
    ctypes.c_uint32, ctypes.c_int32,
    ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_uint32),
    ctypes.c_int32, ctypes.c_int32, ctypes.c_uint64, ctypes.c_int32, ctypes.c_int32,
    ctypes.POINTER(ctypes.c_uint8), ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_uint32), ctypes.POINTER(ctypes.c_int32),
    ctypes.POINTER(ctypes.c_uint64), ctypes.POINTER(ctypes.c_uint32),
    ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_uint32),
]
lib_sparse.bls_sparse_solve.restype = ctypes.c_uint32

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small_primes:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small_primes:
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

def get_divisors(pp: dict) -> list[int]:
    divs = [1]
    for p, e in pp.items():
        new_divs = []
        pe = 1
        for _ in range(e + 1):
            for d in divs:
                new_divs.append(d * pe)
            pe *= p
        divs = new_divs
    return divs

def solve_flat_stage(M: int, pp: dict, forbid_q2: bool = True, used_init: set = None, n_workers: int = 16, max_sweeps: int = 400):
    used_init = used_init or set()
    divs = get_divisors(pp)
    qs_py = sorted([q for q in divs if q >= 2 and (not forbid_q2 or q != 2) and q not in used_init and is_prime(2 * q + 1)])
    qs = np.array(qs_py, dtype=np.uint32)
    nq = len(qs)
    max_q = int(qs[-1])

    def worker(idx):
        as_io = np.zeros(nq, dtype=np.uint32)
        cov = np.zeros(M, dtype=np.uint8)
        wt = np.zeros(M, dtype=np.uint32)
        unc_list = np.zeros(M, dtype=np.uint32)
        unc_pos = np.zeros(M, dtype=np.int32)
        scores = np.zeros(max_q + 1, dtype=np.uint64)
        touched = np.zeros(max_q + 1, dtype=np.uint32)
        order = np.zeros(nq, dtype=np.int32)
        best_as = np.zeros(nq, dtype=np.uint32)
        u_cnt = lib_flat.bls_cover_solve(
            M, nq,
            qs.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            as_io.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            0, max_sweeps, 5000 + idx * 17, 30 if idx % 2 == 0 else 50, 0 if idx % 3 == 0 else 2,
            cov.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            wt.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            unc_list.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            unc_pos.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            scores.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
            touched.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            order.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            best_as.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
        )
        return u_cnt, as_io

    t0 = time.time()
    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        results = list(ex.map(worker, range(n_workers)))
    results.sort(key=lambda x: x[0])
    best_unc, best_as = results[0]

    # Reconstruct surviving U
    cov = np.zeros(M, dtype=np.uint8)
    congs = []
    for q, a in zip(qs_py, best_as.tolist()):
        cov[a::q] = 1
        congs.append((q, a))
    U = np.nonzero(cov == 0)[0].tolist()
    assert len(U) == best_unc
    print(f"[Flat M={M:,}] {time.time()-t0:.2f}s | |Q|={nq} | best_unc={len(U):,} (dens={len(U)/M:.3e}) | top4={[r[0] for r in results[:4]]}", flush=True)
    return U, congs, set(qs_py)

def build_sparse_csr(U: list[int], new_qs: list[int]):
    """Build CSR bucket arrays for N elements U and nq moduli new_qs."""
    N = len(U)
    nq = len(new_qs)
    use_i64 = (N > 0 and max(U) < (1 << 62))
    U_arr = np.array(U, dtype=np.int64) if use_i64 else None

    elem_bucket = np.empty((nq, N), dtype=np.uint32)
    nbuckets = np.empty(nq, dtype=np.uint32)
    mod_bucket_base = np.empty(nq, dtype=np.uint32)
    bucket_vals_per_mod = []

    offset_chunks = []
    elems_chunks = []
    cur_elem_off = 0
    cur_b_base = 0

    for i, q in enumerate(new_qs):
        if use_i64:
            rems = U_arr % q
            uniq, inv = np.unique(rems, return_inverse=True)
            nb = len(uniq)
            inv_u32 = inv.astype(np.uint32)
            elem_bucket[i] = inv_u32
            order = np.argsort(inv_u32, kind='mergesort').astype(np.uint32)
            counts = np.bincount(inv_u32, minlength=nb).astype(np.uint32)
            offs = np.empty(nb + 1, dtype=np.uint32)
            offs[0] = cur_elem_off
            np.cumsum(counts, out=offs[1:])
            offs[1:] += cur_elem_off
            bucket_vals_per_mod.append(uniq.tolist())
        else:
            rems = [u % q for u in U]
            val_to_b = {}
            b_list = []
            inv_list = [0] * N
            buckets = []
            for k, r in enumerate(rems):
                b = val_to_b.get(r)
                if b is None:
                    b = len(b_list)
                    val_to_b[r] = b
                    b_list.append(r)
                    buckets.append([k])
                else:
                    buckets[b].append(k)
                inv_list[k] = b
            nb = len(b_list)
            elem_bucket[i] = np.array(inv_list, dtype=np.uint32)
            offs = np.empty(nb + 1, dtype=np.uint32)
            offs[0] = cur_elem_off
            flat_elems = []
            for b_idx, bl in enumerate(buckets):
                flat_elems.extend(bl)
                offs[b_idx + 1] = cur_elem_off + len(flat_elems)
            order = np.array(flat_elems, dtype=np.uint32)
            bucket_vals_per_mod.append(b_list)

        nbuckets[i] = nb
        mod_bucket_base[i] = cur_b_base
        offset_chunks.append(offs)
        elems_chunks.append(order)
        cur_b_base += nb + 1
        cur_elem_off += N

    bucket_offsets = np.concatenate(offset_chunks)
    bucket_elems = np.concatenate(elems_chunks)
    return elem_bucket.ravel(), nbuckets, mod_bucket_base, bucket_offsets, bucket_elems, bucket_vals_per_mod

def solve_sparse_stage(U_prev: list[int], M_prev: int, pp: dict, p: int, used_q: set, forbid_q2: bool = True, n_workers: int = 16, max_sweeps: int = 300):
    t0 = time.time()
    # Lift U_prev mod M_prev -> mod M_prev * p
    U_lifted = []
    for u in U_prev:
        for j in range(p):
            U_lifted.append(u + j * M_prev)
    M_new = M_prev * p
    pp_new = dict(pp)
    pp_new[p] = pp_new.get(p, 0) + 1
    pe = p ** pp_new[p]

    divs = get_divisors(pp_new)
    new_qs = sorted([q for q in divs if q % pe == 0 and q >= 2 and (not forbid_q2 or q != 2) and q not in used_q and is_prime(2 * q + 1)])

    N = len(U_lifted)
    nq = len(new_qs)
    if nq == 0:
        print(f"[Sparse *{p}] NO new moduli! |U|={N:,}", flush=True)
        return U_lifted, M_new, pp_new, [], used_q

    t_csr = time.time()
    elem_bucket, nbuckets, mod_bucket_base, bucket_offsets, bucket_elems, bucket_vals = build_sparse_csr(U_lifted, new_qs)
    dt_csr = time.time() - t_csr
    max_nb = int(np.max(nbuckets))

    def worker(idx):
        choice_io = np.zeros(nq, dtype=np.uint32)
        cov = np.zeros(N, dtype=np.uint8)
        wt = np.zeros(N, dtype=np.uint32)
        unc_list = np.zeros(N, dtype=np.uint32)
        unc_pos = np.zeros(N, dtype=np.int32)
        scores = np.zeros(max_nb + 1, dtype=np.uint64)
        touched = np.zeros(max_nb + 1, dtype=np.uint32)
        order = np.zeros(nq, dtype=np.int32)
        best_choice = np.zeros(nq, dtype=np.uint32)
        u_cnt = lib_sparse.bls_sparse_solve(
            N, nq,
            nbuckets.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            mod_bucket_base.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            bucket_offsets.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            bucket_elems.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            elem_bucket.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            choice_io.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            0, max_sweeps, 90000 + idx * 31 + p * 997,
            25 if idx % 2 == 0 else 50,
            0 if idx % 3 == 0 else 2,
            cov.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            wt.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            unc_list.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            unc_pos.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            scores.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
            touched.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
            order.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            best_choice.ctypes.data_as(ctypes.POINTER(ctypes.c_uint32)),
        )
        return u_cnt, choice_io

    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        results = list(ex.map(worker, range(n_workers)))
    results.sort(key=lambda x: x[0])
    best_unc, best_choice = results[0]

    # Reconstruct surviving U_next and chosen congruences
    covered = np.zeros(N, dtype=np.uint8)
    new_congs = []
    new_used = set(used_q)
    for i, b in enumerate(best_choice.tolist()):
        if b == 0xFFFFFFFF:
            continue
        q = new_qs[i]
        a = int(bucket_vals[i][b])
        new_congs.append((q, a))
        new_used.add(q)
        base_off = int(mod_bucket_base[i])
        s = int(bucket_offsets[base_off + b])
        e = int(bucket_offsets[base_off + b + 1])
        covered[bucket_elems[s:e]] = 1

    U_next = [U_lifted[k] for k in np.nonzero(covered == 0)[0].tolist()]
    assert len(U_next) == best_unc
    dt = time.time() - t0
    print(f"[Sparse *{p:2d}^{pp_new[p]}] {dt:.2f}s (csr {dt_csr:.2f}s) | N={N:7,d} | new_Q={nq:4d} (used {len(new_congs):4d}) | unc={len(U_next):6,d} (ratio={len(U_next)/len(U_prev):.3f}, dens={len(U_next)/M_new:.3e}) | top4={[r[0] for r in results[:4]]}", flush=True)
    return U_next, M_new, pp_new, new_congs, new_used

if __name__ == "__main__":
    # Start from M0 = 831,600 = 2^4 * 3^3 * 5^2 * 7 * 11
    pp = {2: 4, 3: 3, 5: 2, 7: 1, 11: 1}
    M = 831600
    U, all_congs, used_q = solve_flat_stage(M, pp, forbid_q2=True, n_workers=20, max_sweeps=600)

    # Now extend prime-by-prime! Notice power-lifts right after fresh primes!
    ext_schedule = [2, 13, 3, 2, 7, 17, 5, 2, 3, 19, 2, 23, 7, 29, 31]
    for p in ext_schedule:
        if not U:
            break
        if len(U) * p > 600_000:
            print(f"STOPPING before *{p}: N = {len(U)*p:,} too large!")
            break
        nw = 16 if len(U) * p <= 150_000 else 8
        sw = 300 if len(U) * p <= 50_000 else (150 if len(U) * p <= 150_000 else 60)
        U, M, pp, new_congs, used_q = solve_sparse_stage(U, M, pp, p, used_q, forbid_q2=True, n_workers=nw, max_sweeps=sw)
        all_congs.extend(new_congs)
        if not U:
            print(f"\n*** BOOM!! SYSTEM O COMPLETELY SOLVED!! Total congs={len(all_congs)}, max_p={2*max(q for q,_ in all_congs)+1} ***")
            with open(r"C:\Users\jagge\.t3\projects\erdos-558\273\data\system_O_raw.json", "w") as f:
                json.dump({"M": str(M), "pp": pp, "congs": all_congs}, f)
            break
