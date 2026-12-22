// Freestanding high-speed CSR Sparse Covering BLS Engine (works for arbitrarily large M!).
// Compile: clang -O3 -march=native -mno-stack-arg-probe -fno-builtin -shared -nostdlib sparse_engine.c -o sparse_engine.dll

typedef unsigned char uint8_t;
typedef unsigned int uint32_t;
typedef int int32_t;
typedef unsigned long long uint64_t;
typedef long long int64_t;
typedef unsigned long long size_t;

int DllMainCRTStartup(void *a, unsigned b, void *c) { (void)a; (void)b; (void)c; return 1; }
void *memset(void *dst, int c, size_t n) { uint8_t *p = (uint8_t *)dst; for (size_t i = 0; i < n; i++) p[i] = (uint8_t)c; return dst; }
void *memcpy(void *dst, const void *src, size_t n) { uint8_t *d = (uint8_t *)dst; const uint8_t *s = (const uint8_t *)src; for (size_t i = 0; i < n; i++) d[i] = s[i]; return dst; }

static inline uint64_t xorshift64(uint64_t *st) {
    uint64_t x = *st;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *st = x;
    return x;
}

static inline void unc_add(uint32_t u, uint32_t *unc_list, int32_t *unc_pos, uint32_t *unc_len) {
    uint32_t len = *unc_len;
    unc_pos[u] = (int32_t)len;
    unc_list[len] = u;
    *unc_len = len + 1;
}

static inline void unc_remove(uint32_t u, uint32_t *unc_list, int32_t *unc_pos, uint32_t *unc_len) {
    int32_t idx = unc_pos[u];
    uint32_t len = *unc_len - 1;
    uint32_t last = unc_list[len];
    unc_list[idx] = last;
    unc_pos[last] = idx;
    unc_pos[u] = -1;
    *unc_len = len;
}

// Each modulus i (0..nq-1) has nbuckets[i] active buckets (0..nbuckets[i]-1),
// stored in global CSR arrays:
//   mod_bucket_base[i]: starting index in bucket_offsets for modulus i
//   bucket_offsets[mod_bucket_base[i] + b] .. bucket_offsets[mod_bucket_base[i] + b + 1]:
//     slice inside bucket_elems[0 .. nq*N - 1]
//   elem_bucket[(size_t)i * N + k]: bucket index b for element k under modulus i
// Note: bucket index = 0xFFFFFFFF means "unused / empty bucket" (covers 0 elements).

static inline void apply_bucket(
    uint32_t b, uint32_t base_off,
    const uint32_t *bucket_offsets, const uint32_t *bucket_elems,
    uint8_t *cov, uint32_t *unc_list, int32_t *unc_pos, uint32_t *unc_len
) {
    if (b == 0xFFFFFFFFU) return;
    uint32_t s = bucket_offsets[base_off + b];
    uint32_t e = bucket_offsets[base_off + b + 1];
    for (uint32_t p = s; p < e; p++) {
        uint32_t u = bucket_elems[p];
        if (cov[u] == 0) unc_remove(u, unc_list, unc_pos, unc_len);
        cov[u]++;
    }
}

static inline void remove_bucket(
    uint32_t b, uint32_t base_off,
    const uint32_t *bucket_offsets, const uint32_t *bucket_elems,
    uint8_t *cov, uint32_t *unc_list, int32_t *unc_pos, uint32_t *unc_len
) {
    if (b == 0xFFFFFFFFU) return;
    uint32_t s = bucket_offsets[base_off + b];
    uint32_t e = bucket_offsets[base_off + b + 1];
    for (uint32_t p = s; p < e; p++) {
        uint32_t u = bucket_elems[p];
        uint8_t c = cov[u] - 1;
        cov[u] = c;
        if (c == 0) unc_add(u, unc_list, unc_pos, unc_len);
    }
}

__declspec(dllexport)
uint32_t bls_sparse_solve(
    uint32_t N,
    int32_t nq,
    const uint32_t *nbuckets,         // size nq
    const uint32_t *mod_bucket_base,  // size nq
    const uint32_t *bucket_offsets,   // size total_buckets + nq
    const uint32_t *bucket_elems,     // size nq * N
    const uint32_t *elem_bucket,      // size nq * N (row-major: i*N + u)
    uint32_t *choice_io,              // size nq (in/out bucket index)
    int32_t warm_start,
    int32_t max_sweeps,
    uint64_t seed,
    int32_t decay_period,
    int32_t noise_pct,
    uint8_t *cov,                     // size N
    uint32_t *wt,                     // size N
    uint32_t *unc_list,               // size N
    int32_t *unc_pos,                 // size N
    uint64_t *scores,                 // size max_nbuckets + 1 (zeroed on entry!)
    uint32_t *touched,                // size max_nbuckets + 1
    int32_t *order,                   // size nq
    uint32_t *best_choice             // size nq
) {
    uint64_t rng = seed ^ 0x9e3779b97f4a7c15ULL;
    if (rng == 0) rng = 1;

    uint32_t unc_len = N;
    for (uint32_t u = 0; u < N; u++) {
        cov[u] = 0;
        wt[u] = 1;
        unc_list[u] = u;
        unc_pos[u] = (int32_t)u;
    }

    if (warm_start) {
        for (int32_t i = 0; i < nq; i++) {
            apply_bucket(choice_io[i], mod_bucket_base[i], bucket_offsets, bucket_elems,
                         cov, unc_list, unc_pos, &unc_len);
        }
    } else {
        for (int32_t i = 0; i < nq; i++) {
            const uint32_t *eb = elem_bucket + (size_t)i * N;
            uint32_t nt = 0;
            for (uint32_t k = 0; k < unc_len; k++) {
                uint32_t b = eb[unc_list[k]];
                if (scores[b] == 0) touched[nt++] = b;
                scores[b] += 1;
            }
            uint32_t best_b = (nbuckets[i] > 0) ? 0 : 0xFFFFFFFFU;
            uint64_t best_sc = 0;
            uint32_t ties = 0;
            for (uint32_t t = 0; t < nt; t++) {
                uint32_t b = touched[t];
                uint64_t sc = scores[b];
                scores[b] = 0;
                if (sc > best_sc) {
                    best_sc = sc;
                    best_b = b;
                    ties = 1;
                } else if (sc == best_sc) {
                    ties++;
                    if ((xorshift64(&rng) % ties) == 0) best_b = b;
                }
            }
            if (nt == 0) best_b = 0xFFFFFFFFU;
            choice_io[i] = best_b;
            apply_bucket(best_b, mod_bucket_base[i], bucket_offsets, bucket_elems,
                         cov, unc_list, unc_pos, &unc_len);
        }
    }

    uint32_t best_unc = unc_len;
    memcpy(best_choice, choice_io, (size_t)nq * sizeof(uint32_t));
    if (best_unc == 0) return 0;

    for (int32_t i = 0; i < nq; i++) order[i] = i;

    for (int32_t sweep = 1; sweep <= max_sweeps; sweep++) {
        for (int32_t i = nq - 1; i > 0; i--) {
            int32_t j = (int32_t)(xorshift64(&rng) % (uint64_t)(i + 1));
            int32_t tmp = order[i]; order[i] = order[j]; order[j] = tmp;
        }

        for (int32_t idx = 0; idx < nq; idx++) {
            int32_t i = order[idx];
            uint32_t old_b = choice_io[i];
            uint32_t base_off = mod_bucket_base[i];

            remove_bucket(old_b, base_off, bucket_offsets, bucket_elems,
                          cov, unc_list, unc_pos, &unc_len);

            const uint32_t *eb = elem_bucket + (size_t)i * N;
            uint32_t nt = 0;
            for (uint32_t k = 0; k < unc_len; k++) {
                uint32_t u = unc_list[k];
                uint32_t b = eb[u];
                if (scores[b] == 0) touched[nt++] = b;
                scores[b] += wt[u];
            }

            uint32_t best_b = old_b;
            uint64_t best_sc = 0;
            uint32_t second_b = old_b;
            uint64_t second_sc = 0;
            uint32_t ties = 0;

            for (uint32_t t = 0; t < nt; t++) {
                uint32_t b = touched[t];
                uint64_t sc = scores[b];
                scores[b] = 0;
                if (sc > best_sc) {
                    second_sc = best_sc;
                    second_b = best_b;
                    best_sc = sc;
                    best_b = b;
                    ties = 1;
                } else if (sc == best_sc) {
                    ties++;
                    if ((xorshift64(&rng) % ties) == 0) best_b = b;
                } else if (sc > second_sc) {
                    second_sc = sc;
                    second_b = b;
                }
            }

            uint32_t chosen_b = (nt == 0) ? 0xFFFFFFFFU : best_b;
            if (noise_pct > 0 && second_sc > 0 && (int32_t)(xorshift64(&rng) % 100) < noise_pct) {
                chosen_b = second_b;
            }

            choice_io[i] = chosen_b;
            apply_bucket(chosen_b, base_off, bucket_offsets, bucket_elems,
                         cov, unc_list, unc_pos, &unc_len);

            if (unc_len < best_unc) {
                best_unc = unc_len;
                memcpy(best_choice, choice_io, (size_t)nq * sizeof(uint32_t));
                if (best_unc == 0) {
                    memcpy(choice_io, best_choice, (size_t)nq * sizeof(uint32_t));
                    return 0;
                }
            }
        }

        for (uint32_t k = 0; k < unc_len; k++) {
            wt[unc_list[k]] += 1;
        }
        if (decay_period > 0 && (sweep % decay_period) == 0) {
            for (uint32_t u = 0; u < N; u++) {
                if (wt[u] > 1) wt[u] = (wt[u] + 1) >> 1;
            }
        }
    }

    memcpy(choice_io, best_choice, (size_t)nq * sizeof(uint32_t));
    return best_unc;
}

__declspec(dllexport)
uint32_t bls_sparse_weighted(
    uint32_t N,
    int32_t nq,
    const uint32_t *nbuckets,
    const uint32_t *mod_bucket_base,
    const uint32_t *bucket_offsets,
    const uint32_t *bucket_elems,
    const uint32_t *elem_bucket,
    uint32_t *choice_io,
    int32_t warm_start,
    int32_t max_sweeps,
    uint64_t seed,
    int32_t decay_period,
    int32_t noise_pct,
    const uint32_t *base_wt,          // size N: priority weight per element!
    uint8_t *cov,
    uint32_t *wt,
    uint32_t *unc_list,
    int32_t *unc_pos,
    uint64_t *scores,
    uint32_t *touched,
    int32_t *order,
    uint32_t *best_choice
) {
    uint64_t rng = seed ^ 0x9e3779b97f4a7c15ULL;
    if (rng == 0) rng = 1;

    uint32_t unc_len = N;
    for (uint32_t u = 0; u < N; u++) {
        cov[u] = 0;
        wt[u] = base_wt[u];
        unc_list[u] = u;
        unc_pos[u] = (int32_t)u;
    }

    if (warm_start) {
        for (int32_t i = 0; i < nq; i++) {
            apply_bucket(choice_io[i], mod_bucket_base[i], bucket_offsets, bucket_elems,
                         cov, unc_list, unc_pos, &unc_len);
        }
    } else {
        for (int32_t i = 0; i < nq; i++) {
            const uint32_t *eb = elem_bucket + (size_t)i * N;
            uint32_t nt = 0;
            for (uint32_t k = 0; k < unc_len; k++) {
                uint32_t u = unc_list[k];
                uint32_t b = eb[u];
                if (scores[b] == 0) touched[nt++] = b;
                scores[b] += base_wt[u];
            }
            uint32_t best_b = (nbuckets[i] > 0) ? 0 : 0xFFFFFFFFU;
            uint64_t best_sc = 0;
            uint32_t ties = 0;
            for (uint32_t t = 0; t < nt; t++) {
                uint32_t b = touched[t];
                uint64_t sc = scores[b];
                scores[b] = 0;
                if (sc > best_sc) {
                    best_sc = sc;
                    best_b = b;
                    ties = 1;
                } else if (sc == best_sc) {
                    ties++;
                    if ((xorshift64(&rng) % ties) == 0) best_b = b;
                }
            }
            if (nt == 0) best_b = 0xFFFFFFFFU;
            choice_io[i] = best_b;
            apply_bucket(best_b, mod_bucket_base[i], bucket_offsets, bucket_elems,
                         cov, unc_list, unc_pos, &unc_len);
        }
    }

    uint64_t best_wsum = 0;
    for (uint32_t k = 0; k < unc_len; k++) best_wsum += base_wt[unc_list[k]];
    uint32_t best_unc = unc_len;
    memcpy(best_choice, choice_io, (size_t)nq * sizeof(uint32_t));
    if (best_unc == 0) return 0;

    for (int32_t i = 0; i < nq; i++) order[i] = i;

    for (int32_t sweep = 1; sweep <= max_sweeps; sweep++) {
        for (int32_t i = nq - 1; i > 0; i--) {
            int32_t j = (int32_t)(xorshift64(&rng) % (uint64_t)(i + 1));
            int32_t tmp = order[i]; order[i] = order[j]; order[j] = tmp;
        }

        for (int32_t idx = 0; idx < nq; idx++) {
            int32_t i = order[idx];
            uint32_t old_b = choice_io[i];
            uint32_t base_off = mod_bucket_base[i];

            remove_bucket(old_b, base_off, bucket_offsets, bucket_elems,
                          cov, unc_list, unc_pos, &unc_len);

            const uint32_t *eb = elem_bucket + (size_t)i * N;
            uint32_t nt = 0;
            for (uint32_t k = 0; k < unc_len; k++) {
                uint32_t u = unc_list[k];
                uint32_t b = eb[u];
                if (scores[b] == 0) touched[nt++] = b;
                scores[b] += wt[u];
            }

            uint32_t best_b = old_b;
            uint64_t best_sc = 0;
            uint32_t second_b = old_b;
            uint64_t second_sc = 0;
            uint32_t ties = 0;

            for (uint32_t t = 0; t < nt; t++) {
                uint32_t b = touched[t];
                uint64_t sc = scores[b];
                scores[b] = 0;
                if (sc > best_sc) {
                    second_sc = best_sc;
                    second_b = best_b;
                    best_sc = sc;
                    best_b = b;
                    ties = 1;
                } else if (sc == best_sc) {
                    ties++;
                    if ((xorshift64(&rng) % ties) == 0) best_b = b;
                } else if (sc > second_sc) {
                    second_sc = sc;
                    second_b = b;
                }
            }

            uint32_t chosen_b = (nt == 0) ? 0xFFFFFFFFU : best_b;
            if (noise_pct > 0 && second_sc > 0 && (int32_t)(xorshift64(&rng) % 100) < noise_pct) {
                chosen_b = second_b;
            }

            choice_io[i] = chosen_b;
            apply_bucket(chosen_b, base_off, bucket_offsets, bucket_elems,
                         cov, unc_list, unc_pos, &unc_len);

            if (unc_len == 0) {
                memcpy(best_choice, choice_io, (size_t)nq * sizeof(uint32_t));
                memcpy(choice_io, best_choice, (size_t)nq * sizeof(uint32_t));
                return 0;
            }
        }

        uint64_t cur_wsum = 0;
        for (uint32_t k = 0; k < unc_len; k++) {
            uint32_t u = unc_list[k];
            cur_wsum += base_wt[u];
            wt[u] += base_wt[u];
        }
        if (cur_wsum < best_wsum || (cur_wsum == best_wsum && unc_len < best_unc)) {
            best_wsum = cur_wsum;
            best_unc = unc_len;
            memcpy(best_choice, choice_io, (size_t)nq * sizeof(uint32_t));
        }

        if (decay_period > 0 && (sweep % decay_period) == 0) {
            for (uint32_t u = 0; u < N; u++) {
                uint32_t bw = base_wt[u];
                if (wt[u] > bw) {
                    uint32_t nv = (wt[u] + bw) >> 1;
                    wt[u] = (nv < bw) ? bw : nv;
                }
            }
        }
    }

    memcpy(choice_io, best_choice, (size_t)nq * sizeof(uint32_t));
    return best_unc;
}
