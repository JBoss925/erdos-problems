// Freestanding high-speed C engine for covering system Breakout Local Search (BLS / PAWS).
// Compile: clang -O3 -march=native -mno-stack-arg-probe -fno-builtin -shared -nostdlib cover_engine.c -o cover_engine.dll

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

static inline void apply_cong(uint32_t M, uint32_t q, uint32_t a,
                              uint8_t *cov, uint32_t *unc_list, int32_t *unc_pos, uint32_t *unc_len) {
    for (uint32_t u = a; u < M; u += q) {
        if (cov[u] == 0) unc_remove(u, unc_list, unc_pos, unc_len);
        cov[u]++;
    }
}

static inline void remove_cong(uint32_t M, uint32_t q, uint32_t a,
                               uint8_t *cov, uint32_t *unc_list, int32_t *unc_pos, uint32_t *unc_len) {
    for (uint32_t u = a; u < M; u += q) {
        uint8_t c = cov[u] - 1;
        cov[u] = c;
        if (c == 0) unc_add(u, unc_list, unc_pos, unc_len);
    }
}

__declspec(dllexport)
uint32_t bls_cover_solve(
    uint32_t M,
    int32_t nq,
    const uint32_t *qs,
    uint32_t *as_io,          // in/out: if warm_start==1, uses initial as_io; outputs best_as
    int32_t warm_start,
    int32_t max_sweeps,
    uint64_t seed,
    int32_t decay_period,     // e.g. 40
    int32_t noise_pct,        // 0..100 probability of picking 2nd-best or random on stall
    uint8_t *cov,             // size M
    uint32_t *wt,             // size M
    uint32_t *unc_list,       // size M
    int32_t *unc_pos,         // size M
    uint64_t *scores,         // size max_q + 1 (must be zeroed on entry!)
    uint32_t *touched,        // size max_q + 1
    int32_t *order,           // size nq
    uint32_t *best_as         // size nq
) {
    uint64_t rng = seed ^ 0x9e3779b97f4a7c15ULL;
    if (rng == 0) rng = 1;

    uint32_t unc_len = M;
    for (uint32_t u = 0; u < M; u++) {
        cov[u] = 0;
        wt[u] = 1;
        unc_list[u] = u;
        unc_pos[u] = (int32_t)u;
    }

    uint64_t *inv_qs = (uint64_t *)scores; // temp? No, compute per-q inv inline!
    if (warm_start) {
        for (int32_t i = 0; i < nq; i++) {
            apply_cong(M, qs[i], as_io[i], cov, unc_list, unc_pos, &unc_len);
        }
    } else {
        // Greedy init (smallest q first, random tie breaking)
        for (int32_t i = 0; i < nq; i++) {
            uint32_t q = qs[i];
            uint64_t inv_q = (0xFFFFFFFFFFFFFFFFULL / q) + 1ULL;
            uint32_t nt = 0;
            for (uint32_t k = 0; k < unc_len; k++) {
                uint32_t u = unc_list[k];
                uint32_t quot = (uint32_t)(((unsigned __int128)u * inv_q) >> 64);
                uint32_t r = u - quot * q;
                if (scores[r] == 0) touched[nt++] = r;
                scores[r] += 1;
            }
            uint32_t best_r = 0;
            uint64_t best_sc = 0;
            uint32_t ties = 0;
            for (uint32_t t = 0; t < nt; t++) {
                uint32_t r = touched[t];
                uint64_t sc = scores[r];
                scores[r] = 0;
                if (sc > best_sc) {
                    best_sc = sc;
                    best_r = r;
                    ties = 1;
                } else if (sc == best_sc) {
                    ties++;
                    if ((xorshift64(&rng) % ties) == 0) best_r = r;
                }
            }
            as_io[i] = best_r;
            apply_cong(M, q, best_r, cov, unc_list, unc_pos, &unc_len);
        }
    }

    uint32_t best_unc = unc_len;
    memcpy(best_as, as_io, (size_t)nq * sizeof(uint32_t));
    if (best_unc == 0) return 0;

    for (int32_t i = 0; i < nq; i++) order[i] = i;

    for (int32_t sweep = 1; sweep <= max_sweeps; sweep++) {
        // Shuffle order
        for (int32_t i = nq - 1; i > 0; i--) {
            int32_t j = (int32_t)(xorshift64(&rng) % (uint64_t)(i + 1));
            int32_t tmp = order[i]; order[i] = order[j]; order[j] = tmp;
        }

        for (int32_t idx = 0; idx < nq; idx++) {
            int32_t i = order[idx];
            uint32_t q = qs[i];
            uint64_t inv_q = (0xFFFFFFFFFFFFFFFFULL / q) + 1ULL;
            uint32_t old_a = as_io[i];

            remove_cong(M, q, old_a, cov, unc_list, unc_pos, &unc_len);

            uint32_t nt = 0;
            for (uint32_t k = 0; k < unc_len; k++) {
                uint32_t u = unc_list[k];
                uint32_t quot = (uint32_t)(((unsigned __int128)u * inv_q) >> 64);
                uint32_t r = u - quot * q;
                if (scores[r] == 0) touched[nt++] = r;
                scores[r] += wt[u];
            }

            uint32_t best_r = old_a;
            uint64_t best_sc = 0;
            uint32_t second_r = old_a;
            uint64_t second_sc = 0;
            uint32_t ties = 0;

            for (uint32_t t = 0; t < nt; t++) {
                uint32_t r = touched[t];
                uint64_t sc = scores[r];
                scores[r] = 0;
                if (sc > best_sc) {
                    second_sc = best_sc;
                    second_r = best_r;
                    best_sc = sc;
                    best_r = r;
                    ties = 1;
                } else if (sc == best_sc) {
                    ties++;
                    if ((xorshift64(&rng) % ties) == 0) best_r = r;
                } else if (sc > second_sc) {
                    second_sc = sc;
                    second_r = r;
                }
            }

            uint32_t chosen_r = best_r;
            if (noise_pct > 0 && second_sc > 0 && (int32_t)(xorshift64(&rng) % 100) < noise_pct) {
                chosen_r = second_r;
            }

            as_io[i] = chosen_r;
            apply_cong(M, q, chosen_r, cov, unc_list, unc_pos, &unc_len);

            if (unc_len < best_unc) {
                best_unc = unc_len;
                memcpy(best_as, as_io, (size_t)nq * sizeof(uint32_t));
                if (best_unc == 0) {
                    memcpy(as_io, best_as, (size_t)nq * sizeof(uint32_t));
                    return 0;
                }
            }
        }

        // Dynamic clause weighting (PAWS/Breakout)
        for (uint32_t k = 0; k < unc_len; k++) {
            wt[unc_list[k]] += 1;
        }
        if (decay_period > 0 && (sweep % decay_period) == 0) {
            for (uint32_t u = 0; u < M; u++) {
                if (wt[u] > 1) wt[u] = (wt[u] + 1) >> 1;
            }
        }
    }

    memcpy(as_io, best_as, (size_t)nq * sizeof(uint32_t));
    return best_unc;
}

__declspec(dllexport)
uint32_t bls_cover_weighted(
    uint32_t M,
    int32_t nq,
    const uint32_t *qs,
    uint32_t *as_io,
    int32_t warm_start,
    int32_t max_sweeps,
    uint64_t seed,
    int32_t decay_period,
    int32_t noise_pct,
    const uint32_t *base_wt,  // size M: priority weight per residue!
    uint8_t *cov,             // size M
    uint32_t *wt,             // size M
    uint32_t *unc_list,       // size M
    int32_t *unc_pos,         // size M
    uint64_t *scores,         // size max_q + 1 (zeroed on entry)
    uint32_t *touched,        // size max_q + 1
    int32_t *order,           // size nq
    uint32_t *best_as         // size nq
) {
    uint64_t rng = seed ^ 0x9e3779b97f4a7c15ULL;
    if (rng == 0) rng = 1;

    uint32_t unc_len = M;
    uint64_t cur_wsum = 0;
    for (uint32_t u = 0; u < M; u++) {
        cov[u] = 0;
        wt[u] = base_wt[u];
        cur_wsum += base_wt[u];
        unc_list[u] = u;
        unc_pos[u] = (int32_t)u;
    }

    if (warm_start) {
        for (int32_t i = 0; i < nq; i++) {
            apply_cong(M, qs[i], as_io[i], cov, unc_list, unc_pos, &unc_len);
        }
    } else {
        for (int32_t i = 0; i < nq; i++) {
            uint32_t q = qs[i];
            uint64_t inv_q = (0xFFFFFFFFFFFFFFFFULL / q) + 1ULL;
            uint32_t nt = 0;
            for (uint32_t k = 0; k < unc_len; k++) {
                uint32_t u = unc_list[k];
                uint32_t quot = (uint32_t)(((unsigned __int128)u * inv_q) >> 64);
                uint32_t r = u - quot * q;
                if (scores[r] == 0) touched[nt++] = r;
                scores[r] += base_wt[u];
            }
            uint32_t best_r = 0;
            uint64_t best_sc = 0;
            uint32_t ties = 0;
            for (uint32_t t = 0; t < nt; t++) {
                uint32_t r = touched[t];
                uint64_t sc = scores[r];
                scores[r] = 0;
                if (sc > best_sc) {
                    best_sc = sc;
                    best_r = r;
                    ties = 1;
                } else if (sc == best_sc) {
                    ties++;
                    if ((xorshift64(&rng) % ties) == 0) best_r = r;
                }
            }
            as_io[i] = best_r;
            apply_cong(M, q, best_r, cov, unc_list, unc_pos, &unc_len);
        }
    }

    uint64_t best_wsum = 0;
    for (uint32_t k = 0; k < unc_len; k++) best_wsum += base_wt[unc_list[k]];
    uint32_t best_unc = unc_len;
    memcpy(best_as, as_io, (size_t)nq * sizeof(uint32_t));
    if (best_unc == 0) return 0;

    for (int32_t i = 0; i < nq; i++) order[i] = i;

    for (int32_t sweep = 1; sweep <= max_sweeps; sweep++) {
        for (int32_t i = nq - 1; i > 0; i--) {
            int32_t j = (int32_t)(xorshift64(&rng) % (uint64_t)(i + 1));
            int32_t tmp = order[i]; order[i] = order[j]; order[j] = tmp;
        }

        for (int32_t idx = 0; idx < nq; idx++) {
            int32_t i = order[idx];
            uint32_t q = qs[i];
            uint64_t inv_q = (0xFFFFFFFFFFFFFFFFULL / q) + 1ULL;
            uint32_t old_a = as_io[i];

            remove_cong(M, q, old_a, cov, unc_list, unc_pos, &unc_len);

            uint32_t nt = 0;
            for (uint32_t k = 0; k < unc_len; k++) {
                uint32_t u = unc_list[k];
                uint32_t quot = (uint32_t)(((unsigned __int128)u * inv_q) >> 64);
                uint32_t r = u - quot * q;
                if (scores[r] == 0) touched[nt++] = r;
                scores[r] += wt[u];
            }

            uint32_t best_r = old_a;
            uint64_t best_sc = 0;
            uint32_t second_r = old_a;
            uint64_t second_sc = 0;
            uint32_t ties = 0;
            for (uint32_t t = 0; t < nt; t++) {
                uint32_t r = touched[t];
                uint64_t sc = scores[r];
                scores[r] = 0;
                if (sc > best_sc) {
                    second_sc = best_sc;
                    second_r = best_r;
                    best_sc = sc;
                    best_r = r;
                    ties = 1;
                } else if (sc == best_sc) {
                    ties++;
                    if ((xorshift64(&rng) % ties) == 0) best_r = r;
                } else if (sc > second_sc) {
                    second_sc = sc;
                    second_r = r;
                }
            }

            uint32_t chosen_r = best_r;
            if (noise_pct > 0 && second_sc > 0 && (int32_t)(xorshift64(&rng) % 100) < noise_pct) {
                chosen_r = second_r;
            }
            as_io[i] = chosen_r;
            apply_cong(M, q, chosen_r, cov, unc_list, unc_pos, &unc_len);

            if (unc_len == 0) {
                memcpy(best_as, as_io, (size_t)nq * sizeof(uint32_t));
                memcpy(as_io, best_as, (size_t)nq * sizeof(uint32_t));
                return 0;
            }
        }

        // Track best by base_wt sum (prioritizes completely clearing high-weight classes!)
        cur_wsum = 0;
        for (uint32_t k = 0; k < unc_len; k++) {
            uint32_t u = unc_list[k];
            cur_wsum += base_wt[u];
            wt[u] += base_wt[u];
        }
        if (cur_wsum < best_wsum || (cur_wsum == best_wsum && unc_len < best_unc)) {
            best_wsum = cur_wsum;
            best_unc = unc_len;
            memcpy(best_as, as_io, (size_t)nq * sizeof(uint32_t));
        }

        if (decay_period > 0 && (sweep % decay_period) == 0) {
            for (uint32_t u = 0; u < M; u++) {
                uint32_t bw = base_wt[u];
                if (wt[u] > bw) {
                    uint32_t nv = (wt[u] + bw) >> 1;
                    wt[u] = (nv < bw) ? bw : nv;
                }
            }
        }
    }

    memcpy(as_io, best_as, (size_t)nq * sizeof(uint32_t));
    return best_unc;
}
