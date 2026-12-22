// Freestanding high-speed Coupled Dynamic Lagrangian / Primal-Dual BLS Engine
// Holds BOTH System O (mod M_O) and System E (mod M_E) simultaneously!
// Every move optimizes BOTH ownership owner[i] in {0(O), 1(E)} AND residue res[i]
// under dynamic Multiplicative-Weights-Update (MWU) dual prices (lam_O, lam_E) + PAWS weights.
//
// Compile:
//   clang -O3 -march=native -mno-stack-arg-probe -fno-builtin -shared -nostdlib coupled_lagrangian.c -o coupled_lagrangian.dll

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

static inline void apply_flat(uint32_t M, uint32_t q, uint32_t a,
                              uint8_t *cov, uint32_t *unc_list, int32_t *unc_pos, uint32_t *unc_len) {
    for (uint32_t u = a; u < M; u += q) {
        if (cov[u] == 0) unc_remove(u, unc_list, unc_pos, unc_len);
        cov[u]++;
    }
}

static inline void remove_flat(uint32_t M, uint32_t q, uint32_t a,
                               uint8_t *cov, uint32_t *unc_list, int32_t *unc_pos, uint32_t *unc_len) {
    for (uint32_t u = a; u < M; u += q) {
        uint8_t c = cov[u] - 1;
        cov[u] = c;
        if (c == 0) unc_add(u, unc_list, unc_pos, unc_len);
    }
}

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

// Coupled Flat Dynamic Lagrangian / Primal-Dual BLS Solver.
// Returns (best_unc_O, best_unc_E) via out_best[0], out_best[1].
// Objective for best-state tracking: minimize max(unc_O / M_O, unc_E / M_E), tie-break by sum.
__declspec(dllexport)
uint64_t coupled_flat_lagrangian(
    uint32_t M_O,
    uint32_t M_E,
    int32_t nq,
    const uint32_t *q_O,
    const uint32_t *q_E,
    const uint8_t *allow_O,
    const uint8_t *allow_E,
    uint8_t *owner_io,         // in/out: 0=O, 1=E
    uint32_t *res_io,          // in/out: residue mod q_O[i] or q_E[i]
    int32_t warm_start,
    int32_t max_sweeps,
    uint64_t seed,
    int32_t decay_period,
    int32_t noise_pct,
    int32_t mwu_mode,          // 0 = fixed (lam_O_init, lam_E_init), 1 = dynamic MWU balancing
    uint32_t lam_O_init,       // fixed-point scale (e.g. 1024)
    uint32_t lam_E_init,       // fixed-point scale (e.g. 2048 when M_E = M_O / 2)
    uint32_t mwu_step_bps,     // e.g. 400 (= 4% per sweep)
    const uint32_t *base_wt_O, // size M_O
    const uint32_t *base_wt_E, // size M_E
    // Scratch buffers:
    uint8_t *cov_O, uint32_t *wt_O, uint32_t *unc_list_O, int32_t *unc_pos_O,
    uint8_t *cov_E, uint32_t *wt_E, uint32_t *unc_list_E, int32_t *unc_pos_E,
    uint64_t *scores,          // size max_q + 1 (zeroed on entry)
    uint32_t *touched,         // size max_q + 1
    int32_t *order,            // size nq
    uint8_t *best_owner,       // size nq
    uint32_t *best_res,        // size nq
    uint32_t *out_best         // size 4: [best_unc_O, best_unc_E, final_lam_O, final_lam_E]
) {
    uint64_t rng = seed ^ 0x9e3779b97f4a7c15ULL;
    if (rng == 0) rng = 1;

    uint32_t unc_len_O = M_O;
    for (uint32_t u = 0; u < M_O; u++) {
        cov_O[u] = 0;
        wt_O[u] = base_wt_O[u];
        unc_list_O[u] = u;
        unc_pos_O[u] = (int32_t)u;
    }

    uint32_t unc_len_E = M_E;
    for (uint32_t v = 0; v < M_E; v++) {
        cov_E[v] = 0;
        wt_E[v] = base_wt_E[v];
        unc_list_E[v] = v;
        unc_pos_E[v] = (int32_t)v;
    }

    uint64_t lam_O = (uint64_t)lam_O_init;
    uint64_t lam_E = (uint64_t)lam_E_init;
    uint64_t lam_sum = lam_O + lam_E;
    if (lam_sum < 64) { lam_O = 1024; lam_E = 2048; lam_sum = 3072; }

    if (warm_start) {
        for (int32_t i = 0; i < nq; i++) {
            if (owner_io[i] == 0) {
                apply_flat(M_O, q_O[i], res_io[i], cov_O, unc_list_O, unc_pos_O, &unc_len_O);
            } else {
                apply_flat(M_E, q_E[i], res_io[i], cov_E, unc_list_E, unc_pos_E, &unc_len_E);
            }
        }
    } else {
        // Coupled greedy init (smallest q first)
        for (int32_t i = 0; i < nq; i++) {
            uint64_t best_sc_O = 0;
            uint32_t best_r_O = 0;
            if (allow_O[i]) {
                uint32_t q = q_O[i];
                uint64_t inv_q = (0xFFFFFFFFFFFFFFFFULL / q) + 1ULL;
                uint32_t nt = 0;
                for (uint32_t k = 0; k < unc_len_O; k++) {
                    uint32_t u = unc_list_O[k];
                    uint32_t quot = (uint32_t)(((unsigned __int128)u * inv_q) >> 64);
                    uint32_t r = u - quot * q;
                    if (scores[r] == 0) touched[nt++] = r;
                    scores[r] += wt_O[u];
                }
                uint32_t ties = 0;
                for (uint32_t t = 0; t < nt; t++) {
                    uint32_t r = touched[t];
                    uint64_t sc = scores[r];
                    scores[r] = 0;
                    if (sc > best_sc_O) { best_sc_O = sc; best_r_O = r; ties = 1; }
                    else if (sc == best_sc_O) { ties++; if ((xorshift64(&rng) % ties) == 0) best_r_O = r; }
                }
            }

            uint64_t best_sc_E = 0;
            uint32_t best_r_E = 0;
            if (allow_E[i]) {
                uint32_t q = q_E[i];
                uint64_t inv_q = (0xFFFFFFFFFFFFFFFFULL / q) + 1ULL;
                uint32_t nt = 0;
                for (uint32_t k = 0; k < unc_len_E; k++) {
                    uint32_t v = unc_list_E[k];
                    uint32_t quot = (uint32_t)(((unsigned __int128)v * inv_q) >> 64);
                    uint32_t r = v - quot * q;
                    if (scores[r] == 0) touched[nt++] = r;
                    scores[r] += wt_E[v];
                }
                uint32_t ties = 0;
                for (uint32_t t = 0; t < nt; t++) {
                    uint32_t r = touched[t];
                    uint64_t sc = scores[r];
                    scores[r] = 0;
                    if (sc > best_sc_E) { best_sc_E = sc; best_r_E = r; ties = 1; }
                    else if (sc == best_sc_E) { ties++; if ((xorshift64(&rng) % ties) == 0) best_r_E = r; }
                }
            }

            uint8_t own = 0;
            uint32_t res = 0;
            if (!allow_O[i]) { own = 1; res = best_r_E; }
            else if (!allow_E[i]) { own = 0; res = best_r_O; }
            else {
                unsigned __int128 wO = (unsigned __int128)best_sc_O * lam_O;
                unsigned __int128 wE = (unsigned __int128)best_sc_E * lam_E;
                if (wE > wO) { own = 1; res = best_r_E; }
                else { own = 0; res = best_r_O; }
            }
            owner_io[i] = own;
            res_io[i] = res;
            if (own == 0) apply_flat(M_O, q_O[i], res, cov_O, unc_list_O, unc_pos_O, &unc_len_O);
            else apply_flat(M_E, q_E[i], res, cov_E, unc_list_E, unc_pos_E, &unc_len_E);
        }
    }

    // Track best minimax density: scaled metric = max(unc_O * M_E, unc_E * M_O)
    uint64_t best_max_metric = (uint64_t)unc_len_O * (uint64_t)M_E;
    uint64_t e_metric0 = (uint64_t)unc_len_E * (uint64_t)M_O;
    if (e_metric0 > best_max_metric) best_max_metric = e_metric0;
    uint64_t best_sum_metric = (uint64_t)unc_len_O * (uint64_t)M_E + e_metric0;
    uint32_t best_uO = unc_len_O;
    uint32_t best_uE = unc_len_E;
    memcpy(best_owner, owner_io, (size_t)nq);
    memcpy(best_res, res_io, (size_t)nq * sizeof(uint32_t));

    if (best_uO == 0 && best_uE == 0) {
        out_best[0] = 0; out_best[1] = 0;
        out_best[2] = (uint32_t)lam_O; out_best[3] = (uint32_t)lam_E;
        return 0;
    }

    for (int32_t i = 0; i < nq; i++) order[i] = i;

    for (int32_t sweep = 1; sweep <= max_sweeps; sweep++) {
        // Shuffle order
        for (int32_t i = nq - 1; i > 0; i--) {
            int32_t j = (int32_t)(xorshift64(&rng) % (uint64_t)(i + 1));
            int32_t tmp = order[i]; order[i] = order[j]; order[j] = tmp;
        }

        for (int32_t idx = 0; idx < nq; idx++) {
            int32_t i = order[idx];
            uint8_t old_own = owner_io[i];
            uint32_t old_r = res_io[i];

            if (old_own == 0) remove_flat(M_O, q_O[i], old_r, cov_O, unc_list_O, unc_pos_O, &unc_len_O);
            else remove_flat(M_E, q_E[i], old_r, cov_E, unc_list_E, unc_pos_E, &unc_len_E);

            unsigned __int128 best_w = 0, sec_w = 0;
            uint8_t best_own = old_own, sec_own = old_own;
            uint32_t best_r = old_r, sec_r = old_r;
            uint32_t ties = 0;
            int has_cand = 0;

            // Evaluate Side O
            if (allow_O[i]) {
                uint32_t q = q_O[i];
                uint64_t inv_q = (0xFFFFFFFFFFFFFFFFULL / q) + 1ULL;
                uint32_t nt = 0;
                for (uint32_t k = 0; k < unc_len_O; k++) {
                    uint32_t u = unc_list_O[k];
                    uint32_t quot = (uint32_t)(((unsigned __int128)u * inv_q) >> 64);
                    uint32_t r = u - quot * q;
                    if (scores[r] == 0) touched[nt++] = r;
                    scores[r] += wt_O[u];
                }
                if (nt == 0 && !has_cand) {
                    has_cand = 1; best_w = 0; best_own = 0; best_r = (old_own == 0 ? old_r : 0); ties = 1;
                }
                for (uint32_t t = 0; t < nt; t++) {
                    uint32_t r = touched[t];
                    unsigned __int128 w = (unsigned __int128)scores[r] * lam_O;
                    scores[r] = 0;
                    if (!has_cand || w > best_w) {
                        if (has_cand) { sec_w = best_w; sec_own = best_own; sec_r = best_r; }
                        best_w = w; best_own = 0; best_r = r; ties = 1; has_cand = 1;
                    } else if (w == best_w) {
                        ties++;
                        if ((xorshift64(&rng) % ties) == 0) { best_own = 0; best_r = r; }
                    } else if (w > sec_w) {
                        sec_w = w; sec_own = 0; sec_r = r;
                    }
                }
            }

            // Evaluate Side E
            if (allow_E[i]) {
                uint32_t q = q_E[i];
                uint64_t inv_q = (0xFFFFFFFFFFFFFFFFULL / q) + 1ULL;
                uint32_t nt = 0;
                for (uint32_t k = 0; k < unc_len_E; k++) {
                    uint32_t v = unc_list_E[k];
                    uint32_t quot = (uint32_t)(((unsigned __int128)v * inv_q) >> 64);
                    uint32_t r = v - quot * q;
                    if (scores[r] == 0) touched[nt++] = r;
                    scores[r] += wt_E[v];
                }
                if (nt == 0 && !has_cand) {
                    has_cand = 1; best_w = 0; best_own = 1; best_r = (old_own == 1 ? old_r : 0); ties = 1;
                }
                for (uint32_t t = 0; t < nt; t++) {
                    uint32_t r = touched[t];
                    unsigned __int128 w = (unsigned __int128)scores[r] * lam_E;
                    scores[r] = 0;
                    if (!has_cand || w > best_w) {
                        if (has_cand) { sec_w = best_w; sec_own = best_own; sec_r = best_r; }
                        best_w = w; best_own = 1; best_r = r; ties = 1; has_cand = 1;
                    } else if (w == best_w) {
                        ties++;
                        if ((xorshift64(&rng) % ties) == 0) { best_own = 1; best_r = r; }
                    } else if (w > sec_w) {
                        sec_w = w; sec_own = 1; sec_r = r;
                    }
                }
            }

            uint8_t chosen_own = best_own;
            uint32_t chosen_r = best_r;
            if (noise_pct > 0 && sec_w > 0 && (int32_t)(xorshift64(&rng) % 100) < noise_pct) {
                chosen_own = sec_own;
                chosen_r = sec_r;
            }

            owner_io[i] = chosen_own;
            res_io[i] = chosen_r;
            if (chosen_own == 0) apply_flat(M_O, q_O[i], chosen_r, cov_O, unc_list_O, unc_pos_O, &unc_len_O);
            else apply_flat(M_E, q_E[i], chosen_r, cov_E, unc_list_E, unc_pos_E, &unc_len_E);

            // Check best minimax state
            uint64_t mO = (uint64_t)unc_len_O * (uint64_t)M_E;
            uint64_t mE = (uint64_t)unc_len_E * (uint64_t)M_O;
            uint64_t cur_max = (mO > mE) ? mO : mE;
            uint64_t cur_sum = mO + mE;
            if (cur_max < best_max_metric || (cur_max == best_max_metric && cur_sum < best_sum_metric)) {
                best_max_metric = cur_max;
                best_sum_metric = cur_sum;
                best_uO = unc_len_O;
                best_uE = unc_len_E;
                memcpy(best_owner, owner_io, (size_t)nq);
                memcpy(best_res, res_io, (size_t)nq * sizeof(uint32_t));
                if (best_uO == 0 && best_uE == 0) {
                    memcpy(owner_io, best_owner, (size_t)nq);
                    memcpy(res_io, best_res, (size_t)nq * sizeof(uint32_t));
                    out_best[0] = 0; out_best[1] = 0;
                    out_best[2] = (uint32_t)lam_O; out_best[3] = (uint32_t)lam_E;
                    return 0;
                }
            }
        }

        // PAWS clause weighting on BOTH sides
        for (uint32_t k = 0; k < unc_len_O; k++) {
            uint32_t u = unc_list_O[k];
            wt_O[u] += base_wt_O[u];
        }
        for (uint32_t k = 0; k < unc_len_E; k++) {
            uint32_t v = unc_list_E[k];
            wt_E[v] += base_wt_E[v];
        }
        if (decay_period > 0 && (sweep % decay_period) == 0) {
            for (uint32_t u = 0; u < M_O; u++) {
                uint32_t b = base_wt_O[u];
                if (wt_O[u] > b) wt_O[u] = (wt_O[u] + b) >> 1;
            }
            for (uint32_t v = 0; v < M_E; v++) {
                uint32_t b = base_wt_E[v];
                if (wt_E[v] > b) wt_E[v] = (wt_E[v] + b) >> 1;
            }
        }

        // Primal-Dual Multiplicative Weights Update on (lam_O, lam_E)!
        if (mwu_mode == 1) {
            uint64_t mO = (uint64_t)unc_len_O * (uint64_t)M_E;
            uint64_t mE = (uint64_t)unc_len_E * (uint64_t)M_O;
            if (mO > mE) {
                lam_O = (lam_O * (10000ULL + (uint64_t)mwu_step_bps)) / 10000ULL;
            } else if (mE > mO) {
                lam_E = (lam_E * (10000ULL + (uint64_t)mwu_step_bps)) / 10000ULL;
            }
            // Renormalize to keep lam_O + lam_E == lam_sum, clamped to [16, lam_sum - 16]
            uint64_t s = lam_O + lam_E;
            lam_O = (lam_O * lam_sum) / s;
            if (lam_O < 16) lam_O = 16;
            if (lam_O > lam_sum - 16) lam_O = lam_sum - 16;
            lam_E = lam_sum - lam_O;
        }
    }

    memcpy(owner_io, best_owner, (size_t)nq);
    memcpy(res_io, best_res, (size_t)nq * sizeof(uint32_t));
    out_best[0] = best_uO;
    out_best[1] = best_uE;
    out_best[2] = (uint32_t)lam_O;
    out_best[3] = (uint32_t)lam_E;
    return best_max_metric;
}

// Coupled SPARSE CSR Dynamic Lagrangian / Primal-Dual BLS Solver!
// Works on arbitrary explicit uncovered sets U_O (size N_O) and U_E (size N_E) at ANY M > 10^18!
__declspec(dllexport)
uint64_t coupled_sparse_lagrangian(
    uint32_t N_O,
    uint32_t N_E,
    int32_t nq,
    const uint8_t *allow_O,
    const uint8_t *allow_E,
    // Side O CSR
    const uint32_t *mod_base_O,
    const uint32_t *nbuckets_O,
    const uint32_t *boff_O,
    const uint32_t *belems_O,
    const uint32_t *ebucket_O, // size nq * N_O (or 0xFFFFFFFF if not covered)
    // Side E CSR
    const uint32_t *mod_base_E,
    const uint32_t *nbuckets_E,
    const uint32_t *boff_E,
    const uint32_t *belems_E,
    const uint32_t *ebucket_E, // size nq * N_E
    // State in/out
    uint8_t *owner_io,
    uint32_t *bucket_io,
    int32_t warm_start,
    int32_t max_sweeps,
    uint64_t seed,
    int32_t decay_period,
    int32_t noise_pct,
    int32_t mwu_mode,
    uint32_t lam_O_init,
    uint32_t lam_E_init,
    uint32_t mwu_step_bps,
    // Relative scale for minimax comparison: compares unc_O * scale_O vs unc_E * scale_E
    uint64_t scale_O,
    uint64_t scale_E,
    const uint32_t *base_wt_O,
    const uint32_t *base_wt_E,
    // Scratch
    uint8_t *cov_O, uint32_t *wt_O, uint32_t *unc_list_O, int32_t *unc_pos_O,
    uint8_t *cov_E, uint32_t *wt_E, uint32_t *unc_list_E, int32_t *unc_pos_E,
    uint64_t *scores,          // size max_nbuckets + 1
    uint32_t *touched,         // size max_nbuckets + 1
    int32_t *order,
    uint8_t *best_owner,
    uint32_t *best_bucket,
    uint32_t *out_best         // [best_uO, best_uE, lam_O, lam_E]
) {
    uint64_t rng = seed ^ 0x517cc1b727220a95ULL;
    if (rng == 0) rng = 1;

    uint32_t unc_len_O = N_O;
    for (uint32_t u = 0; u < N_O; u++) {
        cov_O[u] = 0;
        wt_O[u] = base_wt_O[u];
        unc_list_O[u] = u;
        unc_pos_O[u] = (int32_t)u;
    }

    uint32_t unc_len_E = N_E;
    for (uint32_t v = 0; v < N_E; v++) {
        cov_E[v] = 0;
        wt_E[v] = base_wt_E[v];
        unc_list_E[v] = v;
        unc_pos_E[v] = (int32_t)v;
    }

    uint64_t lam_O = (uint64_t)lam_O_init;
    uint64_t lam_E = (uint64_t)lam_E_init;
    uint64_t lam_sum = lam_O + lam_E;
    if (lam_sum < 64) { lam_O = 1024; lam_E = 1024; lam_sum = 2048; }

    if (warm_start) {
        for (int32_t i = 0; i < nq; i++) {
            if (owner_io[i] == 0) {
                apply_bucket(bucket_io[i], mod_base_O[i], boff_O, belems_O, cov_O, unc_list_O, unc_pos_O, &unc_len_O);
            } else {
                apply_bucket(bucket_io[i], mod_base_E[i], boff_E, belems_E, cov_E, unc_list_E, unc_pos_E, &unc_len_E);
            }
        }
    } else {
        for (int32_t i = 0; i < nq; i++) {
            uint64_t best_sc_O = 0; uint32_t best_b_O = 0xFFFFFFFFU;
            if (allow_O[i] && nbuckets_O[i] > 0) {
                const uint32_t *eb = ebucket_O + (size_t)i * N_O;
                uint32_t nt = 0;
                for (uint32_t k = 0; k < unc_len_O; k++) {
                    uint32_t u = unc_list_O[k];
                    uint32_t b = eb[u];
                    if (b == 0xFFFFFFFFU) continue;
                    if (scores[b] == 0) touched[nt++] = b;
                    scores[b] += wt_O[u];
                }
                uint32_t ties = 0;
                for (uint32_t t = 0; t < nt; t++) {
                    uint32_t b = touched[t];
                    uint64_t sc = scores[b];
                    scores[b] = 0;
                    if (sc > best_sc_O) { best_sc_O = sc; best_b_O = b; ties = 1; }
                    else if (sc == best_sc_O) { ties++; if ((xorshift64(&rng) % ties) == 0) best_b_O = b; }
                }
            }

            uint64_t best_sc_E = 0; uint32_t best_b_E = 0xFFFFFFFFU;
            if (allow_E[i] && nbuckets_E[i] > 0) {
                const uint32_t *eb = ebucket_E + (size_t)i * N_E;
                uint32_t nt = 0;
                for (uint32_t k = 0; k < unc_len_E; k++) {
                    uint32_t v = unc_list_E[k];
                    uint32_t b = eb[v];
                    if (b == 0xFFFFFFFFU) continue;
                    if (scores[b] == 0) touched[nt++] = b;
                    scores[b] += wt_E[v];
                }
                uint32_t ties = 0;
                for (uint32_t t = 0; t < nt; t++) {
                    uint32_t b = touched[t];
                    uint64_t sc = scores[b];
                    scores[b] = 0;
                    if (sc > best_sc_E) { best_sc_E = sc; best_b_E = b; ties = 1; }
                    else if (sc == best_sc_E) { ties++; if ((xorshift64(&rng) % ties) == 0) best_b_E = b; }
                }
            }

            uint8_t own = 0; uint32_t bkt = 0xFFFFFFFFU;
            if (!allow_O[i]) { own = 1; bkt = best_b_E; }
            else if (!allow_E[i]) { own = 0; bkt = best_b_O; }
            else {
                unsigned __int128 wO = (unsigned __int128)best_sc_O * lam_O;
                unsigned __int128 wE = (unsigned __int128)best_sc_E * lam_E;
                if (wE > wO) { own = 1; bkt = best_b_E; }
                else { own = 0; bkt = best_b_O; }
            }
            owner_io[i] = own;
            bucket_io[i] = bkt;
            if (own == 0) apply_bucket(bkt, mod_base_O[i], boff_O, belems_O, cov_O, unc_list_O, unc_pos_O, &unc_len_O);
            else apply_bucket(bkt, mod_base_E[i], boff_E, belems_E, cov_E, unc_list_E, unc_pos_E, &unc_len_E);
        }
    }

    uint64_t mO0 = (uint64_t)unc_len_O * scale_O;
    uint64_t mE0 = (uint64_t)unc_len_E * scale_E;
    uint64_t best_max = (mO0 > mE0) ? mO0 : mE0;
    uint64_t best_sum = mO0 + mE0;
    uint32_t best_uO = unc_len_O, best_uE = unc_len_E;
    memcpy(best_owner, owner_io, (size_t)nq);
    memcpy(best_bucket, bucket_io, (size_t)nq * sizeof(uint32_t));

    if (best_uO == 0 && best_uE == 0) {
        out_best[0] = 0; out_best[1] = 0;
        out_best[2] = (uint32_t)lam_O; out_best[3] = (uint32_t)lam_E;
        return 0;
    }

    for (int32_t i = 0; i < nq; i++) order[i] = i;

    for (int32_t sweep = 1; sweep <= max_sweeps; sweep++) {
        for (int32_t i = nq - 1; i > 0; i--) {
            int32_t j = (int32_t)(xorshift64(&rng) % (uint64_t)(i + 1));
            int32_t tmp = order[i]; order[i] = order[j]; order[j] = tmp;
        }

        for (int32_t idx = 0; idx < nq; idx++) {
            int32_t i = order[idx];
            uint8_t old_own = owner_io[i];
            uint32_t old_b = bucket_io[i];

            if (old_own == 0) remove_bucket(old_b, mod_base_O[i], boff_O, belems_O, cov_O, unc_list_O, unc_pos_O, &unc_len_O);
            else remove_bucket(old_b, mod_base_E[i], boff_E, belems_E, cov_E, unc_list_E, unc_pos_E, &unc_len_E);

            unsigned __int128 best_w = 0, sec_w = 0;
            uint8_t best_own = old_own, sec_own = old_own;
            uint32_t best_b = 0xFFFFFFFFU, sec_b = 0xFFFFFFFFU;
            uint32_t ties = 0;
            int has_cand = 0;

            if (allow_O[i] && nbuckets_O[i] > 0) {
                const uint32_t *eb = ebucket_O + (size_t)i * N_O;
                uint32_t nt = 0;
                for (uint32_t k = 0; k < unc_len_O; k++) {
                    uint32_t u = unc_list_O[k];
                    uint32_t b = eb[u];
                    if (b == 0xFFFFFFFFU) continue;
                    if (scores[b] == 0) touched[nt++] = b;
                    scores[b] += wt_O[u];
                }
                for (uint32_t t = 0; t < nt; t++) {
                    uint32_t b = touched[t];
                    unsigned __int128 w = (unsigned __int128)scores[b] * lam_O;
                    scores[b] = 0;
                    if (!has_cand || w > best_w) {
                        if (has_cand) { sec_w = best_w; sec_own = best_own; sec_b = best_b; }
                        best_w = w; best_own = 0; best_b = b; ties = 1; has_cand = 1;
                    } else if (w == best_w) {
                        ties++;
                        if ((xorshift64(&rng) % ties) == 0) { best_own = 0; best_b = b; }
                    } else if (w > sec_w) {
                        sec_w = w; sec_own = 0; sec_b = b;
                    }
                }
            }

            if (allow_E[i] && nbuckets_E[i] > 0) {
                const uint32_t *eb = ebucket_E + (size_t)i * N_E;
                uint32_t nt = 0;
                for (uint32_t k = 0; k < unc_len_E; k++) {
                    uint32_t v = unc_list_E[k];
                    uint32_t b = eb[v];
                    if (b == 0xFFFFFFFFU) continue;
                    if (scores[b] == 0) touched[nt++] = b;
                    scores[b] += wt_E[v];
                }
                for (uint32_t t = 0; t < nt; t++) {
                    uint32_t b = touched[t];
                    unsigned __int128 w = (unsigned __int128)scores[b] * lam_E;
                    scores[b] = 0;
                    if (!has_cand || w > best_w) {
                        if (has_cand) { sec_w = best_w; sec_own = best_own; sec_b = best_b; }
                        best_w = w; best_own = 1; best_b = b; ties = 1; has_cand = 1;
                    } else if (w == best_w) {
                        ties++;
                        if ((xorshift64(&rng) % ties) == 0) { best_own = 1; best_b = b; }
                    } else if (w > sec_w) {
                        sec_w = w; sec_own = 1; sec_b = b;
                    }
                }
            }

            uint8_t chosen_own = has_cand ? best_own : old_own;
            uint32_t chosen_b = has_cand ? best_b : 0xFFFFFFFFU;
            if (noise_pct > 0 && sec_w > 0 && (int32_t)(xorshift64(&rng) % 100) < noise_pct) {
                chosen_own = sec_own;
                chosen_b = sec_b;
            }

            owner_io[i] = chosen_own;
            bucket_io[i] = chosen_b;
            if (chosen_own == 0) apply_bucket(chosen_b, mod_base_O[i], boff_O, belems_O, cov_O, unc_list_O, unc_pos_O, &unc_len_O);
            else apply_bucket(chosen_b, mod_base_E[i], boff_E, belems_E, cov_E, unc_list_E, unc_pos_E, &unc_len_E);

            uint64_t mO = (uint64_t)unc_len_O * scale_O;
            uint64_t mE = (uint64_t)unc_len_E * scale_E;
            uint64_t cur_max = (mO > mE) ? mO : mE;
            uint64_t cur_sum = mO + mE;
            if (cur_max < best_max || (cur_max == best_max && cur_sum < best_sum)) {
                best_max = cur_max;
                best_sum = cur_sum;
                best_uO = unc_len_O;
                best_uE = unc_len_E;
                memcpy(best_owner, owner_io, (size_t)nq);
                memcpy(best_bucket, bucket_io, (size_t)nq * sizeof(uint32_t));
                if (best_uO == 0 && best_uE == 0) {
                    memcpy(owner_io, best_owner, (size_t)nq);
                    memcpy(bucket_io, best_bucket, (size_t)nq * sizeof(uint32_t));
                    out_best[0] = 0; out_best[1] = 0;
                    out_best[2] = (uint32_t)lam_O; out_best[3] = (uint32_t)lam_E;
                    return 0;
                }
            }
        }

        for (uint32_t k = 0; k < unc_len_O; k++) {
            uint32_t u = unc_list_O[k];
            wt_O[u] += base_wt_O[u];
        }
        for (uint32_t k = 0; k < unc_len_E; k++) {
            uint32_t v = unc_list_E[k];
            wt_E[v] += base_wt_E[v];
        }
        if (decay_period > 0 && (sweep % decay_period) == 0) {
            for (uint32_t u = 0; u < N_O; u++) {
                uint32_t b = base_wt_O[u];
                if (wt_O[u] > b) wt_O[u] = (wt_O[u] + b) >> 1;
            }
            for (uint32_t v = 0; v < N_E; v++) {
                uint32_t b = base_wt_E[v];
                if (wt_E[v] > b) wt_E[v] = (wt_E[v] + b) >> 1;
            }
        }

        if (mwu_mode == 1) {
            uint64_t mO = (uint64_t)unc_len_O * scale_O;
            uint64_t mE = (uint64_t)unc_len_E * scale_E;
            if (mO > mE) {
                lam_O = (lam_O * (10000ULL + (uint64_t)mwu_step_bps)) / 10000ULL;
            } else if (mE > mO) {
                lam_E = (lam_E * (10000ULL + (uint64_t)mwu_step_bps)) / 10000ULL;
            }
            uint64_t s = lam_O + lam_E;
            lam_O = (lam_O * lam_sum) / s;
            if (lam_O < 16) lam_O = 16;
            if (lam_O > lam_sum - 16) lam_O = lam_sum - 16;
            lam_E = lam_sum - lam_O;
        }
    }

    memcpy(owner_io, best_owner, (size_t)nq);
    memcpy(bucket_io, best_bucket, (size_t)nq * sizeof(uint32_t));
    out_best[0] = best_uO;
    out_best[1] = best_uE;
    out_best[2] = (uint32_t)lam_O;
    out_best[3] = (uint32_t)lam_E;
    return best_max;
}
