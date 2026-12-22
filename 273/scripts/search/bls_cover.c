#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

static uint64_t rng_state;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    rng_state = x;
    return x;
}

static uint64_t mulmod(uint64_t a, uint64_t b, uint64_t m) {
    return (unsigned __int128)a * b % m;
}

static uint64_t powmod(uint64_t a, uint64_t d, uint64_t m) {
    uint64_t r = 1;
    a %= m;
    while (d > 0) {
        if (d & 1) r = mulmod(r, a, m);
        a = mulmod(a, a, m);
        d >>= 1;
    }
    return r;
}

static int is_prime(uint64_t n) {
    if (n < 2) return 0;
    static const uint64_t sp[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (int i = 0; i < 12; i++) {
        if (n == sp[i]) return 1;
        if (n % sp[i] == 0) return 0;
    }
    uint64_t d = n - 1;
    int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    for (int i = 0; i < 12; i++) {
        uint64_t a = sp[i];
        if (a >= n) break;
        uint64_t x = powmod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        int comp = 1;
        for (int r = 1; r < s; r++) {
            x = mulmod(x, x, n);
            if (x == n - 1) { comp = 0; break; }
        }
        if (comp) return 0;
    }
    return 1;
}

// Uncovered set maintained as compact array + index map for O(1) add/remove!
static uint32_t M;
static uint8_t *cov;
static uint32_t *wt;
static uint32_t *unc_list;
static int32_t *unc_pos;
static uint32_t unc_len = 0;

static inline void unc_add(uint32_t u) {
    unc_pos[u] = (int32_t)unc_len;
    unc_list[unc_len++] = u;
}

static inline void unc_remove(uint32_t u) {
    int32_t idx = unc_pos[u];
    uint32_t last = unc_list[--unc_len];
    unc_list[idx] = last;
    unc_pos[last] = idx;
    unc_pos[u] = -1;
}

static inline void apply_cong(uint32_t q, uint32_t a) {
    for (uint32_t u = a; u < M; u += q) {
        if (cov[u] == 0) unc_remove(u);
        cov[u]++;
    }
}

static inline void remove_cong(uint32_t q, uint32_t a) {
    for (uint32_t u = a; u < M; u += q) {
        cov[u]--;
        if (cov[u] == 0) unc_add(u);
    }
}

static int cmp_u32(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a;
    uint32_t y = *(const uint32_t *)b;
    return (x > y) - (x < y);
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s <M> <seed> <max_sweeps> [forbid_q2=1] [out_file]\n", argv[0]);
        return 1;
    }
    M = (uint32_t)strtoul(argv[1], NULL, 10);
    rng_state = strtoull(argv[2], NULL, 10) ^ 0x9e3779b97f4a7c15ULL;
    if (rng_state == 0) rng_state = 1;
    int max_sweeps = atoi(argv[3]);
    int forbid_q2 = (argc >= 5) ? atoi(argv[4]) : 1;
    const char *out_file = (argc >= 6) ? argv[5] : NULL;

    // Find all divisors q | M with q >= 2, (!forbid_q2 || q != 2), 2q+1 prime
    uint32_t *qs = (uint32_t *)malloc(100000 * sizeof(uint32_t));
    int nq = 0;
    for (uint32_t d = 1; (uint64_t)d * d <= M; d++) {
        if (M % d == 0) {
            uint32_t d1 = d, d2 = M / d;
            if (d1 >= 2 && (!forbid_q2 || d1 != 2) && is_prime(2ULL * d1 + 1)) qs[nq++] = d1;
            if (d2 != d1 && d2 >= 2 && (!forbid_q2 || d2 != 2) && is_prime(2ULL * d2 + 1)) qs[nq++] = d2;
        }
    }
    qsort(qs, nq, sizeof(uint32_t), cmp_u32);
    double S = 0.0;
    for (int i = 0; i < nq; i++) S += 1.0 / qs[i];
    printf("M=%u, |Q_M|=%d, S(M)=%.6f, seed=%s, forbid_q2=%d\n", M, nq, S, argv[2], forbid_q2);
    fflush(stdout);

    cov = (uint8_t *)calloc(M, sizeof(uint8_t));
    wt = (uint32_t *)malloc(M * sizeof(uint32_t));
    unc_list = (uint32_t *)malloc(M * sizeof(uint32_t));
    unc_pos = (int32_t *)malloc(M * sizeof(int32_t));
    for (uint32_t u = 0; u < M; u++) {
        wt[u] = 1;
        unc_list[u] = u;
        unc_pos[u] = (int32_t)u;
    }
    unc_len = M;

    uint32_t *as = (uint32_t *)malloc(nq * sizeof(uint32_t));
    uint32_t *best_as = (uint32_t *)malloc(nq * sizeof(uint32_t));
    uint32_t max_q = qs[nq - 1];
    uint64_t *scores = (uint64_t *)malloc((max_q + 1) * sizeof(uint64_t));
    uint32_t *touched = (uint32_t *)malloc((max_q + 1) * sizeof(uint32_t));

    // Initial greedy (with slight random tie breaking)
    for (int i = 0; i < nq; i++) {
        uint32_t q = qs[i];
        uint32_t nt = 0;
        for (uint32_t k = 0; k < unc_len; k++) {
            uint32_t r = unc_list[k] % q;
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
                if ((xorshift64() % ties) == 0) best_r = r;
            }
        }
        as[i] = best_r;
        apply_cong(q, best_r);
    }

    uint32_t best_unc = unc_len;
    memcpy(best_as, as, nq * sizeof(uint32_t));
    printf("Init greedy: unc=%u (%.6f)\n", unc_len, (double)unc_len / M);
    fflush(stdout);

    int *order = (int *)malloc(nq * sizeof(int));
    for (int i = 0; i < nq; i++) order[i] = i;

    int stall = 0;
    for (int sweep = 1; sweep <= max_sweeps && best_unc > 0; sweep++) {
        // Shuffle order
        for (int i = nq - 1; i > 0; i--) {
            int j = (int)(xorshift64() % (uint64_t)(i + 1));
            int tmp = order[i]; order[i] = order[j]; order[j] = tmp;
        }

        int changed = 0;
        for (int idx = 0; idx < nq; idx++) {
            int i = order[idx];
            uint32_t q = qs[i];
            uint32_t old_a = as[i];

            remove_cong(q, old_a);

            // Evaluate weighted gain over currently uncovered elements
            // Wait: if unc_len is small, O(unc_len) is super fast!
            uint32_t nt = 0;
            for (uint32_t k = 0; k < unc_len; k++) {
                uint32_t u = unc_list[k];
                uint32_t r = u % q;
                if (scores[r] == 0) touched[nt++] = r;
                scores[r] += wt[u];
            }

            uint32_t best_r = old_a;
            uint64_t best_sc = 0;
            uint32_t ties = 0;
            // Small probability (2%) of random walk among top residues if stalled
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
                    if ((xorshift64() % ties) == 0) best_r = r;
                }
            }
            if (nt == 0) best_r = old_a;

            if (best_r != old_a) changed++;
            as[i] = best_r;
            apply_cong(q, best_r);

            if (unc_len < best_unc) {
                best_unc = unc_len;
                memcpy(best_as, as, nq * sizeof(uint32_t));
                stall = 0;
                if (best_unc == 0) break;
            }
        }

        if (best_unc == 0) break;

        // Dynamic clause weighting (PAWS/Breakout) on uncovered elements!
        stall++;
        for (uint32_t k = 0; k < unc_len; k++) {
            wt[unc_list[k]] += 1;
        }
        // Periodic weight decay to prevent overflow & keep landscape responsive
        if (sweep % 50 == 0) {
            for (uint32_t u = 0; u < M; u++) {
                if (wt[u] > 1) wt[u] = (wt[u] + 1) >> 1;
            }
        }

        if (sweep % 20 == 0 || sweep <= 5) {
            printf("Sweep %4d: unc=%6u (best=%6u, dens=%.6e), changed=%3d\n",
                   sweep, unc_len, best_unc, (double)best_unc / M, changed);
            fflush(stdout);
        }
    }

    printf("FINAL: M=%u, best_unc=%u (%.6e)\n", M, best_unc, (double)best_unc / M);
    if (best_unc == 0 && out_file) {
        FILE *f = fopen(out_file, "w");
        if (f) {
            for (int i = 0; i < nq; i++) {
                fprintf(f, "%u %u\n", qs[i], best_as[i]);
            }
            fclose(f);
            printf("Wrote solution to %s\n", out_file);
        }
    }
    return 0;
}
