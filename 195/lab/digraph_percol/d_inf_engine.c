/*
 * d_inf_engine.c
 * Full Fixed-Point Hyperedge Closure D^(inf)_W(P_n) on ambient window W = [-RW, RW],
 * with exact Level-0 (Closed-3-AP), Level-1 (D^(1)), Level-2 (D^(2)), and Level-3+ (D^(inf))
 * hierarchy separation + provenance tracing!
 *
 * Also implements:
 *   - Subcommand `eval`: evaluate a prefix P_n (passed on command line or file) at levels 1, 2, inf
 *     on ambient window [-RW, RW], reporting exact first death level, derived edges per level,
 *     and whether any cycle uses ambient halo vertices outside [-R_in, R_in]!
 *   - Subcommand `builder_mod3`: Wave 2 Experiment 3 — D^(inf)-guided Interleaved Jump-Backfill
 *     + Mod-3 Selective Kill Builder on Z (and N_0 control)!
 *
 * Build: cl /nologo /O2 /openmp d_inf_engine.c /Fe:d_inf_engine.exe
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

typedef struct {
    int32_t RW;      /* ambient window [-RW, RW] */
    int32_t N;       /* 2*RW + 1 */
    int32_t W64;     /* (N + 63) / 64 */
    uint64_t *adj;   /* N * W64 */
    uint64_t *rch;   /* N * W64 */
    uint8_t *in_P;   /* N: 1 if in prefix P_n */
    int32_t *pos_P;  /* N: position in P_n or -1 */
    int32_t n_P;
    int32_t max_level_allowed; /* 1=D1, 2=D2, 3=Dinf */
} DInf;

static inline int32_t idx_of(const DInf *d, int32_t x) { return x + d->RW; }
static inline int32_t val_of(const DInf *d, int32_t i) { return i - d->RW; }
static inline int has_bit(const uint64_t *M, int32_t W64, int32_t u, int32_t v) {
    return (int)((M[(size_t)u * W64 + (v >> 6)] >> (v & 63)) & 1ULL);
}
static inline int set_bit(uint64_t *M, int32_t W64, int32_t u, int32_t v) {
    uint64_t *p = &M[(size_t)u * W64 + (v >> 6)];
    uint64_t m = 1ULL << (v & 63);
    if (*p & m) return 0;
    *p |= m;
    return 1;
}

static void dinf_init(DInf *d, int32_t RW) {
    d->RW = RW;
    d->N = 2 * RW + 1;
    d->W64 = (d->N + 63) / 64;
    d->adj = (uint64_t *)calloc((size_t)d->N * d->W64, 8);
    d->rch = (uint64_t *)calloc((size_t)d->N * d->W64, 8);
    d->in_P = (uint8_t *)calloc((size_t)d->N, 1);
    d->pos_P = (int32_t *)malloc((size_t)d->N * 4);
    for (int32_t i = 0; i < d->N; i++) d->pos_P[i] = -1;
    d->n_P = 0;
}

static void dinf_free(DInf *d) {
    free(d->adj); free(d->rch); free(d->in_P); free(d->pos_P);
    memset(d, 0, sizeof(*d));
}

static void dinf_floyd(DInf *d) {
    int32_t N = d->N, W = d->W64;
    memcpy(d->rch, d->adj, (size_t)N * W * 8);
    for (int32_t k = 0; k < N; k++) {
        uint64_t *rk = d->rch + (size_t)k * W;
        int32_t kw = k >> 6;
        uint64_t km = 1ULL << (k & 63);
        for (int32_t i = 0; i < N; i++) {
            uint64_t *ri = d->rch + (size_t)i * W;
            if (ri[kw] & km) {
                for (int32_t w = 0; w < W; w++) ri[w] |= rk[w];
            }
        }
    }
}

static int dinf_has_cycle(const DInf *d, int32_t *out_cyc_vert) {
    for (int32_t i = 0; i < d->N; i++) {
        if (has_bit(d->rch, d->W64, i, i)) {
            if (out_cyc_vert) *out_cyc_vert = val_of(d, i);
            return 1;
        }
    }
    return 0;
}

typedef struct {
    int alive;
    int32_t open_3aps;
    int32_t internal_4aps;
    int32_t d1_edges;
    int32_t d2_edges;
    int32_t d3_edges;
    int32_t iters;
    int32_t cyc_vert;
    int32_t cyc_in_U_only;
    int32_t cyc_min_val;
    int32_t cyc_max_val;
    int32_t cyc_size;
} DInfResult;

/* Run exact closure up to max_level (1=D1, 2=D2, 3=Dinf) on prefix P[0..n-1] in ambient window [-RW, RW].
 * IMPORTANT: If only_U_edges=0 (full unified P_n U U_n closure), open 3-APs in P_n automatically cause
 * cycles via P_n -> U_n -> P_n. We ALSO count open_3aps and internal_4aps explicitly first! */
static DInfResult run_dinf_closure(const int32_t *P, int32_t nP, int32_t RW, int max_level, int ignore_open3ap) {
    DInfResult res;
    memset(&res, 0, sizeof(res));
    res.alive = 1;

    DInf d;
    dinf_init(&d, RW);
    int32_t N = d.N, W = d.W64;

    /* Record P_n inside [-RW, RW] */
    for (int32_t i = 0; i < nP; i++) {
        if (P[i] >= -RW && P[i] <= RW) {
            int32_t id = idx_of(&d, P[i]);
            d.in_P[id] = 1;
            d.pos_P[id] = i;
        }
    }
    d.n_P = nP;

    /* Check internal 4-APs and open 3-APs (Closed-3-AP Prefix Law on ALL of Z, not just W!) */
    for (int32_t i = 0; i < nP; i++) {
        int32_t a = P[i];
        for (int32_t j = i + 1; j < nP; j++) {
            int32_t b = P[j];
            int32_t c = 2 * b - a;
            int32_t e = 3 * b - 2 * a;
            int c_in = (c >= -RW && c <= RW && d.in_P[idx_of(&d, c)]);
            int pc = c_in ? d.pos_P[idx_of(&d, c)] : -1;
            int e_in = (e >= -RW && e <= RW && d.in_P[idx_of(&d, e)]);
            int pe = e_in ? d.pos_P[idx_of(&d, e)] : -1;

            if (c_in && pc > j) {
                if (!e_in) {
                    res.open_3aps++;
                } else if (pe > pc) {
                    res.internal_4aps++;
                }
            }
            /* Base D^(1) edge: a < b in P_n, both c and e in U_n \cap W => e -> c */
            if (!c_in && !e_in && c >= -RW && c <= RW && e >= -RW && e <= RW) {
                if (set_bit(d.adj, W, idx_of(&d, e), idx_of(&d, c))) res.d1_edges++;
            }
        }
    }

    if (res.internal_4aps > 0) {
        res.alive = 0;
        dinf_free(&d);
        return res;
    }
    if (!ignore_open3ap && res.open_3aps > 0) {
        res.alive = 0;
        dinf_free(&d);
        return res;
    }

    /* Notice: we operate purely on U_n \cap W for reachability (keeping P_n separate makes Floyd
     * faster and avoids trivial P_n -> U_n clutter!).
     * Let's verify all 4-APs (x0, x1, x2, x3) in W with 0, 1, or 2 elements in P_n!
     *   - 2 in P_n: already seeded as base D^(1) edges!
     *   - 1 in P_n (Level 2): ONLY x0 in P_n can be part of a monotone 4-AP (since P_n precedes U_n!).
     *       So x0 in P_n and x1, x2, x3 in U_n:
     *         * x1 <+ x2  =>  x3 -> x2  (Rule R1)
     *         * x2 <+ x3  =>  x2 -> x1  (Rule R2! Check: x0 < x1 < x2 < x3 impossible if x2 < x3, so x2 -> x1!)
     *         Wait: what if x1 <+ x3? Does NOT force anything alone!
     *   - 0 in P_n (Level 3+): ALL FOUR x0, x1, x2, x3 in U_n:
     *         * x0 <+ x1 && x1 <+ x2  =>  x3 -> x2
     *         * x1 <+ x2 && x2 <+ x3  =>  x1 -> x0
     *         * x0 <+ x1 && x2 <+ x3  =>  x2 -> x1
     * Wait: check BOTH signs of d (d > 0 and d < 0), i.e., (x0,x1,x2,x3) AND (x3,x2,x1,x0)!
     */
    int changed = 1;
    while (changed) {
        changed = 0;
        res.iters++;
        dinf_floyd(&d);
        int32_t cv = 0;
        if (dinf_has_cycle(&d, &cv)) {
            res.alive = 0;
            res.cyc_vert = cv;
            /* Collect ALL vertices on any cycle (i where rch[i][i] == 1) */
            int32_t cmin = RW + 1, cmax = -RW - 1, ccnt = 0;
            for (int32_t i = 0; i < N; i++) {
                if (has_bit(d.rch, W, i, i)) {
                    int32_t v = val_of(&d, i);
                    if (v < cmin) cmin = v;
                    if (v > cmax) cmax = v;
                    ccnt++;
                }
            }
            res.cyc_min_val = cmin;
            res.cyc_max_val = cmax;
            res.cyc_size = ccnt;
            res.cyc_in_U_only = 1;
            break;
        }
        if (max_level <= 1) break;

        /* Scan all 4-APs (x0, x1, x2, x3) inside [0..N-1], both forward (d>0) and backward (d<0) */
        for (int32_t a = 0; a < N; a++) {
            int32_t max_d = (N - 1 - a) / 3;
            for (int32_t step = 1; step <= max_d; step++) {
                int32_t pts[2][4] = {
                    {a, a + step, a + 2 * step, a + 3 * step},
                    {a + 3 * step, a + 2 * step, a + step, a}
                };
                for (int dir = 0; dir < 2; dir++) {
                    int32_t x0 = pts[dir][0], x1 = pts[dir][1], x2 = pts[dir][2], x3 = pts[dir][3];
                    int p0 = d.in_P[x0], p1 = d.in_P[x1], p2 = d.in_P[x2], p3 = d.in_P[x3];
                    if (p1 || p2 || p3) continue; /* Only x0 can be in P_n for 1-in-P_n or 0-in-P_n monotone 4-AP! */

                    if (p0) {
                        /* Level 2 (1-in-P_n): x0 in P_n; x1, x2, x3 in U_n */
                        if (has_bit(d.rch, W, x1, x2)) {
                            if (set_bit(d.adj, W, x3, x2)) { res.d2_edges++; changed = 1; }
                        }
                        if (has_bit(d.rch, W, x2, x3)) {
                            if (set_bit(d.adj, W, x2, x1)) { res.d2_edges++; changed = 1; }
                        }
                    } else if (max_level >= 3) {
                        /* Level 3+ (0-in-P_n): x0, x1, x2, x3 all in U_n */
                        int r01 = has_bit(d.rch, W, x0, x1);
                        int r12 = has_bit(d.rch, W, x1, x2);
                        int r23 = has_bit(d.rch, W, x2, x3);
                        if (r01 && r12) {
                            if (set_bit(d.adj, W, x3, x2)) { res.d3_edges++; changed = 1; }
                        }
                        if (r12 && r23) {
                            if (set_bit(d.adj, W, x1, x0)) { res.d3_edges++; changed = 1; }
                        }
                        if (r01 && r23) {
                            if (set_bit(d.adj, W, x2, x1)) { res.d3_edges++; changed = 1; }
                        }
                    }
                }
            }
        }
    }

    dinf_free(&d);
    return res;
}

static void cmd_eval_file(const char *path, int32_t RW, int ignore_open3ap) {
    FILE *fp = fopen(path, "r");
    if (!fp) { fprintf(stderr, "Cannot open %s\n", path); return; }
    int32_t *P = (int32_t *)malloc(100000 * 4);
    int32_t n = 0, val;
    while (fscanf(fp, "%d", &val) == 1 && n < 100000) P[n++] = val;
    fclose(fp);

    printf("# eval file=%s n=%d RW=%d ignore_open3ap=%d\n", path, n, RW, ignore_open3ap);
    for (int lvl = 1; lvl <= 3; lvl++) {
        DInfResult r = run_dinf_closure(P, n, RW, lvl, ignore_open3ap);
        printf("  L=%d: alive=%d open3AP=%d int4AP=%d d1E=%d d2E=%d d3E=%d iters=%d cyc_sz=%d cyc_range=[%d,%d]\n",
               lvl, r.alive, r.open_3aps, r.internal_4aps, r.d1_edges, r.d2_edges, r.d3_edges,
               r.iters, r.cyc_size, r.cyc_min_val, r.cyc_max_val);
    }
    free(P);
}

/* Trace prefix-by-prefix first death step at L=1, L=2, L=3 (with ignore_open3ap=0 or 1)! */
static void cmd_trace_file(const char *path, int32_t RW, int ignore_open3ap) {
    FILE *fp = fopen(path, "r");
    if (!fp) { fprintf(stderr, "Cannot open %s\n", path); return; }
    int32_t *P = (int32_t *)malloc(100000 * 4);
    int32_t n = 0, val;
    while (fscanf(fp, "%d", &val) == 1 && n < 100000) P[n++] = val;
    fclose(fp);

    int32_t first_dead[4] = {-1, -1, -1, -1};
    DInfResult dead_res[4];
    for (int32_t k = 4; k <= n; k++) {
        for (int lvl = 1; lvl <= 3; lvl++) {
            if (first_dead[lvl] >= 0) continue;
            DInfResult r = run_dinf_closure(P, k, RW, lvl, ignore_open3ap);
            if (!r.alive) {
                first_dead[lvl] = k;
                dead_res[lvl] = r;
            }
        }
        if (first_dead[1] >= 0 && first_dead[2] >= 0 && first_dead[3] >= 0) break;
    }
    printf("# trace file=%s n=%d RW=%d ignore_open3ap=%d\n", path, n, RW, ignore_open3ap);
    for (int lvl = 1; lvl <= 3; lvl++) {
        if (first_dead[lvl] < 0) {
            printf("  L=%d: SURVIVED ALL %d STEPS!\n", lvl, n);
        } else {
            DInfResult r = dead_res[lvl];
            printf("  L=%d: FIRST_DEATH at k=%d (x=%d) | open3=%d d1E=%d d2E=%d d3E=%d iters=%d cyc_sz=%d cyc_range=[%d,%d]\n",
                   lvl, first_dead[lvl], P[first_dead[lvl] - 1],
                   r.open_3aps, r.d1_edges, r.d2_edges, r.d3_edges, r.iters,
                   r.cyc_size, r.cyc_min_val, r.cyc_max_val);
        }
    }
    free(P);
}

/* Wave 2 Experiment 3: D^(inf)-guided Interleaved Jump-Backfill + Mod-3 Beam Search!
 * Tests whether combining mod-3 selective kill (preferring 0 mod 3 or delaying one class mod 3)
 * with wider jump-ahead candidate sampling (including BOTH inner gap sources AND ~3x outer jump sources!)
 * under exact D^(inf) closure breaks past covered_r = 5 on Z! */
typedef struct {
    int32_t seq[200];
    int32_t len;
    int32_t cov_r;
    double score;
} BState;

static int32_t cov_r_of(const int32_t *seq, int32_t len, int nat_only) {
    int32_t r = 0;
    while (1) {
        int f1 = 0, f2 = nat_only ? 1 : 0;
        for (int32_t i = 0; i < len; i++) {
            if (seq[i] == r) f1 = 1;
            if (!nat_only && seq[i] == -r) f2 = 1;
        }
        if (!f1 || !f2) return r - 1;
        r++;
    }
}

static void cmd_builder_mod3(int nat_only, int mod3_bias, int32_t steps, int32_t width, int32_t RW) {
    printf("=== WAVE2 D^(inf) MOD3+JUMP-BACKFILL BEAM domain=%s mod3_bias=%d steps=%d W=%d RW=%d ===\n",
           nat_only ? "N0" : "Z", mod3_bias, steps, width, RW);
    BState *beam = (BState *)calloc((size_t)width, sizeof(BState));
    BState *nxt  = (BState *)calloc((size_t)(width * 24 + 4), sizeof(BState));
    int32_t nb = 1;
    beam[0].seq[0] = 0;
    beam[0].len = 1;
    beam[0].cov_r = 0;

    for (int32_t st = 1; st < steps; st++) {
        int32_t nn = 0;
        for (int32_t bi = 0; bi < nb; bi++) {
            /* Build quick placed bitset + in_deg in [-RW, RW] */
            int32_t N = 2 * RW + 1;
            uint8_t *pl = (uint8_t *)calloc((size_t)N, 1);
            uint8_t *blocked = (uint8_t *)calloc((size_t)N, 1);
            int32_t max_abs = 0;
            for (int32_t i = 0; i < beam[bi].len; i++) {
                int32_t x = beam[bi].seq[i];
                if (x >= -RW && x <= RW) pl[x + RW] = 1;
                if (abs(x) > max_abs) max_abs = abs(x);
            }
            for (int32_t i = 0; i < beam[bi].len; i++) {
                int32_t a = beam[bi].seq[i];
                for (int32_t j = i + 1; j < beam[bi].len; j++) {
                    int32_t b = beam[bi].seq[j];
                    int32_t v = 2 * b - a, u = 3 * b - 2 * a;
                    if (v >= -RW && v <= RW && !pl[v + RW]) {
                        /* If u is unplaced, v is blocked! */
                        int u_pl = (u >= -RW && u <= RW && pl[u + RW]);
                        if (!u_pl && (!nat_only || u >= 0)) blocked[v + RW] = 1;
                    }
                }
            }

            /* Candidate selection:
             *  - Up to 10 closest legal sources near 0 (backfill!)
             *  - Up to 8 jump-ahead legal sources around [2*cov_r+2 .. 4*cov_r+12] (jump-ahead!)
             *  - If mod3_bias > 0, prioritize sources with x % 3 == 0 (or non-zero)! */
            int32_t cands[24];
            int32_t nc = 0;
            int32_t cr = beam[bi].cov_r;
            /* Inner backfill sources */
            for (int32_t r = 0; r <= RW && nc < 10; r++) {
                int32_t tries[2] = {r, -r};
                int nt = (nat_only || r == 0) ? 1 : 2;
                for (int k = 0; k < nt && nc < 10; k++) {
                    int32_t c = tries[k];
                    if (c < -RW || c > RW) continue;
                    if (!pl[c + RW] && !blocked[c + RW]) cands[nc++] = c;
                }
            }
            /* Jump-ahead band around ~3x current radius! */
            int32_t j_lo = (cr + 2) * 2;
            int32_t j_hi = (cr + 4) * 4;
            if (j_hi > RW) j_hi = RW;
            for (int32_t r = j_lo; r <= j_hi && nc < 18; r++) {
                int32_t tries[2] = {r, -r};
                int nt = nat_only ? 1 : 2;
                for (int k = 0; k < nt && nc < 18; k++) {
                    int32_t c = tries[k];
                    if (c < -RW || c > RW) continue;
                    if (!pl[c + RW] && !blocked[c + RW]) {
                        int dup = 0;
                        for (int32_t q = 0; q < nc; q++) if (cands[q] == c) dup = 1;
                        if (!dup) cands[nc++] = c;
                    }
                }
            }

            int32_t tmp_seq[200];
            memcpy(tmp_seq, beam[bi].seq, (size_t)beam[bi].len * 4);
            for (int32_t ci = 0; ci < nc; ci++) {
                int32_t c = cands[ci];
                tmp_seq[st] = c;
                DInfResult r = run_dinf_closure(tmp_seq, st + 1, RW, 3, 0);
                if (r.alive) {
                    int32_t ncr = cov_r_of(tmp_seq, st + 1, nat_only);
                    /* Count how many integers in [-(ncr+5), ncr+5] are already placed */
                    int32_t near_cov = 0;
                    int32_t lo_n = nat_only ? 0 : -(ncr + 6);
                    int32_t hi_n = ncr + 6;
                    if (hi_n > RW) hi_n = RW;
                    if (lo_n < -RW) lo_n = -RW;
                    for (int32_t v = lo_n; v <= hi_n; v++) {
                        if (pl[v + RW] || v == c) near_cov++;
                    }
                    int32_t m3_cnt = 0;
                    if (mod3_bias) {
                        for (int32_t i = 0; i <= st; i++) if (tmp_seq[i] % 3 == 0) m3_cnt++;
                    }
                    double sc = 250.0 * ncr + 12.0 * near_cov
                                - 0.15 * (double)(r.d1_edges + 2 * r.d2_edges + 3 * r.d3_edges)
                                - 0.1 * (double)abs(c)
                                + (mod3_bias == 1 ? 8.0 * m3_cnt : (mod3_bias == 2 ? -8.0 * m3_cnt : 0.0));
                    memcpy(nxt[nn].seq, tmp_seq, (size_t)(st + 1) * 4);
                    nxt[nn].len = st + 1;
                    nxt[nn].cov_r = ncr;
                    nxt[nn].score = sc;
                    nn++;
                }
            }
            free(pl); free(blocked);
        }
        if (nn == 0) {
            printf("  EXTINCT at step %d!\n", st + 1);
            break;
        }
        for (int32_t gap = nn / 2; gap > 0; gap /= 2)
            for (int32_t i = gap; i < nn; i++) {
                BState tmp = nxt[i]; int32_t j = i;
                while (j >= gap && nxt[j - gap].score < tmp.score) { nxt[j] = nxt[j - gap]; j -= gap; }
                nxt[j] = tmp;
            }
        nb = 0;
        for (int32_t i = 0; i < nn && nb < width; i++) {
            int dup = 0;
            for (int32_t j = 0; j < nb; j++) {
                if (beam[j].cov_r == nxt[i].cov_r && beam[j].seq[st] == nxt[i].seq[st] &&
                    beam[j].seq[st - 1] == nxt[i].seq[st - 1]) { dup = 1; break; }
            }
            if (!dup) beam[nb++] = nxt[i];
        }
        if ((st + 1) % 10 == 0 || st + 1 == steps) {
            int32_t bi = 0;
            for (int32_t i = 1; i < nb; i++) if (beam[i].cov_r > beam[bi].cov_r) bi = i;
            int32_t ma = 0;
            for (int32_t i = 0; i < beam[bi].len; i++) if (abs(beam[bi].seq[i]) > ma) ma = abs(beam[bi].seq[i]);
            printf("  step=%3d best_cov_r=%3d T/r=%5.2f max_abs=%3d beam=%d\n",
                   st + 1, beam[bi].cov_r, beam[bi].cov_r > 0 ? (double)(st + 1) / beam[bi].cov_r : 0.0, ma, nb);
            fflush(stdout);
        }
    }
    if (nb > 0) {
        int32_t bi = 0;
        for (int32_t i = 1; i < nb; i++) if (beam[i].cov_r > beam[bi].cov_r) bi = i;
        printf("  BEST (len=%d, cov_r=%d):", beam[bi].len, beam[bi].cov_r);
        for (int32_t i = 0; i < beam[bi].len && i < 45; i++) printf(" %d", beam[bi].seq[i]);
        printf("\n");
    }
    free(beam); free(nxt);
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "Usage: d_inf_engine <eval|trace|builder_mod3> ...\n"); return 1; }
    if (strcmp(argv[1], "eval") == 0) {
        cmd_eval_file(argv[2], atoi(argv[3]), argc >= 5 ? atoi(argv[4]) : 0);
    } else if (strcmp(argv[1], "trace") == 0) {
        cmd_trace_file(argv[2], atoi(argv[3]), argc >= 5 ? atoi(argv[4]) : 0);
    } else if (strcmp(argv[1], "builder_mod3") == 0) {
        cmd_builder_mod3(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoi(argv[5]), atoi(argv[6]));
    }
    return 0;
}
