// Freestanding high-speed C engine for multicolor K_{2,t}-free Ramsey colorings,
// single-color K_{2,t}-free Turan graphs, and exhaustive Cayley/circulant sweeps.
// All large per-thread arrays live in caller-provided workspace `ws` (zero stack overflow!).

typedef unsigned char uint8_t;
typedef signed char int8_t;
typedef unsigned short uint16_t;
typedef unsigned int uint32_t;
typedef int int32_t;
typedef unsigned long long uint64_t;
typedef long long int64_t;
typedef unsigned long long size_t;

int DllMainCRTStartup(void *a, unsigned b, void *c) {
    (void)a; (void)b; (void)c;
    return 1;
}

void *memset(void *dst, int c, size_t n) {
    uint8_t *p = (uint8_t *)dst;
    for (size_t i = 0; i < n; i++) p[i] = (uint8_t)c;
    return dst;
}

void *memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0; i < n; i++) d[i] = s[i];
    return dst;
}

typedef struct { uint64_t s[4]; } rng_t;

static inline uint64_t rotl64(const uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static inline uint64_t rng_next(rng_t *r) {
    const uint64_t result = rotl64(r->s[1] * 5, 7) * 9;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0];
    r->s[3] ^= r->s[1];
    r->s[1] ^= r->s[2];
    r->s[0] ^= r->s[3];
    r->s[2] ^= t;
    r->s[3] = rotl64(r->s[3], 45);
    return result;
}

static inline void rng_seed(rng_t *r, uint64_t seed) {
    uint64_t z = seed + 0x9e3779b97f4a7c15ULL;
    for (int i = 0; i < 4; i++) {
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        r->s[i] = z ^ (z >> 31);
        z += 0x9e3779b97f4a7c15ULL;
    }
}

static inline double fast_exp_neg(double x) {
    if (x <= 0.0) return 1.0;
    if (x > 25.0) return 0.0;
    double y = x * (1.0 / 32.0);
    double denom = 1.0 + y * (1.0 + y * (0.5 + y * (1.0/6.0 + y * (1.0/24.0))));
    double r = 1.0 / denom;
    r *= r; r *= r; r *= r; r *= r; r *= r;
    return r;
}

static inline int popcnt64(uint64_t x) { return __builtin_popcountll(x); }
static inline int ctz64(uint64_t x) { return __builtin_ctzll(x); }

#define MAXN 64
#define MAXK 8

static inline int64_t pen(int c, int L, int mode) {
    if (c <= L) return 0;
    int e = c - L;
    if (mode == 0) return e;
    if (mode == 1) return (int64_t)e * e;
    int t = L + 1;
    int64_t num = 1, den = 1;
    for (int i = 0; i < t; i++) { num *= (c - i); den *= (i + 1); }
    return num / den;
}

// Workspace structs (allocated by caller, >= 512 KB)
typedef struct {
    uint8_t col[MAXN][MAXN];
    uint8_t best_col[MAXN][MAXN];
    uint64_t adj[MAXK][MAXN];
    uint8_t cd[MAXK][MAXN][MAXN];
    uint32_t viol_list[MAXK * MAXN * MAXN];
    int32_t viol_pos[MAXK * MAXN * MAXN];
    int32_t tabu[MAXN][MAXN][MAXK];
    int32_t edge_stamp[MAXN][MAXN];
} ramsey_ws_t;

typedef struct {
    uint64_t adj[MAXN];
    uint64_t best_adj[MAXN];
    uint8_t cd[MAXN][MAXN];
    uint16_t edges[MAXN * MAXN / 2];
    uint16_t nonedges[MAXN * MAXN / 2];
    uint16_t allp[MAXN * MAXN / 2];
} turan_ws_t;

__declspec(dllexport) int get_ramsey_ws_size(void) { return (int)sizeof(ramsey_ws_t); }
__declspec(dllexport) int get_turan_ws_size(void) { return (int)sizeof(turan_ws_t); }

__declspec(dllexport) int64_t sa_ramsey_k2t(
    int n, int k, int t,
    uint8_t *col_io,
    int init_random,
    uint64_t seed,
    int64_t max_steps,
    double t_start,
    double t_end,
    int pen_mode,
    int conflict_bias_pct,
    void *ws_ptr
) {
    if (n > MAXN || k > MAXK || k < 2 || t < 2) return -1;
    ramsey_ws_t *ws = (ramsey_ws_t *)ws_ptr;
    int L = t - 1;
    rng_t rng;
    rng_seed(&rng, seed);

    for (int c = 0; c < k; c++)
        for (int i = 0; i < n; i++) {
            ws->adj[c][i] = 0ULL;
            for (int j = 0; j < n; j++) ws->cd[c][i][j] = 0;
        }

    for (int i = 0; i < n; i++) {
        ws->col[i][i] = 0;
        for (int j = i + 1; j < n; j++) {
            uint8_t c = init_random ? (uint8_t)(rng_next(&rng) % (uint64_t)k) : col_io[i * n + j];
            if (c >= k) c = 0;
            ws->col[i][j] = ws->col[j][i] = c;
            ws->adj[c][i] |= (1ULL << j);
            ws->adj[c][j] |= (1ULL << i);
        }
    }

    int viol_cnt = 0;
    for (int idx = 0; idx < k * n * n; idx++) ws->viol_pos[idx] = -1;

    int64_t energy = 0;
    for (int c = 0; c < k; c++) {
        for (int u = 0; u < n; u++) {
            for (int v = u + 1; v < n; v++) {
                uint8_t cnt = (uint8_t)popcnt64(ws->adj[c][u] & ws->adj[c][v]);
                ws->cd[c][u][v] = ws->cd[c][v][u] = cnt;
                if (cnt > L) {
                    energy += pen(cnt, L, pen_mode);
                    int key = (c * n + u) * n + v;
                    ws->viol_pos[key] = viol_cnt;
                    ws->viol_list[viol_cnt++] = (uint32_t)key;
                }
            }
        }
    }

    int64_t best_energy = energy;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            ws->best_col[i][j] = ws->col[i][j];

    if (energy == 0) goto sa_done;

    double temp = t_start;
    int64_t nblocks = max_steps / 4096;
    if (nblocks < 1) nblocks = 1;
    double ratio = 1.0;
    if (t_start > t_end && t_end > 0.0) {
        double lo = 0.0, hi = 1.0, target = t_end / t_start;
        for (int it = 0; it < 50; it++) {
            double mid = 0.5 * (lo + hi), p = 1.0, b = mid;
            int64_t e = nblocks;
            while (e > 0) { if (e & 1) p *= b; b *= b; e >>= 1; }
            if (p < target) lo = mid; else hi = mid;
        }
        ratio = 0.5 * (lo + hi);
    }

    for (int64_t step = 0; step < max_steps; step++) {
        if ((step & 4095) == 0 && step > 0) {
            temp *= ratio;
            if (temp < t_end) temp = t_end;
        }

        int u, v;
        uint8_t c1, c2;

        if (viol_cnt > 0 && (int)(rng_next(&rng) % 100ULL) < conflict_bias_pct) {
            uint32_t key = ws->viol_list[rng_next(&rng) % (uint64_t)viol_cnt];
            int y = (int)(key % (uint32_t)n);
            int tmp = (int)(key / (uint32_t)n);
            int x = tmp % n;
            c1 = (uint8_t)(tmp / n);
            uint64_t common = ws->adj[c1][x] & ws->adj[c1][y];
            int cnt = popcnt64(common);
            if (cnt == 0) continue;
            int pick = (int)(rng_next(&rng) % (uint64_t)cnt);
            int w = 0;
            uint64_t m = common;
            for (int r = 0; r <= pick; r++) { w = ctz64(m); m &= m - 1; }
            if (rng_next(&rng) & 1) { u = x; v = w; } else { u = y; v = w; }
            c2 = (uint8_t)((c1 + 1 + (rng_next(&rng) % (uint64_t)(k - 1))) % (uint64_t)k);
        } else {
            u = (int)(rng_next(&rng) % (uint64_t)n);
            v = (int)(rng_next(&rng) % (uint64_t)(n - 1));
            if (v >= u) v++;
            c1 = ws->col[u][v];
            c2 = (uint8_t)((c1 + 1 + (rng_next(&rng) % (uint64_t)(k - 1))) % (uint64_t)k);
        }

        int64_t delta = 0;
        uint64_t mask_uv = ~((1ULL << u) | (1ULL << v));

        uint64_t m1 = ws->adj[c1][v] & mask_uv;
        while (m1) { int w = ctz64(m1); m1 &= m1 - 1; int oc = ws->cd[c1][u][w]; if (oc > L) delta += pen(oc-1, L, pen_mode) - pen(oc, L, pen_mode); }
        uint64_t m2 = ws->adj[c1][u] & mask_uv;
        while (m2) { int w = ctz64(m2); m2 &= m2 - 1; int oc = ws->cd[c1][v][w]; if (oc > L) delta += pen(oc-1, L, pen_mode) - pen(oc, L, pen_mode); }
        uint64_t m3 = ws->adj[c2][v] & mask_uv;
        while (m3) { int w = ctz64(m3); m3 &= m3 - 1; int oc = ws->cd[c2][u][w]; if (oc >= L) delta += pen(oc+1, L, pen_mode) - pen(oc, L, pen_mode); }
        uint64_t m4 = ws->adj[c2][u] & mask_uv;
        while (m4) { int w = ctz64(m4); m4 &= m4 - 1; int oc = ws->cd[c2][v][w]; if (oc >= L) delta += pen(oc+1, L, pen_mode) - pen(oc, L, pen_mode); }

        int accept = 0;
        if (delta <= 0) accept = 1;
        else if (temp > 1e-12) {
            double prob = fast_exp_neg((double)delta / temp);
            double r = (double)(rng_next(&rng) >> 11) * (1.0 / 9007199254740992.0);
            if (r < prob) accept = 1;
        }

        if (accept) {
            #define DEC_CD(c, a, b) do { \
                uint8_t oldv = ws->cd[c][a][b]; \
                uint8_t newv = oldv - 1; \
                ws->cd[c][a][b] = ws->cd[c][b][a] = newv; \
                if (oldv == (uint8_t)(L + 1)) { \
                    int x0 = (a < b) ? a : b, y0 = (a < b) ? b : a; \
                    int k0 = ((c) * n + x0) * n + y0; \
                    int p0 = ws->viol_pos[k0]; \
                    if (p0 >= 0) { \
                        uint32_t last = ws->viol_list[--viol_cnt]; \
                        ws->viol_list[p0] = last; \
                        ws->viol_pos[last] = p0; \
                        ws->viol_pos[k0] = -1; \
                    } \
                } \
            } while(0)

            #define INC_CD(c, a, b) do { \
                uint8_t oldv = ws->cd[c][a][b]; \
                uint8_t newv = oldv + 1; \
                ws->cd[c][a][b] = ws->cd[c][b][a] = newv; \
                if (oldv == (uint8_t)L) { \
                    int x0 = (a < b) ? a : b, y0 = (a < b) ? b : a; \
                    int k0 = ((c) * n + x0) * n + y0; \
                    if (ws->viol_pos[k0] < 0) { \
                        ws->viol_pos[k0] = viol_cnt; \
                        ws->viol_list[viol_cnt++] = (uint32_t)k0; \
                    } \
                } \
            } while(0)

            uint64_t t1 = ws->adj[c1][v] & mask_uv;
            while (t1) { int w = ctz64(t1); t1 &= t1 - 1; DEC_CD(c1, u, w); }
            uint64_t t2 = ws->adj[c1][u] & mask_uv;
            while (t2) { int w = ctz64(t2); t2 &= t2 - 1; DEC_CD(c1, v, w); }
            uint64_t t3 = ws->adj[c2][v] & mask_uv;
            while (t3) { int w = ctz64(t3); t3 &= t3 - 1; INC_CD(c2, u, w); }
            uint64_t t4 = ws->adj[c2][u] & mask_uv;
            while (t4) { int w = ctz64(t4); t4 &= t4 - 1; INC_CD(c2, v, w); }

            ws->adj[c1][u] ^= (1ULL << v);
            ws->adj[c1][v] ^= (1ULL << u);
            ws->adj[c2][u] ^= (1ULL << v);
            ws->adj[c2][v] ^= (1ULL << u);
            ws->col[u][v] = ws->col[v][u] = c2;
            energy += delta;

            if (energy < best_energy) {
                best_energy = energy;
                for (int i = 0; i < n; i++)
                    for (int j = 0; j < n; j++)
                        ws->best_col[i][j] = ws->col[i][j];
                if (best_energy == 0) break;
            }
        }
    }

sa_done:
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            col_io[i * n + j] = ws->best_col[i][j];
    return best_energy;
}

__declspec(dllexport) int64_t tabu_ramsey_k2t(
    int n, int k, int t,
    uint8_t *col_io,
    int init_random,
    uint64_t seed,
    int64_t max_iters,
    int tabu_tenure_min,
    int tabu_tenure_max,
    int pen_mode,
    void *ws_ptr
) {
    if (n > MAXN || k > MAXK || k < 2 || t < 2) return -1;
    ramsey_ws_t *ws = (ramsey_ws_t *)ws_ptr;
    int L = t - 1;
    rng_t rng;
    rng_seed(&rng, seed);

    for (int c = 0; c < k; c++)
        for (int i = 0; i < n; i++) {
            ws->adj[c][i] = 0ULL;
            for (int j = 0; j < n; j++) {
                ws->cd[c][i][j] = 0;
                ws->tabu[i][j][c] = 0;
            }
        }
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            ws->edge_stamp[i][j] = 0;

    for (int i = 0; i < n; i++) {
        ws->col[i][i] = 0;
        for (int j = i + 1; j < n; j++) {
            uint8_t c = init_random ? (uint8_t)(rng_next(&rng) % (uint64_t)k) : col_io[i * n + j];
            if (c >= k) c = 0;
            ws->col[i][j] = ws->col[j][i] = c;
            ws->adj[c][i] |= (1ULL << j);
            ws->adj[c][j] |= (1ULL << i);
        }
    }

    int viol_cnt = 0;
    for (int idx = 0; idx < k * n * n; idx++) ws->viol_pos[idx] = -1;

    int64_t energy = 0;
    for (int c = 0; c < k; c++) {
        for (int u = 0; u < n; u++) {
            for (int v = u + 1; v < n; v++) {
                uint8_t cnt = (uint8_t)popcnt64(ws->adj[c][u] & ws->adj[c][v]);
                ws->cd[c][u][v] = ws->cd[c][v][u] = cnt;
                if (cnt > L) {
                    energy += pen(cnt, L, pen_mode);
                    int key = (c * n + u) * n + v;
                    ws->viol_pos[key] = viol_cnt;
                    ws->viol_list[viol_cnt++] = (uint32_t)key;
                }
            }
        }
    }

    int64_t best_energy = energy;
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            ws->best_col[i][j] = ws->col[i][j];

    if (energy == 0) goto tabu_done;

    int32_t seen_stamp = 0;

    for (int64_t iter = 1; iter <= max_iters; iter++) {
        if (viol_cnt == 0) break;
        seen_stamp++;

        int best_u = -1, best_v = -1;
        uint8_t best_c2 = 0;
        int64_t best_delta = 1000000000LL;
        int tie_cnt = 0;

        int limit = viol_cnt;
        int start = 0;
        if (limit > 40) {
            start = (int)(rng_next(&rng) % (uint64_t)viol_cnt);
            limit = 40;
        }

        for (int vi = 0; vi < limit; vi++) {
            int idx = (start + vi) % viol_cnt;
            uint32_t key = ws->viol_list[idx];
            int y = (int)(key % (uint32_t)n);
            int tmp = (int)(key / (uint32_t)n);
            int x = tmp % n;
            uint8_t c1 = (uint8_t)(tmp / n);
            uint64_t common = ws->adj[c1][x] & ws->adj[c1][y];
            while (common) {
                int w = ctz64(common); common &= common - 1;
                int ends[2][2] = { {x, w}, {y, w} };
                for (int e = 0; e < 2; e++) {
                    int u = ends[e][0], v = ends[e][1];
                    if (u > v) { int tt = u; u = v; v = tt; }
                    if (ws->edge_stamp[u][v] == seen_stamp) continue;
                    ws->edge_stamp[u][v] = seen_stamp;

                    uint64_t mask_uv = ~((1ULL << u) | (1ULL << v));
                    int64_t rem_delta = 0;
                    uint64_t m1 = ws->adj[c1][v] & mask_uv;
                    while (m1) { int z = ctz64(m1); m1 &= m1 - 1; int oc = ws->cd[c1][u][z]; if (oc > L) rem_delta += pen(oc-1, L, pen_mode) - pen(oc, L, pen_mode); }
                    uint64_t m2 = ws->adj[c1][u] & mask_uv;
                    while (m2) { int z = ctz64(m2); m2 &= m2 - 1; int oc = ws->cd[c1][v][z]; if (oc > L) rem_delta += pen(oc-1, L, pen_mode) - pen(oc, L, pen_mode); }

                    for (uint8_t c2 = 0; c2 < (uint8_t)k; c2++) {
                        if (c2 == c1) continue;
                        int64_t delta = rem_delta;
                        uint64_t m3 = ws->adj[c2][v] & mask_uv;
                        while (m3) { int z = ctz64(m3); m3 &= m3 - 1; int oc = ws->cd[c2][u][z]; if (oc >= L) delta += pen(oc+1, L, pen_mode) - pen(oc, L, pen_mode); }
                        uint64_t m4 = ws->adj[c2][u] & mask_uv;
                        while (m4) { int z = ctz64(m4); m4 &= m4 - 1; int oc = ws->cd[c2][v][z]; if (oc >= L) delta += pen(oc+1, L, pen_mode) - pen(oc, L, pen_mode); }

                        int is_tabu = (ws->tabu[u][v][c2] > iter);
                        if (is_tabu && (energy + delta >= best_energy)) continue;

                        if (delta < best_delta) {
                            best_delta = delta;
                            best_u = u; best_v = v; best_c2 = c2;
                            tie_cnt = 1;
                        } else if (delta == best_delta) {
                            tie_cnt++;
                            if ((int)(rng_next(&rng) % (uint64_t)tie_cnt) == 0) {
                                best_u = u; best_v = v; best_c2 = c2;
                            }
                        }
                    }
                }
            }
        }

        if (best_u < 0) {
            best_u = (int)(rng_next(&rng) % (uint64_t)n);
            best_v = (int)(rng_next(&rng) % (uint64_t)(n - 1));
            if (best_v >= best_u) best_v++;
            if (best_u > best_v) { int tt = best_u; best_u = best_v; best_v = tt; }
            uint8_t c1 = ws->col[best_u][best_v];
            best_c2 = (uint8_t)((c1 + 1 + (rng_next(&rng) % (uint64_t)(k - 1))) % (uint64_t)k);
            uint64_t mask_uv = ~((1ULL << best_u) | (1ULL << best_v));
            best_delta = 0;
            uint64_t m1 = ws->adj[c1][best_v] & mask_uv;
            while (m1) { int z = ctz64(m1); m1 &= m1 - 1; int oc = ws->cd[c1][best_u][z]; if (oc > L) best_delta += pen(oc-1, L, pen_mode) - pen(oc, L, pen_mode); }
            uint64_t m2 = ws->adj[c1][best_u] & mask_uv;
            while (m2) { int z = ctz64(m2); m2 &= m2 - 1; int oc = ws->cd[c1][best_v][z]; if (oc > L) best_delta += pen(oc-1, L, pen_mode) - pen(oc, L, pen_mode); }
            uint64_t m3 = ws->adj[best_c2][best_v] & mask_uv;
            while (m3) { int z = ctz64(m3); m3 &= m3 - 1; int oc = ws->cd[best_c2][best_u][z]; if (oc >= L) best_delta += pen(oc+1, L, pen_mode) - pen(oc, L, pen_mode); }
            uint64_t m4 = ws->adj[best_c2][best_u] & mask_uv;
            while (m4) { int z = ctz64(m4); m4 &= m4 - 1; int oc = ws->cd[best_c2][best_v][z]; if (oc >= L) best_delta += pen(oc+1, L, pen_mode) - pen(oc, L, pen_mode); }
        }

        int u = best_u, v = best_v;
        uint8_t c1 = ws->col[u][v], c2 = best_c2;
        uint64_t mask_uv = ~((1ULL << u) | (1ULL << v));

        int tenure = tabu_tenure_min + (int)(rng_next(&rng) % (uint64_t)(tabu_tenure_max - tabu_tenure_min + 1));
        ws->tabu[u][v][c1] = (int32_t)(iter + tenure);

        uint64_t t1 = ws->adj[c1][v] & mask_uv;
        while (t1) { int w = ctz64(t1); t1 &= t1 - 1; DEC_CD(c1, u, w); }
        uint64_t t2 = ws->adj[c1][u] & mask_uv;
        while (t2) { int w = ctz64(t2); t2 &= t2 - 1; DEC_CD(c1, v, w); }
        uint64_t t3 = ws->adj[c2][v] & mask_uv;
        while (t3) { int w = ctz64(t3); t3 &= t3 - 1; INC_CD(c2, u, w); }
        uint64_t t4 = ws->adj[c2][u] & mask_uv;
        while (t4) { int w = ctz64(t4); t4 &= t4 - 1; INC_CD(c2, v, w); }

        ws->adj[c1][u] ^= (1ULL << v);
        ws->adj[c1][v] ^= (1ULL << u);
        ws->adj[c2][u] ^= (1ULL << v);
        ws->adj[c2][v] ^= (1ULL << u);
        ws->col[u][v] = ws->col[v][u] = c2;
        energy += best_delta;

        if (energy < best_energy) {
            best_energy = energy;
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++)
                    ws->best_col[i][j] = ws->col[i][j];
            if (best_energy == 0) break;
        }
    }

tabu_done:
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            col_io[i * n + j] = ws->best_col[i][j];
    return best_energy;
}

__declspec(dllexport) int64_t sa_turan_k2t(
    int n, int t, int target_edges,
    uint8_t *adj_io,
    int init_random,
    uint64_t seed,
    int64_t max_steps,
    double t_start,
    double t_end,
    void *ws_ptr
) {
    if (n > MAXN || t < 2) return -1;
    turan_ws_t *ws = (turan_ws_t *)ws_ptr;
    int L = t - 1;
    rng_t rng;
    rng_seed(&rng, seed);

    for (int i = 0; i < n; i++) {
        ws->adj[i] = 0ULL;
        for (int j = 0; j < n; j++) ws->cd[i][j] = 0;
    }

    int total_pairs = n * (n - 1) / 2;
    if (target_edges > total_pairs) return -1;
    int ne = 0, nne = 0;

    if (init_random) {
        int p = 0;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                ws->allp[p++] = (uint16_t)((i << 8) | j);
        for (int i = p - 1; i > 0; i--) {
            int j = (int)(rng_next(&rng) % (uint64_t)(i + 1));
            uint16_t tmp = ws->allp[i]; ws->allp[i] = ws->allp[j]; ws->allp[j] = tmp;
        }
        for (int i = 0; i < target_edges; i++) {
            ws->edges[ne++] = ws->allp[i];
            int u = ws->allp[i] >> 8, v = ws->allp[i] & 0xFF;
            ws->adj[u] |= (1ULL << v);
            ws->adj[v] |= (1ULL << u);
        }
        for (int i = target_edges; i < p; i++) ws->nonedges[nne++] = ws->allp[i];
    } else {
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                uint16_t code = (uint16_t)((i << 8) | j);
                if (adj_io[i * n + j]) {
                    ws->edges[ne++] = code;
                    ws->adj[i] |= (1ULL << j);
                    ws->adj[j] |= (1ULL << i);
                } else {
                    ws->nonedges[nne++] = code;
                }
            }
    }

    int64_t energy = 0;
    for (int u = 0; u < n; u++)
        for (int v = u + 1; v < n; v++) {
            uint8_t c = (uint8_t)popcnt64(ws->adj[u] & ws->adj[v]);
            ws->cd[u][v] = ws->cd[v][u] = c;
            if (c > L) energy += (c - L);
        }

    int64_t best_energy = energy;
    for (int i = 0; i < n; i++) ws->best_adj[i] = ws->adj[i];
    if (energy == 0) goto done_turan;

    double temp = t_start;
    int64_t nblocks = max_steps / 4096;
    if (nblocks < 1) nblocks = 1;
    double ratio = 1.0;
    if (t_start > t_end && t_end > 0.0) {
        double lo = 0.0, hi = 1.0, target = t_end / t_start;
        for (int it = 0; it < 50; it++) {
            double mid = 0.5 * (lo + hi), p = 1.0, b = mid;
            int64_t e = nblocks;
            while (e > 0) { if (e & 1) p *= b; b *= b; e >>= 1; }
            if (p < target) lo = mid; else hi = mid;
        }
        ratio = 0.5 * (lo + hi);
    }

    for (int64_t step = 0; step < max_steps; step++) {
        if ((step & 4095) == 0 && step > 0) {
            temp *= ratio;
            if (temp < t_end) temp = t_end;
        }
        if (ne == 0 || nne == 0) break;
        int ei = (int)(rng_next(&rng) % (uint64_t)ne);
        int ni = (int)(rng_next(&rng) % (uint64_t)nne);
        int u1 = ws->edges[ei] >> 8, v1 = ws->edges[ei] & 0xFF;
        int u2 = ws->nonedges[ni] >> 8, v2 = ws->nonedges[ni] & 0xFF;

        int64_t delta = 0;
        uint64_t mask1 = ~((1ULL << u1) | (1ULL << v1));
        uint64_t m1 = ws->adj[v1] & mask1;
        while (m1) { int w = ctz64(m1); m1 &= m1 - 1; if (ws->cd[u1][w] > L) delta--; ws->cd[u1][w]--; ws->cd[w][u1]--; }
        uint64_t m2 = ws->adj[u1] & mask1;
        while (m2) { int w = ctz64(m2); m2 &= m2 - 1; if (ws->cd[v1][w] > L) delta--; ws->cd[v1][w]--; ws->cd[w][v1]--; }
        ws->adj[u1] ^= (1ULL << v1);
        ws->adj[v1] ^= (1ULL << u1);

        uint64_t mask2 = ~((1ULL << u2) | (1ULL << v2));
        uint64_t m3 = ws->adj[v2] & mask2;
        while (m3) { int w = ctz64(m3); m3 &= m3 - 1; if (ws->cd[u2][w] >= L) delta++; ws->cd[u2][w]++; ws->cd[w][u2]++; }
        uint64_t m4 = ws->adj[u2] & mask2;
        while (m4) { int w = ctz64(m4); m4 &= m4 - 1; if (ws->cd[v2][w] >= L) delta++; ws->cd[v2][w]++; ws->cd[w][v2]++; }
        ws->adj[u2] |= (1ULL << v2);
        ws->adj[v2] |= (1ULL << u2);

        int accept = 0;
        if (delta <= 0) accept = 1;
        else if (temp > 1e-12) {
            double prob = fast_exp_neg((double)delta / temp);
            double r = (double)(rng_next(&rng) >> 11) * (1.0 / 9007199254740992.0);
            if (r < prob) accept = 1;
        }

        if (accept) {
            uint16_t tmp = ws->edges[ei];
            ws->edges[ei] = ws->nonedges[ni];
            ws->nonedges[ni] = tmp;
            energy += delta;
            if (energy < best_energy) {
                best_energy = energy;
                for (int i = 0; i < n; i++) ws->best_adj[i] = ws->adj[i];
                if (best_energy == 0) break;
            }
        } else {
            ws->adj[u2] ^= (1ULL << v2);
            ws->adj[v2] ^= (1ULL << u2);
            m3 = ws->adj[v2] & mask2;
            while (m3) { int w = ctz64(m3); m3 &= m3 - 1; ws->cd[u2][w]--; ws->cd[w][u2]--; }
            m4 = ws->adj[u2] & mask2;
            while (m4) { int w = ctz64(m4); m4 &= m4 - 1; ws->cd[v2][w]--; ws->cd[w][v2]--; }
            m1 = ws->adj[v1] & mask1;
            while (m1) { int w = ctz64(m1); m1 &= m1 - 1; ws->cd[u1][w]++; ws->cd[w][u1]++; }
            m2 = ws->adj[u1] & mask1;
            while (m2) { int w = ctz64(m2); m2 &= m2 - 1; ws->cd[v1][w]++; ws->cd[w][v1]++; }
            ws->adj[u1] |= (1ULL << v1);
            ws->adj[v1] |= (1ULL << u1);
        }
    }

done_turan:
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            adj_io[i * n + j] = (uint8_t)((ws->best_adj[i] >> j) & 1ULL);
    return best_energy;
}

typedef struct {
    int n, k, m, L;
    uint64_t orb_mask[32];
    uint64_t orb_shift[32][64];
    int orb_size[32];
    int max_deg;
    int found;
    int best_assign[32];
    uint64_t checked;
} cayley_ctx_t;

static void cayley_dfs(cayley_ctx_t *ctx, int idx, int used_colors, uint64_t *S, int *deg, int *assign) {
    if (ctx->found) return;
    if (idx == ctx->m) {
        ctx->checked++;
        for (int c = 0; c < ctx->k; c++) {
            uint64_t Sc = S[c];
            for (int d = 1; d < ctx->n; d++) {
                uint64_t dSc = 0ULL;
                for (int o = 0; o < ctx->m; o++) {
                    if (assign[o] == c) dSc |= ctx->orb_shift[o][d];
                }
                if (popcnt64(Sc & dSc) > ctx->L) return;
            }
        }
        ctx->found = 1;
        for (int o = 0; o < ctx->m; o++) ctx->best_assign[o] = assign[o];
        return;
    }

    int c_lim = (used_colors < ctx->k) ? (used_colors + 1) : ctx->k;
    int sz = ctx->orb_size[idx];
    uint64_t om = ctx->orb_mask[idx];

    for (int c = 0; c < c_lim; c++) {
        if (deg[c] + sz > ctx->max_deg) continue;
        uint64_t newS = S[c] | om;
        int ok = 1;
        if (deg[c] + sz > ctx->L) {
            for (int d = 1; d < ctx->n; d++) {
                uint64_t dSc = ctx->orb_shift[idx][d];
                for (int o = 0; o < idx; o++) {
                    if (assign[o] == c) dSc |= ctx->orb_shift[o][d];
                }
                if (popcnt64(newS & dSc) > ctx->L) { ok = 0; break; }
            }
        }
        if (!ok) continue;

        S[c] = newS;
        deg[c] += sz;
        assign[idx] = c;
        cayley_dfs(ctx, idx + 1, (c == used_colors) ? (used_colors + 1) : used_colors, S, deg, assign);
        deg[c] -= sz;
        S[c] ^= om;
        if (ctx->found) return;
    }
}

__declspec(dllexport) int search_cayley_k2t(
    int n, int k, int t, int m, int max_deg,
    const uint64_t *orb_mask,
    const uint64_t *orb_shift_flat,
    const int *orb_size,
    int *assign_out,
    void *ws_ptr
) {
    if (n > 64 || k > MAXK || m > 32) return -1;
    cayley_ctx_t *ctx = (cayley_ctx_t *)ws_ptr;
    ctx->n = n; ctx->k = k; ctx->m = m; ctx->L = t - 1; ctx->max_deg = max_deg;
    ctx->found = 0; ctx->checked = 0;
    for (int o = 0; o < m; o++) {
        ctx->orb_mask[o] = orb_mask[o];
        ctx->orb_size[o] = orb_size[o];
        for (int d = 0; d < n; d++) ctx->orb_shift[o][d] = orb_shift_flat[o * n + d];
    }
    uint64_t S[MAXK] = {0};
    int deg[MAXK] = {0};
    int assign[32] = {0};
    cayley_dfs(ctx, 0, 0, S, deg, assign);
    if (ctx->found) {
        for (int o = 0; o < m; o++) assign_out[o] = ctx->best_assign[o];
        return 1;
    }
    return 0;
}
