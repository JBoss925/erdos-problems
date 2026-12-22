// Freestanding high-speed C engine for group-orbit-symmetric K_{2,t}-free Ramsey colorings.
// Given an arbitrary partition of E(K_n) into M edge-orbits, runs SA + Tabu over orbit colors!
// Compile: clang -O3 -march=native -mno-stack-arg-probe -fno-builtin -shared -nostdlib scripts/orbit_engine.c -o scripts/orbit_engine.dll

typedef unsigned char uint8_t;
typedef unsigned short uint16_t;
typedef unsigned int uint32_t;
typedef int int32_t;
typedef unsigned long long uint64_t;
typedef long long int64_t;
typedef unsigned long long size_t;

int DllMainCRTStartup(void *a, unsigned b, void *c) { (void)a; (void)b; (void)c; return 1; }
void *memset(void *dst, int c, size_t n) { uint8_t *p = (uint8_t *)dst; for (size_t i = 0; i < n; i++) p[i] = (uint8_t)c; return dst; }
void *memcpy(void *dst, const void *src, size_t n) { uint8_t *d = (uint8_t *)dst; const uint8_t *s = (const uint8_t *)src; for (size_t i = 0; i < n; i++) d[i] = s[i]; return dst; }

typedef struct { uint64_t s[4]; } rng_t;
static inline uint64_t rotl64(const uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_next(rng_t *r) {
    const uint64_t res = rotl64(r->s[1] * 5, 7) * 9;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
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
#define MAXM 1024

typedef struct {
    uint8_t ocol[MAXM];
    uint8_t best_ocol[MAXM];
    uint64_t adj[MAXK][MAXN];
    uint8_t cd[MAXK][MAXN][MAXN];
    int32_t tabu[MAXM][MAXK];
} orbit_ws_t;

__declspec(dllexport) int get_orbit_ws_size(void) { return (int)sizeof(orbit_ws_t); }

// Apply toggling a single edge (u, v) from c1 to c2 in place, returning delta energy (linear excess over L).
static inline int64_t flip_edge_inplace(orbit_ws_t *ws, int L, int u, int v, uint8_t c1, uint8_t c2) {
    int64_t delta = 0;
    uint64_t mask_uv = ~((1ULL << u) | (1ULL << v));
    // Remove (u, v) from c1
    uint64_t m1 = ws->adj[c1][v] & mask_uv;
    while (m1) {
        int w = ctz64(m1); m1 &= m1 - 1;
        uint8_t oc = ws->cd[c1][u][w];
        if (oc > L) delta--;
        ws->cd[c1][u][w] = ws->cd[c1][w][u] = oc - 1;
    }
    uint64_t m2 = ws->adj[c1][u] & mask_uv;
    while (m2) {
        int w = ctz64(m2); m2 &= m2 - 1;
        uint8_t oc = ws->cd[c1][v][w];
        if (oc > L) delta--;
        ws->cd[c1][v][w] = ws->cd[c1][w][v] = oc - 1;
    }
    ws->adj[c1][u] ^= (1ULL << v);
    ws->adj[c1][v] ^= (1ULL << u);

    // Add (u, v) to c2
    uint64_t m3 = ws->adj[c2][v] & mask_uv;
    while (m3) {
        int w = ctz64(m3); m3 &= m3 - 1;
        uint8_t oc = ws->cd[c2][u][w];
        if (oc >= L) delta++;
        ws->cd[c2][u][w] = ws->cd[c2][w][u] = oc + 1;
    }
    uint64_t m4 = ws->adj[c2][u] & mask_uv;
    while (m4) {
        int w = ctz64(m4); m4 &= m4 - 1;
        uint8_t oc = ws->cd[c2][v][w];
        if (oc >= L) delta++;
        ws->cd[c2][v][w] = ws->cd[c2][w][v] = oc + 1;
    }
    ws->adj[c2][u] ^= (1ULL << v);
    ws->adj[c2][v] ^= (1ULL << u);
    return delta;
}

static inline int64_t flip_orbit_inplace(
    orbit_ws_t *ws, int L, int o,
    const int32_t *orb_off, const uint8_t *edge_u, const uint8_t *edge_v,
    uint8_t c1, uint8_t c2
) {
    int64_t delta = 0;
    int s = orb_off[o], e = orb_off[o + 1];
    for (int i = s; i < e; i++) {
        delta += flip_edge_inplace(ws, L, edge_u[i], edge_v[i], c1, c2);
    }
    return delta;
}

// Simulated Annealing over orbit colors.
// orb_off: length M+1; edge_u, edge_v: length orb_off[M] (all undirected edges u < v).
__declspec(dllexport) int64_t sa_orbit_k2t(
    int n, int k, int t, int M,
    const int32_t *orb_off,
    const uint8_t *edge_u,
    const uint8_t *edge_v,
    uint8_t *ocol_io,
    int init_random,
    uint64_t seed,
    int64_t max_steps,
    double t_start,
    double t_end,
    void *ws_ptr
) {
    if (n > MAXN || k > MAXK || M > MAXM || M <= 0) return -1;
    orbit_ws_t *ws = (orbit_ws_t *)ws_ptr;
    int L = t - 1;
    rng_t rng;
    rng_seed(&rng, seed);

    for (int c = 0; c < k; c++)
        for (int i = 0; i < n; i++) {
            ws->adj[c][i] = 0ULL;
            for (int j = 0; j < n; j++) ws->cd[c][i][j] = 0;
        }

    for (int o = 0; o < M; o++) {
        uint8_t c = init_random ? (uint8_t)(rng_next(&rng) % (uint64_t)k) : ocol_io[o];
        if (c >= k) c = 0;
        ws->ocol[o] = c;
        for (int i = orb_off[o]; i < orb_off[o + 1]; i++) {
            int u = edge_u[i], v = edge_v[i];
            ws->adj[c][u] |= (1ULL << v);
            ws->adj[c][v] |= (1ULL << u);
        }
    }

    int64_t energy = 0;
    for (int c = 0; c < k; c++)
        for (int u = 0; u < n; u++)
            for (int v = u + 1; v < n; v++) {
                uint8_t cnt = (uint8_t)popcnt64(ws->adj[c][u] & ws->adj[c][v]);
                ws->cd[c][u][v] = ws->cd[c][v][u] = cnt;
                if (cnt > L) energy += (cnt - L);
            }

    int64_t best_energy = energy;
    for (int o = 0; o < M; o++) ws->best_ocol[o] = ws->ocol[o];
    if (energy == 0) goto orbit_sa_done;

    double temp = t_start;
    int64_t nblocks = max_steps / 1024;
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
        if ((step & 1023) == 0 && step > 0) {
            temp *= ratio;
            if (temp < t_end) temp = t_end;
        }
        int o = (int)(rng_next(&rng) % (uint64_t)M);
        uint8_t c1 = ws->ocol[o];
        uint8_t c2 = (uint8_t)((c1 + 1 + (rng_next(&rng) % (uint64_t)(k - 1))) % (uint64_t)k);

        int64_t delta = flip_orbit_inplace(ws, L, o, orb_off, edge_u, edge_v, c1, c2);
        int accept = 0;
        if (delta <= 0) accept = 1;
        else if (temp > 1e-12) {
            double prob = fast_exp_neg((double)delta / temp);
            double r = (double)(rng_next(&rng) >> 11) * (1.0 / 9007199254740992.0);
            if (r < prob) accept = 1;
        }
        if (accept) {
            ws->ocol[o] = c2;
            energy += delta;
            if (energy < best_energy) {
                best_energy = energy;
                for (int i = 0; i < M; i++) ws->best_ocol[i] = ws->ocol[i];
                if (best_energy == 0) break;
            }
        } else {
            // Undo
            flip_orbit_inplace(ws, L, o, orb_off, edge_u, edge_v, c2, c1);
        }
    }

orbit_sa_done:
    for (int o = 0; o < M; o++) ocol_io[o] = ws->best_ocol[o];
    return best_energy;
}

// Exhaustive-neighborhood Tabu Search over orbit colors (super strong when M <= 150!).
__declspec(dllexport) int64_t tabu_orbit_k2t(
    int n, int k, int t, int M,
    const int32_t *orb_off,
    const uint8_t *edge_u,
    const uint8_t *edge_v,
    uint8_t *ocol_io,
    int init_random,
    uint64_t seed,
    int64_t max_iters,
    int tmin, int tmax,
    void *ws_ptr
) {
    if (n > MAXN || k > MAXK || M > MAXM || M <= 0) return -1;
    orbit_ws_t *ws = (orbit_ws_t *)ws_ptr;
    int L = t - 1;
    rng_t rng;
    rng_seed(&rng, seed);

    for (int c = 0; c < k; c++)
        for (int i = 0; i < n; i++) {
            ws->adj[c][i] = 0ULL;
            for (int j = 0; j < n; j++) ws->cd[c][i][j] = 0;
        }
    for (int o = 0; o < M; o++)
        for (int c = 0; c < k; c++)
            ws->tabu[o][c] = 0;

    for (int o = 0; o < M; o++) {
        uint8_t c = init_random ? (uint8_t)(rng_next(&rng) % (uint64_t)k) : ocol_io[o];
        if (c >= k) c = 0;
        ws->ocol[o] = c;
        for (int i = orb_off[o]; i < orb_off[o + 1]; i++) {
            int u = edge_u[i], v = edge_v[i];
            ws->adj[c][u] |= (1ULL << v);
            ws->adj[c][v] |= (1ULL << u);
        }
    }

    int64_t energy = 0;
    for (int c = 0; c < k; c++)
        for (int u = 0; u < n; u++)
            for (int v = u + 1; v < n; v++) {
                uint8_t cnt = (uint8_t)popcnt64(ws->adj[c][u] & ws->adj[c][v]);
                ws->cd[c][u][v] = ws->cd[c][v][u] = cnt;
                if (cnt > L) energy += (cnt - L);
            }

    int64_t best_energy = energy;
    for (int o = 0; o < M; o++) ws->best_ocol[o] = ws->ocol[o];
    if (energy == 0) goto orbit_tabu_done;

    for (int64_t iter = 1; iter <= max_iters; iter++) {
        int best_o = -1;
        uint8_t best_c2 = 0;
        int64_t best_delta = 1000000000LL;
        int ties = 0;

        for (int o = 0; o < M; o++) {
            uint8_t c1 = ws->ocol[o];
            for (uint8_t c2 = 0; c2 < (uint8_t)k; c2++) {
                if (c2 == c1) continue;
                int64_t delta = flip_orbit_inplace(ws, L, o, orb_off, edge_u, edge_v, c1, c2);
                flip_orbit_inplace(ws, L, o, orb_off, edge_u, edge_v, c2, c1);
                int is_tabu = (ws->tabu[o][c2] > iter);
                if (is_tabu && (energy + delta >= best_energy)) continue;
                if (delta < best_delta) {
                    best_delta = delta; best_o = o; best_c2 = c2; ties = 1;
                } else if (delta == best_delta) {
                    ties++;
                    if ((int)(rng_next(&rng) % (uint64_t)ties) == 0) {
                        best_o = o; best_c2 = c2;
                    }
                }
            }
        }
        if (best_o < 0) {
            best_o = (int)(rng_next(&rng) % (uint64_t)M);
            uint8_t c1 = ws->ocol[best_o];
            best_c2 = (uint8_t)((c1 + 1 + (rng_next(&rng) % (uint64_t)(k - 1))) % (uint64_t)k);
            best_delta = flip_orbit_inplace(ws, L, best_o, orb_off, edge_u, edge_v, c1, best_c2);
        } else {
            uint8_t c1 = ws->ocol[best_o];
            flip_orbit_inplace(ws, L, best_o, orb_off, edge_u, edge_v, c1, best_c2);
        }
        uint8_t old_c = ws->ocol[best_o];
        int tenure = tmin + (int)(rng_next(&rng) % (uint64_t)(tmax - tmin + 1));
        ws->tabu[best_o][old_c] = (int32_t)(iter + tenure);
        ws->ocol[best_o] = best_c2;
        energy += best_delta;
        if (energy < best_energy) {
            best_energy = energy;
            for (int i = 0; i < M; i++) ws->best_ocol[i] = ws->ocol[i];
            if (best_energy == 0) break;
        }
    }

orbit_tabu_done:
    for (int o = 0; o < M; o++) ocol_io[o] = ws->best_ocol[o];
    return best_energy;
}
