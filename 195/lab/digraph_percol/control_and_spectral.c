/*
 * control_and_spectral.c
 * 1. N_0 vs Z Control Experiment: Compare greedy D^(1) & D^(2)-guarded source-peeling
 *    and Beam Search on N_0 (where k=3 is PROVEN by Ho 2026) vs Z (Erdos #195)!
 * 2. Spectral Phase Transition: Track Perron-Frobenius spectral radius rho(A_n),
 *    max SCC size, nilpotency index k(P_n), and D^(2) survival curve vs density theta on [-R, R].
 * 3. Constructive Moonshot: D^(2)-guarded Anti-Hydra Beam Search & Multi-Scale 2-adic/3-adic
 *    extensions pushing covered_r as high as possible on Z!
 *
 * Build (MSVC x64):
 *   cl /nologo /O2 /openmp control_and_spectral.c /Fe:control_and_spectral.exe
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

#ifdef _OPENMP
#include <omp.h>
#endif

/* ---------- PRNG ---------- */
typedef struct { uint64_t s[4]; } Rng;
static inline uint64_t sm64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static void rng_seed(Rng *r, uint64_t seed) { for (int i = 0; i < 4; i++) r->s[i] = sm64(&seed); }
static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_next(Rng *r) {
    uint64_t res = rotl64(r->s[1] * 5, 7) * 9, t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}

/* ---------- Fast IntMap ---------- */
typedef struct {
    int64_t *keys; int32_t *vals; uint8_t *used;
    size_t cap, count;
} IntMap;

static inline uint64_t hi64(int64_t k) {
    uint64_t x = (uint64_t)k;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}
static void imap_init(IntMap *m, size_t c0) {
    size_t c = 64; while (c < c0) c <<= 1;
    m->cap = c; m->count = 0;
    m->keys = (int64_t *)malloc(c * sizeof(int64_t));
    m->vals = (int32_t *)malloc(c * sizeof(int32_t));
    m->used = (uint8_t *)calloc(c, sizeof(uint8_t));
}
static void imap_free(IntMap *m) { free(m->keys); free(m->vals); free(m->used); memset(m, 0, sizeof(*m)); }
static void imap_grow(IntMap *m) {
    size_t oc = m->cap, nc = oc << 1, mask = nc - 1;
    int64_t *ok = m->keys; int32_t *ov = m->vals; uint8_t *ou = m->used;
    m->cap = nc;
    m->keys = (int64_t *)malloc(nc * sizeof(int64_t));
    m->vals = (int32_t *)malloc(nc * sizeof(int32_t));
    m->used = (uint8_t *)calloc(nc, sizeof(uint8_t));
    for (size_t i = 0; i < oc; i++) if (ou[i]) {
        size_t idx = (size_t)hi64(ok[i]) & mask;
        while (m->used[idx]) idx = (idx + 1) & mask;
        m->used[idx] = 1; m->keys[idx] = ok[i]; m->vals[idx] = ov[i];
    }
    free(ok); free(ov); free(ou);
}
static inline int32_t imap_get(const IntMap *m, int64_t k) {
    size_t mask = m->cap - 1, idx = (size_t)hi64(k) & mask;
    while (m->used[idx]) { if (m->keys[idx] == k) return m->vals[idx]; idx = (idx + 1) & mask; }
    return -1;
}
static inline void imap_put(IntMap *m, int64_t k, int32_t v) {
    if ((m->count + 1) * 10 >= m->cap * 7) imap_grow(m);
    size_t mask = m->cap - 1, idx = (size_t)hi64(k) & mask;
    while (m->used[idx]) { if (m->keys[idx] == k) { m->vals[idx] = v; return; } idx = (idx + 1) & mask; }
    m->used[idx] = 1; m->keys[idx] = k; m->vals[idx] = v; m->count++;
}

typedef struct { int32_t *d; int32_t len, cap; } Vec;
static inline void vpush(Vec *v, int32_t x) {
    if (v->len == v->cap) { v->cap = v->cap ? v->cap << 1 : 4; v->d = (int32_t *)realloc(v->d, (size_t)v->cap * 4); }
    v->d[v->len++] = x;
}

/* ---------- Digraph supporting BOTH domain=Z (nat_only=0) and domain=N_0 (nat_only=1) ---------- */
typedef struct {
    int64_t val;
    int32_t place_time;
    int32_t in_deg, out_deg;
    Vec out_e, in_e;
} Vert;

typedef struct {
    int nat_only; /* 1 => universe is N_0 = {0, 1, 2, ...}; 0 => universe is Z */
    IntMap map;
    Vert *verts; int32_t nv, capv;
    int64_t *placed; int32_t np, capp;
    int64_t min_p, max_p;
    int32_t *core; int32_t ncore, capcore;
    uint8_t *in_core;
    int64_t active_edges;
    int64_t pincers;
    int32_t *sc_in, *sc_q, *sc_mk;
    int32_t sccap, epoch;
} DG;

static void dg_sc(DG *g, int32_t need) {
    if (need <= g->sccap) return;
    int32_t nc = g->sccap ? g->sccap : 1024;
    while (nc < need) nc <<= 1;
    g->sc_in = (int32_t *)realloc(g->sc_in, (size_t)nc * 4);
    g->sc_q  = (int32_t *)realloc(g->sc_q,  (size_t)nc * 4);
    g->sc_mk = (int32_t *)realloc(g->sc_mk, (size_t)nc * 4);
    memset(g->sc_mk + g->sccap, 0, (size_t)(nc - g->sccap) * 4);
    g->sccap = nc;
}

static void dg_init(DG *g, int nat_only, size_t v0) {
    memset(g, 0, sizeof(*g));
    g->nat_only = nat_only;
    imap_init(&g->map, v0 * 2);
    g->capv = (int32_t)(v0 > 256 ? v0 : 256);
    g->verts = (Vert *)calloc((size_t)g->capv, sizeof(Vert));
    g->in_core = (uint8_t *)calloc((size_t)g->capv, 1);
    g->capcore = 1024;
    g->core = (int32_t *)malloc((size_t)g->capcore * 4);
    g->capp = 1024;
    g->placed = (int64_t *)malloc((size_t)g->capp * 8);
    g->min_p = INT64_MAX; g->max_p = INT64_MIN;
    dg_sc(g, g->capv);
}

static void dg_free(DG *g) {
    for (int32_t i = 0; i < g->nv; i++) { free(g->verts[i].out_e.d); free(g->verts[i].in_e.d); }
    free(g->verts); free(g->in_core); free(g->core); free(g->placed);
    imap_free(&g->map); free(g->sc_in); free(g->sc_q); free(g->sc_mk);
    memset(g, 0, sizeof(*g));
}

static inline int in_univ(const DG *g, int64_t x) { return (!g->nat_only || x >= 0); }

static inline int32_t dg_vid(DG *g, int64_t x) {
    int32_t id = imap_get(&g->map, x);
    if (id >= 0) return id;
    if (g->nv == g->capv) {
        int32_t nc = g->capv << 1;
        g->verts = (Vert *)realloc(g->verts, (size_t)nc * sizeof(Vert));
        memset(g->verts + g->capv, 0, (size_t)(nc - g->capv) * sizeof(Vert));
        g->in_core = (uint8_t *)realloc(g->in_core, (size_t)nc);
        memset(g->in_core + g->capv, 0, (size_t)(nc - g->capv));
        g->capv = nc;
    }
    id = g->nv++;
    g->verts[id].val = x;
    g->verts[id].place_time = -1;
    imap_put(&g->map, x, id);
    return id;
}

static inline int dg_placed(const DG *g, int64_t x) {
    int32_t id = imap_get(&g->map, x);
    return (id >= 0 && g->verts[id].place_time >= 0);
}
static inline int32_t dg_indeg(const DG *g, int64_t x) {
    int32_t id = imap_get(&g->map, x);
    return (id < 0) ? 0 : g->verts[id].in_deg;
}
static inline int dg_has_edge(const DG *g, int64_t u, int64_t v) {
    if (!in_univ(g, u) || !in_univ(g, v) || dg_placed(g, u) || dg_placed(g, v)) return 0;
    int32_t va = imap_get(&g->map, 3 * v - 2 * u);
    if (va < 0 || g->verts[va].place_time < 0) return 0;
    int32_t vb = imap_get(&g->map, 2 * v - u);
    if (vb < 0 || g->verts[vb].place_time < 0) return 0;
    return g->verts[va].place_time < g->verts[vb].place_time;
}
static inline void dg_add_core(DG *g, int32_t id) {
    if (!g->in_core[id] && g->verts[id].place_time < 0 && g->verts[id].in_deg > 0 && g->verts[id].out_deg > 0) {
        g->in_core[id] = 1;
        if (g->ncore == g->capcore) { g->capcore <<= 1; g->core = (int32_t *)realloc(g->core, (size_t)g->capcore * 4); }
        g->core[g->ncore++] = id;
    }
}

static void dg_place(DG *g, int64_t x) {
    int32_t xid = dg_vid(g, x);
    if (g->verts[xid].place_time >= 0) return;
    int32_t t = g->np;
    if (g->np == g->capp) { g->capp <<= 1; g->placed = (int64_t *)realloc(g->placed, (size_t)g->capp * 8); }
    Vert *xv = &g->verts[xid];
    for (int32_t i = 0; i < xv->out_e.len; i++) {
        int32_t y = xv->out_e.d[i];
        if (g->verts[y].place_time < 0) {
            if (dg_has_edge(g, g->verts[y].val, x)) g->pincers--;
            g->verts[y].in_deg--;
            g->active_edges--;
        }
    }
    for (int32_t i = 0; i < xv->in_e.len; i++) {
        int32_t u = xv->in_e.d[i];
        if (g->verts[u].place_time < 0) {
            g->verts[u].out_deg--;
            g->active_edges--;
        }
    }
    xv->in_deg = 0; xv->out_deg = 0;
    xv->place_time = t;
    g->placed[t] = x; g->np++;
    if (x < g->min_p) g->min_p = x;
    if (x > g->max_p) g->max_p = x;

    for (int32_t i = 0; i < t; i++) {
        int64_t a = g->placed[i];
        int64_t v = 2 * x - a;
        int64_t u = 3 * x - 2 * a;
        if (in_univ(g, u) && in_univ(g, v) && !dg_placed(g, u) && !dg_placed(g, v)) {
            int32_t uid = dg_vid(g, u), vid = dg_vid(g, v);
            vpush(&g->verts[uid].out_e, vid);
            vpush(&g->verts[vid].in_e, uid);
            g->verts[uid].out_deg++;
            g->verts[vid].in_deg++;
            dg_add_core(g, uid);
            dg_add_core(g, vid);
            g->active_edges++;
            if (dg_has_edge(g, v, u)) g->pincers++;
        }
    }
}

static int dg_would_stay_acyclic_d1(DG *g, int64_t x) {
    int64_t L = (x < g->min_p) ? x : g->min_p;
    int64_t R = (x > g->max_p) ? x : g->max_p;
    int32_t n = g->np;
    typedef struct { int32_t u, v; } EP;
    EP *ne = (EP *)malloc((size_t)(n + 1) * sizeof(EP));
    int32_t nne = 0;
    int32_t xid = imap_get(&g->map, x);

    for (int32_t i = 0; i < n; i++) {
        int64_t a = g->placed[i];
        int64_t v = 2 * x - a;
        int64_t u = 3 * x - 2 * a;
        if (u == x || v == x || !in_univ(g, u) || !in_univ(g, v)) continue;
        if (u <= L || u >= R || v <= L || v >= R) continue;
        if (dg_placed(g, u) || dg_placed(g, v)) continue;
        if (dg_has_edge(g, v, u)) { free(ne); return 0; }
        ne[nne].u = dg_vid(g, u);
        ne[nne].v = dg_vid(g, v);
        nne++;
    }
    if (nne == 0) { free(ne); return 1; }

    dg_sc(g, g->nv);
    int32_t ep = ++g->epoch;
    int32_t *cl = (int32_t *)malloc((size_t)(g->ncore + 2 * nne + 4) * 4);
    int32_t nc = 0, wi = 0;
    for (int32_t ci = 0; ci < g->ncore; ci++) {
        int32_t i = g->core[ci];
        Vert *v = &g->verts[i];
        if (v->place_time < 0 && v->in_deg > 0 && v->out_deg > 0) {
            g->core[wi++] = i;
            if (i != xid && v->val > L && v->val < R) {
                g->sc_mk[i] = ep; g->sc_in[i] = 0; cl[nc++] = i;
            }
        } else g->in_core[i] = 0;
    }
    g->ncore = wi;
    for (int32_t i = 0; i < nne; i++) {
        if (g->sc_mk[ne[i].u] != ep) { g->sc_mk[ne[i].u] = ep; g->sc_in[ne[i].u] = 0; cl[nc++] = ne[i].u; }
        if (g->sc_mk[ne[i].v] != ep) { g->sc_mk[ne[i].v] = ep; g->sc_in[ne[i].v] = 0; cl[nc++] = ne[i].v; }
    }
    for (int32_t ci = 0; ci < nc; ci++) {
        int32_t i = cl[ci];
        Vert *v = &g->verts[i];
        for (int32_t j = 0; j < v->out_e.len; j++) {
            int32_t to = v->out_e.d[j];
            if (g->sc_mk[to] == ep) g->sc_in[to]++;
        }
    }
    for (int32_t i = 0; i < nne; i++) {
        vpush(&g->verts[ne[i].u].out_e, ne[i].v);
        g->sc_in[ne[i].v]++;
    }
    int32_t qh = 0, qt = 0;
    for (int32_t ci = 0; ci < nc; ci++) if (g->sc_in[cl[ci]] == 0) g->sc_q[qt++] = cl[ci];
    while (qh < qt) {
        int32_t u = g->sc_q[qh++];
        Vert *uv = &g->verts[u];
        for (int32_t j = 0; j < uv->out_e.len; j++) {
            int32_t to = uv->out_e.d[j];
            if (g->sc_mk[to] == ep && --g->sc_in[to] == 0) g->sc_q[qt++] = to;
        }
    }
    for (int32_t i = nne - 1; i >= 0; i--) g->verts[ne[i].u].out_e.len--;
    free(cl); free(ne);
    return (qt == nc);
}

/* Exact D^(2) check on hull (L, R) for a candidate placement x (via lightweight bitset closure).
 * Checks D^(1) first! Returns 1 if D^(2) stays acyclic, 0 if D^(2) finds a cycle! */
static int dg_check_d2_after_place(DG *g, int64_t x, int32_t max_nodes) {
    if (!dg_would_stay_acyclic_d1(g, x)) return 0;

    int64_t L = (x < g->min_p) ? x : g->min_p;
    int64_t R = (x > g->max_p) ? x : g->max_p;
    int32_t xid = imap_get(&g->map, x);

    /* Collect hull active vertices + endpoints of new edges in (L, R) */
    int32_t n = g->np;
    typedef struct { int32_t u, v; } EP;
    EP *ne = (EP *)malloc((size_t)(n + 1) * sizeof(EP));
    int32_t nne = 0;
    for (int32_t i = 0; i < n; i++) {
        int64_t a = g->placed[i];
        int64_t v = 2 * x - a, u = 3 * x - 2 * a;
        if (u == x || v == x || !in_univ(g, u) || !in_univ(g, v)) continue;
        if (u <= L || u >= R || v <= L || v >= R) continue;
        if (dg_placed(g, u) || dg_placed(g, v)) continue;
        ne[nne].u = dg_vid(g, u);
        ne[nne].v = dg_vid(g, v);
        nne++;
    }

    int32_t *v2l = (int32_t *)malloc((size_t)(g->nv + 1) * 4);
    int32_t *nodes = (int32_t *)malloc((size_t)(max_nodes + 4) * 4);
    for (int32_t i = 0; i < g->nv; i++) v2l[i] = -1;
    int32_t N = 0;

    /* Include all unplaced vertices in (L, R) \ {x} with any incident edge (up to max_nodes) */
    for (int32_t i = 0; i < g->nv && N < max_nodes; i++) {
        if (i == xid) continue;
        Vert *v = &g->verts[i];
        if (v->place_time < 0 && (v->in_deg > 0 || v->out_deg > 0) && v->val > L && v->val < R) {
            v2l[i] = N; nodes[N++] = i;
        }
    }
    for (int32_t i = 0; i < nne && N < max_nodes; i++) {
        if (v2l[ne[i].u] < 0) { v2l[ne[i].u] = N; nodes[N++] = ne[i].u; }
        if (N < max_nodes && v2l[ne[i].v] < 0) { v2l[ne[i].v] = N; nodes[N++] = ne[i].v; }
    }
    if (N == 0) { free(v2l); free(nodes); free(ne); return 1; }

    int32_t W64 = (N + 63) / 64;
    uint64_t *adj = (uint64_t *)calloc((size_t)N * W64, 8);
    uint64_t *rch = (uint64_t *)calloc((size_t)N * W64, 8);

    for (int32_t u = 0; u < N; u++) {
        Vert *uv = &g->verts[nodes[u]];
        for (int32_t j = 0; j < uv->out_e.len; j++) {
            int32_t vid = uv->out_e.d[j];
            if (vid < g->nv && v2l[vid] >= 0) {
                int32_t v = v2l[vid];
                adj[(size_t)u * W64 + (v >> 6)] |= (1ULL << (v & 63));
            }
        }
    }
    for (int32_t i = 0; i < nne; i++) {
        int32_t ul = v2l[ne[i].u], vl = v2l[ne[i].v];
        if (ul >= 0 && vl >= 0) adj[(size_t)ul * W64 + (vl >> 6)] |= (1ULL << (vl & 63));
    }

    int acyclic = 1, changed = 1;
    while (changed) {
        changed = 0;
        memcpy(rch, adj, (size_t)N * W64 * 8);
        for (int32_t k = 0; k < N; k++) {
            uint64_t *rk = rch + (size_t)k * W64;
            int32_t kw = k >> 6; uint64_t km = 1ULL << (k & 63);
            for (int32_t i = 0; i < N; i++) {
                uint64_t *ri = rch + (size_t)i * W64;
                if (ri[kw] & km) for (int32_t w = 0; w < W64; w++) ri[w] |= rk[w];
            }
        }
        for (int32_t i = 0; i < N; i++) {
            if (rch[(size_t)i * W64 + (i >> 6)] & (1ULL << (i & 63))) { acyclic = 0; break; }
        }
        if (!acyclic) break;

        for (int32_t u = 0; u < N; u++) {
            int64_t vu = g->verts[nodes[u]].val;
            uint64_t *ru = rch + (size_t)u * W64;
            for (int32_t ww = 0; ww < W64; ww++) {
                uint64_t bits = ru[ww];
                while (bits) {
                    uint64_t lsb = bits & (~bits + 1);
                    int32_t tz = 0; uint64_t tmp = lsb; while ((tmp & 1ULL) == 0) { tmp >>= 1; tz++; }
                    bits ^= lsb;
                    int32_t v = (ww << 6) + tz;
                    if (v >= N || v == u) continue;
                    int64_t vv = g->verts[nodes[v]].val;

                    int64_t a1 = 2 * vu - vv;
                    if (a1 == x || dg_placed(g, a1)) {
                        int64_t w1 = 2 * vv - vu;
                        int32_t wid = imap_get(&g->map, w1);
                        if (wid >= 0 && wid < g->nv && v2l[wid] >= 0) {
                            int32_t wl = v2l[wid];
                            uint64_t *aw = adj + (size_t)wl * W64;
                            if (!(aw[v >> 6] & (1ULL << (v & 63)))) { aw[v >> 6] |= (1ULL << (v & 63)); changed = 1; }
                        }
                    }
                    int64_t a2 = 3 * vu - 2 * vv;
                    if (a2 == x || dg_placed(g, a2)) {
                        int64_t w2 = 2 * vu - vv;
                        int32_t wid = imap_get(&g->map, w2);
                        if (wid >= 0 && wid < g->nv && v2l[wid] >= 0) {
                            int32_t wl = v2l[wid];
                            uint64_t *au = adj + (size_t)u * W64;
                            if (!(au[wl >> 6] & (1ULL << (wl & 63)))) { au[wl >> 6] |= (1ULL << (wl & 63)); changed = 1; }
                        }
                    }
                }
            }
        }
    }

    free(adj); free(rch); free(v2l); free(nodes); free(ne);
    return acyclic;
}

static int32_t dg_anc_size(DG *g, int64_t target) {
    int32_t tid = imap_get(&g->map, target);
    if (tid < 0 || g->verts[tid].place_time >= 0 || g->verts[tid].in_deg == 0) return 0;
    dg_sc(g, g->nv);
    int32_t ep = ++g->epoch, qh = 0, qt = 0;
    g->sc_mk[tid] = ep; g->sc_q[qt++] = tid;
    while (qh < qt) {
        int32_t v = g->sc_q[qh++];
        Vert *vv = &g->verts[v];
        for (int32_t j = 0; j < vv->in_e.len; j++) {
            int32_t u = vv->in_e.d[j];
            if (g->verts[u].place_time < 0 && g->sc_mk[u] != ep) {
                g->sc_mk[u] = ep; g->sc_q[qt++] = u;
            }
        }
    }
    return qt - 1;
}

static int64_t next_uncovered(const DG *g, int32_t *cur_r) {
    while (1) {
        int32_t r = *cur_r;
        if (g->nat_only) {
            if (!dg_placed(g, r)) return r;
            (*cur_r)++;
        } else {
            if (r == 0) { if (!dg_placed(g, 0)) return 0; (*cur_r)++; continue; }
            if (!dg_placed(g, r)) return r;
            if (!dg_placed(g, -r)) return -r;
            (*cur_r)++;
        }
    }
}

/* ---------- Experiment A: N_0 vs Z Control (D^(1) vs D^(2)-guarded!) ---------- */
static void run_control_one(int nat_only, int use_d2, int32_t max_steps, int32_t d2_cap) {
    DG g;
    dg_init(&g, nat_only, (size_t)max_steps * 8);
    int32_t cur_r = 0;
    int64_t max_abs = 0;
    int32_t deadlock = 0;
    int32_t d2_rejects = 0;

    for (int32_t step = 0; step < max_steps; step++) {
        next_uncovered(&g, &cur_r);
        int64_t scan_lim = max_abs + 400;
        if (scan_lim < 300) scan_lim = 300;
        if (scan_lim > 30000) scan_lim = 30000;

        int64_t chosen = 0;
        int found = 0;
        int32_t d2_checks_this_step = 0;
        for (int64_t r = 0; r <= scan_lim && !found; r++) {
            int64_t tries[2] = {r, -r};
            int nt = (nat_only || r == 0) ? 1 : 2;
            for (int k = 0; k < nt; k++) {
                int64_t c = tries[k];
                if (!dg_placed(&g, c) && dg_indeg(&g, c) == 0) {
                    if (dg_would_stay_acyclic_d1(&g, c)) {
                        if (!use_d2) {
                            chosen = c; found = 1; break;
                        } else {
                            d2_checks_this_step++;
                            if (dg_check_d2_after_place(&g, c, d2_cap)) {
                                chosen = c; found = 1; break;
                            } else {
                                d2_rejects++;
                                if (d2_checks_this_step >= 40) break;
                            }
                        }
                    }
                }
            }
            if (use_d2 && d2_checks_this_step >= 40) break;
        }
        if (!found) { deadlock = 1; break; }
        dg_place(&g, chosen);
        int64_t av = chosen < 0 ? -chosen : chosen;
        if (av > max_abs) max_abs = av;
    }
    int64_t rem = next_uncovered(&g, &cur_r);
    int32_t cov = cur_r - 1;
    int32_t rem_anc = dg_anc_size(&g, rem);
    int final_d2 = dg_check_d2_after_place(&g, max_abs + 1000000, d2_cap); /* check current state */

    printf("CONTROL domain=%-2s guard=%-3s steps=%3d covered_r=%3d T_over_r=%6.2f max_abs=%6lld "
           "rem_target=%4lld rem_anc=%5d d2_rejects=%4d d2_alive=%d deadlock=%d\n",
           nat_only ? "N0" : "Z", use_d2 ? "D2" : "D1",
           g.np, cov, cov > 0 ? (double)g.np / cov : 0.0,
           (long long)max_abs, (long long)rem, rem_anc, d2_rejects, final_d2, deadlock);
    printf("  first 25:");
    int lim = g.np < 25 ? g.np : 25;
    for (int i = 0; i < lim; i++) printf(" %lld", (long long)g.placed[i]);
    printf("\n");
    fflush(stdout);
    dg_free(&g);
}

/* ---------- Experiment B: Spectral Radius rho(A_n) Phase Transition on [-R, R] ----------
 * Computes exact Perron-Frobenius spectral radius rho(A_n) of D(P_n)|_{(-R, R)} via
 * Tarjan SCC + power iteration on the largest SCC as n increases from 1 to 2R+1! */
static void compute_scc_and_rho(DG *g, int64_t R_box, int32_t *out_max_scc, double *out_rho, int64_t *out_hull_edges) {
    int32_t M = (int32_t)(2 * R_box + 1);
    int32_t *v2l = (int32_t *)malloc((size_t)(g->nv + 1) * 4);
    int32_t *nodes = (int32_t *)malloc((size_t)(M + 4) * 4);
    for (int32_t i = 0; i < g->nv; i++) v2l[i] = -1;
    int32_t N = 0;
    for (int32_t ci = 0; ci < g->ncore; ci++) {
        int32_t id = g->core[ci];
        Vert *v = &g->verts[id];
        if (v->place_time < 0 && v->in_deg > 0 && v->out_deg > 0 && v->val > -R_box && v->val < R_box) {
            if (v2l[id] < 0 && N < M) { v2l[id] = N; nodes[N++] = id; }
        }
    }
    int64_t he = 0;
    for (int32_t u = 0; u < N; u++) {
        Vert *uv = &g->verts[nodes[u]];
        for (int32_t j = 0; j < uv->out_e.len; j++) {
            int32_t to = uv->out_e.d[j];
            if (to < g->nv && v2l[to] >= 0) he++;
        }
    }
    *out_hull_edges = he;
    if (N == 0 || he == 0) { *out_max_scc = 0; *out_rho = 0.0; free(v2l); free(nodes); return; }

    /* Iterative Tarjan SCC on induced subgraph [0..N-1] */
    int32_t *dfn = (int32_t *)calloc((size_t)N, 4);
    int32_t *low = (int32_t *)calloc((size_t)N, 4);
    uint8_t *on_st = (uint8_t *)calloc((size_t)N, 1);
    int32_t *st = (int32_t *)malloc((size_t)N * 4);
    int32_t *comp = (int32_t *)malloc((size_t)N * 4);
    int32_t *comp_sz = (int32_t *)calloc((size_t)(N + 1), 4);
    int32_t sp = 0, timer = 0, ncomp = 0;

    /* Explicit DFS stack */
    int32_t *du = (int32_t *)malloc((size_t)(N + 2) * 4);
    int32_t *de = (int32_t *)malloc((size_t)(N + 2) * 4);
    for (int32_t start = 0; start < N; start++) {
        if (dfn[start]) continue;
        int32_t dsp = 0;
        du[dsp] = start; de[dsp] = 0; dsp++;
        dfn[start] = low[start] = ++timer;
        st[sp++] = start; on_st[start] = 1;
        while (dsp > 0) {
            int32_t u = du[dsp - 1];
            Vert *uv = &g->verts[nodes[u]];
            int pushed = 0;
            while (de[dsp - 1] < uv->out_e.len) {
                int32_t to_vid = uv->out_e.d[de[dsp - 1]++];
                if (to_vid >= g->nv) continue;
                int32_t v = v2l[to_vid];
                if (v < 0) continue;
                if (!dfn[v]) {
                    dfn[v] = low[v] = ++timer;
                    st[sp++] = v; on_st[v] = 1;
                    du[dsp] = v; de[dsp] = 0; dsp++;
                    pushed = 1;
                    break;
                } else if (on_st[v]) {
                    if (dfn[v] < low[u]) low[u] = dfn[v];
                }
            }
            if (!pushed) {
                if (low[u] == dfn[u]) {
                    while (1) {
                        int32_t w = st[--sp]; on_st[w] = 0;
                        comp[w] = ncomp; comp_sz[ncomp]++;
                        if (w == u) break;
                    }
                    ncomp++;
                }
                dsp--;
                if (dsp > 0) {
                    int32_t par = du[dsp - 1];
                    if (low[u] < low[par]) low[par] = low[u];
                }
            }
        }
    }

    int32_t max_scc = 0, best_c = -1;
    for (int32_t c = 0; c < ncomp; c++) {
        if (comp_sz[c] > max_scc) { max_scc = comp_sz[c]; best_c = c; }
    }
    *out_max_scc = (max_scc >= 2) ? max_scc : 0;

    /* Power iteration on the full induced subgraph (or largest SCC) for spectral radius rho(A) */
    double rho = 0.0;
    if (max_scc >= 2) {
        double *x = (double *)malloc((size_t)N * sizeof(double));
        double *y = (double *)malloc((size_t)N * sizeof(double));
        for (int32_t i = 0; i < N; i++) x[i] = (comp[i] == best_c) ? 1.0 : 0.0;
        for (int it = 0; it < 60; it++) {
            memset(y, 0, (size_t)N * sizeof(double));
            for (int32_t u = 0; u < N; u++) {
                if (comp[u] != best_c || x[u] == 0.0) continue;
                Vert *uv = &g->verts[nodes[u]];
                for (int32_t j = 0; j < uv->out_e.len; j++) {
                    int32_t vid = uv->out_e.d[j];
                    if (vid < g->nv) {
                        int32_t v = v2l[vid];
                        if (v >= 0 && comp[v] == best_c) y[u] += x[v];
                    }
                }
            }
            double norm = 0.0, num = 0.0, den = 0.0;
            for (int32_t i = 0; i < N; i++) {
                if (comp[i] == best_c) {
                    norm += y[i] * y[i];
                    num += x[i] * y[i];
                    den += x[i] * x[i];
                }
            }
            if (norm <= 1e-18) { rho = 0.0; break; }
            rho = (den > 0) ? (num / den) : 0.0;
            double inv = 1.0 / sqrt(norm);
            for (int32_t i = 0; i < N; i++) x[i] = y[i] * inv;
        }
        free(x); free(y);
    }
    *out_rho = rho;

    free(dfn); free(low); free(on_st); free(st); free(comp); free(comp_sz);
    free(du); free(de); free(v2l); free(nodes);
}

static void cmd_spectral_curve(int32_t R, int32_t trials) {
    int32_t M = 2 * R + 1;
    printf("# spectral_curve R=%d trials=%d (random_source on [-R, R])\n", R, trials);
    printf("n,theta,n_over_sqrtR,mean_hull_edges,mean_avg_indeg,pct_cyclic,mean_max_scc,mean_rho\n");

    int32_t max_n = (int32_t)(0.65 * M);
    int32_t step_n = (R <= 100) ? 5 : 10;
    int32_t n_pts = max_n / step_n + 1;

    double *sum_he = (double *)calloc((size_t)n_pts, 8);
    double *sum_cyc = (double *)calloc((size_t)n_pts, 8);
    double *sum_scc = (double *)calloc((size_t)n_pts, 8);
    double *sum_rho = (double *)calloc((size_t)n_pts, 8);
    int32_t *cnt = (int32_t *)calloc((size_t)n_pts, 4);

    int t;
    #pragma omp parallel for schedule(dynamic)
    for (t = 0; t < trials; t++) {
        Rng rng; rng_seed(&rng, 77777ULL + (uint64_t)R * 131 + (uint64_t)t * 999983ULL);
        DG g; dg_init(&g, 0, (size_t)M * 4);
        int64_t *order = (int64_t *)malloc((size_t)M * 8);
        for (int32_t i = 0; i < M; i++) order[i] = i - R;
        for (int32_t i = M - 1; i > 0; i--) {
            int32_t j = (int32_t)(rng_next(&rng) % (uint64_t)(i + 1));
            int64_t tmp = order[i]; order[i] = order[j]; order[j] = tmp;
        }
        for (int32_t n = 1; n <= max_n; n++) {
            dg_place(&g, order[n - 1]);
            if (n % step_n == 0) {
                int32_t idx = n / step_n;
                int32_t mscc = 0; double rho = 0.0; int64_t he = 0;
                compute_scc_and_rho(&g, R, &mscc, &rho, &he);
                #pragma omp critical
                {
                    sum_he[idx] += (double)he;
                    sum_cyc[idx] += (mscc >= 2 ? 1.0 : 0.0);
                    sum_scc[idx] += (double)mscc;
                    sum_rho[idx] += rho;
                    cnt[idx]++;
                }
            }
        }
        free(order);
        dg_free(&g);
    }

    for (int32_t idx = 1; idx < n_pts; idx++) {
        if (cnt[idx] == 0) continue;
        int32_t n = idx * step_n;
        double theta = (double)n / M;
        double mhe = sum_he[idx] / cnt[idx];
        double rem = (double)(M - n);
        printf("%d,%.4f,%.3f,%.1f,%.4f,%.1f,%.2f,%.4f\n",
               n, theta, n / sqrt((double)R), mhe, rem > 0 ? mhe / rem : 0.0,
               100.0 * sum_cyc[idx] / cnt[idx],
               sum_scc[idx] / cnt[idx],
               sum_rho[idx] / cnt[idx]);
    }
    free(sum_he); free(sum_cyc); free(sum_scc); free(sum_rho); free(cnt);
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: control_and_spectral <control|spectral_curve> [args]\n");
        return 1;
    }
    if (strcmp(argv[1], "control") == 0) {
        int32_t steps = (argc >= 3) ? atoi(argv[2]) : 200;
        printf("=== N_0 vs Z CONTROL EXPERIMENT (D1 vs D2 guard, steps=%d) ===\n", steps);
        run_control_one(1, 0, steps, 512);
        run_control_one(1, 1, steps, 512);
        run_control_one(0, 0, steps, 512);
        run_control_one(0, 1, steps, 512);
    } else if (strcmp(argv[1], "spectral_curve") == 0) {
        int32_t R = (argc >= 3) ? atoi(argv[2]) : 200;
        int32_t T = (argc >= 4) ? atoi(argv[3]) : 40;
        cmd_spectral_curve(R, T);
    }
    return 0;
}
