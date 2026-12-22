/*
 * beam_and_game.c
 * 1. Anti-Hydra Beam Search (width B) comparing N_0 vs Z under D^(1) and D^(2) guards,
 *    directly testing whether non-myopic source-peeling can cover [-R, R] cleanly on Z!
 * 2. Exact asymptotic halo ancestor-cone scaling of 2adic_full([-r, r]) for r = 2^k up to 512.
 * 3. Multi-Scale Surjectivity Game G_195^can: Exact minimax / DFS testing whether Spoiler
 *    forces an unavoidable D^(1) or D^(2) cycle under multi-scale cover bound T(r) <= c*r + b!
 *
 * Build: cl /nologo /O2 /openmp beam_and_game.c /Fe:beam_and_game.exe
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

/* ---------- Fast IntMap ---------- */
typedef struct { int64_t *k; int32_t *v; uint8_t *u; size_t cap, cnt; } IMap;
static inline uint64_t hi64(int64_t k) {
    uint64_t x = (uint64_t)k;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}
static void im_init(IMap *m, size_t c0) {
    size_t c = 64; while (c < c0) c <<= 1;
    m->cap = c; m->cnt = 0;
    m->k = (int64_t *)malloc(c * 8); m->v = (int32_t *)malloc(c * 4); m->u = (uint8_t *)calloc(c, 1);
}
static void im_free(IMap *m) { free(m->k); free(m->v); free(m->u); memset(m, 0, sizeof(*m)); }
static void im_grow(IMap *m) {
    size_t oc = m->cap, nc = oc << 1, mask = nc - 1;
    int64_t *ok = m->k; int32_t *ov = m->v; uint8_t *ou = m->u;
    m->cap = nc; m->k = (int64_t *)malloc(nc * 8); m->v = (int32_t *)malloc(nc * 4); m->u = (uint8_t *)calloc(nc, 1);
    for (size_t i = 0; i < oc; i++) if (ou[i]) {
        size_t idx = (size_t)hi64(ok[i]) & mask;
        while (m->u[idx]) idx = (idx + 1) & mask;
        m->u[idx] = 1; m->k[idx] = ok[i]; m->v[idx] = ov[i];
    }
    free(ok); free(ov); free(ou);
}
static inline int32_t im_get(const IMap *m, int64_t k) {
    size_t mask = m->cap - 1, idx = (size_t)hi64(k) & mask;
    while (m->u[idx]) { if (m->k[idx] == k) return m->v[idx]; idx = (idx + 1) & mask; }
    return -1;
}
static inline void im_put(IMap *m, int64_t k, int32_t v) {
    if ((m->cnt + 1) * 10 >= m->cap * 7) im_grow(m);
    size_t mask = m->cap - 1, idx = (size_t)hi64(k) & mask;
    while (m->u[idx]) { if (m->k[idx] == k) { m->v[idx] = v; return; } idx = (idx + 1) & mask; }
    m->u[idx] = 1; m->k[idx] = k; m->v[idx] = v; m->cnt++;
}

typedef struct { int32_t *d; int32_t len, cap; } Vec;
static inline void vpush(Vec *v, int32_t x) {
    if (v->len == v->cap) { v->cap = v->cap ? v->cap << 1 : 4; v->d = (int32_t *)realloc(v->d, (size_t)v->cap * 4); }
    v->d[v->len++] = x;
}

typedef struct { int64_t val; int32_t pt, in_deg, out_deg; Vec out_e, in_e; } Vert;

typedef struct {
    int nat_only;
    IMap map;
    Vert *verts; int32_t nv, capv;
    int64_t *placed; int32_t np, capp;
    int64_t min_p, max_p;
    int32_t *core; int32_t ncore, capcore;
    uint8_t *in_core;
    int64_t active_edges;
    int32_t *sc_in, *sc_q, *sc_mk; int32_t sccap, epoch;
} DG;

static void dg_sc(DG *g, int32_t need) {
    if (need <= g->sccap) return;
    int32_t nc = g->sccap ? g->sccap : 512;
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
    im_init(&g->map, v0 * 2);
    g->capv = (int32_t)(v0 > 128 ? v0 : 128);
    g->verts = (Vert *)calloc((size_t)g->capv, sizeof(Vert));
    g->in_core = (uint8_t *)calloc((size_t)g->capv, 1);
    g->capcore = 256; g->core = (int32_t *)malloc((size_t)g->capcore * 4);
    g->capp = 256; g->placed = (int64_t *)malloc((size_t)g->capp * 8);
    g->min_p = INT64_MAX; g->max_p = INT64_MIN;
    dg_sc(g, g->capv);
}
static void dg_free(DG *g) {
    for (int32_t i = 0; i < g->nv; i++) { free(g->verts[i].out_e.d); free(g->verts[i].in_e.d); }
    free(g->verts); free(g->in_core); free(g->core); free(g->placed);
    im_free(&g->map); free(g->sc_in); free(g->sc_q); free(g->sc_mk);
    memset(g, 0, sizeof(*g));
}
static inline int in_univ(const DG *g, int64_t x) { return (!g->nat_only || x >= 0); }
static inline int32_t dg_vid(DG *g, int64_t x) {
    int32_t id = im_get(&g->map, x);
    if (id >= 0) return id;
    if (g->nv == g->capv) {
        int32_t nc = g->capv << 1;
        g->verts = (Vert *)realloc(g->verts, (size_t)nc * sizeof(Vert));
        memset(g->verts + g->capv, 0, (size_t)(nc - g->capv) * sizeof(Vert));
        g->in_core = (uint8_t *)realloc(g->in_core, (size_t)nc);
        memset(g->in_core + g->capv, 0, (size_t)(nc - g->capv));
        g->capv = nc;
    }
    id = g->nv++; g->verts[id].val = x; g->verts[id].pt = -1;
    im_put(&g->map, x, id);
    return id;
}
static inline int dg_placed(const DG *g, int64_t x) {
    int32_t id = im_get(&g->map, x); return (id >= 0 && g->verts[id].pt >= 0);
}
static inline int32_t dg_indeg(const DG *g, int64_t x) {
    int32_t id = im_get(&g->map, x); return (id < 0) ? 0 : g->verts[id].in_deg;
}
static inline int dg_has_edge(const DG *g, int64_t u, int64_t v) {
    if (!in_univ(g, u) || !in_univ(g, v) || dg_placed(g, u) || dg_placed(g, v)) return 0;
    int32_t va = im_get(&g->map, 3 * v - 2 * u); if (va < 0 || g->verts[va].pt < 0) return 0;
    int32_t vb = im_get(&g->map, 2 * v - u);     if (vb < 0 || g->verts[vb].pt < 0) return 0;
    return g->verts[va].pt < g->verts[vb].pt;
}
static void dg_place(DG *g, int64_t x) {
    int32_t xid = dg_vid(g, x);
    if (g->verts[xid].pt >= 0) return;
    int32_t t = g->np;
    if (g->np == g->capp) { g->capp <<= 1; g->placed = (int64_t *)realloc(g->placed, (size_t)g->capp * 8); }
    Vert *xv = &g->verts[xid];
    for (int32_t i = 0; i < xv->out_e.len; i++) {
        int32_t y = xv->out_e.d[i];
        if (g->verts[y].pt < 0) { g->verts[y].in_deg--; g->active_edges--; }
    }
    for (int32_t i = 0; i < xv->in_e.len; i++) {
        int32_t u = xv->in_e.d[i];
        if (g->verts[u].pt < 0) { g->verts[u].out_deg--; g->active_edges--; }
    }
    xv->in_deg = 0; xv->out_deg = 0; xv->pt = t;
    g->placed[t] = x; g->np++;
    if (x < g->min_p) g->min_p = x;
    if (x > g->max_p) g->max_p = x;
    for (int32_t i = 0; i < t; i++) {
        int64_t a = g->placed[i], v = 2 * x - a, u = 3 * x - 2 * a;
        if (in_univ(g, u) && in_univ(g, v) && !dg_placed(g, u) && !dg_placed(g, v)) {
            int32_t uid = dg_vid(g, u), vid = dg_vid(g, v);
            vpush(&g->verts[uid].out_e, vid); vpush(&g->verts[vid].in_e, uid);
            g->verts[uid].out_deg++; g->verts[vid].in_deg++;
            if (!g->in_core[uid] && g->verts[uid].in_deg > 0) {
                g->in_core[uid] = 1;
                if (g->ncore == g->capcore) { g->capcore <<= 1; g->core = (int32_t *)realloc(g->core, (size_t)g->capcore * 4); }
                g->core[g->ncore++] = uid;
            }
            if (!g->in_core[vid] && g->verts[vid].out_deg > 0) {
                g->in_core[vid] = 1;
                if (g->ncore == g->capcore) { g->capcore <<= 1; g->core = (int32_t *)realloc(g->core, (size_t)g->capcore * 4); }
                g->core[g->ncore++] = vid;
            }
            g->active_edges++;
        }
    }
}

static int dg_is_acyclic_d1(DG *g) {
    if (g->np < 3) return 1;
    dg_sc(g, g->nv);
    int32_t ep = ++g->epoch, nc = 0, wi = 0;
    int64_t L = g->min_p, R = g->max_p;
    for (int32_t ci = 0; ci < g->ncore; ci++) {
        int32_t i = g->core[ci]; Vert *v = &g->verts[i];
        if (v->pt < 0 && v->in_deg > 0 && v->out_deg > 0) {
            g->core[wi++] = i;
            if (v->val > L && v->val < R) { g->sc_mk[i] = ep; g->sc_in[i] = 0; nc++; }
        } else g->in_core[i] = 0;
    }
    g->ncore = wi;
    if (nc == 0) return 1;
    for (int32_t ci = 0; ci < g->ncore; ci++) {
        int32_t i = g->core[ci]; if (g->sc_mk[i] != ep) continue;
        Vert *v = &g->verts[i];
        for (int32_t j = 0; j < v->out_e.len; j++) {
            int32_t to = v->out_e.d[j];
            if (g->sc_mk[to] == ep) g->sc_in[to]++;
        }
    }
    int32_t qh = 0, qt = 0;
    for (int32_t ci = 0; ci < g->ncore; ci++) {
        int32_t i = g->core[ci];
        if (g->sc_mk[i] == ep && g->sc_in[i] == 0) g->sc_q[qt++] = i;
    }
    while (qh < qt) {
        int32_t u = g->sc_q[qh++]; Vert *uv = &g->verts[u];
        for (int32_t j = 0; j < uv->out_e.len; j++) {
            int32_t to = uv->out_e.d[j];
            if (g->sc_mk[to] == ep && --g->sc_in[to] == 0) g->sc_q[qt++] = to;
        }
    }
    return (qt == nc);
}

/* Exact D^(2) acyclicity on current state g (hull vertices up to max_nodes) */
static int dg_is_acyclic_d2(DG *g, int32_t max_nodes) {
    if (!dg_is_acyclic_d1(g)) return 0;
    int64_t L = g->min_p, R = g->max_p;
    int32_t *v2l = (int32_t *)malloc((size_t)(g->nv + 1) * 4);
    int32_t *nodes = (int32_t *)malloc((size_t)(max_nodes + 4) * 4);
    for (int32_t i = 0; i < g->nv; i++) v2l[i] = -1;
    int32_t N = 0;
    for (int32_t i = 0; i < g->nv && N < max_nodes; i++) {
        Vert *v = &g->verts[i];
        if (v->pt < 0 && (v->in_deg > 0 || v->out_deg > 0) && v->val > L && v->val < R) {
            v2l[i] = N; nodes[N++] = i;
        }
    }
    if (N == 0) { free(v2l); free(nodes); return 1; }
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
    int acyc = 1, chg = 1;
    while (chg) {
        chg = 0;
        memcpy(rch, adj, (size_t)N * W64 * 8);
        for (int32_t k = 0; k < N; k++) {
            uint64_t *rk = rch + (size_t)k * W64; int32_t kw = k >> 6; uint64_t km = 1ULL << (k & 63);
            for (int32_t i = 0; i < N; i++) {
                uint64_t *ri = rch + (size_t)i * W64;
                if (ri[kw] & km) for (int32_t w = 0; w < W64; w++) ri[w] |= rk[w];
            }
        }
        for (int32_t i = 0; i < N; i++) if (rch[(size_t)i * W64 + (i >> 6)] & (1ULL << (i & 63))) { acyc = 0; break; }
        if (!acyc) break;
        for (int32_t u = 0; u < N; u++) {
            int64_t vu = g->verts[nodes[u]].val; uint64_t *ru = rch + (size_t)u * W64;
            for (int32_t ww = 0; ww < W64; ww++) {
                uint64_t bits = ru[ww];
                while (bits) {
                    uint64_t lsb = bits & (~bits + 1);
                    int32_t tz = 0; uint64_t tmp = lsb; while ((tmp & 1ULL) == 0) { tmp >>= 1; tz++; }
                    bits ^= lsb;
                    int32_t v = (ww << 6) + tz; if (v >= N || v == u) continue;
                    int64_t vv = g->verts[nodes[v]].val;
                    if (dg_placed(g, 2 * vu - vv)) {
                        int32_t wid = im_get(&g->map, 2 * vv - vu);
                        if (wid >= 0 && wid < g->nv && v2l[wid] >= 0) {
                            int32_t wl = v2l[wid]; uint64_t *aw = adj + (size_t)wl * W64;
                            if (!(aw[v >> 6] & (1ULL << (v & 63)))) { aw[v >> 6] |= (1ULL << (v & 63)); chg = 1; }
                        }
                    }
                    if (dg_placed(g, 3 * vu - 2 * vv)) {
                        int32_t wid = im_get(&g->map, 2 * vu - vv);
                        if (wid >= 0 && wid < g->nv && v2l[wid] >= 0) {
                            int32_t wl = v2l[wid]; uint64_t *au = adj + (size_t)u * W64;
                            if (!(au[wl >> 6] & (1ULL << (wl & 63)))) { au[wl >> 6] |= (1ULL << (wl & 63)); chg = 1; }
                        }
                    }
                }
            }
        }
    }
    free(adj); free(rch); free(v2l); free(nodes);
    return acyc;
}

static int32_t dg_anc(DG *g, int64_t target) {
    int32_t tid = im_get(&g->map, target);
    if (tid < 0 || g->verts[tid].pt >= 0 || g->verts[tid].in_deg == 0) return 0;
    dg_sc(g, g->nv);
    int32_t ep = ++g->epoch, qh = 0, qt = 0;
    g->sc_mk[tid] = ep; g->sc_q[qt++] = tid;
    while (qh < qt) {
        int32_t v = g->sc_q[qh++]; Vert *vv = &g->verts[v];
        for (int32_t j = 0; j < vv->in_e.len; j++) {
            int32_t u = vv->in_e.d[j];
            if (g->verts[u].pt < 0 && g->sc_mk[u] != ep) { g->sc_mk[u] = ep; g->sc_q[qt++] = u; }
        }
    }
    return qt - 1;
}

static int32_t compute_covered_r(const DG *g) {
    int32_t r = 0;
    while (1) {
        if (g->nat_only) { if (!dg_placed(g, r)) return r - 1; }
        else { if (!dg_placed(g, r) || !dg_placed(g, -r)) return r - 1; }
        r++;
    }
}

/* ---------- Test 3B: Exact 2adic_full([-r, r]) Halo Ancestor-Cone Scaling up to r=512 ---------- */
static uint64_t key2(int64_t x, int bits) {
    uint64_t u = (uint64_t)x, r = 0;
    for (int i = 0; i < bits; i++) { r = (r << 1) | (u & 1ULL); u >>= 1; }
    return r;
}

static void cmd_halo_2adic(void) {
    printf("=== 2ADIC_FULL([-r, r]) EXACT HALO SCALING (r = 2^k, k=2..9) ===\n");
    printf("r,n,active_E,max_anc_2r,max_anc_2r_over_r,T_lb_2r_over_2r,max_anc_3r,T_lb_3r_over_3r\n");
    int32_t Rs[] = {4, 8, 16, 32, 64, 128, 256, 512};
    for (int ri = 0; ri < 8; ri++) {
        int32_t r = Rs[ri];
        int32_t M = 2 * r + 1;
        typedef struct { uint64_t k; int64_t v; } KV;
        KV *arr = (KV *)malloc((size_t)M * sizeof(KV));
        for (int32_t i = 0; i < M; i++) { arr[i].v = i - r; arr[i].k = key2(arr[i].v, 16); }
        for (int32_t gap = M / 2; gap > 0; gap /= 2)
            for (int32_t i = gap; i < M; i++) {
                KV tmp = arr[i]; int32_t j = i;
                while (j >= gap && arr[j - gap].k > tmp.k) { arr[j] = arr[j - gap]; j -= gap; }
                arr[j] = tmp;
            }
        DG g; dg_init(&g, 0, (size_t)M * 10);
        for (int32_t i = 0; i < M; i++) dg_place(&g, arr[i].v);
        int32_t ma2 = 0, ma3 = 0;
        for (int64_t v = -2 * r; v <= 2 * r; v++) {
            if (!dg_placed(&g, v)) { int32_t a = dg_anc(&g, v); if (a > ma2) ma2 = a; }
        }
        for (int64_t v = -3 * r; v <= 3 * r; v++) {
            if (!dg_placed(&g, v)) { int32_t a = dg_anc(&g, v); if (a > ma3) ma3 = a; }
        }
        printf("%d,%d,%lld,%d,%.4f,%.4f,%d,%.4f\n",
               r, M, (long long)g.active_edges,
               ma2, (double)ma2 / r, (double)(M + ma2) / (2.0 * r),
               ma3, (double)(M + ma3) / (3.0 * r));
        fflush(stdout);
        free(arr); dg_free(&g);
    }
}

/* ---------- Test 3A: Anti-Hydra Beam Search on N_0 vs Z ---------- */
typedef struct {
    int64_t *seq;
    int32_t len;
    int32_t cov_r;
    int32_t target_anc;
    int32_t core_sz;
    double score;
} BeamState;

static void cmd_beam(int nat_only, int use_d2, int32_t steps, int32_t beam_w) {
    printf("=== BEAM SEARCH domain=%s guard=%s steps=%d width=%d ===\n",
           nat_only ? "N0" : "Z", use_d2 ? "D2" : "D1", steps, beam_w);
    BeamState *beam = (BeamState *)calloc((size_t)beam_w, sizeof(BeamState));
    int32_t nb = 1;
    beam[0].seq = (int64_t *)malloc(8);
    beam[0].seq[0] = 0;
    beam[0].len = 1;
    beam[0].cov_r = 0;

    int32_t max_cands_per_state = 14;
    int32_t max_next = beam_w * max_cands_per_state + 4;
    BeamState *next_b = (BeamState *)calloc((size_t)max_next, sizeof(BeamState));

    for (int32_t st = 1; st < steps; st++) {
        int32_t nn = 0;
        for (int32_t bi = 0; bi < nb; bi++) {
            DG g; dg_init(&g, nat_only, (size_t)(st * 6 + 64));
            for (int32_t i = 0; i < beam[bi].len; i++) dg_place(&g, beam[bi].seq[i]);

            /* Gather closest legal sources */
            int64_t cands[64]; int32_t nc = 0;
            int64_t lim = (g.max_p > -g.min_p ? g.max_p : -g.min_p) + 80;
            if (lim < 40) lim = 40;
            if (lim > 5000) lim = 5000;
            for (int64_t r = 0; r <= lim && nc < max_cands_per_state; r++) {
                int64_t tries[2] = {r, -r};
                int nt = (nat_only || r == 0) ? 1 : 2;
                for (int k = 0; k < nt && nc < max_cands_per_state; k++) {
                    int64_t c = tries[k];
                    if (!dg_placed(&g, c) && dg_indeg(&g, c) == 0) cands[nc++] = c;
                }
            }
            for (int32_t ci = 0; ci < nc; ci++) {
                DG g2; dg_init(&g2, nat_only, (size_t)(st * 6 + 64));
                for (int32_t i = 0; i < beam[bi].len; i++) dg_place(&g2, beam[bi].seq[i]);
                dg_place(&g2, cands[ci]);
                int ok = use_d2 ? dg_is_acyclic_d2(&g2, 256) : dg_is_acyclic_d1(&g2);
                if (ok) {
                    int32_t cr = compute_covered_r(&g2);
                    int64_t rem = (!nat_only && dg_placed(&g2, cr + 1)) ? -(cr + 1) : (cr + 1);
                    int32_t tanc = dg_anc(&g2, rem);
                    /* Also sum ancestor cones of next 3 uncovered targets! */
                    int32_t sum_anc = tanc;
                    for (int32_t dr = 1; dr <= 3; dr++) {
                        int64_t u1 = cr + 1 + dr;
                        if (!dg_placed(&g2, u1)) sum_anc += dg_anc(&g2, u1);
                        if (!nat_only && !dg_placed(&g2, -u1)) sum_anc += dg_anc(&g2, -u1);
                    }
                    int64_t mabs = (g2.max_p > -g2.min_p) ? g2.max_p : -g2.min_p;
                    /* Higher score = better! Reward covered_r, penalize Hydra anc cones & hull explosion */
                    double sc = 200.0 * cr - 3.0 * tanc - 0.5 * sum_anc - 0.08 * (double)mabs - 0.05 * g2.ncore;
                    next_b[nn].seq = (int64_t *)malloc((size_t)(st + 1) * 8);
                    memcpy(next_b[nn].seq, beam[bi].seq, (size_t)st * 8);
                    next_b[nn].seq[st] = cands[ci];
                    next_b[nn].len = st + 1;
                    next_b[nn].cov_r = cr;
                    next_b[nn].target_anc = tanc;
                    next_b[nn].core_sz = g2.ncore;
                    next_b[nn].score = sc;
                    nn++;
                }
                dg_free(&g2);
            }
            dg_free(&g);
        }
        if (nn == 0) {
            printf("  BEAM EXTINCT at step %d!\n", st + 1);
            break;
        }
        /* Sort next_b descending by score */
        for (int32_t gap = nn / 2; gap > 0; gap /= 2)
            for (int32_t i = gap; i < nn; i++) {
                BeamState tmp = next_b[i]; int32_t j = i;
                while (j >= gap && next_b[j - gap].score < tmp.score) { next_b[j] = next_b[j - gap]; j -= gap; }
                next_b[j] = tmp;
            }
        /* Deduplicate identical final covered sets? Keep top beam_w distinct by (cov_r, last 2 elements, target_anc) */
        for (int32_t i = 0; i < nb; i++) free(beam[i].seq);
        nb = 0;
        for (int32_t i = 0; i < nn && nb < beam_w; i++) {
            int dup = 0;
            for (int32_t j = 0; j < nb; j++) {
                if (beam[j].cov_r == next_b[i].cov_r && beam[j].target_anc == next_b[i].target_anc &&
                    beam[j].seq[st] == next_b[i].seq[st] && beam[j].core_sz == next_b[i].core_sz) {
                    dup = 1; break;
                }
            }
            if (!dup) {
                beam[nb++] = next_b[i];
                next_b[i].seq = NULL;
            }
        }
        for (int32_t i = 0; i < nn; i++) free(next_b[i].seq);

        if ((st + 1) % 10 == 0 || st + 1 == steps) {
            int32_t best_r = -1, best_idx = 0;
            for (int32_t i = 0; i < nb; i++) if (beam[i].cov_r > best_r) { best_r = beam[i].cov_r; best_idx = i; }
            int64_t ma = 0;
            for (int32_t i = 0; i < beam[best_idx].len; i++) {
                int64_t a = beam[best_idx].seq[i]; if (a < 0) a = -a; if (a > ma) ma = a;
            }
            printf("  step=%3d best_cov_r=%3d T/r=%5.2f t_anc=%4d core=%4d max_abs=%4lld beam=%d\n",
                   st + 1, best_r, best_r > 0 ? (double)(st + 1) / best_r : 0.0,
                   beam[best_idx].target_anc, beam[best_idx].core_sz, (long long)ma, nb);
            fflush(stdout);
        }
    }
    if (nb > 0) {
        int32_t best_idx = 0;
        for (int32_t i = 1; i < nb; i++) if (beam[i].cov_r > beam[best_idx].cov_r) best_idx = i;
        printf("  BEST_SEQ (len=%d, cov_r=%d):", beam[best_idx].len, beam[best_idx].cov_r);
        int lim = beam[best_idx].len < 40 ? beam[best_idx].len : 40;
        for (int32_t i = 0; i < lim; i++) printf(" %lld", (long long)beam[best_idx].seq[i]);
        printf("\n");
    }
    for (int32_t i = 0; i < nb; i++) free(beam[i].seq);
    free(beam); free(next_b);
}

/* ---------- Test 3C: Multi-Scale Surjectivity Game G_195^can ----------
 * Builder must satisfy multi-scale cover bound: for EVERY r in [1..R_goal],
 * T(r) <= floor(c * r) + b, staying inside bounding box [-M, M] with D^(1) or D^(2) acyclicity!
 * Checks exact UNSAT (Spoiler wins!) vs SAT (Builder survives!). */
static uint64_t g_vis = 0, g_p_cyc = 0, g_p_d2 = 0, g_p_rank = 0;
static int g_found_sol = 0;
static int64_t g_sol[256];
static int32_t g_sol_len = 0;

static int game_dfs(const int64_t *seq, int32_t n, int32_t R_goal, int32_t M_box,
                    double c_mult, int32_t b_off, int use_d2, uint64_t cap) {
    if (g_found_sol || g_vis >= cap) return g_found_sol;
    g_vis++;

    DG g; dg_init(&g, 0, 256);
    for (int32_t i = 0; i < n; i++) dg_place(&g, seq[i]);

    /* Check multi-scale rank deadlines: for every r = 1..R_goal, let deadline(r) = floor(c*r)+b.
     * Count how many elements of [-r, r] are STILL unplaced; if n + unplaced > deadline(r), PRUNE!
     * EVEN BETTER (Ancestor-Cone Rank Bound!): for each unplaced v in [-r, r],
     * f^{-1}(v) >= n + |Anc(v)|, so n + 1 + |Anc(v)| <= deadline(r) MUST hold! */
    int all_goal = 1;
    for (int32_t r = 1; r <= R_goal; r++) {
        int32_t dl = (int32_t)floor(c_mult * r) + b_off;
        int32_t uncov = 0;
        for (int64_t v = -r; v <= r; v++) {
            if (!dg_placed(&g, v)) {
                uncov++;
                if (r == R_goal) all_goal = 0;
                int32_t a = dg_anc(&g, v);
                if (n + 1 + a > dl) { g_p_rank++; dg_free(&g); return 0; }
            }
        }
        if (n + uncov > dl) { g_p_rank++; dg_free(&g); return 0; }
    }
    if (all_goal) {
        g_found_sol = 1;
        g_sol_len = n;
        for (int32_t i = 0; i < n; i++) g_sol[i] = seq[i];
        dg_free(&g);
        return 1;
    }

    /* Prioritize legal sources closest to 0 (helps meet tight deadlines) */
    int64_t cands[128]; int32_t nc = 0;
    for (int64_t rad = 0; rad <= M_box && nc < 128; rad++) {
        int64_t tries[2] = {rad, -rad};
        for (int k = 0; k < 2; k++) {
            if (rad == 0 && k == 1) continue;
            int64_t x = tries[k];
            if (n == 0 && x < 0) continue; /* negation symmetry */
            if (!dg_placed(&g, x) && dg_indeg(&g, x) == 0) cands[nc++] = x;
        }
    }

    int64_t next_seq[256];
    for (int32_t i = 0; i < n; i++) next_seq[i] = seq[i];

    for (int32_t i = 0; i < nc; i++) {
        DG g2; dg_init(&g2, 0, 256);
        for (int32_t j = 0; j < n; j++) dg_place(&g2, seq[j]);
        dg_place(&g2, cands[i]);
        if (!dg_is_acyclic_d1(&g2)) { g_p_cyc++; dg_free(&g2); continue; }
        if (use_d2 && !dg_is_acyclic_d2(&g2, 128)) { g_p_d2++; dg_free(&g2); continue; }
        dg_free(&g2);

        next_seq[n] = cands[i];
        if (game_dfs(next_seq, n + 1, R_goal, M_box, c_mult, b_off, use_d2, cap)) {
            dg_free(&g);
            return 1;
        }
        if (g_vis >= cap) break;
    }
    dg_free(&g);
    return 0;
}

static void cmd_game(void) {
    printf("=== MULTI-SCALE SURJECTIVITY GAME G_195^can (T(r) <= floor(c*r)+b for ALL r<=R) ===\n");
    double cs[] = {2.5, 3.0, 3.5, 4.0};
    for (int ci = 0; ci < 4; ci++) {
        double c = cs[ci];
        for (int32_t R = 3; R <= 7; R++) {
            int32_t M = R * 3;
            g_vis = 0; g_p_cyc = 0; g_p_d2 = 0; g_p_rank = 0; g_found_sol = 0;
            int64_t empty[1] = {0};
            game_dfs(empty, 0, R, M, c, 2, 1, 80000);
            printf("c=%.1f b=2 R=%d M=%2d -> %s (nodes=%6llu p_cyc=%5llu p_d2=%5llu p_rank=%6llu)",
                   c, R, M,
                   g_found_sol ? "BUILDER_WINS" : (g_vis < 80000 ? "SPOILER_WINS!" : "CAP_HIT"),
                   (unsigned long long)g_vis, (unsigned long long)g_p_cyc,
                   (unsigned long long)g_p_d2, (unsigned long long)g_p_rank);
            if (g_found_sol) {
                printf(" len=%d:", g_sol_len);
                for (int i = 0; i < g_sol_len && i < 20; i++) printf(" %lld", (long long)g_sol[i]);
            }
            printf("\n");
            fflush(stdout);
            if (!g_found_sol && g_vis < 80000) break; /* proven Spoiler win at this R! */
        }
    }
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "Usage: beam_and_game <halo2|beam|game>\n"); return 1; }
    if (strcmp(argv[1], "halo2") == 0) {
        cmd_halo_2adic();
    } else if (strcmp(argv[1], "beam") == 0) {
        int32_t steps = (argc >= 3) ? atoi(argv[2]) : 80;
        int32_t width = (argc >= 4) ? atoi(argv[3]) : 20;
        cmd_beam(1, 0, steps, width);
        cmd_beam(0, 0, steps, width);
        cmd_beam(1, 1, steps > 50 ? 50 : steps, width > 12 ? 12 : width);
        cmd_beam(0, 1, steps > 50 ? 50 : steps, width > 12 ? 12 : width);
    } else if (strcmp(argv[1], "game") == 0) {
        cmd_game();
    }
    return 0;
}
