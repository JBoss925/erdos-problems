/*
 * digraph_engine.c
 * High-speed incremental Forced-Precedence Digraph D(P_n) engine for Erdos Problem #195.
 *
 * Mathematical model (100% exact):
 *   Prefix P_n = (p_0, ..., p_{n-1}) of distinct integers; U_n = Z \ P_n.
 *   For every ordered pair a <_{P_n} b (i.e. pos(a) < pos(b)):
 *     u = 3b - 2a, v = 2b - a.
 *     If u in U_n and v in U_n, then (u -> v) is a directed edge in D(P_n).
 *   Note: (a, b) -> (3b - 2a, 2b - a) is a bijection on Z^2 (inverse: b = 2v - u, a = 3v - 2u),
 *   so every edge in D(P_n) has a unique witness pair (a, b) and no duplicate edges exist!
 *
 * Exact Theorems implemented:
 *   1. Closed-3-AP Prefix Law <=> every step places a source (in_deg == 0) of D(P_n).
 *   2. Convex-Hull Cycle Localization Theorem: every directed cycle in D(P_n) lies strictly
 *      inside (min(P_n), max(P_n)) \cap U_n.
 *   3. Exact shortest cycle & Perron-Frobenius witness extraction.
 *   4. Exact ancestor-cone sizes |Anc_{D(P_n)}(v)| and nilpotency index k(P_n).
 *   5. Higher-order D^(2)(P_n) closure (1-in-P_n hyperedge propagation).
 *
 * Build (MSVC x64):
 *   cl /nologo /O2 /openmp digraph_engine.c /Fe:digraph_engine.exe
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

#ifdef _OPENMP
#include <omp.h>
#endif

/* ---------- Fast PRNG (xoshiro256**) ---------- */
typedef struct {
    uint64_t s[4];
} Rng;

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_seed(Rng *r, uint64_t seed) {
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&seed);
}

static inline uint64_t rotl(const uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static inline uint64_t rng_next(Rng *r) {
    const uint64_t result = rotl(r->s[1] * 5, 7) * 9;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0];
    r->s[3] ^= r->s[1];
    r->s[1] ^= r->s[2];
    r->s[0] ^= r->s[3];
    r->s[2] ^= t;
    r->s[3] = rotl(r->s[3], 45);
    return result;
}

static inline uint64_t rng_bound(Rng *r, uint64_t bound) {
    return rng_next(r) % bound;
}

/* ---------- Hash map int64 -> int32 ---------- */
typedef struct {
    int64_t *keys;
    int32_t *vals;
    uint8_t *used;
    size_t cap;   /* power of 2 */
    size_t count;
} IntMap;

static inline uint64_t hash_i64(int64_t k) {
    uint64_t x = (uint64_t)k;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static void imap_init(IntMap *m, size_t init_cap) {
    size_t c = 64;
    while (c < init_cap) c <<= 1;
    m->cap = c;
    m->count = 0;
    m->keys = (int64_t *)malloc(c * sizeof(int64_t));
    m->vals = (int32_t *)malloc(c * sizeof(int32_t));
    m->used = (uint8_t *)calloc(c, sizeof(uint8_t));
}

static void imap_free(IntMap *m) {
    free(m->keys);
    free(m->vals);
    free(m->used);
    m->keys = NULL; m->vals = NULL; m->used = NULL;
    m->cap = 0; m->count = 0;
}

static void imap_clear(IntMap *m) {
    memset(m->used, 0, m->cap * sizeof(uint8_t));
    m->count = 0;
}

static void imap_grow(IntMap *m) {
    size_t old_cap = m->cap;
    int64_t *ok = m->keys;
    int32_t *ov = m->vals;
    uint8_t *ou = m->used;
    size_t new_cap = old_cap << 1;
    m->cap = new_cap;
    m->keys = (int64_t *)malloc(new_cap * sizeof(int64_t));
    m->vals = (int32_t *)malloc(new_cap * sizeof(int32_t));
    m->used = (uint8_t *)calloc(new_cap, sizeof(uint8_t));
    size_t mask = new_cap - 1;
    for (size_t i = 0; i < old_cap; i++) {
        if (ou[i]) {
            size_t idx = (size_t)hash_i64(ok[i]) & mask;
            while (m->used[idx]) idx = (idx + 1) & mask;
            m->used[idx] = 1;
            m->keys[idx] = ok[i];
            m->vals[idx] = ov[i];
        }
    }
    free(ok); free(ov); free(ou);
}

static inline int32_t imap_get(const IntMap *m, int64_t key) {
    size_t mask = m->cap - 1;
    size_t idx = (size_t)hash_i64(key) & mask;
    while (m->used[idx]) {
        if (m->keys[idx] == key) return m->vals[idx];
        idx = (idx + 1) & mask;
    }
    return -1;
}

static inline void imap_put(IntMap *m, int64_t key, int32_t val) {
    if ((m->count + 1) * 10 >= m->cap * 7) imap_grow(m);
    size_t mask = m->cap - 1;
    size_t idx = (size_t)hash_i64(key) & mask;
    while (m->used[idx]) {
        if (m->keys[idx] == key) { m->vals[idx] = val; return; }
        idx = (idx + 1) & mask;
    }
    m->used[idx] = 1;
    m->keys[idx] = key;
    m->vals[idx] = val;
    m->count++;
}

/* ---------- Dynamic Adjacency List ---------- */
typedef struct {
    int32_t *data;
    int32_t len;
    int32_t cap;
} Vec32;

static inline void vec_push(Vec32 *v, int32_t x) {
    if (v->len == v->cap) {
        int32_t nc = v->cap ? (v->cap << 1) : 4;
        v->data = (int32_t *)realloc(v->data, (size_t)nc * sizeof(int32_t));
        v->cap = nc;
    }
    v->data[v->len++] = x;
}

/* ---------- Digraph D(P_n) State ---------- */
typedef struct {
    int64_t val;
    int32_t place_time; /* -1 if in U_n, else 0..n-1 */
    int32_t in_deg;     /* active incoming edges from U_n */
    int32_t out_deg;    /* active outgoing edges to U_n */
    Vec32 out_edges;    /* target vids (some may become placed; filter by place_time == -1) */
    Vec32 in_edges;     /* source vids (some may become placed; filter by place_time == -1) */
} Vertex;

typedef struct {
    IntMap val_to_vid;
    Vertex *verts;
    int32_t n_verts;
    int32_t cap_verts;

    int64_t *placed;
    int32_t *placed_vid;
    int32_t n_placed;
    int32_t cap_placed;

    int64_t min_placed;
    int64_t max_placed;

    int64_t total_active_edges;
    int64_t hull_active_edges;   /* edges with both endpoints in (min_placed, max_placed) */
    int64_t pincer_2cycles;      /* number of active 2-cycles {u, v} */

    /* Compact list of unplaced vertices that have (in_deg > 0 || out_deg > 0) and are in-use,
     * plus compact 1-core list (in_deg > 0 && out_deg > 0) for O(core) cycle checks! */
    int32_t *core_verts;
    int32_t n_core;
    int32_t cap_core;
    uint8_t *in_core_flag;

    /* Reusable scratch buffers for fast cycle/anc queries */
    int32_t *scratch_in;
    int32_t *scratch_q;
    int32_t *scratch_mark;
    int32_t *scratch_dist;
    int32_t *scratch_parent;
    int32_t scratch_cap;
    int32_t mark_epoch;
} Digraph;

static void dg_ensure_scratch(Digraph *g, int32_t need) {
    if (need <= g->scratch_cap) return;
    int32_t nc = g->scratch_cap ? g->scratch_cap : 1024;
    while (nc < need) nc <<= 1;
    g->scratch_in     = (int32_t *)realloc(g->scratch_in, (size_t)nc * sizeof(int32_t));
    g->scratch_q      = (int32_t *)realloc(g->scratch_q, (size_t)nc * sizeof(int32_t));
    g->scratch_mark   = (int32_t *)realloc(g->scratch_mark, (size_t)nc * sizeof(int32_t));
    g->scratch_dist   = (int32_t *)realloc(g->scratch_dist, (size_t)nc * sizeof(int32_t));
    g->scratch_parent = (int32_t *)realloc(g->scratch_parent, (size_t)nc * sizeof(int32_t));
    memset(g->scratch_mark + g->scratch_cap, 0, (size_t)(nc - g->scratch_cap) * sizeof(int32_t));
    g->scratch_cap = nc;
}

static void dg_init(Digraph *g, size_t init_verts) {
    memset(g, 0, sizeof(Digraph));
    imap_init(&g->val_to_vid, init_verts * 2);
    g->cap_verts = (int32_t)(init_verts > 256 ? init_verts : 256);
    g->verts = (Vertex *)calloc((size_t)g->cap_verts, sizeof(Vertex));
    g->in_core_flag = (uint8_t *)calloc((size_t)g->cap_verts, sizeof(uint8_t));
    g->cap_core = 1024;
    g->core_verts = (int32_t *)malloc((size_t)g->cap_core * sizeof(int32_t));
    g->n_core = 0;
    g->cap_placed = 1024;
    g->placed = (int64_t *)malloc((size_t)g->cap_placed * sizeof(int64_t));
    g->placed_vid = (int32_t *)malloc((size_t)g->cap_placed * sizeof(int32_t));
    g->min_placed = INT64_MAX;
    g->max_placed = INT64_MIN;
    dg_ensure_scratch(g, g->cap_verts);
}

static void dg_free(Digraph *g) {
    for (int32_t i = 0; i < g->n_verts; i++) {
        free(g->verts[i].out_edges.data);
        free(g->verts[i].in_edges.data);
    }
    free(g->verts);
    free(g->in_core_flag);
    free(g->core_verts);
    free(g->placed);
    free(g->placed_vid);
    imap_free(&g->val_to_vid);
    free(g->scratch_in);
    free(g->scratch_q);
    free(g->scratch_mark);
    free(g->scratch_dist);
    free(g->scratch_parent);
    memset(g, 0, sizeof(Digraph));
}

static inline int32_t dg_get_or_create(Digraph *g, int64_t val) {
    int32_t vid = imap_get(&g->val_to_vid, val);
    if (vid >= 0) return vid;
    if (g->n_verts == g->cap_verts) {
        int32_t nc = g->cap_verts << 1;
        g->verts = (Vertex *)realloc(g->verts, (size_t)nc * sizeof(Vertex));
        memset(g->verts + g->cap_verts, 0, (size_t)(nc - g->cap_verts) * sizeof(Vertex));
        g->in_core_flag = (uint8_t *)realloc(g->in_core_flag, (size_t)nc * sizeof(uint8_t));
        memset(g->in_core_flag + g->cap_verts, 0, (size_t)(nc - g->cap_verts) * sizeof(uint8_t));
        g->cap_verts = nc;
    }
    vid = g->n_verts++;
    g->verts[vid].val = val;
    g->verts[vid].place_time = -1;
    g->verts[vid].in_deg = 0;
    g->verts[vid].out_deg = 0;
    imap_put(&g->val_to_vid, val, vid);
    return vid;
}

static inline int dg_is_placed(const Digraph *g, int64_t val) {
    int32_t vid = imap_get(&g->val_to_vid, val);
    return (vid >= 0 && g->verts[vid].place_time >= 0);
}

static inline int32_t dg_in_deg_val(const Digraph *g, int64_t val) {
    int32_t vid = imap_get(&g->val_to_vid, val);
    if (vid < 0) return 0;
    return g->verts[vid].in_deg;
}

/* Check O(1) whether reverse edge v -> u exists in D(P_n):
 * Reverse edge v -> u has witness a' = 3u - 2v, b' = 2u - v with pos(a') < pos(b'). */
static inline int dg_has_edge_vals(const Digraph *g, int64_t u, int64_t v) {
    if (dg_is_placed(g, u) || dg_is_placed(g, v)) return 0;
    int64_t a = 3 * v - 2 * u;
    int64_t b = 2 * v - u;
    int32_t va = imap_get(&g->val_to_vid, a);
    if (va < 0 || g->verts[va].place_time < 0) return 0;
    int32_t vb = imap_get(&g->val_to_vid, b);
    if (vb < 0 || g->verts[vb].place_time < 0) return 0;
    return g->verts[va].place_time < g->verts[vb].place_time;
}

static inline void dg_maybe_add_core(Digraph *g, int32_t vid) {
    if (!g->in_core_flag[vid] && g->verts[vid].place_time < 0 &&
        g->verts[vid].in_deg > 0 && g->verts[vid].out_deg > 0) {
        g->in_core_flag[vid] = 1;
        if (g->n_core == g->cap_core) {
            g->cap_core <<= 1;
            g->core_verts = (int32_t *)realloc(g->core_verts, (size_t)g->cap_core * sizeof(int32_t));
        }
        g->core_verts[g->n_core++] = vid;
    }
}

/* Place integer x into P_n -> P_{n+1}.
 * Updates active edges, degrees, and pincer_2cycles exactly!
 * Note: does NOT require in_deg(x) == 0 (for raw random percolation tests). */
static void dg_place(Digraph *g, int64_t x) {
    int32_t xvid = dg_get_or_create(g, x);
    if (g->verts[xvid].place_time >= 0) return; /* already placed */

    int32_t t = g->n_placed;
    if (g->n_placed == g->cap_placed) {
        g->cap_placed <<= 1;
        g->placed = (int64_t *)realloc(g->placed, (size_t)g->cap_placed * sizeof(int64_t));
        g->placed_vid = (int32_t *)realloc(g->placed_vid, (size_t)g->cap_placed * sizeof(int32_t));
    }

    /* Before marking x placed, remove incident active edges of x and update pincer count */
    Vertex *xv = &g->verts[xvid];
    for (int32_t i = 0; i < xv->out_edges.len; i++) {
        int32_t yvid = xv->out_edges.data[i];
        if (g->verts[yvid].place_time < 0) {
            /* Check if reverse edge y -> x was active (a pincer 2-cycle destroyed) */
            if (dg_has_edge_vals(g, g->verts[yvid].val, x)) {
                g->pincer_2cycles--;
            }
            g->verts[yvid].in_deg--;
            g->total_active_edges--;
        }
    }
    for (int32_t i = 0; i < xv->in_edges.len; i++) {
        int32_t uvid = xv->in_edges.data[i];
        if (g->verts[uvid].place_time < 0) {
            /* Reverse pincer already subtracted above if x -> u existed */
            g->verts[uvid].out_deg--;
            g->total_active_edges--;
        }
    }
    xv->in_deg = 0;
    xv->out_deg = 0;

    xv->place_time = t;
    g->placed[t] = x;
    g->placed_vid[t] = xvid;
    g->n_placed++;
    if (x < g->min_placed) g->min_placed = x;
    if (x > g->max_placed) g->max_placed = x;

    /* Add new forced edges from all pairs (a, x) with a in P_n */
    for (int32_t i = 0; i < t; i++) {
        int64_t a = g->placed[i];
        int64_t v = 2 * x - a;
        int64_t u = 3 * x - 2 * a;
        if (!dg_is_placed(g, u) && !dg_is_placed(g, v)) {
            int32_t uvid = dg_get_or_create(g, u);
            int32_t vvid = dg_get_or_create(g, v);
            vec_push(&g->verts[uvid].out_edges, vvid);
            vec_push(&g->verts[vvid].in_edges, uvid);
            g->verts[uvid].out_deg++;
            g->verts[vvid].in_deg++;
            dg_maybe_add_core(g, uvid);
            dg_maybe_add_core(g, vvid);
            g->total_active_edges++;
            if (dg_has_edge_vals(g, v, u)) {
                g->pincer_2cycles++;
            }
        }
    }
}

/* ---------- Exact Acyclicity Check via Convex-Hull Localization + 1-Core Kahn ----------
 * By our Convex-Hull Cycle Localization Theorem, every directed cycle in D(P_n) lies
 * strictly inside (min_placed, max_placed) \cap U_n AND has in_deg > 0, out_deg > 0!
 * Returns 1 if acyclic, 0 if a cycle exists.
 * Also optionally outputs:
 *   *out_core_verts: number of unplaced vertices in (L, R) with in_deg > 0 && out_deg > 0
 *   *out_hull_edges: number of active edges with both endpoints in (L, R)
 */
static int dg_is_acyclic(Digraph *g, int32_t *out_core_verts, int64_t *out_hull_edges) {
    if (g->pincer_2cycles > 0) {
        if (out_core_verts) *out_core_verts = -1;
        if (out_hull_edges) *out_hull_edges = -1;
        return 0;
    }
    if (g->n_placed < 3) {
        if (out_core_verts) *out_core_verts = 0;
        if (out_hull_edges) *out_hull_edges = 0;
        return 1;
    }
    dg_ensure_scratch(g, g->n_verts);
    int64_t L = g->min_placed;
    int64_t R = g->max_placed;
    int32_t epoch = ++g->mark_epoch;

    /* Collect candidate vertices strictly inside (L, R) from compact core_verts! */
    int32_t n_cand = 0;
    int32_t write_idx = 0;
    for (int32_t ci = 0; ci < g->n_core; ci++) {
        int32_t i = g->core_verts[ci];
        Vertex *v = &g->verts[i];
        if (v->place_time < 0 && v->in_deg > 0 && v->out_deg > 0) {
            g->core_verts[write_idx++] = i;
            if (v->val > L && v->val < R) {
                g->scratch_mark[i] = epoch;
                g->scratch_in[i] = 0;
                n_cand++;
            }
        } else {
            g->in_core_flag[i] = 0;
        }
    }
    g->n_core = write_idx;
    if (n_cand == 0) {
        if (out_core_verts) *out_core_verts = 0;
        if (out_hull_edges) *out_hull_edges = 0;
        return 1;
    }

    int64_t hull_e = 0;
    /* Compute induced in-degrees within candidate set */
    for (int32_t ci = 0; ci < g->n_core; ci++) {
        int32_t i = g->core_verts[ci];
        if (g->scratch_mark[i] != epoch) continue;
        Vertex *v = &g->verts[i];
        for (int32_t j = 0; j < v->out_edges.len; j++) {
            int32_t to = v->out_edges.data[j];
            if (g->scratch_mark[to] == epoch) {
                g->scratch_in[to]++;
                hull_e++;
            }
        }
    }

    int32_t qh = 0, qt = 0;
    for (int32_t ci = 0; ci < g->n_core; ci++) {
        int32_t i = g->core_verts[ci];
        if (g->scratch_mark[i] == epoch && g->scratch_in[i] == 0) {
            g->scratch_q[qt++] = i;
        }
    }

    while (qh < qt) {
        int32_t u = g->scratch_q[qh++];
        Vertex *uv = &g->verts[u];
        for (int32_t j = 0; j < uv->out_edges.len; j++) {
            int32_t to = uv->out_edges.data[j];
            if (g->scratch_mark[to] == epoch) {
                if (--g->scratch_in[to] == 0) {
                    g->scratch_q[qt++] = to;
                }
            }
        }
    }

    if (out_core_verts) *out_core_verts = n_cand;
    if (out_hull_edges) *out_hull_edges = hull_e;
    return (qt == n_cand);
}

/* Fast lookahead: would placing candidate source x keep D(P_{n+1}) acyclic?
 * Does NOT permanently mutate g (simulates vertex removal of x + added edges (3x-2a)->(2x-a)).
 * Precondition: D(P_n) is currently acyclic and x is unplaced. */
static int dg_would_stay_acyclic(Digraph *g, int64_t x) {
    /* First, O(n) instant Pincer 2-cycle check! */
    int64_t L = (x < g->min_placed) ? x : g->min_placed;
    int64_t R = (x > g->max_placed) ? x : g->max_placed;
    int32_t n = g->n_placed;

    /* Collect new edges (u -> v) that lie inside (L, R) and neither u nor v is placed or x */
    typedef struct { int32_t u; int32_t v; } EdgePair;
    EdgePair *new_e = (EdgePair *)malloc((size_t)(n + 1) * sizeof(EdgePair));
    int32_t n_new = 0;

    int32_t xvid = imap_get(&g->val_to_vid, x);

    for (int32_t i = 0; i < n; i++) {
        int64_t a = g->placed[i];
        int64_t v = 2 * x - a;
        int64_t u = 3 * x - 2 * a;
        if (u == x || v == x) continue;
        if (u <= L || u >= R || v <= L || v >= R) continue;
        if (dg_is_placed(g, u) || dg_is_placed(g, v)) continue;
        /* Instant Pincer 2-cycle check against existing P_n */
        if (dg_has_edge_vals(g, v, u)) {
            free(new_e);
            return 0;
        }
        /* Check if reverse pair could also be newly created? No: a' = 3u-2v = 5x-4a, b'=2u-v=4x-3a;
         * since b' != x (as a != x), reverse edge cannot be created at this same step! */
        int32_t uvid = imap_get(&g->val_to_vid, u);
        int32_t vvid = imap_get(&g->val_to_vid, v);
        /* For a cycle involving new edge u -> v, u must have an incoming edge and v must have an outgoing edge
         * (either existing or new). Keep all new edges inside (L, R) whose endpoints exist or might chain! */
        if (uvid < 0) uvid = dg_get_or_create(g, u);
        if (vvid < 0) vvid = dg_get_or_create(g, v);
        new_e[n_new].u = uvid;
        new_e[n_new].v = vvid;
        n_new++;
    }

    if (n_new == 0) {
        free(new_e);
        return 1;
    }

    /* Quick cycle test using ONLY compact core_verts + new_e endpoints!
     * Any vertex in a cycle MUST either be in existing core_verts (in_deg>0 && out_deg>0)
     * OR be an endpoint of a new edge in new_e! Wait: what if a vertex had in_deg>0, out_deg==0
     * and gets a NEW outgoing edge (so it's an endpoint u of new_e!), OR had in_deg==0, out_deg>0
     * and gets a NEW incoming edge (so it's an endpoint v of new_e!)?
     * BOTH cases are endpoints of new_e! So core_verts UNION endpoints(new_e) is 100% COMPLETE! */
    dg_ensure_scratch(g, g->n_verts);
    int32_t epoch = ++g->mark_epoch;
    int32_t *cand_list = (int32_t *)malloc((size_t)(g->n_core + 2 * n_new + 4) * sizeof(int32_t));
    int32_t n_cand = 0;

    int32_t write_idx = 0;
    for (int32_t ci = 0; ci < g->n_core; ci++) {
        int32_t i = g->core_verts[ci];
        Vertex *v = &g->verts[i];
        if (v->place_time < 0 && v->in_deg > 0 && v->out_deg > 0) {
            g->core_verts[write_idx++] = i;
            if (i != xvid && v->val > L && v->val < R) {
                g->scratch_mark[i] = epoch;
                g->scratch_in[i] = 0;
                cand_list[n_cand++] = i;
            }
        } else {
            g->in_core_flag[i] = 0;
        }
    }
    g->n_core = write_idx;

    for (int32_t i = 0; i < n_new; i++) {
        int32_t u = new_e[i].u, v = new_e[i].v;
        if (g->scratch_mark[u] != epoch) { g->scratch_mark[u] = epoch; g->scratch_in[u] = 0; cand_list[n_cand++] = u; }
        if (g->scratch_mark[v] != epoch) { g->scratch_mark[v] = epoch; g->scratch_in[v] = 0; cand_list[n_cand++] = v; }
    }

    /* Count induced in-degrees over cand_list only! */
    for (int32_t ci = 0; ci < n_cand; ci++) {
        int32_t i = cand_list[ci];
        Vertex *v = &g->verts[i];
        for (int32_t j = 0; j < v->out_edges.len; j++) {
            int32_t to = v->out_edges.data[j];
            if (g->scratch_mark[to] == epoch) {
                g->scratch_in[to]++;
            }
        }
    }
    /* Add temporary out-edges for new_e into vertex lists (pop them right after!) */
    for (int32_t i = 0; i < n_new; i++) {
        vec_push(&g->verts[new_e[i].u].out_edges, new_e[i].v);
        g->scratch_in[new_e[i].v]++;
    }

    int32_t qh = 0, qt = 0;
    for (int32_t ci = 0; ci < n_cand; ci++) {
        int32_t i = cand_list[ci];
        if (g->scratch_in[i] == 0) {
            g->scratch_q[qt++] = i;
        }
    }

    while (qh < qt) {
        int32_t u = g->scratch_q[qh++];
        Vertex *uv = &g->verts[u];
        for (int32_t j = 0; j < uv->out_edges.len; j++) {
            int32_t to = uv->out_edges.data[j];
            if (g->scratch_mark[to] == epoch) {
                if (--g->scratch_in[to] == 0) {
                    g->scratch_q[qt++] = to;
                }
            }
        }
    }

    /* Pop temporary edges */
    for (int32_t i = n_new - 1; i >= 0; i--) {
        g->verts[new_e[i].u].out_edges.len--;
    }

    free(cand_list);
    free(new_e);
    return (qt == n_cand);
}

/* Extract the EXACT shortest directed cycle in D(P_n).
 * Returns cycle length L (0 if acyclic), writes vertex values into cycle_out[0..L-1]
 * such that cycle_out[i] -> cycle_out[(i+1)%L] is an edge in D(P_n). */
static int32_t dg_find_shortest_cycle(Digraph *g, int64_t *cycle_out, int32_t max_out) {
    dg_ensure_scratch(g, g->n_verts);
    int64_t L = g->min_placed;
    int64_t R = g->max_placed;

    /* First find vertices that survive Kahn (non-zero remaining in-degree -> contain all cycles) */
    int32_t epoch = ++g->mark_epoch;
    int32_t n_cand = 0;
    for (int32_t i = 0; i < g->n_verts; i++) {
        Vertex *v = &g->verts[i];
        if (v->place_time < 0 && v->in_deg > 0 && v->out_deg > 0 && v->val > L && v->val < R) {
            g->scratch_mark[i] = epoch;
            g->scratch_in[i] = 0;
            n_cand++;
        }
    }
    if (n_cand == 0) return 0;

    for (int32_t i = 0; i < g->n_verts; i++) {
        if (g->scratch_mark[i] != epoch) continue;
        Vertex *v = &g->verts[i];
        for (int32_t j = 0; j < v->out_edges.len; j++) {
            int32_t to = v->out_edges.data[j];
            if (g->scratch_mark[to] == epoch) g->scratch_in[to]++;
        }
    }
    int32_t qh = 0, qt = 0;
    for (int32_t i = 0; i < g->n_verts; i++) {
        if (g->scratch_mark[i] == epoch && g->scratch_in[i] == 0) g->scratch_q[qt++] = i;
    }
    while (qh < qt) {
        int32_t u = g->scratch_q[qh++];
        Vertex *uv = &g->verts[u];
        for (int32_t j = 0; j < uv->out_edges.len; j++) {
            int32_t to = uv->out_edges.data[j];
            if (g->scratch_mark[to] == epoch && --g->scratch_in[to] == 0) {
                g->scratch_q[qt++] = to;
            }
        }
    }
    if (qt == n_cand) return 0; /* acyclic */

    /* Collect vertices still with scratch_in > 0 */
    int32_t *rem = (int32_t *)malloc((size_t)(n_cand - qt) * sizeof(int32_t));
    int32_t n_rem = 0;
    int32_t core_epoch = ++g->mark_epoch;
    for (int32_t i = 0; i < g->n_verts; i++) {
        if (g->scratch_mark[i] == epoch && g->scratch_in[i] > 0) {
            rem[n_rem++] = i;
            g->scratch_mark[i] = core_epoch;
        }
    }

    int32_t best_len = INT32_MAX;
    int32_t *best_path = (int32_t *)malloc((size_t)(n_rem + 2) * sizeof(int32_t));

    /* BFS from each surviving vertex s to find shortest path back to s */
    int32_t *vis = (int32_t *)calloc((size_t)g->n_verts, sizeof(int32_t));
    int32_t vis_id = 0;

    for (int32_t idx = 0; idx < n_rem; idx++) {
        int32_t s = rem[idx];
        vis_id++;
        qh = 0; qt = 0;
        Vertex *sv = &g->verts[s];
        for (int32_t j = 0; j < sv->out_edges.len; j++) {
            int32_t to = sv->out_edges.data[j];
            if (g->scratch_mark[to] != core_epoch) continue;
            if (vis[to] == vis_id) continue;
            vis[to] = vis_id;
            g->scratch_dist[to] = 1;
            g->scratch_parent[to] = s;
            g->scratch_q[qt++] = to;
        }
        int found = 0;
        while (qh < qt && !found) {
            int32_t u = g->scratch_q[qh++];
            int32_t du = g->scratch_dist[u];
            if (du + 1 >= best_len) break;
            Vertex *uv = &g->verts[u];
            for (int32_t j = 0; j < uv->out_edges.len; j++) {
                int32_t to = uv->out_edges.data[j];
                if (to == s) {
                    best_len = du + 1;
                    /* Reconstruct path s -> ... -> u -> s */
                    int32_t cur = u;
                    for (int32_t k = best_len - 1; k >= 1; k--) {
                        best_path[k] = cur;
                        cur = g->scratch_parent[cur];
                    }
                    best_path[0] = s;
                    found = 1;
                    break;
                }
                if (g->scratch_mark[to] == core_epoch && vis[to] != vis_id) {
                    vis[to] = vis_id;
                    g->scratch_dist[to] = du + 1;
                    g->scratch_parent[to] = u;
                    g->scratch_q[qt++] = to;
                }
            }
        }
        if (best_len == 2) break;
    }

    int32_t ret = (best_len == INT32_MAX) ? 0 : best_len;
    if (ret > 0 && cycle_out) {
        int32_t lim = (ret < max_out) ? ret : max_out;
        for (int32_t i = 0; i < lim; i++) cycle_out[i] = g->verts[best_path[i]].val;
    }
    free(vis);
    free(best_path);
    free(rem);
    return ret;
}

/* ---------- Exact Ancestor Cone |Anc(v)| and Mandatory Sources S(v) ----------
 * Reverse BFS from target vertex val.
 * Returns number of STRICT ancestors in U_n (does not include val itself).
 * Writes source ancestors (in_deg == 0) into sources_out[0..*n_sources-1] if non-NULL. */
static int32_t dg_ancestor_cone(Digraph *g, int64_t target_val,
                                int64_t *sources_out, int32_t max_sources, int32_t *n_sources_out) {
    if (n_sources_out) *n_sources_out = 0;
    int32_t tvid = imap_get(&g->val_to_vid, target_val);
    if (tvid < 0) {
        /* Unplaced vertex with no incident edges -> it IS a source itself! */
        if (sources_out && max_sources > 0) {
            sources_out[0] = target_val;
            if (n_sources_out) *n_sources_out = 1;
        }
        return 0;
    }
    if (g->verts[tvid].place_time >= 0) return 0;
    if (g->verts[tvid].in_deg == 0) {
        if (sources_out && max_sources > 0) {
            sources_out[0] = target_val;
            if (n_sources_out) *n_sources_out = 1;
        }
        return 0;
    }

    dg_ensure_scratch(g, g->n_verts);
    int32_t epoch = ++g->mark_epoch;
    int32_t qh = 0, qt = 0;
    g->scratch_mark[tvid] = epoch;
    g->scratch_q[qt++] = tvid;

    int32_t n_src = 0;
    while (qh < qt) {
        int32_t v = g->scratch_q[qh++];
        Vertex *vv = &g->verts[v];
        if (vv->in_deg == 0 && v != tvid) {
            if (sources_out && n_src < max_sources) sources_out[n_src] = vv->val;
            n_src++;
            continue;
        }
        for (int32_t j = 0; j < vv->in_edges.len; j++) {
            int32_t u = vv->in_edges.data[j];
            if (g->verts[u].place_time < 0 && g->scratch_mark[u] != epoch) {
                g->scratch_mark[u] = epoch;
                g->scratch_q[qt++] = u;
            }
        }
    }
    if (n_sources_out) *n_sources_out = n_src;
    return qt - 1; /* strict ancestors */
}

/* ---------- Nilpotency Index (Longest Directed Path + 1) on Acyclic D(P_n) ---------- */
static int32_t dg_nilpotency_index(Digraph *g) {
    dg_ensure_scratch(g, g->n_verts);
    int32_t epoch = ++g->mark_epoch;
    int32_t n_act = 0;
    for (int32_t i = 0; i < g->n_verts; i++) {
        Vertex *v = &g->verts[i];
        if (v->place_time < 0 && (v->in_deg > 0 || v->out_deg > 0)) {
            g->scratch_mark[i] = epoch;
            g->scratch_in[i] = v->in_deg;
            g->scratch_dist[i] = 0;
            n_act++;
        }
    }
    if (n_act == 0) return 1;

    int32_t qh = 0, qt = 0;
    for (int32_t i = 0; i < g->n_verts; i++) {
        if (g->scratch_mark[i] == epoch && g->scratch_in[i] == 0) {
            g->scratch_q[qt++] = i;
        }
    }
    int32_t max_d = 0;
    while (qh < qt) {
        int32_t u = g->scratch_q[qh++];
        int32_t du = g->scratch_dist[u];
        if (du > max_d) max_d = du;
        Vertex *uv = &g->verts[u];
        for (int32_t j = 0; j < uv->out_edges.len; j++) {
            int32_t to = uv->out_edges.data[j];
            if (g->scratch_mark[to] == epoch) {
                if (du + 1 > g->scratch_dist[to]) g->scratch_dist[to] = du + 1;
                if (--g->scratch_in[to] == 0) g->scratch_q[qt++] = to;
            }
        }
    }
    if (qt < n_act) return -1; /* cycle! */
    return max_d + 1;
}

/* ---------- Exact Brute-Force Monotone 4-AP Verifier ---------- */
static int verify_no_4ap(const int64_t *seq, int32_t n) {
    IntMap pos;
    imap_init(&pos, (size_t)n * 2 + 16);
    for (int32_t i = 0; i < n; i++) {
        if (imap_get(&pos, seq[i]) >= 0) {
            fprintf(stderr, "ERROR: duplicate value %lld at pos %d!\n", (long long)seq[i], i);
            imap_free(&pos);
            return 0;
        }
        imap_put(&pos, seq[i], i);
    }
    for (int32_t i = 0; i < n; i++) {
        int64_t a = seq[i];
        for (int32_t j = i + 1; j < n; j++) {
            int64_t b = seq[j];
            int64_t c = 2 * b - a;
            int32_t pc = imap_get(&pos, c);
            if (pc > j) {
                int64_t d = 3 * b - 2 * a;
                int32_t pd = imap_get(&pos, d);
                if (pd > pc) {
                    fprintf(stderr, "ERROR: monotone 4-AP (%lld,%lld,%lld,%lld) at (%d,%d,%d,%d)!\n",
                            (long long)a, (long long)b, (long long)c, (long long)d, i, j, pc, pd);
                    imap_free(&pos);
                    return 0;
                }
            }
        }
    }
    imap_free(&pos);
    return 1;
}

/* ---------- Higher-Order D^(2)(P_n) Hyperedge Propagation Check ----------
 * Given acyclic D(P_n), consider all active vertices in window [-W, W] \cap U_n
 * (or all vertices with edges in D(P_n) inside (L, R)).
 * Whenever u ->* v is forced (reachability in current derived digraph) and:
 *   Rule 1: a = 2u - v in P_n and w = 2v - u in U_n => a < u <* v forbids v < w, so ADD w -> v!
 *   Rule 2: a = 3u - 2v in P_n and w = 2u - v in U_n => a < w, u <* v forbids w < u, so ADD u -> w!
 * Wait: check Rule 2 carefully!
 *   4-AP is (a, w, u, v) with step d = v - u:
 *     w = u - d = 2u - v, a = u - 2d = 3u - 2v.
 *   If a in P_n and u <* v, then we CANNOT have w < u (else a < w < u < v is monotone 4-AP),
 *   so we MUST have u < w, i.e. ADD EDGE u -> w!
 * Check Rule 1 carefully!
 *   4-AP is (a, u, v, w) with step d = v - u:
 *     a = u - d = 2u - v, w = v + d = 2v - u.
 *   If a in P_n and u <* v, then we CANNOT have v < w (else a < u < v < w is monotone 4-AP),
 *   so we MUST have w < v, i.e. ADD EDGE w -> v!
 * Repeat until fixpoint or cycle! Returns 1 if D^(2) stays acyclic, 0 if D^(2) finds a cycle!
 * Outputs *out_derived_edges = number of derived edges added. */
static int dg_check_d2_closure(Digraph *g, int32_t max_nodes, int32_t *out_derived_edges) {
    if (out_derived_edges) *out_derived_edges = 0;
    if (!dg_is_acyclic(g, NULL, NULL)) return 0;

    /* Collect all active unplaced vertices in [L, R] (or all active unplaced up to max_nodes) */
    int64_t L = g->min_placed, R = g->max_placed;
    int32_t *nodes = (int32_t *)malloc((size_t)(g->n_verts + 1) * sizeof(int32_t));
    int32_t *vid_to_local = (int32_t *)malloc((size_t)(g->n_verts + 1) * sizeof(int32_t));
    for (int32_t i = 0; i < g->n_verts; i++) vid_to_local[i] = -1;

    int32_t N = 0;
    for (int32_t i = 0; i < g->n_verts; i++) {
        Vertex *v = &g->verts[i];
        if (v->place_time < 0 && (v->in_deg > 0 || v->out_deg > 0) && v->val > L && v->val < R) {
            if (N < max_nodes) {
                vid_to_local[i] = N;
                nodes[N++] = i;
            }
        }
    }
    if (N == 0) { free(nodes); free(vid_to_local); return 1; }

    /* Bitset reachability matrix R[u][v] (N x W64) */
    int32_t W64 = (N + 63) / 64;
    uint64_t *adj   = (uint64_t *)calloc((size_t)N * W64, sizeof(uint64_t));
    uint64_t *reach = (uint64_t *)calloc((size_t)N * W64, sizeof(uint64_t));
    for (int32_t u = 0; u < N; u++) {
        Vertex *uv = &g->verts[nodes[u]];
        for (int32_t j = 0; j < uv->out_edges.len; j++) {
            int32_t vvid = uv->out_edges.data[j];
            if (vvid < g->n_verts && vid_to_local[vvid] >= 0) {
                int32_t v = vid_to_local[vvid];
                adj[(size_t)u * W64 + (v >> 6)] |= (1ULL << (v & 63));
            }
        }
    }

    int32_t derived = 0;
    int acyclic = 1;
    int changed = 1;
    while (changed) {
        changed = 0;
        /* Compute transitive closure via Floyd-Warshall bitset */
        memcpy(reach, adj, (size_t)N * W64 * sizeof(uint64_t));
        for (int32_t k = 0; k < N; k++) {
            uint64_t *rk = reach + (size_t)k * W64;
            int32_t kw = k >> 6;
            uint64_t km = 1ULL << (k & 63);
            for (int32_t i = 0; i < N; i++) {
                uint64_t *ri = reach + (size_t)i * W64;
                if (ri[kw] & km) {
                    for (int32_t w = 0; w < W64; w++) ri[w] |= rk[w];
                }
            }
        }
        /* Check diagonal for cycle */
        for (int32_t i = 0; i < N; i++) {
            if (reach[(size_t)i * W64 + (i >> 6)] & (1ULL << (i & 63))) {
                acyclic = 0;
                break;
            }
        }
        if (!acyclic) break;

        /* Apply Rule 1 and Rule 2 for every forced pair u <* v */
        for (int32_t u = 0; u < N; u++) {
            int64_t vu = g->verts[nodes[u]].val;
            uint64_t *ru = reach + (size_t)u * W64;
            for (int32_t ww = 0; ww < W64; ww++) {
                uint64_t bits = ru[ww];
                while (bits) {
                    unsigned long tz = 0;
                    uint64_t lsb = bits & (~bits + 1);
                    /* count trailing zeros portable */
                    uint64_t tmp = lsb;
                    while ((tmp & 1ULL) == 0) { tmp >>= 1; tz++; }
                    bits ^= lsb;
                    int32_t v = (ww << 6) + (int32_t)tz;
                    if (v >= N || v == u) continue;
                    int64_t vv = g->verts[nodes[v]].val;

                    /* Rule 1: a = 2*vu - vv in P_n, w = 2*vv - vu in local U_n => add w -> v */
                    int64_t a1 = 2 * vu - vv;
                    if (dg_is_placed(g, a1)) {
                        int64_t w1 = 2 * vv - vu;
                        int32_t wvid = imap_get(&g->val_to_vid, w1);
                        if (wvid >= 0 && wvid < g->n_verts && vid_to_local[wvid] >= 0) {
                            int32_t wl = vid_to_local[wvid];
                            uint64_t *aw = adj + (size_t)wl * W64;
                            if (!(aw[v >> 6] & (1ULL << (v & 63)))) {
                                aw[v >> 6] |= (1ULL << (v & 63));
                                derived++;
                                changed = 1;
                            }
                        }
                    }

                    /* Rule 2: a = 3*vu - 2*vv in P_n, w = 2*vu - vv in local U_n => add u -> w */
                    int64_t a2 = 3 * vu - 2 * vv;
                    if (dg_is_placed(g, a2)) {
                        int64_t w2 = 2 * vu - vv;
                        int32_t wvid = imap_get(&g->val_to_vid, w2);
                        if (wvid >= 0 && wvid < g->n_verts && vid_to_local[wvid] >= 0) {
                            int32_t wl = vid_to_local[wvid];
                            uint64_t *au = adj + (size_t)u * W64;
                            if (!(au[wl >> 6] & (1ULL << (wl & 63)))) {
                                au[wl >> 6] |= (1ULL << (wl & 63));
                                derived++;
                                changed = 1;
                            }
                        }
                    }
                }
            }
        }
    }

    if (out_derived_edges) *out_derived_edges = derived;
    free(adj); free(reach); free(nodes); free(vid_to_local);
    return acyclic;
}

/* ---------- Helper: Bit-reversed 2-adic and 3-adic keys ---------- */
static uint64_t key_2adic(int64_t x, int bits) {
    /* Map x into non-negative mod 2^bits, reverse bits (LSB becomes MSB -> 2-adic tree order!) */
    uint64_t u = (uint64_t)x;
    uint64_t r = 0;
    for (int i = 0; i < bits; i++) {
        r = (r << 1) | (u & 1ULL);
        u >>= 1;
    }
    return r;
}

static uint64_t key_3adic(int64_t x, int trits) {
    /* LSB-first balanced/unsigned base-3 key */
    uint64_t p3 = 1;
    for (int i = 0; i < trits; i++) p3 *= 3;
    int64_t m = x % (int64_t)p3;
    if (m < 0) m += (int64_t)p3;
    uint64_t u = (uint64_t)m;
    uint64_t r = 0;
    for (int i = 0; i < trits; i++) {
        r = r * 3 + (u % 3);
        u /= 3;
    }
    return r;
}

/* ---------- Experiment 1A: Percolation Sweep on [-R, R] ---------- */
typedef struct {
    int32_t n_cycle;       /* first n with cycle, or 2R+2 if survived */
    int32_t n_pincer;      /* first n with pincer 2-cycle, or 2R+2 if none */
    int32_t first_cyc_len; /* shortest cycle length at n_cycle (0 if survived) */
    int32_t n_deadlock;    /* for source-peeling: when no legal source remains */
    int64_t active_edges_at_cyc;
    int64_t hull_edges_at_cyc;
    int32_t core_verts_at_cyc;
} PercolTrial;

static PercolTrial run_percol_trial(int32_t R, const char *mode, uint64_t seed) {
    PercolTrial res;
    int32_t M = 2 * R + 1;
    res.n_cycle = M + 1;
    res.n_pincer = M + 1;
    res.first_cyc_len = 0;
    res.n_deadlock = M + 1;
    res.active_edges_at_cyc = 0;
    res.hull_edges_at_cyc = 0;
    res.core_verts_at_cyc = 0;

    Rng rng;
    rng_seed(&rng, seed);

    Digraph g;
    dg_init(&g, (size_t)M * 4);

    if (strcmp(mode, "random_raw") == 0 ||
        strcmp(mode, "2adic_full") == 0 ||
        strcmp(mode, "3adic_full") == 0 ||
        strcmp(mode, "2adic_shell") == 0 ||
        strcmp(mode, "3adic_shell") == 0) {

        int64_t *order = (int64_t *)malloc((size_t)M * sizeof(int64_t));
        for (int32_t i = 0; i < M; i++) order[i] = (int64_t)(i - R);

        if (strcmp(mode, "random_raw") == 0) {
            for (int32_t i = M - 1; i > 0; i--) {
                int32_t j = (int32_t)rng_bound(&rng, (uint64_t)(i + 1));
                int64_t tmp = order[i]; order[i] = order[j]; order[j] = tmp;
            }
        } else if (strcmp(mode, "2adic_full") == 0) {
            /* Sort by (key_2adic, value) with random flip bits per depth! */
            uint64_t mask = rng_next(&rng);
            typedef struct { uint64_t k; int64_t v; } KV;
            KV *arr = (KV *)malloc((size_t)M * sizeof(KV));
            for (int32_t i = 0; i < M; i++) {
                arr[i].v = order[i];
                arr[i].k = key_2adic(order[i], 20) ^ (mask & ((1ULL << 20) - 1));
            }
            /* Simple shell/insertion or qsort */
            for (int32_t gap = M / 2; gap > 0; gap /= 2)
                for (int32_t i = gap; i < M; i++) {
                    KV tmp = arr[i]; int32_t j = i;
                    while (j >= gap && arr[j - gap].k > tmp.k) { arr[j] = arr[j - gap]; j -= gap; }
                    arr[j] = tmp;
                }
            for (int32_t i = 0; i < M; i++) order[i] = arr[i].v;
            free(arr);
        } else if (strcmp(mode, "3adic_full") == 0) {
            typedef struct { uint64_t k; int64_t v; } KV;
            KV *arr = (KV *)malloc((size_t)M * sizeof(KV));
            for (int32_t i = 0; i < M; i++) {
                arr[i].v = order[i];
                arr[i].k = key_3adic(order[i], 12);
            }
            for (int32_t gap = M / 2; gap > 0; gap /= 2)
                for (int32_t i = gap; i < M; i++) {
                    KV tmp = arr[i]; int32_t j = i;
                    while (j >= gap && arr[j - gap].k > tmp.k) { arr[j] = arr[j - gap]; j -= gap; }
                    arr[j] = tmp;
                }
            for (int32_t i = 0; i < M; i++) order[i] = arr[i].v;
            free(arr);
        } else if (strcmp(mode, "2adic_shell") == 0 || strcmp(mode, "3adic_shell") == 0) {
            /* Dyadic shells S_0={0}, S_k={2^{k-1} <= |x| < 2^k}, sorted by 2-adic or 3-adic inside each shell */
            int is3 = (mode[0] == '3');
            typedef struct { int32_t sh; uint64_t k; int64_t v; } SKV;
            SKV *arr = (SKV *)malloc((size_t)M * sizeof(SKV));
            for (int32_t i = 0; i < M; i++) {
                int64_t v = order[i];
                int64_t av = v < 0 ? -v : v;
                int32_t sh = 0;
                int64_t p = 1;
                while (av >= p) { sh++; p <<= 1; }
                arr[i].sh = sh;
                arr[i].k = is3 ? key_3adic(v, 12) : key_2adic(v, 20);
                arr[i].v = v;
            }
            for (int32_t gap = M / 2; gap > 0; gap /= 2)
                for (int32_t i = gap; i < M; i++) {
                    SKV tmp = arr[i]; int32_t j = i;
                    while (j >= gap && (arr[j - gap].sh > tmp.sh ||
                           (arr[j - gap].sh == tmp.sh && arr[j - gap].k > tmp.k))) {
                        arr[j] = arr[j - gap]; j -= gap;
                    }
                    arr[j] = tmp;
                }
            for (int32_t i = 0; i < M; i++) order[i] = arr[i].v;
            free(arr);
        }

        for (int32_t step = 0; step < M; step++) {
            dg_place(&g, order[step]);
            if (g.pincer_2cycles > 0 && res.n_pincer > M) {
                res.n_pincer = step + 1;
            }
            if (res.n_cycle > M) {
                int32_t cv = 0; int64_t he = 0;
                if (!dg_is_acyclic(&g, &cv, &he)) {
                    res.n_cycle = step + 1;
                    res.first_cyc_len = dg_find_shortest_cycle(&g, NULL, 0);
                    res.active_edges_at_cyc = g.total_active_edges;
                    res.hull_edges_at_cyc = he;
                    res.core_verts_at_cyc = cv;
                    if (res.n_pincer <= M) break; /* have both */
                }
            } else if (res.n_pincer <= M) {
                break;
            }
        }
        free(order);
    } else if (strcmp(mode, "random_source") == 0 ||
               strcmp(mode, "random_acyclic_source") == 0 ||
               strcmp(mode, "greedy_min_abs") == 0) {
        int require_acyclic = (strcmp(mode, "random_acyclic_source") == 0);
        int min_abs_mode = (strcmp(mode, "greedy_min_abs") == 0);

        int64_t *cands = (int64_t *)malloc((size_t)M * sizeof(int64_t));
        for (int32_t step = 0; step < M; step++) {
            int32_t nc = 0;
            for (int64_t x = -R; x <= R; x++) {
                if (!dg_is_placed(&g, x) && dg_in_deg_val(&g, x) == 0) {
                    cands[nc++] = x;
                }
            }
            if (nc == 0) {
                res.n_deadlock = step;
                break;
            }
            int64_t chosen = 0;
            int found = 0;
            if (min_abs_mode) {
                int64_t best_a = INT64_MAX;
                for (int32_t i = 0; i < nc; i++) {
                    int64_t av = cands[i] < 0 ? -cands[i] : cands[i];
                    if (av < best_a || (av == best_a && cands[i] > chosen)) {
                        best_a = av; chosen = cands[i]; found = 1;
                    }
                }
            } else if (!require_acyclic) {
                chosen = cands[rng_bound(&rng, (uint64_t)nc)];
                found = 1;
            } else {
                /* Shuffle cands and pick first that keeps D(P_{n+1}) acyclic */
                for (int32_t i = nc - 1; i > 0; i--) {
                    int32_t j = (int32_t)rng_bound(&rng, (uint64_t)(i + 1));
                    int64_t tmp = cands[i]; cands[i] = cands[j]; cands[j] = tmp;
                }
                for (int32_t i = 0; i < nc; i++) {
                    if (dg_would_stay_acyclic(&g, cands[i])) {
                        chosen = cands[i];
                        found = 1;
                        break;
                    }
                }
            }
            if (!found) {
                res.n_deadlock = step;
                break;
            }
            dg_place(&g, chosen);
            if (g.pincer_2cycles > 0 && res.n_pincer > M) res.n_pincer = step + 1;
            if (!require_acyclic && res.n_cycle > M) {
                int32_t cv = 0; int64_t he = 0;
                if (!dg_is_acyclic(&g, &cv, &he)) {
                    res.n_cycle = step + 1;
                    res.first_cyc_len = dg_find_shortest_cycle(&g, NULL, 0);
                    res.active_edges_at_cyc = g.total_active_edges;
                    res.hull_edges_at_cyc = he;
                    res.core_verts_at_cyc = cv;
                    break;
                }
            }
        }
        free(cands);
    }

    dg_free(&g);
    return res;
}

static void cmd_percolation(int argc, char **argv) {
    int32_t Rs[] = {50, 100, 200, 500, 1000};
    int nR = 5;
    int trials_small = 100;
    int trials_large = 30;
    if (argc >= 3) trials_small = atoi(argv[2]);
    if (argc >= 4) trials_large = atoi(argv[3]);

    const char *modes[] = {
        "random_raw",
        "random_source",
        "random_acyclic_source",
        "greedy_min_abs",
        "2adic_full",
        "2adic_shell",
        "3adic_full",
        "3adic_shell"
    };
    int n_modes = 8;

    printf("mode,R,trials,survive_pct,mean_n_cyc,std_n_cyc,mean_theta_cyc,n_cyc_over_sqrtR,"
           "mean_n_pincer,mean_cyc_len,pct_len2,pct_len3,pct_len4plus,mean_deadlock,mean_edges_at_cyc\n");
    fflush(stdout);

    for (int m = 0; m < n_modes; m++) {
        for (int ri = 0; ri < nR; ri++) {
            int32_t R = Rs[ri];
            int T = (R <= 200) ? trials_small : ((R <= 500) ? (trials_large * 2) : trials_large);
            /* Cap random_acyclic_source at R<=500 or smaller T for R=1000 */
            if (strcmp(modes[m], "random_acyclic_source") == 0 && R >= 500) T = (R == 500) ? 10 : 4;
            if ((strcmp(modes[m], "greedy_min_abs") == 0 ||
                 strcmp(modes[m], "3adic_full") == 0 ||
                 strcmp(modes[m], "2adic_shell") == 0 ||
                 strcmp(modes[m], "3adic_shell") == 0) && T > 1) {
                T = 1; /* deterministic */
            }
            PercolTrial *out = (PercolTrial *)malloc((size_t)T * sizeof(PercolTrial));

            int t;
            #pragma omp parallel for schedule(dynamic)
            for (t = 0; t < T; t++) {
                uint64_t seed = (uint64_t)(m + 1) * 1000003ULL + (uint64_t)R * 9176ULL + (uint64_t)t * 1315423911ULL;
                out[t] = run_percol_trial(R, modes[m], seed);
            }

            int32_t M = 2 * R + 1;
            int n_surv = 0, n_cyc = 0, n_pin = 0, n_dl = 0;
            int c2 = 0, c3 = 0, c4p = 0;
            double sum_nc = 0, sum_nc2 = 0, sum_np = 0, sum_cl = 0, sum_dl = 0, sum_e = 0;
            for (int t = 0; t < T; t++) {
                if (out[t].n_cycle > M && out[t].n_deadlock > M) n_surv++;
                if (out[t].n_cycle <= M) {
                    n_cyc++;
                    sum_nc += out[t].n_cycle;
                    sum_nc2 += (double)out[t].n_cycle * out[t].n_cycle;
                    sum_cl += out[t].first_cyc_len;
                    sum_e += (double)out[t].active_edges_at_cyc;
                    if (out[t].first_cyc_len == 2) c2++;
                    else if (out[t].first_cyc_len == 3) c3++;
                    else if (out[t].first_cyc_len >= 4) c4p++;
                }
                if (out[t].n_pincer <= M) { n_pin++; sum_np += out[t].n_pincer; }
                if (out[t].n_deadlock <= M) { n_dl++; sum_dl += out[t].n_deadlock; }
            }
            double mean_nc = n_cyc ? (sum_nc / n_cyc) : (double)M;
            double var_nc = n_cyc ? (sum_nc2 / n_cyc - mean_nc * mean_nc) : 0.0;
            double std_nc = var_nc > 0 ? sqrt(var_nc) : 0.0;
            double mean_np = n_pin ? (sum_np / n_pin) : -1.0;
            double mean_cl = n_cyc ? (sum_cl / n_cyc) : 0.0;
            double mean_dl = n_dl ? (sum_dl / n_dl) : -1.0;
            double mean_e  = n_cyc ? (sum_e / n_cyc) : 0.0;

            printf("%s,%d,%d,%.1f,%.2f,%.2f,%.5f,%.3f,%.2f,%.2f,%.1f,%.1f,%.1f,%.2f,%.1f\n",
                   modes[m], R, T, 100.0 * n_surv / T,
                   mean_nc, std_nc, mean_nc / M, mean_nc / sqrt((double)R),
                   mean_np, mean_cl,
                   n_cyc ? 100.0 * c2 / n_cyc : 0.0,
                   n_cyc ? 100.0 * c3 / n_cyc : 0.0,
                   n_cyc ? 100.0 * c4p / n_cyc : 0.0,
                   mean_dl, mean_e);
            fflush(stdout);
            free(out);
        }
    }
}

/* ---------- Experiment 1B: Smart Acyclic Growth on Z (Constructive Moonshot!) ----------
 * Strategies:
 *   dpsp_min_abs      : target = smallest unplaced |v|. Compute mandatory sources S(target).
 *                       Pick s in S(target) keeping D(P_{n+1}) acyclic minimizing |s|.
 *                       If none in S(target) is cycle-free, try CYCLE PRE-DEFUSAL!
 *   dpsp_min_newedges : same, but among cycle-free s in S(target) minimize new hull edges!
 *   dpsp_max_abs      : among cycle-free s in S(target), pick LARGEST |s| (peel outer halo first!).
 *   dpsp_min_outdeg   : among cycle-free s in S(target), pick s minimizing (out_deg(s), |s|), or MAX out_deg (unlock most)!
 *   dpsp_max_outdeg   : peel source unlocking the MOST edges (largest out_deg)!
 *   dpsp_2adic_bias   : prefer sources by 2-adic valuation / alternating parity!
 *   dpsp_3adic_bias   : prefer sources by 3-adic valuation / mod-3!
 *   dpsp_random       : random cycle-free mandatory source!
 *
 * Cycle Pre-Defusal (when EVERY mandatory source s in S(target) would close a cycle):
 *   Take s in S(target). Find a newly added edge (u -> v) from placing s that lies in the hull
 *   (specifically one participating in a cycle or reverse path!). Placing u (or v) FIRST eliminates
 *   that edge! So push u (or its mandatory source!) onto a priority stack and peel it instead!
 */
static int64_t find_smallest_unplaced(const Digraph *g, int32_t *cur_r) {
    while (1) {
        int32_t r = *cur_r;
        if (r == 0) {
            if (!dg_is_placed(g, 0)) return 0;
            (*cur_r)++;
            continue;
        }
        if (!dg_is_placed(g, r)) return r;
        if (!dg_is_placed(g, -r)) return -r;
        (*cur_r)++;
    }
}

/* Score candidate s for strategy */
static double score_candidate(Digraph *g, int64_t s, const char *strat, Rng *rng) {
    int64_t av = s < 0 ? -s : s;
    int32_t svid = imap_get(&g->val_to_vid, s);
    int32_t odeg = (svid >= 0) ? g->verts[svid].out_deg : 0;

    if (strcmp(strat, "dpsp_min_abs") == 0) {
        return (double)av + (s < 0 ? 0.1 : 0.0);
    }
    if (strcmp(strat, "dpsp_max_abs") == 0) {
        return -(double)av;
    }
    if (strcmp(strat, "dpsp_max_outdeg") == 0) {
        return -(double)odeg * 100000.0 + (double)av;
    }
    if (strcmp(strat, "dpsp_min_newedges") == 0) {
        /* Count how many new hull edges placing s would create */
        int64_t L = (s < g->min_placed) ? s : g->min_placed;
        int64_t R = (s > g->max_placed) ? s : g->max_placed;
        int32_t new_h = 0;
        for (int32_t i = 0; i < g->n_placed; i++) {
            int64_t a = g->placed[i];
            int64_t v = 2 * s - a;
            int64_t u = 3 * s - 2 * a;
            if (u > L && u < R && v > L && v < R && !dg_is_placed(g, u) && !dg_is_placed(g, v)) {
                new_h++;
            }
        }
        return (double)new_h * 1000.0 + (double)av * 0.01 - (double)odeg * 5.0;
    }
    if (strcmp(strat, "dpsp_2adic_bias") == 0) {
        /* Prefer higher 2-adic valuation (evens before odds) */
        int v2 = 0;
        if (s == 0) v2 = 30;
        else { uint64_t u = (uint64_t)(s < 0 ? -s : s); while ((u & 1ULL) == 0) { v2++; u >>= 1; } }
        return -(double)v2 * 100000.0 + (double)av;
    }
    if (strcmp(strat, "dpsp_3adic_bias") == 0) {
        int m3 = (int)(((s % 3) + 3) % 3);
        return (double)m3 * 100000.0 + (double)av;
    }
    if (strcmp(strat, "dpsp_random") == 0) {
        return (double)(rng_next(rng) & 0xFFFFFFFFULL);
    }
    return (double)av;
}

static void cmd_grow(int argc, char **argv) {
    const char *strat = (argc >= 3) ? argv[2] : "dpsp_min_abs";
    int32_t target_R  = (argc >= 4) ? atoi(argv[3]) : 200;
    int32_t max_steps = (argc >= 5) ? atoi(argv[4]) : 50000;
    uint64_t seed     = (argc >= 6) ? (uint64_t)atoll(argv[5]) : 42ULL;
    const char *dump_path = (argc >= 7) ? argv[6] : NULL;

    Rng rng;
    rng_seed(&rng, seed);

    Digraph g;
    dg_init(&g, (size_t)max_steps * 8);

    int32_t cur_r = 0;
    int32_t max_sources_buf = 65536;
    int64_t *src_buf = (int64_t *)malloc((size_t)max_sources_buf * sizeof(int64_t));

    int32_t predefusal_count = 0;
    int32_t deadlock = 0;
    int32_t max_anc_seen = 0;
    int64_t max_abs_placed = 0;

    printf("# grow strat=%s target_R=%d max_steps=%d seed=%llu\n",
           strat, target_R, max_steps, (unsigned long long)seed);
    printf("covered_r,n_steps,T_over_r,max_abs_placed,active_edges,max_anc_target,nilpot_idx,predefusals,d2_acyclic,d2_derived\n");
    fflush(stdout);

    int32_t next_report_r = 5;
    int32_t last_covered_r = -1;

    /* Priority stack of targets (for recursive cycle pre-defusal!) */
    int64_t target_stack[256];
    int32_t sp = 0;

    for (int32_t step = 0; step < max_steps; step++) {
        /* Advance cur_r over already-covered integers */
        int64_t main_target = find_smallest_unplaced(&g, &cur_r);
        int32_t covered_r = cur_r - 1;

        if (covered_r >= next_report_r && covered_r > last_covered_r) {
            last_covered_r = covered_r;
            int32_t nilp = dg_nilpotency_index(&g);
            int32_t d2_der = 0;
            int d2_ok = -1;
            if (covered_r <= 80 || (covered_r % 50 == 0 && g.n_placed <= 1500)) {
                d2_ok = dg_check_d2_closure(&g, 1024, &d2_der);
            }
            printf("%d,%d,%.4f,%lld,%lld,%d,%d,%d,%d,%d\n",
                   covered_r, g.n_placed,
                   covered_r > 0 ? (double)g.n_placed / covered_r : 0.0,
                   (long long)max_abs_placed,
                   (long long)g.total_active_edges,
                   max_anc_seen, nilp, predefusal_count, d2_ok, d2_der);
            fflush(stdout);
            if (covered_r < 50) next_report_r += 5;
            else if (covered_r < 200) next_report_r += 10;
            else next_report_r += 25;
        }
        if (covered_r >= target_R) break;

        /* Pop already-placed items from target_stack */
        while (sp > 0 && dg_is_placed(&g, target_stack[sp - 1])) sp--;

        int64_t cur_target = (sp > 0) ? target_stack[sp - 1] : main_target;

        int32_t n_src = 0;
        int32_t anc_sz = dg_ancestor_cone(&g, cur_target, src_buf, max_sources_buf, &n_src);
        if (anc_sz > max_anc_seen) max_anc_seen = anc_sz;

        /* Score & sort candidates FIRST, then break on the FIRST cycle-free candidate! */
        int64_t chosen = 0;
        int found = 0;
        int32_t eval_limit = (n_src < max_sources_buf) ? n_src : max_sources_buf;

        typedef struct { double sc; int64_t val; } ScoredCand;
        ScoredCand *sc_arr = (ScoredCand *)malloc((size_t)(eval_limit + 1) * sizeof(ScoredCand));
        for (int32_t i = 0; i < eval_limit; i++) {
            sc_arr[i].val = src_buf[i];
            sc_arr[i].sc = score_candidate(&g, src_buf[i], strat, &rng);
        }
        /* Shell sort by score ascending */
        for (int32_t gap = eval_limit / 2; gap > 0; gap /= 2) {
            for (int32_t i = gap; i < eval_limit; i++) {
                ScoredCand tmp = sc_arr[i]; int32_t j = i;
                while (j >= gap && sc_arr[j - gap].sc > tmp.sc) { sc_arr[j] = sc_arr[j - gap]; j -= gap; }
                sc_arr[j] = tmp;
            }
        }
        for (int32_t i = 0; i < eval_limit; i++) {
            if (dg_would_stay_acyclic(&g, sc_arr[i].val)) {
                chosen = sc_arr[i].val;
                found = 1;
                break;
            }
        }
        free(sc_arr);

        if (!found) {
            /* EVERY mandatory source in S(cur_target) closes a cycle!
             * Attempt Cycle Pre-Defusal: take s0 = src_buf[0], find a hull edge (u -> v)
             * that s0 would create and push u (or v) onto target_stack to kill that edge first! */
            int64_t s0 = src_buf[0];
            int64_t L = (s0 < g.min_placed) ? s0 : g.min_placed;
            int64_t R = (s0 > g.max_placed) ? s0 : g.max_placed;
            int64_t blocker = 0;
            int have_blocker = 0;

            /* First prioritize Pincer 2-cycle blockers! */
            for (int32_t i = 0; i < g.n_placed; i++) {
                int64_t a = g.placed[i];
                int64_t v = 2 * s0 - a;
                int64_t u = 3 * s0 - 2 * a;
                if (u != s0 && v != s0 && !dg_is_placed(&g, u) && !dg_is_placed(&g, v)) {
                    if (dg_has_edge_vals(&g, v, u)) {
                        /* Placing u or v kills the pincer edge! Pick one with smaller |.| */
                        blocker = ((u < 0 ? -u : u) <= (v < 0 ? -v : v)) ? u : v;
                        have_blocker = 1;
                        break;
                    }
                }
            }
            /* Otherwise pick any hull edge endpoint (u or v) created by s0 that is closest to 0 */
            if (!have_blocker) {
                int64_t best_b = INT64_MAX;
                for (int32_t i = 0; i < g.n_placed; i++) {
                    int64_t a = g.placed[i];
                    int64_t v = 2 * s0 - a;
                    int64_t u = 3 * s0 - 2 * a;
                    if (u > L && u < R && v > L && v < R &&
                        u != s0 && v != s0 && !dg_is_placed(&g, u) && !dg_is_placed(&g, v)) {
                        /* Only pick endpoints that have existing incident edges (participate in cycle) */
                        int32_t uvid = imap_get(&g.val_to_vid, u);
                        int32_t vvid = imap_get(&g.val_to_vid, v);
                        if (uvid >= 0 && vvid >= 0 && g.verts[uvid].in_deg > 0 && g.verts[vvid].out_deg > 0) {
                            int64_t au = u < 0 ? -u : u;
                            if (au < best_b) { best_b = au; blocker = u; have_blocker = 1; }
                        }
                    }
                }
            }

            /* Avoid infinite stack loop */
            int in_stack = 0;
            for (int32_t k = 0; k < sp; k++) if (target_stack[k] == blocker) in_stack = 1;

            if (have_blocker && !in_stack && sp < 250) {
                target_stack[sp++] = blocker;
                predefusal_count++;
                step--; /* didn't place yet, retry with blocker */
                continue;
            }

            /* Fallback: scan nearby [-2000, 2000] for ANY cycle-free source */
            int64_t scan_lim = (max_abs_placed < 50 ? 50 : max_abs_placed + 100);
            if (scan_lim > 4000) scan_lim = 4000;
            for (int64_t r = 0; r <= scan_lim && !found; r++) {
                int64_t tries[2] = {r, -r};
                for (int k = 0; k < 2; k++) {
                    int64_t cand = tries[k];
                    if (r == 0 && k == 1) continue;
                    if (!dg_is_placed(&g, cand) && dg_in_deg_val(&g, cand) == 0) {
                        if (dg_would_stay_acyclic(&g, cand)) {
                            chosen = cand;
                            found = 1;
                            predefusal_count++;
                            break;
                        }
                    }
                }
            }
            if (!found) {
                deadlock = 1;
                printf("# DEADLOCK at step=%d covered_r=%d target=%lld n_src=%d\n",
                       g.n_placed, cur_r - 1, (long long)cur_target, n_src);
                break;
            }
        }

        dg_place(&g, chosen);
        int64_t av = chosen < 0 ? -chosen : chosen;
        if (av > max_abs_placed) max_abs_placed = av;
        if (g.n_placed <= 30 || g.n_placed % 200 == 0) {
            fprintf(stderr, "  [step=%d] cov_r=%d target=%lld anc=%d nsrc=%d chosen=%lld max_abs=%lld core=%d predef=%d\n",
                    g.n_placed, cur_r - 1, (long long)cur_target, anc_sz, n_src,
                    (long long)chosen, (long long)max_abs_placed, g.n_core, predefusal_count);
            fflush(stderr);
        }
    }

    /* Final verification! */
    int ok_4ap = verify_no_4ap(g.placed, g.n_placed);
    int ok_acyc = dg_is_acyclic(&g, NULL, NULL);
    int32_t final_nilp = dg_nilpotency_index(&g);
    int32_t final_d2_der = 0;
    int final_d2 = (g.n_placed <= 3000) ? dg_check_d2_closure(&g, 2048, &final_d2_der) : -1;

    printf("# FINAL covered_r=%d n_placed=%d T_over_r=%.4f max_abs=%lld no_4ap=%d acyclic=%d "
           "nilpot=%d d2_acyclic=%d d2_derived=%d predefusals=%d deadlock=%d\n",
           cur_r - 1, g.n_placed,
           (cur_r > 1) ? (double)g.n_placed / (cur_r - 1) : 0.0,
           (long long)max_abs_placed, ok_4ap, ok_acyc, final_nilp,
           final_d2, final_d2_der, predefusal_count, deadlock);

    if (dump_path) {
        FILE *fp = fopen(dump_path, "w");
        if (fp) {
            for (int32_t i = 0; i < g.n_placed; i++) {
                fprintf(fp, "%lld\n", (long long)g.placed[i]);
            }
            fclose(fp);
        }
    }

    free(src_buf);
    dg_free(&g);
}

/* ---------- Experiment 2: Inspect Exact Minimal Cycle / Spectral Witness ---------- */
static void cmd_inspect_cycles(int argc, char **argv) {
    int32_t R = (argc >= 3) ? atoi(argv[2]) : 100;
    int32_t trials = (argc >= 4) ? atoi(argv[3]) : 200;
    const char *mode = (argc >= 5) ? argv[4] : "random_source";

    int32_t len_hist[32];
    memset(len_hist, 0, sizeof(len_hist));
    int printed_examples[8];
    memset(printed_examples, 0, sizeof(printed_examples));

    printf("# inspect_cycles mode=%s R=%d trials=%d\n", mode, R, trials);
    for (int32_t t = 0; t < trials; t++) {
        Rng rng;
        rng_seed(&rng, 99991ULL + (uint64_t)t * 2654435761ULL);
        Digraph g;
        int32_t M = 2 * R + 1;
        dg_init(&g, (size_t)M * 4);
        int64_t *cands = (int64_t *)malloc((size_t)M * sizeof(int64_t));

        for (int32_t step = 0; step < M; step++) {
            int32_t nc = 0;
            for (int64_t x = -R; x <= R; x++) {
                if (!dg_is_placed(&g, x)) {
                    if (strcmp(mode, "random_raw") == 0 || dg_in_deg_val(&g, x) == 0) {
                        cands[nc++] = x;
                    }
                }
            }
            if (nc == 0) break;
            int64_t chosen = cands[rng_bound(&rng, (uint64_t)nc)];
            dg_place(&g, chosen);

            if (!dg_is_acyclic(&g, NULL, NULL)) {
                int64_t cyc[32];
                int32_t clen = dg_find_shortest_cycle(&g, cyc, 32);
                int32_t bucket = (clen < 31) ? clen : 31;
                len_hist[bucket]++;
                if (clen >= 2 && clen <= 6 && !printed_examples[clen]) {
                    printed_examples[clen] = 1;
                    printf("EXAMPLE_CYCLE len=%d step=%d: ", clen, step + 1);
                    for (int32_t i = 0; i < clen; i++) {
                        int64_t u = cyc[i];
                        int64_t v = cyc[(i + 1) % clen];
                        int64_t a = 3 * v - 2 * u;
                        int64_t b = 2 * v - u;
                        int32_t pa = g.verts[imap_get(&g.val_to_vid, a)].place_time;
                        int32_t pb = g.verts[imap_get(&g.val_to_vid, b)].place_time;
                        printf("(%lld->%lld via %lld@%d<%lld@%d) ",
                               (long long)u, (long long)v,
                               (long long)a, pa, (long long)b, pb);
                    }
                    printf("\n");
                }
                break;
            }
        }
        free(cands);
        dg_free(&g);
    }

    printf("CYCLE_LEN_HISTOGRAM:");
    for (int i = 2; i < 32; i++) {
        if (len_hist[i] > 0) printf(" L%d=%d", i, len_hist[i]);
    }
    printf("\n");
}

/* ---------- Experiment 2B: Exact Minimax / Exhaustive Bounded-Box Search ----------
 * Can Builder cover [-r, r] inside bounding box [-M, M] while avoiding monotone 4-APs
 * AND keeping D(P_n) acyclic (plus optional D^(2) pruning)?
 * Tests small r = 2, 3, 4, 5, 6 and measures exact pruning factor of D(P_n) acyclicity! */
static uint64_t g_nodes_visited = 0;
static uint64_t g_pruned_cycle = 0;
static int32_t g_best_len = INT32_MAX;
static int64_t g_best_seq[256];

static int dfs_cover(Digraph *g, int32_t r_target, int32_t M_box, int use_cycle_prune,
                     int32_t max_len, uint64_t node_cap) {
    if (g_nodes_visited >= node_cap) return 0;
    g_nodes_visited++;

    /* Check if [-r_target, r_target] is fully covered */
    int all_cov = 1;
    int32_t uncov_cnt = 0;
    for (int64_t x = -r_target; x <= r_target; x++) {
        if (!dg_is_placed(g, x)) { all_cov = 0; uncov_cnt++; }
    }
    if (all_cov) {
        if (g->n_placed < g_best_len) {
            g_best_len = g->n_placed;
            for (int32_t i = 0; i < g->n_placed; i++) g_best_seq[i] = g->placed[i];
        }
        return 1;
    }
    if (g->n_placed + uncov_cnt >= g_best_len || g->n_placed + uncov_cnt > max_len) return 0;

    /* Symmetry breaking at step 0: can fix p_0 >= 0? Actually translation invariance is broken by [-r, r],
     * only negation symmetry x -> -x preserves [-r, r] and [-M, M]! */
    int64_t cands[256];
    int32_t nc = 0;
    for (int64_t rad = 0; rad <= M_box; rad++) {
        int64_t tries[2] = {rad, -rad};
        for (int k = 0; k < 2; k++) {
            if (rad == 0 && k == 1) continue;
            int64_t x = tries[k];
            if (g->n_placed == 0 && x < 0) continue; /* negation symmetry */
            if (!dg_is_placed(g, x) && dg_in_deg_val(g, x) == 0) {
                cands[nc++] = x;
            }
        }
    }

    for (int32_t i = 0; i < nc; i++) {
        int64_t x = cands[i];
        if (use_cycle_prune && !dg_would_stay_acyclic(g, x)) {
            g_pruned_cycle++;
            continue;
        }
        /* Save & restore via lightweight replay? Since max_len is small (<= 40), copy or undo! */
        /* For clean exactness, build child Digraph by replaying g.placed + x (tiny n <= 40 -> nanoseconds) */
        Digraph child;
        dg_init(&child, 256);
        for (int32_t j = 0; j < g->n_placed; j++) dg_place(&child, g->placed[j]);
        dg_place(&child, x);
        dfs_cover(&child, r_target, M_box, use_cycle_prune, max_len, node_cap);
        dg_free(&child);
        if (g_nodes_visited >= node_cap) break;
    }
    return (g_best_len <= max_len);
}

static void cmd_minimax(int argc, char **argv) {
    int32_t r_target = (argc >= 3) ? atoi(argv[2]) : 2;
    int32_t M_box    = (argc >= 4) ? atoi(argv[3]) : 6;
    int32_t max_len  = (argc >= 5) ? atoi(argv[4]) : 12;
    uint64_t cap     = (argc >= 6) ? (uint64_t)atoll(argv[5]) : 200000ULL;

    for (int prune = 0; prune <= 1; prune++) {
        g_nodes_visited = 0;
        g_pruned_cycle = 0;
        g_best_len = INT32_MAX;
        Digraph g;
        dg_init(&g, 256);
        dfs_cover(&g, r_target, M_box, prune, max_len, cap);
        dg_free(&g);
        printf("minimax r=%d M=%d max_len=%d cycle_prune=%d best_len=%d nodes=%llu pruned_cyc=%llu\n",
               r_target, M_box, max_len, prune,
               (g_best_len == INT32_MAX ? -1 : g_best_len),
               (unsigned long long)g_nodes_visited,
               (unsigned long long)g_pruned_cycle);
        if (prune == 1 && g_best_len <= max_len) {
            printf("BEST_SEQ:");
            for (int32_t i = 0; i < g_best_len; i++) printf(" %lld", (long long)g_best_seq[i]);
            printf("\n");
        }
    }
}

/* Fast O(n) Beck-style local threat potential delta for placing source x:
 * Measures change in sum_{v in [-W, W] \cap U} (1 + in_deg(v))^2 when placing x.
 * Negative delta = x UNBLOCKS more threats in [-W, W] than it creates! */
static double beck_delta(Digraph *g, int64_t x, int64_t W) {
    double delta = 0.0;
    int32_t xvid = imap_get(&g->val_to_vid, x);
    /* Removing x decreases in_deg of its out-neighbors inside [-W, W] */
    if (xvid >= 0) {
        Vertex *xv = &g->verts[xvid];
        for (int32_t i = 0; i < xv->out_edges.len; i++) {
            int32_t yv = xv->out_edges.data[i];
            if (g->verts[yv].place_time < 0) {
                int64_t val = g->verts[yv].val;
                if (val >= -W && val <= W) {
                    int32_t d = g->verts[yv].in_deg;
                    /* (d)^2 - (d+1)^2 = -(2d + 1) */
                    delta -= (double)(2 * d + 1);
                }
            }
        }
    }
    /* Adding edges (3x - 2a) -> (2x - a) increases in_deg of v = 2x - a if both u, v unplaced */
    for (int32_t i = 0; i < g->n_placed; i++) {
        int64_t a = g->placed[i];
        int64_t v = 2 * x - a;
        if (v < -W || v > W) continue;
        int64_t u = 3 * x - 2 * a;
        if (u == x || v == x) continue;
        if (!dg_is_placed(g, u) && !dg_is_placed(g, v)) {
            int32_t d = dg_in_deg_val(g, v);
            /* (d+2)^2 - (d+1)^2 = 2d + 3 */
            delta += (double)(2 * d + 3);
        }
    }
    return delta;
}

/* Direct (global source-peeling) & hybrid DPSP growth tournament!
 * Strategies starting with "direct_" scan globally closest legal cycle-free sources
 * instead of blindly chasing a single Hydra cone! */
static void cmd_grow_direct(int argc, char **argv) {
    const char *strat = (argc >= 3) ? argv[2] : "direct_min_abs";
    int32_t target_R  = (argc >= 4) ? atoi(argv[3]) : 200;
    int32_t max_steps = (argc >= 5) ? atoi(argv[4]) : 5000;
    uint64_t seed     = (argc >= 6) ? (uint64_t)atoll(argv[5]) : 42ULL;
    const char *dump_path = (argc >= 7) ? argv[6] : NULL;

    Rng rng;
    rng_seed(&rng, seed);

    Digraph g;
    dg_init(&g, (size_t)max_steps * 8);

    int32_t cur_r = 0;
    int64_t max_abs_placed = 0;
    int32_t deadlock = 0;

    printf("# grow_direct strat=%s target_R=%d max_steps=%d seed=%llu\n",
           strat, target_R, max_steps, (unsigned long long)seed);
    printf("covered_r,n_steps,T_over_r,max_abs_placed,active_edges,core_verts,target_anc,nilpot_idx,d2_acyclic,d2_derived\n");
    fflush(stdout);

    int32_t next_report_r = 5;
    int32_t last_covered_r = -1;

    typedef struct { double sc; int64_t val; } ScoredCand;
    int32_t max_pool = 2048;
    ScoredCand *pool = (ScoredCand *)malloc((size_t)max_pool * sizeof(ScoredCand));

    for (int32_t step = 0; step < max_steps; step++) {
        int64_t main_target = find_smallest_unplaced(&g, &cur_r);
        int32_t covered_r = cur_r - 1;

        if (covered_r >= next_report_r && covered_r > last_covered_r) {
            last_covered_r = covered_r;
            int32_t nilp = (g.n_placed <= 1500) ? dg_nilpotency_index(&g) : -1;
            int32_t t_anc = dg_ancestor_cone(&g, main_target, NULL, 0, NULL);
            int32_t d2_der = 0;
            int d2_ok = -1;
            if (covered_r <= 50 && g.n_placed <= 600) {
                d2_ok = dg_check_d2_closure(&g, 1024, &d2_der);
            }
            printf("%d,%d,%.4f,%lld,%lld,%d,%d,%d,%d,%d\n",
                   covered_r, g.n_placed,
                   covered_r > 0 ? (double)g.n_placed / covered_r : 0.0,
                   (long long)max_abs_placed,
                   (long long)g.total_active_edges,
                   g.n_core, t_anc, nilp, d2_ok, d2_der);
            fflush(stdout);
            if (covered_r < 30) next_report_r += 5;
            else if (covered_r < 100) next_report_r += 10;
            else if (covered_r < 300) next_report_r += 25;
            else next_report_r += 50;
        }
        if (covered_r >= target_R) break;

        /* Build candidate pool of legal sources (in_deg == 0) */
        int32_t np = 0;
        int32_t pool_target = 64;
        if (strcmp(strat, "direct_min_abs") == 0) pool_target = 16;
        else if (strcmp(strat, "direct_beck") == 0) pool_target = 80;
        else if (strcmp(strat, "direct_beck_tight") == 0) pool_target = 40;
        else if (strcmp(strat, "direct_2adic_hybrid") == 0) pool_target = 128;
        else if (strcmp(strat, "direct_3adic_hybrid") == 0) pool_target = 128;
        else if (strcmp(strat, "direct_unlock_target") == 0) pool_target = 80;

        /* For direct_unlock_target: also inject immediate parents/shallow sources of main_target! */
        int64_t watch_W = (int64_t)(cur_r + 25);
        if (watch_W < 40) watch_W = 40;

        /* Scan outward from 0 to gather pool_target legal sources */
        int64_t scan_lim = max_abs_placed + 500;
        if (scan_lim < 200) scan_lim = 200;
        if (scan_lim > 200000) scan_lim = 200000;
        for (int64_t r = 0; r <= scan_lim && np < pool_target; r++) {
            int64_t tries[2] = {r, -r};
            for (int k = 0; k < 2 && np < pool_target; k++) {
                if (r == 0 && k == 1) continue;
                int64_t cand = tries[k];
                if (!dg_is_placed(&g, cand) && dg_in_deg_val(&g, cand) == 0) {
                    pool[np++].val = cand;
                }
            }
        }

        if (strcmp(strat, "direct_unlock_target") == 0) {
            /* Also add shallowest ancestors of main_target (BFS depth <= 3) */
            int32_t tvid = imap_get(&g.val_to_vid, main_target);
            if (tvid >= 0 && g.verts[tvid].in_deg > 0) {
                dg_ensure_scratch(&g, g.n_verts);
                int32_t ep = ++g.mark_epoch;
                int32_t qh = 0, qt = 0;
                g.scratch_mark[tvid] = ep;
                g.scratch_dist[tvid] = 0;
                g.scratch_q[qt++] = tvid;
                while (qh < qt && np < max_pool - 1) {
                    int32_t v = g.scratch_q[qh++];
                    int32_t dv = g.scratch_dist[v];
                    if (v != tvid && g.verts[v].in_deg == 0) {
                        pool[np++].val = g.verts[v].val;
                        continue;
                    }
                    if (dv >= 4) continue;
                    Vertex *vv = &g.verts[v];
                    for (int32_t j = 0; j < vv->in_edges.len; j++) {
                        int32_t u = vv->in_edges.data[j];
                        if (g.verts[u].place_time < 0 && g.scratch_mark[u] != ep) {
                            g.scratch_mark[u] = ep;
                            g.scratch_dist[u] = dv + 1;
                            g.scratch_q[qt++] = u;
                        }
                    }
                }
            }
        }

        if (np == 0) { deadlock = 1; break; }

        /* Score every candidate in pool */
        for (int32_t i = 0; i < np; i++) {
            int64_t s = pool[i].val;
            int64_t av = s < 0 ? -s : s;
            int32_t svid = imap_get(&g.val_to_vid, s);
            int32_t odeg = (svid >= 0) ? g.verts[svid].out_deg : 0;
            double sc = 0.0;
            if (strcmp(strat, "direct_min_abs") == 0) {
                sc = (double)av + (s < 0 ? 0.1 : 0.0);
            } else if (strcmp(strat, "direct_beck") == 0) {
                double bd = beck_delta(&g, s, watch_W);
                sc = bd + 0.15 * (double)av;
            } else if (strcmp(strat, "direct_beck_tight") == 0) {
                double bd = beck_delta(&g, s, watch_W);
                sc = bd + 0.8 * (double)av - 2.0 * (double)odeg;
            } else if (strcmp(strat, "direct_2adic_hybrid") == 0) {
                /* Combine 2-adic bit-reversed key with shell distance! */
                int v2 = 0;
                if (s == 0) v2 = 20;
                else { uint64_t u = (uint64_t)av; while ((u & 1ULL) == 0 && v2 < 16) { v2++; u >>= 1; } }
                double bd = beck_delta(&g, s, watch_W);
                sc = bd + 0.25 * (double)av - 8.0 * (double)v2;
            } else if (strcmp(strat, "direct_3adic_hybrid") == 0) {
                int v3 = 0;
                if (s == 0) v3 = 12;
                else { int64_t u = av; while (u % 3 == 0 && v3 < 10) { v3++; u /= 3; } }
                double bd = beck_delta(&g, s, watch_W);
                sc = bd + 0.25 * (double)av - 8.0 * (double)v3;
            } else if (strcmp(strat, "direct_unlock_target") == 0) {
                /* Strongly reward vertices that directly point to main_target or unblock small vertices! */
                int points_to_target = 0;
                if (svid >= 0) {
                    Vertex *sv = &g.verts[svid];
                    for (int32_t j = 0; j < sv->out_edges.len; j++) {
                        int64_t tv = g.verts[sv->out_edges.data[j]].val;
                        if (tv == main_target) points_to_target += 10;
                        else if (tv >= -cur_r - 5 && tv <= cur_r + 5) points_to_target += 2;
                    }
                }
                double bd = beck_delta(&g, s, watch_W);
                sc = bd + 0.2 * (double)av - 15.0 * (double)points_to_target;
            } else if (strcmp(strat, "direct_max_outdeg") == 0) {
                sc = -(double)odeg * 10.0 + 0.3 * (double)av;
            } else {
                sc = (double)av;
            }
            pool[i].sc = sc;
        }

        /* Sort pool ascending by score */
        for (int32_t gap = np / 2; gap > 0; gap /= 2) {
            for (int32_t i = gap; i < np; i++) {
                ScoredCand tmp = pool[i]; int32_t j = i;
                while (j >= gap && pool[j - gap].sc > tmp.sc) { pool[j] = pool[j - gap]; j -= gap; }
                pool[j] = tmp;
            }
        }

        int64_t chosen = 0;
        int found = 0;
        for (int32_t i = 0; i < np; i++) {
            if (dg_would_stay_acyclic(&g, pool[i].val)) {
                chosen = pool[i].val;
                found = 1;
                break;
            }
        }
        /* If all pool candidates closed cycles, scan further out for ANY cycle-free source */
        if (!found) {
            for (int64_t r = 0; r <= scan_lim && !found; r++) {
                int64_t tries[2] = {r, -r};
                for (int k = 0; k < 2; k++) {
                    if (r == 0 && k == 1) continue;
                    int64_t cand = tries[k];
                    if (!dg_is_placed(&g, cand) && dg_in_deg_val(&g, cand) == 0) {
                        if (dg_would_stay_acyclic(&g, cand)) {
                            chosen = cand;
                            found = 1;
                            break;
                        }
                    }
                }
            }
        }
        if (!found) {
            deadlock = 1;
            printf("# DEADLOCK at step=%d covered_r=%d\n", g.n_placed, cur_r - 1);
            break;
        }

        dg_place(&g, chosen);
        int64_t av = chosen < 0 ? -chosen : chosen;
        if (av > max_abs_placed) max_abs_placed = av;
    }

    int ok_4ap = (g.n_placed <= 8000) ? verify_no_4ap(g.placed, g.n_placed) : -1;
    int ok_acyc = dg_is_acyclic(&g, NULL, NULL);
    int32_t final_nilp = (g.n_placed <= 4000) ? dg_nilpotency_index(&g) : -1;
    int32_t final_d2_der = 0;
    int final_d2 = (g.n_placed <= 1200) ? dg_check_d2_closure(&g, 1024, &final_d2_der) : -1;
    int64_t rem_target = find_smallest_unplaced(&g, &cur_r);
    int32_t rem_anc = dg_ancestor_cone(&g, rem_target, NULL, 0, NULL);

    printf("# FINAL strat=%s covered_r=%d n_placed=%d T_over_r=%.4f max_abs=%lld no_4ap=%d "
           "acyclic=%d nilpot=%d rem_target=%lld rem_anc=%d d2_acyclic=%d d2_derived=%d deadlock=%d\n",
           strat, cur_r - 1, g.n_placed,
           (cur_r > 1) ? (double)g.n_placed / (cur_r - 1) : 0.0,
           (long long)max_abs_placed, ok_4ap, ok_acyc, final_nilp,
           (long long)rem_target, rem_anc, final_d2, final_d2_der, deadlock);

    if (dump_path) {
        FILE *fp = fopen(dump_path, "w");
        if (fp) {
            for (int32_t i = 0; i < g.n_placed; i++) fprintf(fp, "%lld\n", (long long)g.placed[i]);
            fclose(fp);
        }
    }
    free(pool);
    dg_free(&g);
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: digraph_engine <percolation|grow|grow_direct|inspect_cycles|minimax> [args...]\n");
        return 1;
    }
    if (strcmp(argv[1], "percolation") == 0) {
        cmd_percolation(argc, argv);
    } else if (strcmp(argv[1], "grow") == 0) {
        cmd_grow(argc, argv);
    } else if (strcmp(argv[1], "grow_direct") == 0) {
        cmd_grow_direct(argc, argv);
    } else if (strcmp(argv[1], "inspect_cycles") == 0) {
        cmd_inspect_cycles(argc, argv);
    } else if (strcmp(argv[1], "minimax") == 0) {
        cmd_minimax(argc, argv);
    } else {
        fprintf(stderr, "Unknown command: %s\n", argv[1]);
        return 1;
    }
    return 0;
}
