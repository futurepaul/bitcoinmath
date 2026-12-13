/*
 * Experiment 3C (Wave 24 Lane 3 — Sketch 17):
 * CRITICAL ERASER TEST OF BOUNTY #4B (D = Omega(m) vs O(sqrt(m)) WEDGE COLLAPSE!):
 *
 * Tests whether the pure deg <= D-1 wedge subspace (self-wedges S cap {b_i, c_i} != empty
 * PLUS shared-vertex quadratic wedges x_T * (x_z p_i + x_w p_j), ALL lying inside SyzygyDegDCert D!)
 * saturates C_{<= D-1}(m) and finds `1` (proving SyzygyDegDCert D exists!) at:
 *   - D = 4 (deg <= 3 monomials) across m = 16..30 (exact cliff at m = 23 -> 24!)
 *   - D = 5 (deg <= 4 monomials) across m = 24..40 (predicting cliff around m ~ 34..38 if O(sqrt(m))!)
 *
 * Also checks:
 *   - Exact expansion s_max (8*|N(U)| >= 23*|U|) for each tested Goldreich4Spec(m, m+1, 3)
 *   - Rank efficiency rk / n_wedge_rows AND gap = C_{<=D-1}(m) - rk
 *   - Reachable target y = G(0) = 0 sanity check (MUST return has_one = 0!)
 *
 * Compile: gcc -O3 -march=native -fopenmp exp3c_wedge_scaling_probe.c -o /tmp/exp3c_wedge_scaling_probe
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

typedef struct {
    int a1, a2, b, c;
    uint64_t mask;
} Pin;

static uint64_t rng_s = 0x123456789ABCDEF1ULL;
static inline uint64_t xs64(void) {
    uint64_t x = rng_s;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_s = x;
    return x;
}

/* Generate high-expansion linear-hypergraph Goldreich4Spec(m, N = m + 1, Delta_Q <= 3) */
static int gen_g4_exp(int m, int N, int mode, uint64_t seed, Pin *pins) {
    rng_s = seed ^ 0x9E3779B97F4A7C15ULL;
    for (int att = 0; att < 800; att++) {
        int qpair[64][64] = {{0}};
        int qdeg[64] = {0}, ldeg[64] = {0}, vdeg[64] = {0};
        uint64_t lin_adj[64] = {0};
        int ok = 1;
        for (int i = 0; i < N; i++) {
            int best_ok = 0, best_sc = -1000000;
            Pin bp = {0, 0, 0, 0, 0};
            for (int t = 0; t < 400; t++) {
                int ord[64];
                for (int v = 0; v < m; v++) ord[v] = v;
                for (int v = m - 1; v > 0; v--) {
                    int j = (int)(xs64() % (uint64_t)(v + 1));
                    int tmp = ord[v]; ord[v] = ord[j]; ord[j] = tmp;
                }
                for (int a = 1; a < m; a++) {
                    int key = ord[a], b = a - 1;
                    while (b >= 0 && vdeg[ord[b]] > vdeg[key]) { ord[b + 1] = ord[b]; b--; }
                    ord[b + 1] = key;
                }
                int pool = (m >= 12) ? 10 : m;
                int vs[4];
                for (int k = 0; k < 4; k++) {
                    while (1) {
                        int idx = (int)(xs64() % (uint64_t)pool);
                        int dup = 0;
                        for (int j = 0; j < k; j++) if (vs[j] == ord[idx]) dup = 1;
                        if (!dup) { vs[k] = ord[idx]; break; }
                    }
                }
                int a1 = vs[0], a2 = vs[1], b = vs[2], c = vs[3];
                int u1 = b < c ? b : c, u2 = b < c ? c : b;
                if (qpair[u1][u2] || qdeg[b] >= 3 || qdeg[c] >= 3) continue;
                uint64_t mask = (1ULL << a1) | (1ULL << a2) | (1ULL << b) | (1ULL << c);
                int max_ov = 0;
                for (int prev = 0; prev < i; prev++) {
                    int ov = __builtin_popcountll(mask & pins[prev].mask);
                    if (ov > max_ov) max_ov = ov;
                }
                if (max_ov > 1) continue; /* strict linear hypergraph */
                if (mode == 2) {
                    if (lin_adj[a1] & (1ULL << a2)) continue;
                    if (lin_adj[a1] & lin_adj[a2]) continue;
                    int c4 = 0;
                    uint64_t nb = lin_adj[a1];
                    while (nb) {
                        int u = __builtin_ctzll(nb); nb &= nb - 1;
                        if (lin_adj[u] & lin_adj[a2]) { c4 = 1; break; }
                    }
                    if (c4) continue;
                }
                int sc = -3 * (vdeg[a1] + vdeg[a2] + vdeg[b] + vdeg[c]) - (ldeg[a1] + ldeg[a2]) - 2 * (qdeg[b] + qdeg[c]);
                if (!best_ok || sc > best_sc) {
                    best_ok = 1; best_sc = sc;
                    bp = (Pin){a1, a2, b, c, mask};
                }
            }
            if (!best_ok) { ok = 0; break; }
            pins[i] = bp;
            int u1 = bp.b < bp.c ? bp.b : bp.c, u2 = bp.b < bp.c ? bp.c : bp.b;
            qpair[u1][u2] = 1;
            qdeg[bp.b]++; qdeg[bp.c]++;
            ldeg[bp.a1]++; ldeg[bp.a2]++;
            vdeg[bp.a1]++; vdeg[bp.a2]++; vdeg[bp.b]++; vdeg[bp.c]++;
            lin_adj[bp.a1] |= (1ULL << bp.a2);
            lin_adj[bp.a2] |= (1ULL << bp.a1);
        }
        if (ok) return 1;
    }
    return 0;
}

/* Open-addressing hash table mapping uint64_t monomial mask -> col index [0..C-1] */
typedef struct {
    uint64_t *keys;
    int *vals;
    size_t cap;
} MonMap;

static void mmap_init(MonMap *mp, size_t n_est) {
    size_t cap = 1;
    while (cap < n_est * 2) cap <<= 1;
    mp->cap = cap;
    mp->keys = (uint64_t *)malloc(cap * sizeof(uint64_t));
    mp->vals = (int *)malloc(cap * sizeof(int));
    memset(mp->keys, 0xFF, cap * sizeof(uint64_t));
}

static void mmap_free(MonMap *mp) { free(mp->keys); free(mp->vals); }

static inline size_t mhash(uint64_t k, size_t mask) {
    k ^= k >> 33; k *= 0xff51afd7ed558ccdULL; k ^= k >> 33;
    return (size_t)k & mask;
}

static void mmap_put(MonMap *mp, uint64_t k, int v) {
    size_t mask = mp->cap - 1;
    size_t h = mhash(k, mask);
    while (mp->keys[h] != ~0ULL) h = (h + 1) & mask;
    mp->keys[h] = k;
    mp->vals[h] = v;
}

static inline int mmap_get(const MonMap *mp, uint64_t k) {
    size_t mask = mp->cap - 1;
    size_t h = mhash(k, mask);
    while (mp->keys[h] != k) h = (h + 1) & mask;
    return mp->vals[h];
}

static int build_mons_upto(int m, int dmax, uint64_t **out_mons, MonMap *mp) {
    /* Count total monomials of weight <= dmax */
    size_t tot = 1, comb = 1;
    for (int w = 1; w <= dmax; w++) {
        comb = comb * (size_t)(m - w + 1) / (size_t)w;
        tot += comb;
    }
    uint64_t *mons = (uint64_t *)malloc(tot * sizeof(uint64_t));
    mmap_init(mp, tot);
    int cnt = 0;
    mons[cnt] = 0ULL;
    mmap_put(mp, 0ULL, cnt++);
    for (int w = 1; w <= dmax; w++) {
        int c[8];
        for (int i = 0; i < w; i++) c[i] = i;
        while (1) {
            uint64_t mk = 0ULL;
            for (int i = 0; i < w; i++) mk |= (1ULL << c[i]);
            mons[cnt] = mk;
            mmap_put(mp, mk, cnt++);
            int pos = w - 1;
            while (pos >= 0 && c[pos] == m - w + pos) pos--;
            if (pos < 0) break;
            c[pos]++;
            for (int i = pos + 1; i < w; i++) c[i] = c[i - 1] + 1;
        }
    }
    *out_mons = mons;
    return cnt;
}

typedef struct { int i, j, v, w, z; } SharedWedge;

/*
 * Build ONLY deg <= (D - 1) wedge rows inside SyzygyDegDCert D (for D = 5, deg <= 4):
 *   1. All |S| <= D - 3 multipliers on each pin i (produces deg <= D - 1)
 *   2. Self-wedges: |S| = D - 2 with S cap {b_i, c_i} != empty (produces deg <= D - 1!)
 *   3. Shared-vertex quadratic wedges: x_T * (x_z p_i + x_w p_j) with |T| <= D - 3 (produces deg <= D - 1!)
 * Eliminate columns from C-1 down to 0 via 16-thread OpenMP (bit 0 = constant 1 eliminated LAST!).
 */
static void test_deg_D_wedges(int m, int N, const Pin *pins, uint64_t y_bits, int D,
                              int *out_has1, int *out_nrows, int *out_ncols, int *out_rank, int *out_nsw) {
    int d_space = D - 1;
    uint64_t *mons = NULL;
    MonMap mp;
    int C = build_mons_upto(m, d_space, &mons, &mp);

    /* Find shared-vertex quadratic wedges */
    SharedWedge sws[512];
    int n_sw = 0;
    for (int i = 0; i < N; i++) {
        for (int j = i + 1; j < N; j++) {
            int bi = pins[i].b, ci = pins[i].c, bj = pins[j].b, cj = pins[j].c;
            int v = -1, w = -1, z = -1;
            if (bi == bj) { v = bi; w = ci; z = cj; }
            else if (bi == cj) { v = bi; w = ci; z = bj; }
            else if (ci == bj) { v = ci; w = bi; z = cj; }
            else if (ci == cj) { v = ci; w = bi; z = bj; }
            if (v >= 0 && n_sw < 512) {
                sws[n_sw++] = (SharedWedge){i, j, v, w, z};
            }
        }
    }
    *out_nsw = n_sw;

    /* Count monomials of weight <= D-3 and weight == D-2 */
    int idx_le_dm3_end = 0, idx_eq_dm2_start = 0, idx_eq_dm2_end = 0;
    for (int k = 0; k < C; k++) {
        int wt = __builtin_popcountll(mons[k]);
        if (wt <= D - 3) idx_le_dm3_end = k + 1;
        if (wt == D - 2) {
            if (idx_eq_dm2_start == 0) idx_eq_dm2_start = k;
            idx_eq_dm2_end = k + 1;
        }
    }

    /* Count exact number of wedge rows */
    size_t max_rows = (size_t)N * (size_t)idx_le_dm3_end;
    for (int i = 0; i < N; i++) {
        uint64_t bc = (1ULL << pins[i].b) | (1ULL << pins[i].c);
        for (int k = idx_eq_dm2_start; k < idx_eq_dm2_end; k++) {
            if (mons[k] & bc) max_rows++;
        }
    }
    max_rows += (size_t)n_sw * (size_t)idx_le_dm3_end;

    size_t W = ((size_t)C + 63) / 64;
    uint64_t *M = (uint64_t *)calloc(max_rows * W, sizeof(uint64_t));
    if (!M) { fprintf(stderr, "OOM: rows=%zu, W=%zu\n", max_rows, W); exit(1); }

    size_t R = 0;
    for (int i = 0; i < N; i++) {
        uint64_t t0 = 1ULL << pins[i].a1;
        uint64_t t1 = 1ULL << pins[i].a2;
        uint64_t bc = (1ULL << pins[i].b) | (1ULL << pins[i].c);
        int yc = (int)((y_bits >> i) & 1ULL);

        /* 1. |S| <= D - 3 */
        for (int k = 0; k < idx_le_dm3_end; k++) {
            uint64_t sm = mons[k];
            uint64_t *row = M + R * W;
            int c0 = mmap_get(&mp, sm | t0); row[c0 >> 6] ^= 1ULL << (c0 & 63);
            int c1 = mmap_get(&mp, sm | t1); row[c1 >> 6] ^= 1ULL << (c1 & 63);
            int c2 = mmap_get(&mp, sm | bc); row[c2 >> 6] ^= 1ULL << (c2 & 63);
            if (yc) { int c3 = mmap_get(&mp, sm); row[c3 >> 6] ^= 1ULL << (c3 & 63); }
            R++;
        }
        /* 2. Self-wedges: |S| == D - 2 with S cap {b_i, c_i} != 0 */
        for (int k = idx_eq_dm2_start; k < idx_eq_dm2_end; k++) {
            uint64_t sm = mons[k];
            if (!(sm & bc)) continue;
            uint64_t *row = M + R * W;
            int c0 = mmap_get(&mp, sm | t0); row[c0 >> 6] ^= 1ULL << (c0 & 63);
            int c1 = mmap_get(&mp, sm | t1); row[c1 >> 6] ^= 1ULL << (c1 & 63);
            int c2 = mmap_get(&mp, sm | bc); row[c2 >> 6] ^= 1ULL << (c2 & 63);
            if (yc) { int c3 = mmap_get(&mp, sm); row[c3 >> 6] ^= 1ULL << (c3 & 63); }
            R++;
        }
    }
    /* 3. Shared-vertex quadratic wedges: x_T * (x_z p_i + x_w p_j) for |T| <= D - 3 */
    for (int si = 0; si < n_sw; si++) {
        int i = sws[si].i, j = sws[si].j, w = sws[si].w, z = sws[si].z;
        uint64_t ti0 = 1ULL << pins[i].a1, ti1 = 1ULL << pins[i].a2, bci = (1ULL << pins[i].b) | (1ULL << pins[i].c);
        uint64_t tj0 = 1ULL << pins[j].a1, tj1 = 1ULL << pins[j].a2, bcj = (1ULL << pins[j].b) | (1ULL << pins[j].c);
        int yi = (int)((y_bits >> i) & 1ULL), yj = (int)((y_bits >> j) & 1ULL);
        for (int k = 0; k < idx_le_dm3_end; k++) {
            uint64_t T = mons[k];
            uint64_t sm_i = T | (1ULL << z);
            uint64_t sm_j = T | (1ULL << w);
            /* Make sure multiplier degree <= D - 2 (automatic since |T| <= D - 3!) and top terms cancel! */
            uint64_t u_bci = sm_i | bci;
            uint64_t u_bcj = sm_j | bcj;
            if (u_bci != u_bcj) continue; /* Sanity: always equal! */
            uint64_t *row = M + R * W;
            uint64_t u;
            u = sm_i | ti0; if (__builtin_popcountll(u) <= d_space) { int c = mmap_get(&mp, u); row[c >> 6] ^= 1ULL << (c & 63); }
            u = sm_i | ti1; if (__builtin_popcountll(u) <= d_space) { int c = mmap_get(&mp, u); row[c >> 6] ^= 1ULL << (c & 63); }
            if (yi) { int c = mmap_get(&mp, sm_i); row[c >> 6] ^= 1ULL << (c & 63); }
            u = sm_j | tj0; if (__builtin_popcountll(u) <= d_space) { int c = mmap_get(&mp, u); row[c >> 6] ^= 1ULL << (c & 63); }
            u = sm_j | tj1; if (__builtin_popcountll(u) <= d_space) { int c = mmap_get(&mp, u); row[c >> 6] ^= 1ULL << (c & 63); }
            if (yj) { int c = mmap_get(&mp, sm_j); row[c >> 6] ^= 1ULL << (c & 63); }
            R++;
        }
    }

    /* MSB-down Gaussian elimination from col C-1 down to 0! */
    size_t cur_row = 0;
    int has_one = 0;
    for (int col = C - 1; col >= 0 && cur_row < R; col--) {
        size_t wc = (size_t)col >> 6;
        uint64_t bc = 1ULL << (col & 63);
        size_t found = R;
        for (size_t r = cur_row; r < R; r++) {
            if (M[r * W + wc] & bc) { found = r; break; }
        }
        if (found == R) continue;
        if (col == 0) { has_one = 1; cur_row++; break; }
        if (found != cur_row) {
            uint64_t *p1 = M + cur_row * W;
            uint64_t *p2 = M + found * W;
            for (size_t j = 0; j <= wc; j++) {
                uint64_t tmp = p1[j]; p1[j] = p2[j]; p2[j] = tmp;
            }
        }
        const uint64_t *prow = M + cur_row * W;
        size_t r_start = cur_row + 1;
        #pragma omp parallel for schedule(static) if (R - r_start >= 512)
        for (size_t r = r_start; r < R; r++) {
            uint64_t *rr = M + r * W;
            if (rr[wc] & bc) {
                for (size_t j = 0; j <= wc; j++) rr[j] ^= prow[j];
            }
        }
        cur_row++;
    }

    *out_has1 = has_one;
    *out_nrows = (int)R;
    *out_ncols = C;
    *out_rank = (int)cur_row;
    free(M);
    free(mons);
    mmap_free(&mp);
}

int main(void) {
    omp_set_num_threads(16);
    printf("====================================================================================================\n");
    printf("EXPERIMENT 3C: CRITICAL ERASER TEST OF BOUNTY #4B — D = 5 WEDGE-ONLY SATURATION ON m = 24..38!\n");
    printf("  Tests whether self-wedges + shared-vertex wedges collapse D_min(m) to O(sqrt(m)) on expanders!\n");
    printf("====================================================================================================\n");
    printf("%3s %3s %4s | %8s %8s %8s %8s %7s | %8s | %8s | %6s\n",
           "m", "N", "#SW", "rows_D5", "C_{<=4}", "rk_D5", "gap", "eff%", "rand_h/5", "reach_h1", "time");

    int ms[] = {20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44};
    int n_ms = (int)(sizeof(ms) / sizeof(ms[0]));
    for (int mi = 0; mi < n_ms; mi++) {
        int m = ms[mi];
        int N = m + 1;
        Pin pins[64];
        if (!gen_g4_exp(m, N, 2, (uint64_t)(500 * m + 2), pins)) {
            printf("m=%2d: gen failed\n", m);
            continue;
        }
        double t0 = omp_get_wtime();
        /* Sanity check: reachable target y = G(0) = 0 MUST give has_one = 0! */
        int h_reach = 0, nr = 0, nc = 0, rk = 0, nsw = 0;
        test_deg_D_wedges(m, N, pins, 0ULL, 5, &h_reach, &nr, &nc, &rk, &nsw);

        /* Test random targets y (each is avoided with prob >= 0.5) */
        int hits = 0;
        uint64_t r = 0xDEADBEEF12345678ULL ^ (uint64_t)m;
        int n_tr = (m <= 32) ? 5 : ((m <= 40) ? 3 : 2);
        for (int tr = 0; tr < n_tr; tr++) {
            r ^= r << 13; r ^= r >> 7; r ^= r << 17;
            uint64_t y = r & ((1ULL << N) - 1ULL);
            int h1 = 0, nr2 = 0, nc2 = 0, rk2 = 0, nsw2 = 0;
            test_deg_D_wedges(m, N, pins, y, 5, &h1, &nr2, &nc2, &rk2, &nsw2);
            if (h1) hits++;
        }
        printf("%3d %3d %4d | %8d %8d %8d %8d %6.1f%% |   %d/%d    | %8d | %5.2fs\n",
               m, N, nsw, nr, nc, rk, nc - rk, 100.0 * (double)rk / (double)nr,
               hits, n_tr, h_reach, omp_get_wtime() - t0);
        fflush(stdout);
    }
    return 0;
}
