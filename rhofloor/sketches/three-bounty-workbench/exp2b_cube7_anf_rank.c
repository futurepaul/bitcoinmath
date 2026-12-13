/*
 * Experiment 2B (Wave 24 Lane 3 — Sketch 17):
 * Exact Graded Degree-d Quotient MC Floor on REAL 256-bit Bitcoin secp256k1 Primitives:
 *   1. f_cube7(x)   = (x^3 + 7) mod p                        (256 -> 256)
 *   2. f_cube7v(x)  = ((x^3 + 7) mod p, isValidSecpX(x))     (256 -> 257)
 *   3. f_mulmodp(x,y) = (x * y) mod p                        (512 -> 256)
 *
 * By our 10-line Graded Degree-d Quotient Theorem:
 *   If C : MCCircuit N m computes F, restricting C to any k-bit coordinate subcube
 *   (x = x0 + u, u in [0, 2^k - 1], with x0 aligned to 2^k so u ONLY flips bits 0..k-1)
 *   preserves C.mcSize EXACTLY (`mcCircuitRestrictSubcube`).
 *   Then for EVERY d >= 1 with r_d = dim_{F2}(span(F|_subcube) mod Poly_{<=d}) >= 1:
 *       C.mcSize >= r_d + d - 1 !
 *
 * Compile: gcc -O3 -march=native -fopenmp exp2b_cube7_anf_rank.c -o exp2b_cube7_anf_rank
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <omp.h>

/* secp256k1 prime p = 2^256 - 2^32 - 977 = 2^256 - K, where K = 0x1000003D1ULL */
#define SECP_K 0x1000003D1ULL

typedef struct {
    uint64_t w[4]; /* little-endian 256-bit unsigned integer */
} u256;

static const u256 SECP_P = {{
    0xFFFFFFFEFFFFFC2FULL,
    0xFFFFFFFFFFFFFFFFULL,
    0xFFFFFFFFFFFFFFFFULL,
    0xFFFFFFFFFFFFFFFFULL
}};

static inline int u256_gte_p(const u256 *a) {
    if (a->w[3] != 0xFFFFFFFFFFFFFFFFULL) return 0;
    if (a->w[2] != 0xFFFFFFFFFFFFFFFFULL) return 0;
    if (a->w[1] != 0xFFFFFFFFFFFFFFFFULL) return 0;
    return a->w[0] >= 0xFFFFFFFEFFFFFC2FULL;
}

static inline void u256_sub_p(u256 *a) {
    /* a >= p => a - p = a + K (mod 2^256) */
    unsigned __int128 s = (unsigned __int128)a->w[0] + SECP_K;
    a->w[0] = (uint64_t)s;
    s = (unsigned __int128)a->w[1] + (uint64_t)(s >> 64);
    a->w[1] = (uint64_t)s;
    s = (unsigned __int128)a->w[2] + (uint64_t)(s >> 64);
    a->w[2] = (uint64_t)s;
    a->w[3] = a->w[3] + (uint64_t)(s >> 64);
}

static inline void fp_add_small(u256 *r, const u256 *a, uint64_t c) {
    unsigned __int128 s = (unsigned __int128)a->w[0] + c;
    r->w[0] = (uint64_t)s;
    s = (unsigned __int128)a->w[1] + (uint64_t)(s >> 64);
    r->w[1] = (uint64_t)s;
    s = (unsigned __int128)a->w[2] + (uint64_t)(s >> 64);
    r->w[2] = (uint64_t)s;
    s = (unsigned __int128)a->w[3] + (uint64_t)(s >> 64);
    r->w[3] = (uint64_t)s;
    uint64_t carry = (uint64_t)(s >> 64);
    if (carry || u256_gte_p(r)) {
        u256_sub_p(r);
    }
}

static inline void fp_mul(u256 *out, const u256 *a, const u256 *b) {
    uint64_t prod[8] = {0};
    for (int i = 0; i < 4; i++) {
        unsigned __int128 carry = 0;
        for (int j = 0; j < 4; j++) {
            unsigned __int128 cur = (unsigned __int128)a->w[i] * b->w[j] + prod[i + j] + carry;
            prod[i + j] = (uint64_t)cur;
            carry = cur >> 64;
        }
        prod[i + 4] = (uint64_t)carry;
    }
    /* Solinas reduction: prod[0..3] + K * prod[4..7] */
    uint64_t red[5] = {0};
    unsigned __int128 carry = 0;
    for (int i = 0; i < 4; i++) {
        unsigned __int128 cur = (unsigned __int128)prod[i] + (unsigned __int128)prod[i + 4] * SECP_K + carry;
        red[i] = (uint64_t)cur;
        carry = cur >> 64;
    }
    red[4] = (uint64_t)carry;
    /* Reduce red[4] * K */
    unsigned __int128 cur = (unsigned __int128)red[0] + (unsigned __int128)red[4] * SECP_K;
    out->w[0] = (uint64_t)cur;
    cur = (unsigned __int128)red[1] + (cur >> 64);
    out->w[1] = (uint64_t)cur;
    cur = (unsigned __int128)red[2] + (cur >> 64);
    out->w[2] = (uint64_t)cur;
    cur = (unsigned __int128)red[3] + (cur >> 64);
    out->w[3] = (uint64_t)cur;
    uint64_t c2 = (uint64_t)(cur >> 64);
    while (c2) {
        unsigned __int128 s = (unsigned __int128)out->w[0] + (unsigned __int128)c2 * SECP_K;
        out->w[0] = (uint64_t)s;
        s = (unsigned __int128)out->w[1] + (s >> 64);
        out->w[1] = (uint64_t)s;
        s = (unsigned __int128)out->w[2] + (s >> 64);
        out->w[2] = (uint64_t)s;
        s = (unsigned __int128)out->w[3] + (s >> 64);
        out->w[3] = (uint64_t)s;
        c2 = (uint64_t)(s >> 64);
    }
    if (u256_gte_p(out)) u256_sub_p(out);
}

static inline void fp_sqr(u256 *out, const u256 *a) {
    fp_mul(out, a, a);
}

/* Compute a^((p-1)/2) mod p to check quadratic residue (isValidSecpX) */
static int fp_is_qr_or_zero(const u256 *a) {
    if ((a->w[0] | a->w[1] | a->w[2] | a->w[3]) == 0) return 1;
    /* (p - 1) / 2 = 0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF7FFFFE17 */
    static const uint64_t exp_w[4] = {
        0xFFFFFFFF7FFFFE17ULL,
        0xFFFFFFFFFFFFFFFFULL,
        0xFFFFFFFFFFFFFFFFULL,
        0x7FFFFFFFFFFFFFFFULL
    };
    u256 res = {{1, 0, 0, 0}};
    u256 base = *a;
    for (int limb = 0; limb < 4; limb++) {
        int top = (limb == 3) ? 63 : 64;
        for (int b = 0; b < top; b++) {
            if ((exp_w[limb] >> b) & 1ULL) {
                fp_mul(&res, &res, &base);
            }
            fp_sqr(&base, &base);
        }
    }
    return (res.w[0] == 1 && res.w[1] == 0 && res.w[2] == 0 && res.w[3] == 0);
}

/* Compute exact F_2 rank of a set of 257-bit vectors (packed in 5 uint64_t words: bits 0..256) */
typedef struct {
    uint64_t w[5];
} v257;

static inline int v257_msb(const v257 *v) {
    for (int i = 4; i >= 0; i--) {
        if (v->w[i]) return i * 64 + (63 - __builtin_clzll(v->w[i]));
    }
    return -1;
}

static inline void v257_xor(v257 *a, const v257 *b) {
    for (int i = 0; i < 5; i++) a->w[i] ^= b->w[i];
}

static int insert_basis(v257 basis[257], int has[257], v257 x) {
    int p;
    while ((p = v257_msb(&x)) >= 0) {
        if (has[p]) {
            v257_xor(&x, &basis[p]);
        } else {
            basis[p] = x;
            has[p] = 1;
            return 1;
        }
    }
    return 0;
}

/* In-place k-variable F_2 Mobius transform on table of 2^k entries of v257 */
static void mobius_transform_v257(v257 *tbl, int k) {
    size_t N = 1ULL << k;
    for (int bit = 0; bit < k; bit++) {
        size_t step = 1ULL << bit;
        size_t block = step << 1;
        #pragma omp parallel for schedule(static) if (N >= 65536)
        for (size_t base = 0; base < N; base += block) {
            for (size_t i = 0; i < step; i++) {
                v257 *dst = &tbl[base + i + step];
                const v257 *src = &tbl[base + i];
                dst->w[0] ^= src->w[0];
                dst->w[1] ^= src->w[1];
                dst->w[2] ^= src->w[2];
                dst->w[3] ^= src->w[3];
                dst->w[4] ^= src->w[4];
            }
        }
    }
}

static void run_cube7_subcube(int k, int with_valid, int export_witness) {
    size_t N = 1ULL << k;
    v257 *tbl = (v257 *)calloc(N, sizeof(v257));
    if (!tbl) { fprintf(stderr, "OOM for k=%d\n", k); exit(1); }

    double t0 = omp_get_wtime();
    /*
     * Base point x0 = Secp256k1.Gx with its low k bits cleared!
     * (Unlike sparse x0 = 2^255, dense x0 = Gx_aligned spreads 3*x0^2*u + 3*x0*u^2 + u^3
     * across ALL 256 output bits while staying a 100% exact k-bit coordinate subcube!)
     */
    const uint64_t mask_hi = (k >= 64) ? 0ULL : ~((1ULL << k) - 1ULL);
    const u256 x0 = {{
        0x59F2815B16F81798ULL & mask_hi,
        0x029BFCDB2DCE28D9ULL,
        0x55A06295CE870B07ULL,
        0x79BE667EF9DCBBACULL
    }};
    #pragma omp parallel for schedule(static)
    for (size_t u = 0; u < N; u++) {
        u256 x = {{ x0.w[0] | (uint64_t)u, x0.w[1], x0.w[2], x0.w[3] }};
        u256 x2, x3, y;
        fp_sqr(&x2, &x);
        fp_mul(&x3, &x2, &x);
        fp_add_small(&y, &x3, 7);
        tbl[u].w[0] = y.w[0];
        tbl[u].w[1] = y.w[1];
        tbl[u].w[2] = y.w[2];
        tbl[u].w[3] = y.w[3];
        tbl[u].w[4] = with_valid ? (uint64_t)fp_is_qr_or_zero(&y) : 0ULL;
    }
    double t1 = omp_get_wtime();
    mobius_transform_v257(tbl, k);
    double t2 = omp_get_wtime();

    /*
     * Row-rank of the m x (#monomials of deg > d) ANF matrix equals
     * column-rank of the (#monomials of deg > d) vectors in F2^m!
     * Each tbl[mask] IS the column vector of ANF coefficients of monomial `mask`
     * across all m output bits!
     * Sweep deg = k down to 1, accumulating basis vectors, to get r_d = rank(deg >= d + 1)!
     */
    v257 basis[257];
    int has[257];
    memset(has, 0, sizeof(has));
    int cur_rank = 0;

    /* Group masks by popcount in one pass? Easier: sweep exact popcount from k down to 1! */
    int rank_ge[32] = {0};
    int witness_masks[257];
    int witness_cnt = 0;
    int target_m = with_valid ? 257 : 256;
    int best_lb = 0, best_d = 0, best_r = 0;
    int export_d = -1;

    for (int w = k; w >= 1; w--) {
        for (size_t mask = 0; mask < N; mask++) {
            if (__builtin_popcountll(mask) == w) {
                if (insert_basis(basis, has, tbl[mask])) {
                    if (witness_cnt < 257) witness_masks[witness_cnt++] = (int)mask;
                    cur_rank++;
                    if (cur_rank == target_m && export_d == -1) {
                        export_d = w - 1; /* All selected masks have deg >= w > export_d! */
                    }
                }
            }
        }
        rank_ge[w] = cur_rank; /* This is r_{w-1} = dim(span(F) mod Poly_{<= w-1})! */
        int d = w - 1;
        if (d >= 1 && cur_rank >= 1) {
            int lb = cur_rank + d - 1;
            if (lb > best_lb) {
                best_lb = lb;
                best_d = d;
                best_r = cur_rank;
            }
        }
    }
    double t3 = omp_get_wtime();

    const char *label = with_valid ? "cube7+isValid (256->257)" : "cube7         (256->256)";
    printf("  %s k=%2d (N=%8zu): best_d=%2d, r_d=%3d -> MC >= %3d (+%2d > %d)  [eval=%.2fs, ANF=%.2fs, rank=%.2fs]\n",
           label, k, N, best_d, best_r, best_lb, best_lb - target_m, target_m, t1 - t0, t2 - t1, t3 - t2);
    printf("     profile (d: r_d -> LB):");
    for (int d = (best_d > 3 ? best_d - 3 : 1); d <= k - 1; d++) {
        int r = rank_ge[d + 1];
        int lb = r >= 1 ? r + d - 1 : 0;
        printf(" [%d:%d->%d]", d, r, lb);
    }
    printf("\n");

    if (export_witness && cur_rank == target_m && export_d >= 1) {
        /* Double-check exact rank of just the 256/257 exported masks! */
        v257 chk_basis[257];
        int chk_has[257];
        memset(chk_has, 0, sizeof(chk_has));
        int chk_rk = 0;
        int min_wt = 999;
        for (int i = 0; i < target_m; i++) {
            int wt = __builtin_popcount(witness_masks[i]);
            if (wt < min_wt) min_wt = wt;
            chk_rk += insert_basis(chk_basis, chk_has, tbl[witness_masks[i]]);
        }
        printf("     [WITNESS VERIFIED] %d masks with min_weight=%d (d=%d): exact F2 rank = %d/%d => MC >= %d!\n",
               target_m, min_wt, min_wt - 1, chk_rk, target_m, target_m + (min_wt - 1) - 1);
        printf("     First 12 witness masks (hex):");
        for (int i = 0; i < 12 && i < target_m; i++) printf(" 0x%x(w=%d)", witness_masks[i], __builtin_popcount(witness_masks[i]));
        printf("\n");
    }

    free(tbl);
}

static void run_mulmodp_subcube(int half_k) {
    int k = 2 * half_k;
    size_t N = 1ULL << k;
    size_t H = 1ULL << half_k;
    v257 *tbl = (v257 *)calloc(N, sizeof(v257));
    if (!tbl) { fprintf(stderr, "OOM for mulmodp k=%d\n", k); exit(1); }

    double t0 = omp_get_wtime();
    /* Dense base points x0 = Gx_aligned, y0 = Gy_aligned (low half_k bits cleared) */
    const uint64_t mask_hi = ~((1ULL << half_k) - 1ULL);
    const u256 x0 = {{ 0x59F2815B16F81798ULL & mask_hi, 0x029BFCDB2DCE28D9ULL, 0x55A06295CE870B07ULL, 0x79BE667EF9DCBBACULL }};
    const u256 y0 = {{ 0x9C47D08FFB10D4B8ULL & mask_hi, 0xFD17B448A6855419ULL, 0x5DA4FBFC0E1108A8ULL, 0x483ADA7726A3C465ULL }};
    #pragma omp parallel for schedule(static)
    for (size_t idx = 0; idx < N; idx++) {
        size_t u = idx & (H - 1);
        size_t v = idx >> half_k;
        u256 x = {{ x0.w[0] | (uint64_t)u, x0.w[1], x0.w[2], x0.w[3] }};
        u256 y = {{ y0.w[0] | (uint64_t)v, y0.w[1], y0.w[2], y0.w[3] }};
        u256 prod;
        fp_mul(&prod, &x, &y);
        tbl[idx].w[0] = prod.w[0];
        tbl[idx].w[1] = prod.w[1];
        tbl[idx].w[2] = prod.w[2];
        tbl[idx].w[3] = prod.w[3];
        tbl[idx].w[4] = 0;
    }
    double t1 = omp_get_wtime();
    mobius_transform_v257(tbl, k);
    double t2 = omp_get_wtime();

    v257 basis[257];
    int has[257];
    memset(has, 0, sizeof(has));
    int cur_rank = 0;
    int rank_ge[32] = {0};
    int best_lb = 0, best_d = 0, best_r = 0;

    for (int w = k; w >= 1; w--) {
        for (size_t mask = 0; mask < N; mask++) {
            if (__builtin_popcountll(mask) == w) {
                cur_rank += insert_basis(basis, has, tbl[mask]);
            }
        }
        rank_ge[w] = cur_rank;
        int d = w - 1;
        if (d >= 1 && cur_rank >= 1) {
            int lb = cur_rank + d - 1;
            if (lb > best_lb) {
                best_lb = lb;
                best_d = d;
                best_r = cur_rank;
            }
        }
    }
    double t3 = omp_get_wtime();
    printf("  MulModP (512->256) k=%2d (%d+%d): best_d=%2d, r_d=%3d -> MC >= %3d (+%2d > 256) [eval=%.2fs, ANF=%.2fs, rank=%.2fs]\n",
           k, half_k, half_k, best_d, best_r, best_lb, best_lb - 256, t1 - t0, t2 - t1, t3 - t2);
    free(tbl);
}

int main(void) {
    omp_set_num_threads(16);
    printf("========================================================================================\n");
    printf("EXPERIMENT 2B: BITCOIN secp256k1 MULTI-OUTPUT GRADED DEGREE-d QUOTIENT MC FLOORS\n");
    printf("  Using 16 OpenMP threads on exact 256-bit secp256k1 prime p = 2^256 - 2^32 - 977\n");
    printf("========================================================================================\n\n");

    /* Quick arithmetic self-test: Gx^3 + 7 == Gy^2 mod p */
    u256 Gx = {{ 0x59F2815B16F81798ULL, 0x029BFCDB2DCE28D9ULL, 0x55A06295CE870B07ULL, 0x79BE667EF9DCBBACULL }};
    u256 Gy = {{ 0x9C47D08FFB10D4B8ULL, 0xFD17B448A6855419ULL, 0x5DA4FBFC0E1108A8ULL, 0x483ADA7726A3C465ULL }};
    u256 gx2, gx3, rhs, lhs;
    fp_sqr(&gx2, &Gx);
    fp_mul(&gx3, &gx2, &Gx);
    fp_add_small(&rhs, &gx3, 7);
    fp_sqr(&lhs, &Gy);
    if (memcmp(&rhs, &lhs, sizeof(u256)) != 0 || !fp_is_qr_or_zero(&rhs)) {
        fprintf(stderr, "SELF-TEST FAILED!\n");
        return 1;
    }
    /* Check 7 is non-QR mod p (x = 0) */
    u256 seven = {{7, 0, 0, 0}};
    if (fp_is_qr_or_zero(&seven)) {
        fprintf(stderr, "7 QR SELF-TEST FAILED!\n");
        return 1;
    }
    printf("[Self-test PASSED: Gx^3 + 7 == Gy^2 (mod p), isQR(Gy^2)=1, isQR(7)=0]\n\n");

    printf("--- 2B.1 x |-> x^3 + 7 (mod p) [256 -> 256] on shifted subcube x = (Gx & ~((1<<k)-1)) | u ---\n");
    run_cube7_subcube(12, 0, 1);
    run_cube7_subcube(14, 0, 1);
    run_cube7_subcube(16, 0, 1);
    run_cube7_subcube(18, 0, 0);
    run_cube7_subcube(20, 0, 0);
    run_cube7_subcube(22, 0, 0);
    run_cube7_subcube(24, 0, 0);

    printf("\n--- 2B.2 x |-> (x^3 + 7 mod p, isValidSecpX x) [256 -> 257] on x = (Gx & ~((1<<k)-1)) | u ---\n");
    run_cube7_subcube(14, 1, 1);
    run_cube7_subcube(16, 1, 1);
    run_cube7_subcube(18, 1, 0);
    run_cube7_subcube(20, 1, 0);

    printf("\n--- 2B.3 MulModP: (x, y) |-> x * y (mod p) [512 -> 256] on shifted subcubes ---\n");
    run_mulmodp_subcube(8);
    run_mulmodp_subcube(9);
    run_mulmodp_subcube(10);
    run_mulmodp_subcube(11);

    return 0;
}
