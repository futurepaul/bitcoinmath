/*
 * Wave 26C — Sketch 18, Experiment 2 C Accelerator (exp2_plucker_c.c)
 * ==================================================================
 * Fast 100%-exact F_p linear algebra (OpenMP <= 16 threads) for:
 *   1. Global Exterior Plucker Linearization on Lambda^S(V_D / 1) for S in {1, 2, 3},
 *      giving 100% RIGOROUS UNCONDITIONAL algebraic lower bounds D_plucker(p, B, S)
 *      on the minimum degree D of S optimized shared polynomials w_1, ..., w_S
 *      with arbitrary per-strip linear combiners c_{j,0} + sum c_{j,r} w_r(P) = k(P).
 *   2. Exact nullspace extraction & exact rank-2 decomposability test for S = 2
 *      (exact for nullity == 1 and nullity == 2 across all t in F_p, plus
 *       pencil / random-C linear constructive upper bound search).
 *
 * Compile to /tmp (NEVER commit binaries to the git worktree):
 *   gcc -O3 -fopenmp sketches/lsb-combiner-workbench/exp2_plucker_c.c -o /tmp/exp2_plucker_c
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

static uint32_t mod_pow(uint64_t a, uint64_t e, uint32_t p) {
    uint64_t r = 1;
    a %= p;
    while (e > 0) {
        if (e & 1) r = (r * a) % p;
        a = (a * a) % p;
        e >>= 1;
    }
    return (uint32_t)r;
}

static uint32_t mod_inv(uint32_t a, uint32_t p) {
    return mod_pow(a, p - 2, p);
}

/* Exact Gaussian elimination mod p on nrows x ncols matrix M (row-major uint32_t).
 * Returns rank. If rref_out != 0, performs full Gauss-Jordan to extract nullspace.
 * piv_cols[0..rank-1] stores pivot column indices.
 */
static int gauss_mod_p(uint32_t *M, int nrows, int ncols, uint32_t p,
                       int rref, int *piv_cols) {
    int r = 0;
    for (int c = 0; c < ncols && r < nrows; c++) {
        int piv = -1;
        for (int i = r; i < nrows; i++) {
            if (M[(size_t)i * ncols + c] != 0) {
                piv = i;
                break;
            }
        }
        if (piv < 0) continue;
        if (piv != r) {
            uint32_t *row_r = M + (size_t)r * ncols;
            uint32_t *row_p = M + (size_t)piv * ncols;
            for (int j = c; j < ncols; j++) {
                uint32_t tmp = row_r[j];
                row_r[j] = row_p[j];
                row_p[j] = tmp;
            }
        }
        uint32_t *row_r = M + (size_t)r * ncols;
        uint32_t inv = mod_inv(row_r[c], p);
        for (int j = c; j < ncols; j++) {
            row_r[j] = (uint32_t)(((uint64_t)row_r[j] * inv) % p);
        }
        int start_i = rref ? 0 : (r + 1);
        #pragma omp parallel for schedule(static) if((nrows - start_i) * (ncols - c) > 65536)
        for (int i = start_i; i < nrows; i++) {
            if (i == r) continue;
            uint32_t *row_i = M + (size_t)i * ncols;
            uint32_t fac = row_i[c];
            if (fac == 0) continue;
            uint32_t neg_fac = (fac == 0) ? 0 : (p - fac);
            for (int j = c; j < ncols; j++) {
                row_i[j] = (uint32_t)((row_i[j] + (uint64_t)neg_fac * row_r[j]) % p);
            }
        }
        if (piv_cols) piv_cols[r] = c;
        r++;
    }
    return r;
}

static int skew_rank_mod_p(const uint32_t *vec, int d, uint32_t p) {
    /* vec has length d*(d-1)/2 storing upper triangle (a < b) of skew matrix Omega */
    uint32_t *A = (uint32_t *)calloc((size_t)d * d, sizeof(uint32_t));
    int idx = 0;
    for (int a = 0; a < d; a++) {
        for (int b = a + 1; b < d; b++) {
            uint32_t v = vec[idx++] % p;
            A[(size_t)a * d + b] = v;
            A[(size_t)b * d + a] = (v == 0) ? 0 : (p - v);
        }
    }
    int rk = gauss_mod_p(A, d, d, p, 0, NULL);
    free(A);
    return rk;
}

/*
 * Input format (stdin):
 *   mode p S d B
 *   For each strip j = 0..B-1:
 *     M_j  (number of points in strip j)
 *     For t = 0..M_j-1:
 *       k_t  phi[t][0] phi[t][1] ... phi[t][d-1]
 *
 * Modes:
 *   "plucker" : build exact Koszul-basis Plucker matrix on Lambda^S(F_p^d),
 *               report nrows, ncols, rank, nullity, and for S=2 with nullity in {1,2}
 *               exact min skew rank in nullspace!
 *   "randc"   : given trials, seed; test random C in F_p^{S x B} for exact linear
 *               solvability of M(C) * vec(A) = delta_k! Also reports rank deficit.
 */
int main(void) {
    omp_set_num_threads(16);
    char mode[32];
    uint32_t p;
    int S, d, B;
    if (scanf("%31s %u %d %d %d", mode, &p, &S, &d, &B) != 5) {
        fprintf(stderr, "Bad header\n");
        return 1;
    }

    int *Ms = (int *)malloc(B * sizeof(int));
    uint32_t **ks = (uint32_t **)malloc(B * sizeof(uint32_t *));
    uint32_t **phis = (uint32_t **)malloc(B * sizeof(uint32_t *));

    for (int j = 0; j < B; j++) {
        if (scanf("%d", &Ms[j]) != 1) return 1;
        int Mj = Ms[j];
        ks[j] = (uint32_t *)malloc(Mj * sizeof(uint32_t));
        phis[j] = (uint32_t *)malloc((size_t)Mj * d * sizeof(uint32_t));
        for (int t = 0; t < Mj; t++) {
            if (scanf("%u", &ks[j][t]) != 1) return 1;
            ks[j][t] %= p;
            for (int c = 0; c < d; c++) {
                if (scanf("%u", &phis[j][(size_t)t * d + c]) != 1) return 1;
                phis[j][(size_t)t * d + c] %= p;
            }
        }
    }

    if (strcmp(mode, "plucker") == 0) {
        /* Precompute strip differences u_t = phi[t] - phi[0], dk_t = k[t] - k[0]
           ensuring dk_1 != 0 (if possible by swapping) */
        long long total_rows = 0;
        for (int j = 0; j < B; j++) {
            int Mj = Ms[j];
            if (Mj < S + 2) continue;
            if (S == 1) total_rows += (Mj - 2);
            else if (S == 2) total_rows += (long long)(Mj - 2) * (Mj - 3) / 2;
            else if (S == 3) total_rows += (long long)(Mj - 2) * (Mj - 3) * (Mj - 4) / 6;
        }
        long long ncols = 0;
        if (S == 1) ncols = d;
        else if (S == 2) ncols = (long long)d * (d - 1) / 2;
        else if (S == 3) ncols = (long long)d * (d - 1) * (d - 2) / 6;

        if (ncols == 0 || total_rows == 0) {
            printf("PLUCKER nrows=%lld ncols=%lld rank=0 nullity=%lld min_skew_rank=-1\n",
                   total_rows, ncols, ncols);
            return 0;
        }

        uint32_t *Mat = (uint32_t *)calloc((size_t)total_rows * ncols, sizeof(uint32_t));
        if (!Mat) {
            fprintf(stderr, "OOM allocating %lld x %lld\n", total_rows, ncols);
            return 2;
        }

        long long r_idx = 0;
        for (int j = 0; j < B; j++) {
            int Mj = Ms[j];
            if (Mj < S + 2) continue;
            /* Ensure dk[1] != 0 by swapping if needed */
            int swap_t = -1;
            for (int t = 1; t < Mj; t++) {
                if ((ks[j][t] + p - ks[j][0]) % p != 0) {
                    swap_t = t;
                    break;
                }
            }
            if (swap_t < 0) continue;
            if (swap_t != 1) {
                uint32_t tk = ks[j][1]; ks[j][1] = ks[j][swap_t]; ks[j][swap_t] = tk;
                for (int c = 0; c < d; c++) {
                    uint32_t tp = phis[j][(size_t)1 * d + c];
                    phis[j][(size_t)1 * d + c] = phis[j][(size_t)swap_t * d + c];
                    phis[j][(size_t)swap_t * d + c] = tp;
                }
            }
            uint32_t *dk = (uint32_t *)malloc(Mj * sizeof(uint32_t));
            uint32_t *u = (uint32_t *)malloc((size_t)Mj * d * sizeof(uint32_t));
            for (int t = 1; t < Mj; t++) {
                dk[t] = (ks[j][t] + p - ks[j][0]) % p;
                for (int c = 0; c < d; c++) {
                    u[(size_t)t * d + c] = (phis[j][(size_t)t * d + c] + p - phis[j][c]) % p;
                }
            }

            if (S == 1) {
                uint32_t dk1 = dk[1];
                for (int t = 2; t < Mj; t++) {
                    uint32_t *row = Mat + (size_t)r_idx * ncols;
                    uint32_t dkt = dk[t];
                    for (int a = 0; a < d; a++) {
                        uint64_t val = (uint64_t)dk1 * u[(size_t)t * d + a]
                                     + (uint64_t)(p - dkt) * u[(size_t)1 * d + a];
                        row[a] = (uint32_t)(val % p);
                    }
                    r_idx++;
                }
            } else if (S == 2) {
                uint32_t dk1 = dk[1];
                for (int t2 = 2; t2 < Mj; t2++) {
                    uint32_t dk2 = dk[t2];
                    for (int t3 = t2 + 1; t3 < Mj; t3++) {
                        uint32_t dk3 = dk[t3];
                        uint32_t *row = Mat + (size_t)r_idx * ncols;
                        const uint32_t *u1 = u + (size_t)1 * d;
                        const uint32_t *u2 = u + (size_t)t2 * d;
                        const uint32_t *u3 = u + (size_t)t3 * d;
                        int col = 0;
                        for (int a = 0; a < d; a++) {
                            uint32_t u1a = u1[a], u2a = u2[a], u3a = u3[a];
                            for (int b = a + 1; b < d; b++) {
                                uint64_t m23 = ((uint64_t)u2a * u3[b] + (uint64_t)(p - u2[b]) * u3a) % p;
                                uint64_t m13 = ((uint64_t)u1a * u3[b] + (uint64_t)(p - u1[b]) * u3a) % p;
                                uint64_t m12 = ((uint64_t)u1a * u2[b] + (uint64_t)(p - u1[b]) * u2a) % p;
                                uint64_t v = ((uint64_t)dk1 * m23 + (uint64_t)(p - dk2) * m13 + (uint64_t)dk3 * m12) % p;
                                row[col++] = (uint32_t)v;
                            }
                        }
                        r_idx++;
                    }
                }
            } else if (S == 3) {
                uint32_t dk1 = dk[1];
                for (int t2 = 2; t2 < Mj; t2++) {
                    uint32_t dk2 = dk[t2];
                    for (int t3 = t2 + 1; t3 < Mj; t3++) {
                        uint32_t dk3 = dk[t3];
                        for (int t4 = t3 + 1; t4 < Mj; t4++) {
                            uint32_t dk4 = dk[t4];
                            uint32_t *row = Mat + (size_t)r_idx * ncols;
                            const uint32_t *u1 = u + (size_t)1 * d;
                            const uint32_t *u2 = u + (size_t)t2 * d;
                            const uint32_t *u3 = u + (size_t)t3 * d;
                            const uint32_t *u4 = u + (size_t)t4 * d;
                            int col = 0;
                            for (int a = 0; a < d; a++) {
                                for (int b = a + 1; b < d; b++) {
                                    uint64_t ab12 = ((uint64_t)u1[a] * u2[b] + (uint64_t)(p - u1[b]) * u2[a]) % p;
                                    uint64_t ab13 = ((uint64_t)u1[a] * u3[b] + (uint64_t)(p - u1[b]) * u3[a]) % p;
                                    uint64_t ab14 = ((uint64_t)u1[a] * u4[b] + (uint64_t)(p - u1[b]) * u4[a]) % p;
                                    uint64_t ab23 = ((uint64_t)u2[a] * u3[b] + (uint64_t)(p - u2[b]) * u3[a]) % p;
                                    uint64_t ab24 = ((uint64_t)u2[a] * u4[b] + (uint64_t)(p - u2[b]) * u4[a]) % p;
                                    uint64_t ab34 = ((uint64_t)u3[a] * u4[b] + (uint64_t)(p - u3[b]) * u4[a]) % p;
                                    for (int c = b + 1; c < d; c++) {
                                        /* det(2,3,4) = ab23*u4c - ab24*u3c + ab34*u2c */
                                        uint64_t d234 = (ab23 * u4[c] + (p - ab24) * u3[c] + ab34 * u2[c]) % p;
                                        uint64_t d134 = (ab13 * u4[c] + (p - ab14) * u3[c] + ab34 * u1[c]) % p;
                                        uint64_t d124 = (ab12 * u4[c] + (p - ab14) * u2[c] + ab24 * u1[c]) % p;
                                        uint64_t d123 = (ab12 * u3[c] + (p - ab13) * u2[c] + ab23 * u1[c]) % p;
                                        uint64_t v = ((uint64_t)dk1 * d234
                                                    + (uint64_t)(p - dk2) * d134
                                                    + (uint64_t)dk3 * d124
                                                    + (uint64_t)(p - dk4) * d123) % p;
                                        row[col++] = (uint32_t)v;
                                    }
                                }
                            }
                            r_idx++;
                        }
                    }
                }
            }
            free(dk);
            free(u);
        }

        int *piv_cols = (int *)malloc((size_t)ncols * sizeof(int));
        int need_rref = (S == 2);
        int rank = gauss_mod_p(Mat, (int)r_idx, (int)ncols, p, need_rref, piv_cols);
        long long nullity = ncols - rank;

        int min_skew_rk = -1;
        if (S == 2 && nullity >= 1 && nullity <= 4) {
            /* Extract nullspace basis vectors */
            uint8_t *is_piv = (uint8_t *)calloc((size_t)ncols, 1);
            for (int i = 0; i < rank; i++) is_piv[piv_cols[i]] = 1;
            int *free_cols = (int *)malloc((size_t)nullity * sizeof(int));
            int fi = 0;
            for (int c = 0; c < ncols; c++) {
                if (!is_piv[c]) free_cols[fi++] = c;
            }
            uint32_t *basis = (uint32_t *)calloc((size_t)nullity * ncols, sizeof(uint32_t));
            for (int k = 0; k < nullity; k++) {
                uint32_t *bv = basis + (size_t)k * ncols;
                int fc = free_cols[k];
                bv[fc] = 1;
                for (int i = 0; i < rank; i++) {
                    uint32_t entry = Mat[(size_t)i * ncols + fc];
                    if (entry != 0) bv[piv_cols[i]] = p - entry;
                }
            }
            if (nullity == 1) {
                min_skew_rk = skew_rank_mod_p(basis, d, p);
            } else if (nullity == 2) {
                min_skew_rk = skew_rank_mod_p(basis + (size_t)ncols, d, p);
                uint32_t *comb = (uint32_t *)malloc((size_t)ncols * sizeof(uint32_t));
                for (uint32_t t = 0; t < p; t++) {
                    for (int c = 0; c < ncols; c++) {
                        comb[c] = (uint32_t)((basis[c] + (uint64_t)t * basis[(size_t)ncols + c]) % p);
                    }
                    int rk = skew_rank_mod_p(comb, d, p);
                    if (rk > 0 && rk < min_skew_rk) min_skew_rk = rk;
                    if (min_skew_rk == 2) break;
                }
                free(comb);
            } else {
                /* nullity 3 or 4: check basis vectors and random samples */
                min_skew_rk = d;
                uint32_t *comb = (uint32_t *)malloc((size_t)ncols * sizeof(uint32_t));
                for (int k = 0; k < nullity; k++) {
                    int rk = skew_rank_mod_p(basis + (size_t)k * ncols, d, p);
                    if (rk > 0 && rk < min_skew_rk) min_skew_rk = rk;
                }
                uint64_t st = 123456789ULL + p * 31 + d;
                for (int tr = 0; tr < 256 && min_skew_rk > 2; tr++) {
                    memset(comb, 0, (size_t)ncols * sizeof(uint32_t));
                    for (int k = 0; k < nullity; k++) {
                        st = st * 6364136223846793005ULL + 1442695040888963407ULL;
                        uint32_t coef = (uint32_t)((st >> 33) % p);
                        const uint32_t *bv = basis + (size_t)k * ncols;
                        for (int c = 0; c < ncols; c++) {
                            comb[c] = (uint32_t)((comb[c] + (uint64_t)coef * bv[c]) % p);
                        }
                    }
                    int rk = skew_rank_mod_p(comb, d, p);
                    if (rk > 0 && rk < min_skew_rk) min_skew_rk = rk;
                }
                free(comb);
            }
            free(is_piv);
            free(free_cols);
            free(basis);
        }

        printf("PLUCKER nrows=%lld ncols=%lld rank=%d nullity=%lld min_skew_rank=%d\n",
               r_idx, ncols, rank, nullity, min_skew_rk);
        free(piv_cols);
        free(Mat);
    } else if (strcmp(mode, "randc") == 0) {
        int trials;
        uint64_t seed;
        if (scanf("%d %llu", &trials, (unsigned long long *)&seed) != 2) return 1;
        /* Count total difference rows = sum_j (M_j - 1) */
        int nrows = 0;
        for (int j = 0; j < B; j++) {
            if (Ms[j] >= 2) nrows += (Ms[j] - 1);
        }
        int ncols = S * d;
        int aug_cols = ncols + 1;

        /* Precompute strip diffs */
        uint32_t *dk_all = (uint32_t *)malloc(nrows * sizeof(uint32_t));
        uint32_t *u_all = (uint32_t *)malloc((size_t)nrows * d * sizeof(uint32_t));
        int *strip_of_row = (int *)malloc(nrows * sizeof(int));
        int ri = 0;
        for (int j = 0; j < B; j++) {
            for (int t = 1; t < Ms[j]; t++) {
                dk_all[ri] = (ks[j][t] + p - ks[j][0]) % p;
                for (int c = 0; c < d; c++) {
                    u_all[(size_t)ri * d + c] = (phis[j][(size_t)t * d + c] + p - phis[j][c]) % p;
                }
                strip_of_row[ri] = j;
                ri++;
            }
        }

        int solved = 0;
        int solved_trial = -1;
        int best_rank = -1;

        #pragma omp parallel for schedule(dynamic, 4)
        for (int tr = 0; tr < trials; tr++) {
            if (solved) continue;
            uint64_t st = seed + (uint64_t)tr * 0x9E3779B97F4A7C15ULL + 1;
            uint32_t *C = (uint32_t *)malloc((size_t)B * S * sizeof(uint32_t));
            for (int j = 0; j < B; j++) {
                for (int r = 0; r < S; r++) {
                    st = st * 6364136223846793005ULL + 1442695040888963407ULL;
                    C[j * S + r] = (uint32_t)((st >> 33) % p);
                }
                if (C[j * S] == 0) C[j * S] = 1;
            }
            uint32_t *Aug = (uint32_t *)malloc((size_t)nrows * aug_cols * sizeof(uint32_t));
            for (int i = 0; i < nrows; i++) {
                int j = strip_of_row[i];
                uint32_t *row = Aug + (size_t)i * aug_cols;
                const uint32_t *ui = u_all + (size_t)i * d;
                for (int r = 0; r < S; r++) {
                    uint32_t cj = C[j * S + r];
                    for (int c = 0; c < d; c++) {
                        row[r * d + c] = (uint32_t)(((uint64_t)cj * ui[c]) % p);
                    }
                }
                row[ncols] = dk_all[i];
            }
            /* Sequential elimination inside thread */
            int rk = 0;
            for (int col = 0; col < ncols && rk < nrows; col++) {
                int piv = -1;
                for (int i = rk; i < nrows; i++) {
                    if (Aug[(size_t)i * aug_cols + col] != 0) { piv = i; break; }
                }
                if (piv < 0) continue;
                if (piv != rk) {
                    uint32_t *rr = Aug + (size_t)rk * aug_cols;
                    uint32_t *rp = Aug + (size_t)piv * aug_cols;
                    for (int k = col; k < aug_cols; k++) {
                        uint32_t tmp = rr[k]; rr[k] = rp[k]; rp[k] = tmp;
                    }
                }
                uint32_t *rr = Aug + (size_t)rk * aug_cols;
                uint32_t inv = mod_inv(rr[col], p);
                for (int k = col; k < aug_cols; k++) {
                    rr[k] = (uint32_t)(((uint64_t)rr[k] * inv) % p);
                }
                for (int i = rk + 1; i < nrows; i++) {
                    uint32_t *ri_ptr = Aug + (size_t)i * aug_cols;
                    uint32_t fac = ri_ptr[col];
                    if (fac == 0) continue;
                    uint32_t nf = p - fac;
                    for (int k = col; k < aug_cols; k++) {
                        ri_ptr[k] = (uint32_t)((ri_ptr[k] + (uint64_t)nf * rr[k]) % p);
                    }
                }
                rk++;
            }
            int ok = 1;
            for (int i = rk; i < nrows; i++) {
                if (Aug[(size_t)i * aug_cols + ncols] != 0) { ok = 0; break; }
            }
            #pragma omp critical
            {
                if (rk > best_rank) best_rank = rk;
                if (ok && !solved) {
                    solved = 1;
                    solved_trial = tr;
                }
            }
            free(Aug);
            free(C);
        }
        printf("RANDC nrows=%d ncols=%d best_rank=%d solved=%d trial=%d\n",
               nrows, ncols, best_rank, solved, solved_trial);
        free(dk_all);
        free(u_all);
        free(strip_of_row);
    } else if (strcmp(mode, "coord") == 0) {
        int restarts, max_sweeps;
        uint64_t seed;
        if (scanf("%d %d %llu", &restarts, &max_sweeps, (unsigned long long *)&seed) != 3) return 1;
        int nrows = 0;
        for (int j = 0; j < B; j++) {
            if (Ms[j] >= 2) nrows += (Ms[j] - 1);
        }
        int ncols = S * d;
        int aug_cols = ncols + 1;

        uint32_t *dk_all = (uint32_t *)malloc(nrows * sizeof(uint32_t));
        uint32_t *u_all = (uint32_t *)malloc((size_t)nrows * d * sizeof(uint32_t));
        int *strip_of_row = (int *)malloc(nrows * sizeof(int));
        int ri = 0;
        for (int j = 0; j < B; j++) {
            for (int t = 1; t < Ms[j]; t++) {
                dk_all[ri] = (ks[j][t] + p - ks[j][0]) % p;
                for (int c = 0; c < d; c++) {
                    u_all[(size_t)ri * d + c] = (phis[j][(size_t)t * d + c] + p - phis[j][c]) % p;
                }
                strip_of_row[ri] = j;
                ri++;
            }
        }

        int solved = 0;
        int best_inc_global = nrows;
        int solved_restart = -1;
        uint32_t *best_C_out = (uint32_t *)calloc((size_t)B * S, sizeof(uint32_t));

        #pragma omp parallel for schedule(dynamic, 1)
        for (int rst = 0; rst < restarts; rst++) {
            if (solved) continue;
            uint64_t st = seed + (uint64_t)rst * 0x9E3779B97F4A7C15ULL + 17;
            uint32_t *C = (uint32_t *)malloc((size_t)B * S * sizeof(uint32_t));
            uint32_t *Aug = (uint32_t *)malloc((size_t)nrows * aug_cols * sizeof(uint32_t));
            int *ord = (int *)malloc(B * sizeof(int));

            for (int j = 0; j < B; j++) {
                ord[j] = j;
                for (int r = 0; r < S; r++) {
                    st = st * 6364136223846793005ULL + 1442695040888963407ULL;
                    C[j * S + r] = (uint32_t)((st >> 33) % p);
                }
                if (C[j * S] == 0) C[j * S] = 1;
            }

            /* Inline helper macro-style eval via block */
            int cur_inc = nrows;
            for (int eval_init = 0; eval_init < 1; eval_init++) {
                for (int i = 0; i < nrows; i++) {
                    int j = strip_of_row[i];
                    uint32_t *row = Aug + (size_t)i * aug_cols;
                    const uint32_t *ui = u_all + (size_t)i * d;
                    for (int r = 0; r < S; r++) {
                        uint32_t cj = C[j * S + r];
                        for (int c = 0; c < d; c++) {
                            row[r * d + c] = (uint32_t)(((uint64_t)cj * ui[c]) % p);
                        }
                    }
                    row[ncols] = dk_all[i];
                }
                int rk = 0;
                for (int col = 0; col < ncols && rk < nrows; col++) {
                    int piv = -1;
                    for (int i = rk; i < nrows; i++) {
                        if (Aug[(size_t)i * aug_cols + col] != 0) { piv = i; break; }
                    }
                    if (piv < 0) continue;
                    if (piv != rk) {
                        uint32_t *rr = Aug + (size_t)rk * aug_cols;
                        uint32_t *rp = Aug + (size_t)piv * aug_cols;
                        for (int k = col; k < aug_cols; k++) {
                            uint32_t tmp = rr[k]; rr[k] = rp[k]; rp[k] = tmp;
                        }
                    }
                    uint32_t *rr = Aug + (size_t)rk * aug_cols;
                    uint32_t inv = mod_inv(rr[col], p);
                    for (int k = col; k < aug_cols; k++) {
                        rr[k] = (uint32_t)(((uint64_t)rr[k] * inv) % p);
                    }
                    for (int i = rk + 1; i < nrows; i++) {
                        uint32_t *ri_ptr = Aug + (size_t)i * aug_cols;
                        uint32_t fac = ri_ptr[col];
                        if (fac == 0) continue;
                        uint32_t nf = p - fac;
                        for (int k = col; k < aug_cols; k++) {
                            ri_ptr[k] = (uint32_t)((ri_ptr[k] + (uint64_t)nf * rr[k]) % p);
                        }
                    }
                    rk++;
                }
                int inc = 0;
                for (int i = rk; i < nrows; i++) {
                    if (Aug[(size_t)i * aug_cols + ncols] != 0) inc++;
                }
                cur_inc = inc;
            }

            if (cur_inc == 0) {
                #pragma omp critical
                {
                    if (!solved) {
                        solved = 1;
                        best_inc_global = 0;
                        solved_restart = rst;
                        memcpy(best_C_out, C, (size_t)B * S * sizeof(uint32_t));
                    }
                }
            }

            for (int sw = 0; sw < max_sweeps && !solved && cur_inc > 0; sw++) {
                int improved = 0;
                /* Fisher-Yates shuffle strip order */
                for (int j = B - 1; j > 0; j--) {
                    st = st * 6364136223846793005ULL + 1442695040888963407ULL;
                    int k = (int)((st >> 33) % (uint64_t)(j + 1));
                    int tmp = ord[j]; ord[j] = ord[k]; ord[k] = tmp;
                }
                for (int oi = 0; oi < B && !solved && cur_inc > 0; oi++) {
                    int j = ord[oi];
                    for (int coord = 0; coord < S && !solved && cur_inc > 0; coord++) {
                        uint32_t orig_val = C[j * S + coord];
                        uint32_t best_val = orig_val;
                        for (uint32_t val = 0; val < p; val++) {
                            if (val == orig_val) continue;
                            C[j * S + coord] = val;
                            /* Check non-all-zero row */
                            int nz = 0;
                            for (int r = 0; r < S; r++) if (C[j * S + r] != 0) nz = 1;
                            if (!nz) continue;

                            for (int i = 0; i < nrows; i++) {
                                int sj = strip_of_row[i];
                                uint32_t *row = Aug + (size_t)i * aug_cols;
                                const uint32_t *ui = u_all + (size_t)i * d;
                                for (int r = 0; r < S; r++) {
                                    uint32_t cj = C[sj * S + r];
                                    for (int c = 0; c < d; c++) {
                                        row[r * d + c] = (uint32_t)(((uint64_t)cj * ui[c]) % p);
                                    }
                                }
                                row[ncols] = dk_all[i];
                            }
                            int rk = 0;
                            for (int col = 0; col < ncols && rk < nrows; col++) {
                                int piv = -1;
                                for (int i = rk; i < nrows; i++) {
                                    if (Aug[(size_t)i * aug_cols + col] != 0) { piv = i; break; }
                                }
                                if (piv < 0) continue;
                                if (piv != rk) {
                                    uint32_t *rr = Aug + (size_t)rk * aug_cols;
                                    uint32_t *rp = Aug + (size_t)piv * aug_cols;
                                    for (int k = col; k < aug_cols; k++) {
                                        uint32_t tmp = rr[k]; rr[k] = rp[k]; rp[k] = tmp;
                                    }
                                }
                                uint32_t *rr = Aug + (size_t)rk * aug_cols;
                                uint32_t inv = mod_inv(rr[col], p);
                                for (int k = col; k < aug_cols; k++) {
                                    rr[k] = (uint32_t)(((uint64_t)rr[k] * inv) % p);
                                }
                                for (int i = rk + 1; i < nrows; i++) {
                                    uint32_t *ri_ptr = Aug + (size_t)i * aug_cols;
                                    uint32_t fac = ri_ptr[col];
                                    if (fac == 0) continue;
                                    uint32_t nf = p - fac;
                                    for (int k = col; k < aug_cols; k++) {
                                        ri_ptr[k] = (uint32_t)((ri_ptr[k] + (uint64_t)nf * rr[k]) % p);
                                    }
                                }
                                rk++;
                            }
                            int inc = 0;
                            for (int i = rk; i < nrows; i++) {
                                if (Aug[(size_t)i * aug_cols + ncols] != 0) inc++;
                            }
                            if (inc < cur_inc) {
                                cur_inc = inc;
                                best_val = val;
                                improved = 1;
                                if (cur_inc == 0) {
                                    #pragma omp critical
                                    {
                                        if (!solved) {
                                            solved = 1;
                                            best_inc_global = 0;
                                            solved_restart = rst;
                                            memcpy(best_C_out, C, (size_t)B * S * sizeof(uint32_t));
                                        }
                                    }
                                    break;
                                }
                            }
                        }
                        C[j * S + coord] = best_val;
                    }
                }
                if (!improved) break;
            }

            #pragma omp critical
            {
                if (cur_inc < best_inc_global) {
                    best_inc_global = cur_inc;
                }
            }
            free(ord);
            free(Aug);
            free(C);
        }

        printf("COORD nrows=%d ncols=%d solved=%d best_inc=%d restart=%d",
               nrows, ncols, solved, best_inc_global, solved_restart);
        if (solved) {
            printf(" C=");
            for (int i = 0; i < B * S; i++) {
                printf("%s%u", i ? "," : "", best_C_out[i]);
            }
        }
        printf("\n");
        free(best_C_out);
        free(dk_all);
        free(u_all);
        free(strip_of_row);
    }

    for (int j = 0; j < B; j++) {
        free(ks[j]);
        free(phis[j]);
    }
    free(Ms);
    free(ks);
    free(phis);
    return 0;
}
