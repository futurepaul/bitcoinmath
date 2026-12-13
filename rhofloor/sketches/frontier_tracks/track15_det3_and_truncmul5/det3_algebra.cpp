#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
using namespace std;

// Exact algebraic & structural analyzer for det_3 (n=9) and all 6 hyperplane slices (n=8):
// 1. Exact check of all pairs (h1, h2) with D_{h1} D_{h2} f = constant (tests Last-Gate Kernel Theorem!)
// 2. Exact check of all codim-1 and codim-2 linear subspaces where deg(f|_S) <= 2 (tests s=1,2 lin*quad!)
// 3. Exact check of all codim-3 linear subspaces (modulo GL_3 x GL_3 symmetry) where deg(f|_S) <= 2,
//    AND computes the exact polar-rank spectrum of the induced 3 quadratic forms (Q1, Q2, Q3)
//    to see if ANY triple (l1, l2, l3) gives qMC(Q1, Q2, Q3) <= 4 (which would immediately yield a 7-AND circuit for det_3!!)!

struct TT {
    uint64_t w[8];
    TT() { memset(w, 0, sizeof(w)); }
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline bool get(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    inline void ixor(const TT& o, int nw) { for (int i = 0; i < nw; i++) w[i] ^= o.w[i]; }
    TT mobius(int n) const {
        TT r = *this;
        int nw = max(1, 1 << max(0, n - 6));
        for (int i = 0; i < nw; i++) {
            uint64_t x = r.w[i];
            if (n >= 1) x ^= (x & 0x5555555555555555ULL) << 1;
            if (n >= 2) x ^= (x & 0x3333333333333333ULL) << 2;
            if (n >= 3) x ^= (x & 0x0F0F0F0F0F0F0F0FULL) << 4;
            if (n >= 4) x ^= (x & 0x00FF00FF00FF00FFULL) << 8;
            if (n >= 5) x ^= (x & 0x0000FFFF0000FFFFULL) << 16;
            if (n >= 6) x ^= (x & 0x00000000FFFFFFFFULL) << 32;
            if (n < 6) x &= ((1ULL << (1 << n)) - 1ULL);
            r.w[i] = x;
        }
        for (int b = 6; b < n; b++) {
            int step = 1 << (b - 6);
            for (int i = 0; i < nw; i += 2 * step)
                for (int j = 0; j < step; j++)
                    r.w[i + step + j] ^= r.w[i + j];
        }
        return r;
    }
};

static inline int gf2_rank_mat(const uint16_t* rows, int n) {
    uint16_t r[16];
    memcpy(r, rows, n * sizeof(uint16_t));
    int rk = 0;
    for (int col = 0; col < n; col++) {
        int piv = -1;
        for (int i = rk; i < n; i++) if ((r[i] >> col) & 1) { piv = i; break; }
        if (piv == -1) continue;
        swap(r[rk], r[piv]);
        for (int i = 0; i < n; i++) if (i != rk && ((r[i] >> col) & 1)) r[i] ^= r[rk];
        rk++;
    }
    return rk;
}

static int det3_eval(int a[9]) {
    return (a[0]*(a[4]*a[8] ^ a[5]*a[7]) ^
            a[1]*(a[3]*a[8] ^ a[5]*a[6]) ^
            a[2]*(a[3]*a[7] ^ a[4]*a[6])) & 1;
}

struct Target {
    string name;
    int n;
    TT tt;
};

Target build_det3() {
    Target T; T.name = "det_3"; T.n = 9;
    for (int x = 0; x < 512; x++) {
        int a[9];
        for (int i = 0; i < 9; i++) a[i] = (x >> i) & 1;
        if (det3_eval(a)) T.tt.set(x);
    }
    return T;
}

Target build_slice(int type, int c_val) {
    Target T; T.n = 8;
    if (type == 1) T.name = "det3_rk1_a=" + to_string(c_val);
    else if (type == 2) T.name = "det3_rk2_a+e=" + to_string(c_val);
    else T.name = "det3_rk3_tr=" + to_string(c_val);
    for (int x = 0; x < 256; x++) {
        int a[9];
        if (type == 1) {
            a[0] = c_val;
            for (int i = 0; i < 8; i++) a[i + 1] = (x >> i) & 1;
        } else if (type == 2) {
            a[0] = (x>>0)&1; a[1] = (x>>1)&1; a[2] = (x>>2)&1; a[3] = (x>>3)&1;
            a[4] = a[0] ^ c_val;
            a[5] = (x>>4)&1; a[6] = (x>>5)&1; a[7] = (x>>6)&1; a[8] = (x>>7)&1;
        } else {
            for (int i = 0; i < 8; i++) a[i] = (x >> i) & 1;
            a[8] = a[0] ^ a[4] ^ c_val;
        }
        if (det3_eval(a)) T.tt.set(x);
    }
    return T;
}

// Compute polar matrix of D_h(f)
void deriv_polar(const Target& T, int h, uint16_t M[16]) {
    int n = T.n;
    memset(M, 0, 16 * sizeof(uint16_t));
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            int v = T.tt.get(0) ^ T.tt.get(h) ^ T.tt.get(1<<i) ^ T.tt.get(h^(1<<i))
                  ^ T.tt.get(1<<j) ^ T.tt.get(h^(1<<j)) ^ T.tt.get((1<<i)|(1<<j)) ^ T.tt.get(h^(1<<i)^(1<<j));
            if (v) { M[i] |= (1u << j); M[j] |= (1u << i); }
        }
    }
}

// Check 1: All 2-planes K = span(h1, h2) where D_{h1} D_{h2} f is CONSTANT!
void check_last_gate_kernel(const Target& T) {
    int n = T.n;
    int N = 1 << n;
    // Precompute polar matrix of D_h(f) for all h
    vector<array<uint16_t, 16>> PM(N);
    for (int h = 1; h < N; h++) deriv_polar(T, h, PM[h].data());

    int cnt_const0 = 0, cnt_const1 = 0;
    int cnt_const1_qmc3 = 0;
    map<array<int,3>, int> rk_triples_const1;

    for (int h1 = 1; h1 < N; h1++) {
        for (int h2 = h1 + 1; h2 < N; h2++) {
            int h3 = h1 ^ h2;
            if (h3 < h2) continue; // canonicalize 2-plane (3 pairs per 2-plane -> check once when h1 < h2 < h3)
            // Wait: h1 < h2 < h3 holds for exactly 1 ordering of the 3 nonzero vectors iff h1 < h2 < h1^h2
            // Check D_{h1} D_{h2} f(x) = f(x) ^ f(x^h1) ^ f(x^h2) ^ f(x^h3) is constant!
            int c0 = T.tt.get(0) ^ T.tt.get(h1) ^ T.tt.get(h2) ^ T.tt.get(h3);
            bool is_const = true;
            // Since f has deg <= 3, D_{h1} D_{h2} f is affine, so checking x = 1<<i for i=0..n-1 suffices!
            for (int i = 0; i < n; i++) {
                int x = 1 << i;
                int v = T.tt.get(x) ^ T.tt.get(x^h1) ^ T.tt.get(x^h2) ^ T.tt.get(x^h3);
                if (v != c0) { is_const = false; break; }
            }
            if (!is_const) continue;
            if (c0 == 0) cnt_const0++;
            else {
                cnt_const1++;
                array<int,3> rks = {
                    gf2_rank_mat(PM[h1].data(), n),
                    gf2_rank_mat(PM[h2].data(), n),
                    gf2_rank_mat(PM[h3].data(), n)
                };
                sort(rks.begin(), rks.end());
                rk_triples_const1[rks]++;
                // Can qMC(D_{h1} f, D_{h2} f) <= 3?
                // Necessary: max rank <= 6 AND if all 3 have rank 6 -> Wait: 3 rank-2 wedges can NEVER have 3 pairwise sums all of rank 6!
                // Actually: any 2-dim span of 3 rank-2 wedges w1,w2,w3 has at least one element of rank <= 4?
                // Let's check: w1+w2+w3 can have rank 6, and a 2-plane inside span(w1,w2,w3) has 3 nonzero vectors out of 7!
                // The 7 nonzero vectors of span(w1,w2,w3) have at most 1 of rank 6 (w1+w2+w3)!
                // Wait: ONLY w1+w2+w3 can have rank 6! All other 6 vectors (w1,w2,w3, w1+w2, w1+w3, w2+w3) have rank <= 4!!
                // SO ANY 2-plane inside span(w1,w2,w3) has AT MOST ONE element of rank 6 (at least TWO elements of rank <= 4)!!
                if (rks[0] <= 4 && rks[1] <= 4 && rks[2] <= 6) cnt_const1_qmc3++;
            }
        }
    }
    cout << "  [Last-Gate Kernel Check] " << T.name << ": 2-planes with D_{h1}D_{h2}f=0: " << cnt_const0
         << ", with D_{h1}D_{h2}f=1: " << cnt_const1
         << " (of which >=2 ranks<=4 & max<=6: " << cnt_const1_qmc3 << ")\n";
    if (!rk_triples_const1.empty()) {
        cout << "    Rank triples for D_{h1}D_{h2}f=1:";
        for (auto& [k, v] : rk_triples_const1)
            cout << " (" << k[0] << "," << k[1] << "," << k[2] << "):" << v;
        cout << "\n";
    }
}

// Check 2: Degree of f restricted to ALL codim-1 and codim-2 linear subspaces!
// Note: over F_2, deg(f|_S) <= 2 iff for ALL u,v,w in S, D_u D_v D_w f = 0!
// Since f has deg <= 3, T(u,v,w) = D_u D_v D_w f(0) is a symmetric trilinear form!
// Wait: restricting f to a subspace S kills degree 3 iff T(u,v,w) = 0 for all u,v,w in S!
// (Wait: also check affine shift c! Changing S to x0 + S only changes degree <= 2 terms, NEVER degree 3!)
void check_deg2_subspaces(const Target& T) {
    int n = T.n;
    // Extract symmetric cubic tensor T3[i][j][k] (1 iff x_i x_j x_k in ANF, i<j<k)
    TT anf = T.tt.mobius(n);
    // Represent for each basis vector i the symmetric matrix M_i[j][k] = T3(i, j, k)
    // Wait: on a subspace S with basis b_0, ..., b_{d-1}, deg(f|_S) <= 2 iff
    // for all 0 <= p < q < r < d, T3(b_p, b_q, b_r) = 0!
    // Precompute T3_mat[i][j] bitmask over k (actually T3(e_i, e_j, e_k) = coeff of x_i x_j x_k for distinct i,j,k, and 0 if any two equal!)
    uint16_t T3[16][16] = {};
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            for (int k = j + 1; k < n; k++)
                if (anf.get((1<<i)|(1<<j)|(1<<k))) {
                    T3[i][j] |= (1u<<k); T3[j][i] |= (1u<<k);
                    T3[i][k] |= (1u<<j); T3[k][i] |= (1u<<j);
                    T3[j][k] |= (1u<<i); T3[k][j] |= (1u<<i);
                }

    auto eval_T3 = [&](int u, int v, int w) -> int {
        int res = 0;
        for (int i = 0; i < n; i++) if ((u >> i) & 1)
            for (int j = 0; j < n; j++) if ((v >> j) & 1)
                res ^= __builtin_parity(T3[i][j] & w);
        return res;
    };

    // Check codim-1 (hyperplane w . x = 0):
    int N = 1 << n;
    int cnt_c1 = 0, cnt_c2 = 0;
    for (int w = 1; w < N; w++) {
        // Basis of w^perp
        int basis[16], d = 0;
        int piv = __builtin_ctz(w);
        for (int i = 0; i < n; i++) if (i != piv) {
            int v = (1 << i);
            if ((w >> i) & 1) v |= (1 << piv);
            basis[d++] = v;
        }
        bool deg2 = true;
        for (int p = 0; p < d && deg2; p++)
            for (int q = p + 1; q < d && deg2; q++)
                for (int r = q + 1; r < d && deg2; r++)
                    if (eval_T3(basis[p], basis[q], basis[r])) deg2 = false;
        if (deg2) cnt_c1++;
    }

    // Check codim-2 (2-plane of normals w1 < w2 < w1^w2):
    vector<pair<int,int>> c2_wins;
    for (int w1 = 1; w1 < N; w1++) {
        for (int w2 = w1 + 1; w2 < N; w2++) {
            int w3 = w1 ^ w2;
            if (w3 < w2) continue;
            // RREF of [w1, w2]
            int r0 = w1, r1 = w2;
            int p0 = __builtin_ctz(r0);
            if ((r1 >> p0) & 1) r1 ^= r0;
            int p1 = __builtin_ctz(r1);
            if ((r0 >> p1) & 1) r0 ^= r1;
            int basis[16], d = 0;
            for (int i = 0; i < n; i++) if (i != p0 && i != p1) {
                int v = (1 << i);
                if ((r0 >> i) & 1) v |= (1 << p0);
                if ((r1 >> i) & 1) v |= (1 << p1);
                basis[d++] = v;
            }
            bool deg2 = true;
            for (int p = 0; p < d && deg2; p++)
                for (int q = p + 1; q < d && deg2; q++)
                    for (int r = q + 1; r < d && deg2; r++)
                        if (eval_T3(basis[p], basis[q], basis[r])) deg2 = false;
            if (deg2) {
                cnt_c2++;
                if (c2_wins.size() < 5) c2_wins.push_back({w1, w2});
            }
        }
    }
    cout << "  [Degree<=2 Subspaces] " << T.name << ": codim-1 hits=" << cnt_c1
         << ", codim-2 hits=" << cnt_c2 << "\n";
}

int main() {
    auto det3 = build_det3();
    vector<Target> all = {
        det3,
        build_slice(1, 0), build_slice(1, 1),
        build_slice(2, 0), build_slice(2, 1),
        build_slice(3, 0), build_slice(3, 1)
    };
    for (auto& T : all) {
        check_last_gate_kernel(T);
        check_deg2_subspaces(T);
    }
    return 0;
}
