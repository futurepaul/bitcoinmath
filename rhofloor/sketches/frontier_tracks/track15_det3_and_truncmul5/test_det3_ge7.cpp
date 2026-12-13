#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
using namespace std;

// Test whether MC(det_3|_H) >= 6 on EACH of the 3 GL_3 x GL_3 hyperplane orbits (which would prove MC(det_3) >= 7!!):
//
// Orbit 3 (rk3_tr=1 & rk3_tr=0, n=8, k=5):
//   Zero rank-2 derivatives! So EVERY 5-AND circuit falls into:
//   - Case A (g5 doesn't use g4): exists 2-plane P with D_{h1}D_{h2}f = const AND qMC(D_{h1}f, D_{h2}f) <= 3!
//     For tr=1: ONLY 28 such 2-planes (all D_{h1}D_{h2}f = 1, rank triple (4,4,4))!
//     Test ALL 28: since (D_{h1}f, D_{h2}f) has rank triple (4,4,4), ANY 3-AND circuit (g1,g2,g3) computing them
//     has ALL 3 gates quadratic: g1,g2,g3 span {D_{h1}f, D_{h2}f, w} where w is a rank-2 wedge with rk(D_{h1}+w)=rk(D_{h2}+w)=2!
//     AND g4 = L4*R4, g5 = L5*R5 with L4,R4,L5,R5 in span(g1,g2,g3, Aff) and invariant under P except linear parts!
//     Check if ANY of the 28 two-planes allows f = L4*R4 + L5*R5 mod span(g1,g2,g3, Aff)!!
//   - Case B (g5 = (g4 + L5)*R5): we proved Subcases B2 (non-const lam), B3, B4 (non-const lam) are IMPOSSIBLE!
//     ONLY surviving subcases have D_{h1}D_{h2}f = const AND D_{h1}f = R5 + aff (computed by g1,g2,g3)!
//     Wait: check BOTH Case A and Case B on tr=1 and tr=0!!
//
// Also check: on ALL 3 orbits (a=0, a+e=1, tr=1), check ALL 255 linear hyperplanes H' of F_2^8 (codim-2 of det_3)
// to see which hyperplanes H' have MC(f|_{H'}) >= 5 (by checking our Last-Gate Kernel at n=7, k=4 or MC<=3 at n=6)!

struct TT {
    uint64_t w[4];
    TT() { memset(w, 0, sizeof(w)); }
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline bool get(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    inline void ixor(const TT& o) { for (int i = 0; i < 4; i++) w[i] ^= o.w[i]; }
    inline bool is_zero() const { return !(w[0]|w[1]|w[2]|w[3]); }
    static inline TT bit_and(const TT& a, const TT& b) {
        TT r; for (int i = 0; i < 4; i++) r.w[i] = a.w[i] & b.w[i]; return r;
    }
    TT mobius() const {
        TT r = *this;
        for (int i = 0; i < 4; i++) {
            uint64_t x = r.w[i];
            x ^= (x & 0x5555555555555555ULL) << 1;
            x ^= (x & 0x3333333333333333ULL) << 2;
            x ^= (x & 0x0F0F0F0F0F0F0F0FULL) << 4;
            x ^= (x & 0x00FF00FF00FF00FFULL) << 8;
            x ^= (x & 0x0000FFFF0000FFFFULL) << 16;
            x ^= (x & 0x00000000FFFFFFFFULL) << 32;
            r.w[i] = x;
        }
        r.w[1] ^= r.w[0]; r.w[3] ^= r.w[2];
        r.w[2] ^= r.w[0]; r.w[3] ^= r.w[1];
        return r;
    }
};

static inline int gf2_rank8(const uint8_t M[8]) {
    uint8_t r[8]; memcpy(r, M, 8);
    int rk = 0;
    for (int col = 0; col < 8; col++) {
        int piv = -1;
        for (int i = rk; i < 8; i++) if ((r[i] >> col) & 1) { piv = i; break; }
        if (piv == -1) continue;
        swap(r[rk], r[piv]);
        for (int i = 0; i < 8; i++) if (i != rk && ((r[i] >> col) & 1)) r[i] ^= r[rk];
        rk++;
    }
    return rk;
}

static int det3_eval(int a[9]) {
    return (a[0]*(a[4]*a[8] ^ a[5]*a[7]) ^
            a[1]*(a[3]*a[8] ^ a[5]*a[6]) ^
            a[2]*(a[3]*a[7] ^ a[4]*a[6])) & 1;
}

TT build_slice8(int type, int c_val) {
    TT tt;
    for (int x = 0; x < 256; x++) {
        int a[9];
        if (type == 1) { a[0]=c_val; for(int i=0;i<8;i++) a[i+1]=(x>>i)&1; }
        else if (type == 2) {
            a[0]=(x>>0)&1; a[1]=(x>>1)&1; a[2]=(x>>2)&1; a[3]=(x>>3)&1;
            a[4]=a[0]^c_val;
            a[5]=(x>>4)&1; a[6]=(x>>5)&1; a[7]=(x>>6)&1; a[8]=(x>>7)&1;
        } else {
            for(int i=0;i<8;i++) a[i]=(x>>i)&1;
            a[8]=a[0]^a[4]^c_val;
        }
        if (det3_eval(a)) tt.set(x);
    }
    return tt;
}

void get_polar8(const TT& f, uint8_t M[8]) {
    memset(M, 0, 8);
    for (int i = 0; i < 8; i++)
        for (int j = i + 1; j < 8; j++) {
            int v = f.get(0)^f.get(1<<i)^f.get(1<<j)^f.get((1<<i)|(1<<j));
            if (v) { M[i] |= (1u<<j); M[j] |= (1u<<i); }
        }
}

// Check Case A on det3_rk3_tr=1 (and tr=0):
// For each 2-plane P = {0, h1, h2, h3} with D_{h1}D_{h2}f = const and qMC(D_{h1}f, D_{h2}f) <= 3:
// Wait: we ALREADY know the 3 quadratic gates (g1,g2,g3) MUST be invariant under P!
// That means the rank-2 wedge w (with rk(D_{h1}f + w) = rk(D_{h2}f + w) = 2) MUST ALSO BE INVARIANT UNDER P
// (i.e., w(h1, *) = 0 and w(h2, *) = 0, so u, v in P^perp)!!
// Let's check how many such P-invariant rank-2 wedges w exist, AND whether ANY pair (g4, g5) with
// L4, R4, L5, R5 in span(D_{h1}f, D_{h2}f, w, Aff) can equal f mod span(g1,g2,g3, Aff)!!
// Even better: LOOK AT THE CUBIC PART OF f!
// Since g1, g2, g3 are QUADRATIC AND INVARIANT UNDER P:
// Pick linear functionals x1, x2 dual to h1, h2 (so x1(h1)=1, x1(h2)=0, x2(h1)=0, x2(h2)=1), and write
// EVERY vector in F_2^8 as (x1, x2, y) where y in F_2^6!
// Since g1, g2, g3 are invariant under P, they depend ONLY on y in F_2^6!
// AND for ANY function g4 = L4*R4 with L4 = a4*x1 + b4*x2 + Q4L(y), R4 = c4*x1 + d4*x2 + Q4R(y):
//   - On {x1 = 0, x2 = 0} (the 6-dim subspace y in F_2^6):
//     f(0, 0, y) = Q4L(y)*Q4R(y) + Q5L(y)*Q5R(y) + (deg <= 2 in y)!!
//   WAIT A SECOND!! STOP!! LOOK AT Q4L(y), Q4R(y), Q5L(y), Q5R(y)!!
//   Their quadratic parts ONLY lie in the 3-DIMENSIONAL space span(g1, g2, g3) = span(D_{h1}f, D_{h2}f, w)!!
//   AND look at D_{h1} f = c4*Q4L + a4*Q4R + c5*Q5L + a5*Q5R + aff (and similarly D_{h2} f)!!
//   WAIT A SECOND!!
//   EVEN SIMPLER!! Just check f(0, 0, y) (the restriction of f to a 6D subspace complementary to P)!!
//   Does f(0, 0, y) even equal a 2-product sum Q4L*Q4R + Q5L*Q5R + quad where Q4L, Q4R, Q5L, Q5R ONLY have quadratic parts in span(g1,g2,g3)?!
void check_tr_caseA(int c_val) {
    cout << "=== Checking Case A on det3_rk3_tr=" << c_val << " ===\n";
    TT tt = build_slice8(3, c_val);
    TT deriv[256];
    uint8_t PM[256][8];
    for (int h = 1; h < 256; h++) {
        for (int x = 0; x < 256; x++) if (tt.get(x) ^ tt.get(x ^ h)) deriv[h].set(x);
        get_polar8(deriv[h], PM[h]);
    }
    int n_planes = 0, n_pinv_wedges = 0, n_caseA_hits = 0;
    for (int h1 = 1; h1 < 256; h1++) {
        for (int h2 = h1 + 1; h2 < 256; h2++) {
            int h3 = h1 ^ h2;
            if (h3 < h2) continue;
            int c0 = tt.get(0)^tt.get(h1)^tt.get(h2)^tt.get(h3);
            bool ok = true;
            for (int i = 0; i < 8; i++) {
                int x = 1 << i;
                if ((tt.get(x)^tt.get(x^h1)^tt.get(x^h2)^tt.get(x^h3)) != c0) { ok = false; break; }
            }
            if (!ok) continue;
            if (gf2_rank8(PM[h1]) != 4 || gf2_rank8(PM[h2]) != 4 || gf2_rank8(PM[h3]) != 4) continue;
            // Find ALL P-invariant rank-2 wedges w (u, v orthogonal to h1, h2!) such that rk(PM[h1]^w)=2 and rk(PM[h2]^w)=2!
            // Note: u orthogonal to h1, h2 means __builtin_parity(u & h1)==0 && __builtin_parity(u & h2)==0!
            vector<int> perp;
            for (int u = 1; u < 256; u++)
                if (__builtin_parity(u & h1) == 0 && __builtin_parity(u & h2) == 0) perp.push_back(u);
            assert(perp.size() == 63);
            int found_w = 0;
            for (int a = 0; a < (int)perp.size(); a++) {
                for (int b = a + 1; b < (int)perp.size(); b++) {
                    int u = perp[a], v = perp[b];
                    if ((u ^ v) < v) continue;
                    uint8_t W[8], A[8], B[8];
                    for (int i = 0; i < 8; i++) {
                        uint8_t row = 0;
                        if ((u >> i) & 1) row ^= v;
                        if ((v >> i) & 1) row ^= u;
                        row &= ~(1u << i);
                        W[i] = row;
                        A[i] = PM[h1][i] ^ row;
                        B[i] = PM[h2][i] ^ row;
                    }
                    if (gf2_rank8(A) == 2 && gf2_rank8(B) == 2) found_w++;
                }
            }
            if (found_w > 0) {
                n_planes++;
                n_pinv_wedges += found_w;
                // Check: what is the degree-3 part of f restricted to a complement of P?
                // Actually check ALL 8 combinations of (h1, h2) dual!
                // Wait: even simpler! Look at the degree-4 part of g4 + g5 = L4*R4 + L5*R5!
                // Notice: in Case A, for c0 = 1 (tr=1!), D_{h1}D_{h2}(g4) + D_{h1}D_{h2}(g5) = 1,
                // so WLOG D_{h1}D_{h2}(g4) = 1 and D_{h1}D_{h2}(g5) = 0!
                // Wait: let's just print how many planes have P-invariant w first!
            }
        }
    }
    cout << "  2-planes with P-invariant 3-wedge cover: " << n_planes << " (total P-inv wedges: " << n_pinv_wedges << ")\n";
}

// Also check ALL 3 orbits: on EVERY hyperplane H' of F_2^8 (255 linear hyperplanes),
// count how many have a 2-plane P with D_{h1}D_{h2}f = const? Wait: on n=7, k=4, dim K_1 >= 1 (NOT 2), dim K_2 >= 3!
// WAIT A SECOND!! CHECK n=7, k=4, dim K_2 >= 3!!
// Wait: on n=8, k=5, ALSO check Case B on tr=0 and tr=1:
// In Case B (g5 = (g4 + L5)*R5), we proved:
//   - Subcase B3 (c4=1, c5=0): IMPOSSIBLE (R5 affine -> rank<=2 deriv!)
//   - Subcase B2 (c4=0, c5=1) and B4 (c4=1, c5=1): forces D_{h1}D_{h2}f = const AND D_{h1}f = R5 + aff!
//   - Subcase B1 (c4=0, c5=0): forces D_{h1}D_{h2}f = 0 AND D_{h0}f = R5 + aff (for h0 killing g4)!
// WAIT A SECOND!! IN ALL OF CASE B (B1, B2, B4), WE HAVE:
//   1. D_{h1}D_{h2}f = const (0 or 1)!
//   2. D_{h1}f = R5 + aff is computed by (g1, g2, g3) (which are INVARIANT under P = {0,h1,h2,h3}!!)!
//   3. Look at the OTHER derivative D_{h2}f in B1/B2/B4:
//      In B1: D_{h2}f = alpha_4 D_{h2}(g4) + R5 * D_{h2}(g4 + L5) + const!
//      WAIT A SECOND!! SINCE R5 = D_{h0}f + c IS QUADRATIC (RANK 4 OR 6 ON tr=0/1!!),
//      AND D_{h2}f IS QUADRATIC, AND D_{h2}(g4) IS COMPUTED BY (g1,g2,g3):
//      Apply deg2_product_polar_rank_le_2 (if D_{h2}(g4+L5) is quadratic)!
//      Wait: even without knowing g1,g2,g3 are quadratic, R5 = D_{h0}f + c HAS POLAR RANK 4 OR 6!
//      AND on {R5 = 0}: D_{h2}f = alpha_4 D_{h2}(g4) + const!
//      Wait: if D_{h2}(g4 + L5) = Q is quadratic, then R5 * Q + alpha_4 Q = (R5 + alpha_4) * Q is QUADRATIC!
//      By SpaDay's deg2_product_polar_rank_le_2: exists a, b in F_2 such that rk(R5*Q + a*R5 + b*Q) <= 2!!
//      WAIT A SECOND!! IF R5 HAS RANK >= 4 AND Q IS NON-CONSTANT:
//      CAN R5 * Q EVEN BE QUADRATIC WHEN rk(R5) >= 4?!?!
//      NO!! CHECK IT!!
//      Suppose R5 is quadratic of polar rank >= 4, and Q is ANY quadratic (or affine) function such that R5 * Q is quadratic!
//      Look at R5 * Q: by Weyl-squaring (2*chi(R5*Q) = 1 + chi(R5) + chi(Q) - chi(R5+Q)):
//      IF Q IS NON-CONSTANT AFFINE: R5 * Q is quadratic => R5|_{Q=0} is... no, on {Q=1}, R5*Q = R5, on {Q=0}, R5*Q = 0!
//      Taking D_u D_v D_w (R5 * Q) = 0 => Q's linear form MUST divide the polar matrix of R5 => rk(R5) <= 2!!
//      WHAT IF Q IS QUADRATIC (NON-AFFINE) AND R5 * Q IS QUADRATIC?!
//      If rk(R5) >= 4, then on the affine space, can R5 * Q have degree <= 2?!
//      In the Boolean ring F_2[x]/(x_i^2 = x_i): R5 * Q has deg <= 2 ONLY IF (R5 = Q) OR (R5 = Q + 1)!!
//      WAIT A SECOND!! IS THAT TRUE?!
//      CHECK: if R5 has rank >= 4, its zero set Z(R5) is an irreducible quadric (or non-degenerate quadric of rank >= 4)!
//      Wait: check over F_2 for rank 4 (x0*x1 + x2*x3):
//      Does (x0*x1 + x2*x3) * Q have degree <= 2 for ANY Q not in {0, 1, R5, R5+1}?!
//      LET'S TEST THAT IN C++ RIGHT NOW!! (IT TAKES 0.001 SECONDS!!)
void check_quad_mul_quad_deg2() {
    cout << "\n=== Testing: if quad R has polar rank >= 4, which functions Q make R*Q have deg <= 2? ===\n";
    // Test on n=4 (R = x0*x1 + x2*x3, rank 4) and n=5 (R = x0*x1 + x2*x3, rank 4) and n=6 (R = x0*x1+x2*x3+x4*x5, rank 6)!
    // Wait: if R * Q = S (deg <= 2), then S vanishes wherever R = 0!
    // In other words, S is a degree <= 2 Boolean function vanishing on {R = 0} (so S = 0 whenever R = 0)!
    // Count ALL degree <= 2 functions S on n=6 vanishing on {R = 0} for:
    //   1) R = x0*x1 + x2*x3 (rank 4, shifted by +0 and +1)
    //   2) R = x0*x1 + x2*x3 + x4*x5 (rank 6, shifted by +0 and +1)
    auto test_R = [](int n, string name, function<int(int)> evalR) {
        int N = 1 << n;
        // Basis of all degree <= 2 monomials on n vars: 1 + n + n*(n-1)/2
        vector<int> mons;
        for (int m = 0; m < N; m++) if (__builtin_popcount(m) <= 2) mons.push_back(m);
        int M = mons.size();
        // Rows: for each x with R(x) == 0, linear equation sum_j c_j mon_j(x) = 0!
        // Compute nullspace dimension over F_2!
        vector<uint64_t> basis;
        for (int x = 0; x < N; x++) {
            if (evalR(x) != 0) continue;
            uint64_t row = 0;
            for (int j = 0; j < M; j++) if ((x & mons[j]) == mons[j]) row |= (1ULL << j);
            for (uint64_t b : basis) if ((row ^ b) < row) row ^= b;
            if (row) {
                basis.push_back(row);
                sort(basis.rbegin(), basis.rend());
            }
        }
        int null_dim = M - (int)basis.size();
        cout << "  " << name << " (n=" << n << "): #deg<=2 monomials=" << M
             << ", rank of {R=0} eqs=" << basis.size()
             << " => dim{S deg<=2 : S|_{R=0}=0} = " << null_dim << " (1 means ONLY S in {0, R}!!)\n";
    };
    test_R(4, "rk4 (x0x1+x2x3)", [](int x){ return (((x>>0)&(x>>1)) ^ ((x>>2)&(x>>3))) & 1; });
    test_R(4, "rk4+1 (x0x1+x2x3+1)", [](int x){ return (((x>>0)&(x>>1)) ^ ((x>>2)&(x>>3)) ^ 1) & 1; });
    test_R(5, "rk4 on n=5 (x0x1+x2x3)", [](int x){ return (((x>>0)&(x>>1)) ^ ((x>>2)&(x>>3))) & 1; });
    test_R(5, "rk4+1 on n=5 (x0x1+x2x3+1)", [](int x){ return (((x>>0)&(x>>1)) ^ ((x>>2)&(x>>3)) ^ 1) & 1; });
    test_R(6, "rk6 (x0x1+x2x3+x4x5)", [](int x){ return (((x>>0)&(x>>1)) ^ ((x>>2)&(x>>3)) ^ ((x>>4)&(x>>5))) & 1; });
    test_R(6, "rk6+1 (x0x1+x2x3+x4x5+1)", [](int x){ return (((x>>0)&(x>>1)) ^ ((x>>2)&(x>>3)) ^ ((x>>4)&(x>>5)) ^ 1) & 1; });
    test_R(5, "rk4+lin (x0x1+x2x3+x4)", [](int x){ return (((x>>0)&(x>>1)) ^ ((x>>2)&(x>>3)) ^ (x>>4)) & 1; });
}

int main() {
    check_tr_caseA(0);
    check_tr_caseA(1);
    check_quad_mul_quad_deg2();
    return 0;
}
