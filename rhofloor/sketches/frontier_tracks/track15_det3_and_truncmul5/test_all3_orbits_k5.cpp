#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
using namespace std;

// Deep exact test of MC >= 6 on ALL THREE hyperplane orbits of det_3 (which would yield MC(det_3) >= 7!!):
//
// TEST 1: det3_rk3_tr=1 (and tr=0) Case A at k=5:
//   For each of the 28 surviving 2-planes P = {0, h1, h2, h3} and its UNIQUE P-invariant rank-2 wedge w:
//   The 3 quadratic gates (g1, g2, g3) MUST have span = span(D_{h1}f, D_{h2}f, w) (mod Aff)!
//   Let Q1 = D_{h1}f, Q2 = D_{h2}f, Q3 = w (all P-invariant quadratics!).
//   In Case A, f = L4*R4 + L5*R5 + (span(Q1,Q2,Q3) + Aff), where L4, R4, L5, R5 are in span(Q1, Q2, Q3, Aff)!
//   Pick a complement Y (dim 6) to P so every x = (u1, u2, y) with u1, u2 in F_2, y in Y!
//   Then on Y (u1 = u2 = 0): L4|_Y, R4|_Y, L5|_Y, R5|_Y lie in span(Q1, Q2, Q3, Aff(Y))!
//   WAIT A SECOND!! Look at the DEGREE-3 AND DEGREE-4 PART of L4*R4 + L5*R5 on ALL of F_2^8:
//   Wait: the quadratic parts of L4, R4, L5, R5 ONLY have 8 choices EACH (in span(Q1, Q2, Q3))!
//   AND look at the linear parts in (u1, u2): they determine D_{h1}f and D_{h2}f!
//   Specifically:
//     D_{h1}(L4*R4 + L5*R5) = a4*R4_0 + b4*L4_0 + a5*R5_0 + b5*L5_0 (mod Aff) == Q1 (mod Aff)!
//     D_{h2}(L4*R4 + L5*R5) = c4*R4_0 + d4*L4_0 + c5*R5_0 + d5*L5_0 (mod Aff) == Q2 (mod Aff)!
//   Wait: even simpler! RESTRICT TO Y (u1 = u2 = 0)!
//   Does f|_Y (a 6-var cubic!) EVER equal P4*S4 + P5*S5 (mod deg <= 2) where the quadratic parts of P4,S4,P5,S5
//   lie in the 3D space span(Q1|_Y, Q2|_Y, Q3|_Y)?!
//   Check ALL 8^4 = 4096 choices of quadratic parts (q4L, q4R, q5L, q5R) in span(Q1,Q2,Q3)!
//   First filter: deg_4(q4L*q4R + q5L*q5R) MUST BE 0!!
//   Second filter: for surviving (q4L, q4R, q5L, q5R), the remaining degree-3 part
//     deg_3(f|_Y) + deg_3(q4L*q4R + q5L*q5R) MUST BE A LINEAR COMBINATION
//     l4L*q4R + l4R*q4L + l5L*q5R + l5R*q5L (a LINEAR SYSTEM over F_2 for the 4*6 = 24 linear coeffs!!)!
//   THAT IS 100% EXACT AND TAKES 0.05 SECONDS!!
//
// TEST 2: Same EXACT check on det3_rk2_a+e=1 Case A!
//
// TEST 3: Check Case B on det3_rk3_tr=1 and tr=0!
//   In Case B (g5 = (g4 + L5)*R5), we proved:
//     D_{h1}D_{h2}f = const AND D_{h1}f = R5 + aff (computed by g1,g2,g3, which are P-invariant!).
//   Wait: in Subcase B2 (c4=0, c5=1) and B4 (c4=1, c5=1):
//     Remember: D_{h1}(g4 + L5) = 1 (in B2) or R5 + c (in B4), and R5 = D_{h1}f + c (rank 4 or 6!).
//     AND what is D_{h2}(f) in B1, B2, B4?!
//     Let's check ALL 2-planes P with D_{h1}D_{h2}f = const on tr=0 and tr=1 for their polar ranks & structure!

struct TT {
    uint64_t w[4];
    TT() { memset(w, 0, sizeof(w)); }
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline bool get(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    inline void ixor(const TT& o) { for (int i = 0; i < 4; i++) w[i] ^= o.w[i]; }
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

// Restrict an 8-var TT to a 6-dim subspace spanned by basis[0..5] (returns 64-bit truth table on F_2^6)
uint64_t restrict6(const TT& f, const int basis[6]) {
    uint64_t r = 0;
    for (int y = 0; y < 64; y++) {
        int x = 0;
        for (int i = 0; i < 6; i++) if ((y >> i) & 1) x ^= basis[i];
        if (f.get(x)) r |= (1ULL << y);
    }
    return r;
}

static inline uint64_t mobius6(uint64_t x) {
    x ^= (x & 0x5555555555555555ULL) << 1;
    x ^= (x & 0x3333333333333333ULL) << 2;
    x ^= (x & 0x0F0F0F0F0F0F0F0FULL) << 4;
    x ^= (x & 0x00FF00FF00FF00FFULL) << 8;
    x ^= (x & 0x0000FFFF0000FFFFULL) << 16;
    x ^= (x & 0x00000000FFFFFFFFULL) << 32;
    return x;
}

// Check if target_deg3 (in 6-var ANF, only degree 3 bits!) is in the F_2-span of
// { x_i * qA, x_i * qB, x_i * qC, x_i * qD : i = 0..5 } (mod deg <= 2)!
// Wait: qA, qB, qC, qD are 6-var truth tables of degree <= 2!
// Since x_i * q has degree <= 3 (NO degree 4!), we just check linear span of 24 vectors in the 20-dim space of deg-3 monomials!
bool in_lin_quad_span6(uint64_t target_anf_deg3, uint64_t qA, uint64_t qB, uint64_t qC, uint64_t qD,
                       const uint64_t xtt[6], uint64_t mask_deg3) {
    uint64_t qs[4] = { qA, qB, qC, qD };
    uint64_t basis[20]; int sz = 0;
    for (int k = 0; k < 4; k++) {
        if (!qs[k]) continue;
        for (int i = 0; i < 6; i++) {
            uint64_t v = mobius6(xtt[i] & qs[k]) & mask_deg3;
            for (int j = 0; j < sz; j++) if ((v ^ basis[j]) < v) v ^= basis[j];
            if (v) {
                basis[sz++] = v;
                for (int j = sz - 1; j > 0 && basis[j] > basis[j-1]; j--) swap(basis[j], basis[j-1]);
            }
        }
    }
    uint64_t rem = target_anf_deg3;
    for (int j = 0; j < sz; j++) if ((rem ^ basis[j]) < rem) rem ^= basis[j];
    return rem == 0;
}

void exact_test_caseA(int type, int c_val, string name) {
    cout << "=== EXACT Case A test on " << name << " (k=5, n=8) ===\n";
    TT tt = build_slice8(type, c_val);
    TT deriv[256];
    uint8_t PM[256][8];
    for (int h = 1; h < 256; h++) {
        for (int x = 0; x < 256; x++) if (tt.get(x) ^ tt.get(x ^ h)) deriv[h].set(x);
        get_polar8(deriv[h], PM[h]);
    }
    uint64_t xtt[6] = {};
    for (int y = 0; y < 64; y++)
        for (int i = 0; i < 6; i++) if ((y >> i) & 1) xtt[i] |= (1ULL << y);
    uint64_t mask_deg3 = 0, mask_deg4 = 0;
    for (int m = 0; m < 64; m++) {
        int d = __builtin_popcount(m);
        if (d == 3) mask_deg3 |= (1ULL << m);
        else if (d >= 4) mask_deg4 |= (1ULL << m);
    }

    int total_planes = 0, total_wedges = 0, total_caseA_survivors = 0;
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
            // For tr=0/1, all derivs have rank 4 or 6, so qMC<=3 forces (4,4,4)!
            // For rk2, could also have (2,4,4) or (2,4,6)? Wait: check rk2 with general 3-wedge test too!
            int r1 = gf2_rank8(PM[h1]), r2 = gf2_rank8(PM[h2]), r3 = gf2_rank8(PM[h3]);
            if (r1 != 4 || r2 != 4 || r3 != 4) continue;

            // Find P-invariant rank-2 wedges w with rk(PM[h1]^w)=2 and rk(PM[h2]^w)=2
            vector<int> perp;
            for (int u = 1; u < 256; u++)
                if (__builtin_parity(u & h1) == 0 && __builtin_parity(u & h2) == 0) perp.push_back(u);

            // Build a 6-dim complement Y to P = span(h1, h2)
            int comp[6], cd = 0;
            int p0 = __builtin_ctz(h1);
            int h2r = ((h2 >> p0) & 1) ? (h2 ^ h1) : h2;
            int p1 = __builtin_ctz(h2r);
            for (int i = 0; i < 8; i++) if (i != p0 && i != p1) comp[cd++] = (1 << i);
            assert(cd == 6);

            uint64_t fY = restrict6(tt, comp);
            uint64_t fY_deg3 = mobius6(fY) & mask_deg3;
            uint64_t Q1 = restrict6(deriv[h1], comp);
            uint64_t Q2 = restrict6(deriv[h2], comp);
            // Strip affine from Q1, Q2 (keep pure deg-2)
            auto pure_deg2 = [](uint64_t f) {
                uint64_t a = mobius6(f);
                uint64_t m2 = 0;
                for (int m = 0; m < 64; m++) if (__builtin_popcount(m) == 2 && ((a >> m) & 1)) m2 |= (1ULL << m);
                return mobius6(m2); // mobius is involution!
            };
            Q1 = pure_deg2(Q1);
            Q2 = pure_deg2(Q2);

            bool plane_had_w = false;
            for (int a = 0; a < (int)perp.size(); a++) {
                for (int b = a + 1; b < (int)perp.size(); b++) {
                    int u = perp[a], v = perp[b];
                    if ((u ^ v) < v) continue;
                    uint8_t A[8], B[8];
                    for (int i = 0; i < 8; i++) {
                        uint8_t row = 0;
                        if ((u >> i) & 1) row ^= v;
                        if ((v >> i) & 1) row ^= u;
                        row &= ~(1u << i);
                        A[i] = PM[h1][i] ^ row;
                        B[i] = PM[h2][i] ^ row;
                    }
                    if (gf2_rank8(A) != 2 || gf2_rank8(B) != 2) continue;
                    plane_had_w = true;
                    total_wedges++;

                    // Build TT of w = (u.x)*(v.x) restricted to Y
                    uint64_t Q3 = 0;
                    for (int y = 0; y < 64; y++) {
                        int x = 0;
                        for (int i = 0; i < 6; i++) if ((y >> i) & 1) x ^= comp[i];
                        if (__builtin_parity(u & x) & __builtin_parity(v & x)) Q3 |= (1ULL << y);
                    }
                    Q3 = pure_deg2(Q3);

                    uint64_t sp[8];
                    for (int m = 0; m < 8; m++)
                        sp[m] = ((m&1)?Q1:0) ^ ((m&2)?Q2:0) ^ ((m&4)?Q3:0);

                    // Test ALL 8^4 = 4096 choices of (q4L, q4R, q5L, q5R) in span(Q1, Q2, Q3)!
                    bool surv = false;
                    for (int m1 = 0; m1 < 8 && !surv; m1++)
                        for (int m2 = m1; m2 < 8 && !surv; m2++) {
                            uint64_t p1 = sp[m1] & sp[m2];
                            uint64_t a1 = mobius6(p1);
                            for (int m3 = 0; m3 < 8 && !surv; m3++)
                                for (int m4 = m3; m4 < 8 && !surv; m4++) {
                                    uint64_t p2 = sp[m3] & sp[m4];
                                    uint64_t a12 = a1 ^ mobius6(p2);
                                    if (a12 & mask_deg4) continue; // degree 4 didn't cancel!
                                    uint64_t rem3 = fY_deg3 ^ (a12 & mask_deg3);
                                    if (in_lin_quad_span6(rem3, sp[m1], sp[m2], sp[m3], sp[m4], xtt, mask_deg3)) {
                                        surv = true;
                                    }
                                }
                        }
                    if (surv) total_caseA_survivors++;
                }
            }
            if (plane_had_w) total_planes++;
        }
    }
    cout << "  (4,4,4) planes with P-inv 3-wedge: " << total_planes << " (wedges=" << total_wedges
         << ") => EXACT Case A survivors on Y: " << total_caseA_survivors << "\n\n";
}

int main() {
    exact_test_caseA(3, 0, "det3_rk3_tr=0");
    exact_test_caseA(3, 1, "det3_rk3_tr=1");
    exact_test_caseA(2, 1, "det3_rk2_a+e=1");
    return 0;
}
