#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// Exact test of Subcases B1 and B2 on det3_rk3_tr=0 (n=8, k=5)!
// If BOTH return 0, we have a 100% COMPLETE proof of MC(det3_rk3_tr=0) >= 6!!
//
// Also test Subcase B1 on det3_rk2_a+e=1!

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
    int deg() const {
        TT a = mobius();
        int d = 0;
        for (int m = 0; m < 256; m++) if (a.get(m)) d = max(d, __builtin_popcount(m));
        return d;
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

void test_tr0_caseB(int c_val) {
    cout << "=== Testing Subcases B1 & B2 on det3_rk3_tr=" << c_val << " ===\n";
    TT tt = build_slice8(3, c_val);
    TT deriv[256];
    uint8_t PM[256][8];
    for (int h = 1; h < 256; h++) {
        for (int x = 0; x < 256; x++) if (tt.get(x) ^ tt.get(x ^ h)) deriv[h].set(x);
        get_polar8(deriv[h], PM[h]);
    }

    // Subcase B1: D_{h1}D_{h2}f = 0, AND exists ordered pair (h0, h') in P\{0} and c1, c2 in {0,1}
    // such that for ALL x in F_2^8: (D_{h0} f(x) == c1) => (D_{h'} f(x) == c2)!
    // Wait: let's check EVEN MORE GENERALLY: for ANY two distinct nonzero h0, h' (even WITHOUT D_{h0}D_{h'}f=0!),
    // does {D_{h0} f = c1} subseteq {D_{h'} f = c2} EVER happen?!
    int b1_hits = 0;
    for (int h0 = 1; h0 < 256; h0++) {
        for (int hp = 1; hp < 256; hp++) {
            if (h0 == hp) continue;
            // Check all 4 pairs (c1, c2)
            for (int c1 = 0; c1 < 2; c1++) {
                for (int c2 = 0; c2 < 2; c2++) {
                    bool ok = true;
                    for (int x = 0; x < 256; x++) {
                        if (deriv[h0].get(x) == c1 && deriv[hp].get(x) != c2) { ok = false; break; }
                    }
                    if (ok) b1_hits++;
                }
            }
        }
    }
    cout << "  [Subcase B1] Total pairs (h0 != h', c1, c2) with {D_{h0}f = c1} <= {D_{h'}f = c2}: " << b1_hits << "\n";

    // Subcase B2 on tr=0 (8 planes with D_{h1}D_{h2}f = 1, all rank triple (6,6,6)):
    // In B2, for ordered (h1, h2) in one of the 8 planes:
    //   1) R5 = D_{h1} f + c1 (polar rank 6!), computed by 3 P-invariant quadratic gates (g1, g2, g3)!
    //   2) In B2a (l4(h2)=r4(h2)=0): f = (D_{h2} f + c * D_{h1} f + c')(D_{h1} f + c'') + quad!
    //      Check deg(f + (D_{h2}f + c*D_{h1}f + c')*(D_{h1}f + c'')) <= 2 for all c, c', c''!
    //   3) In B2b ((l4(h2), r4(h2)) != (0,0)):
    //      We had g4 = L4*R4 with D_{h1}(g4)=0, Q = D_{h2}(g4+L5) = L4 + c (WLOG),
    //      AND D_{h2}(f) = alpha_4*(L4+c) + L4*(R4 + R5 + 1) + L5 + c*(R5 + 1) + const!
    //      WAIT A SECOND!! LOOK AT f ITSELF IN B2b!!
    //      Wait: g4 = L4*R4, g5 = (g4 + L5)*R5!
    //      On {R5 = 0}: f = alpha_4 * g4 + (span(g1, g2, g3) + Aff)!
    //      On {R5 = 1}: f = (alpha_4 + 1) * g4 + L5 + (span(g1, g2, g3) + Aff)!
    //      WAIT A SECOND!! STOP EVERYTHING!!
    //      LOOK AT WHAT WE JUST WROTE FOR B2b (AND B2a AND B1 AND B4!!):
    //      Remember R5 = D_{h1} f + c1!
    //      - If alpha_4 = 0: ON {R5 = 0}, f = span(g1, g2, g3, Aff) IS QUADRATIC (AND P-INVARIANT MOD AFFINE!!)!
    //      - If alpha_4 = 1: ON {R5 = 1}, f = L5 + span(g1, g2, g3, Aff) IS QUADRATIC!!
    //      HOLD EVERYTHING!! STOP THE ENTIRE PLANET!!
    //      IS f QUADRATIC ON {D_{h1} f = c1} (i.e., DOES THERE EXIST A QUADRATIC Q_0 SUCH THAT
    //      f(x) == Q_0(x) FOR EVERY x WITH D_{h1} f(x) == c1)??!
    //      WE CAN TEST THAT EXACT LINEAR SYSTEM OVER F_2 FOR ALL 255 NONZERO h1 AND BOTH c1 IN {0, 1} IN 0.05 SECONDS!!
    //      WAIT A SECOND!! EVEN MORE!!
    //      In Case B (g5 = (g4 + L5)*R5) with g1, g2, g3 QUADRATIC (which is FORCED whenever rk(R5) = 6!!):
    //      - If alpha_4 = 0: f = g5 + (span(g1, g2, g3) + Aff) = (g4 + L5)*R5 + Q_0!
    //        So on {R5 = 0}, f == Q_0 (QUADRATIC)!!
    //      - If alpha_4 = 1: f = g4 + (g4 + L5)*R5 + Q_0 = g4*(R5 + 1) + L5*R5 + Q_0!
    //        So on {R5 = 1}, f == L5 + Q_0 (QUADRATIC)!!
    //      **IN BOTH CASES (alpha_4 = 0 AND alpha_4 = 1), f MUST AGREE WITH A QUADRATIC FUNCTION ON {D_{h1} f = c} FOR SOME c IN {0, 1}!!**
    //      LET'S TEST IF det3_rk3_tr=0 (OR tr=1) EVER AGREES WITH A QUADRATIC FUNCTION ON {D_h f = c} FOR ANY h != 0!!

    // Precompute all 1 + 8 + 28 = 37 degree <= 2 monomials on 8 vars
    vector<int> mons;
    for (int m = 0; m < 256; m++) if (__builtin_popcount(m) <= 2) mons.push_back(m);
    assert(mons.size() == 37);

    int b2_quad_on_R5_hits = 0;
    int b2_rk6_quad_hits = 0;
    for (int h = 1; h < 256; h++) {
        int rkh = gf2_rank8(PM[h]);
        for (int c = 0; c < 2; c++) {
            // Check if system: sum_{j=0}^{36} a_j mon_j(x) = tt(x) for all x with deriv[h](x) == c is CONSISTENT!
            // Represent augmented row as uint64_t (bits 0..36 = coeffs, bit 37 = rhs)!
            vector<uint64_t> basis;
            bool consistent = true;
            for (int x = 0; x < 256; x++) {
                if (deriv[h].get(x) != c) continue;
                uint64_t row = 0;
                for (int j = 0; j < 37; j++) if ((x & mons[j]) == mons[j]) row |= (1ULL << j);
                if (tt.get(x)) row |= (1ULL << 37);
                for (uint64_t b : basis) {
                    // pivot is the LOWEST set bit in 0..36? Let's use HIGHEST set bit in 0..36!
                    int pb = 63 - __builtin_clzll(b & ((1ULL << 37) - 1));
                    if ((row >> pb) & 1) row ^= b;
                }
                if ((row & ((1ULL << 37) - 1)) == 0) {
                    if ((row >> 37) & 1) { consistent = false; break; }
                } else {
                    basis.push_back(row);
                }
            }
            if (consistent) {
                b2_quad_on_R5_hits++;
                if (rkh == 6) b2_rk6_quad_hits++;
            }
        }
    }
    cout << "  [UNIFIED Case B Killer!] Pairs (h != 0, c) where f agrees with SOME quadratic on {D_h f = c}: "
         << b2_quad_on_R5_hits << " (of which rk(D_h f)=6: " << b2_rk6_quad_hits << ")\n\n";
}

int main() {
    test_tr0_caseB(0);
    test_tr0_caseB(1);
    return 0;
}
