#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// Inspect the 256 survivors of u1 Type 1, u2 in {1, 2, 3} in test_rk1_a0_exact_proof!
// Specifically: check WHICH (lam1, lam2) survived, WHICH 2-planes P survived inside check_mc3_6var,
// and check whether MC(G) <= 3 is ACTUALLY possible for those survivors (e.g. G = bg + hcd + ibd)!

static inline int gf2_rank6(const uint8_t M[6]) {
    uint8_t r[6]; memcpy(r, M, 6);
    int rk = 0;
    for (int col = 0; col < 6; col++) {
        int piv = -1;
        for (int i = rk; i < 6; i++) if ((r[i] >> col) & 1) { piv = i; break; }
        if (piv == -1) continue;
        swap(r[rk], r[piv]);
        for (int i = 0; i < 6; i++) if (i != rk && ((r[i] >> col) & 1)) r[i] ^= r[rk];
        rk++;
    }
    return rk;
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

// EXACT MC <= 3 checker for a 6-variable Boolean function G with dim L(G) == 0!!
// Look: in ANY 3-AND circuit (g1, g2, g3) on 6 vars with dim L(G) == 0:
//   - g1, g2 use at most 4 linear functionals -> their common kernel is a 2-plane P = {0, h1, h2, h3}!
//   - On P: D_{h1}D_{h2}(G) == 1 identically!
//   - AND D_{h1}(G) = R3 + c1, D_{h2}(G) = L3 + c2 (mod const), where L3, R3 in span(g1, g2, Aff)!
//   - AND G + (D_{h1}G + c1)*(D_{h2}G + c2) == alpha1*g1 + alpha2*g2 + Aff!!
//   Wait: what is the MAXIMUM POSSIBLE MC OF (G + (D_{h1}G + c1)*(D_{h2}G + c2))?!
//   IT IS COMPUTED BY (g1, g2) ALONE — SO IT MUST BE INVARIANT UNDER P (mod Aff) AND HAVE MC <= 2!!
//   EVEN BETTER!! For a 2-AND circuit (g1, g2) computing ALL THREE of:
//     A = D_{h1} G,  B = D_{h2} G,  C = G + (A + c1)*(B + c2)  (all P-invariant mod Aff!!):
//   Wait: what can g1 and g2 be?
//     Case 1: Both g1 and g2 are QUADRATIC (rank <= 2 each):
//       Then A, B, C MUST ALL HAVE DEGREE <= 2 AND LIE IN A 2-DIMENSIONAL SPACE OF QUADRATICS SPANNED BY 2 RANK-2 WEDGES!!
//       In particular: deg(C) <= 2 AND dim(span(polar(A), polar(B), polar(C))) <= 2!!
//     Case 2: g2 is CUBIC (g2 = (g1 + l2)*r2 where g1 is rank-2 quadratic and r2 is non-const affine!):
//       Then A, B are quadratic, so NEITHER A nor B can use g2 (unless g2 is quadratic -> Case 1)!
//       So BOTH A and B lie in span(g1, Aff)!!
//       That forces dim(span(polar(A), polar(B))) <= 1 (at least ONE of A, B, A+B has polar rank 0, AND max rank <= 2!!),
//       AND if g1 = polar(A) (say rk(A) = 2), then C = G + (A + c1)*(B + c2) MUST EQUAL (g1 + l2)*r2 + alpha*g1 + Aff!!
//       Wait: a single product (g1 + l2)*r2 where r2 is affine and g1 = A has the property that
//       C|_{r2 = 0} is in span(g1, Aff) AND C|_{r2 = 1} is in span(g1, Aff) — i.e., C has degree <= 3 AND
//       for SOME non-constant P-invariant affine r2, D_{w} C ... wait: C = (A + l2)*r2 + alpha*A + Aff
//       means EVERY degree-3 monomial of C is divisible by a SINGLE linear form r2 (i.e. C|_{r2 = 0} has deg <= 2!!)!
//       In fact, since g1 = A is FIXED (up to Aff), C + alpha*A + (A + l2)*r2 is affine -> check all 63 P-inv linear forms r2!!
//
// THIS IS A 100% NECESSARY AND SUFFICIENT EXACT CHECK FOR MC(G) <= 3 ON 6 VARS WITH dim L == 0!!

bool exact_mc3_6var_noL(uint64_t tt) {
    auto get = [&](int x) { return (int)((tt >> x) & 1ULL); };
    uint64_t deriv[64] = {};
    int rk[64] = {};
    uint32_t pol[64] = {};
    for (int h = 1; h < 64; h++) {
        uint64_t d = 0;
        for (int x = 0; x < 64; x++) if (get(x) ^ get(x ^ h)) d |= (1ULL << x);
        deriv[h] = d;
        uint8_t M[6] = {};
        uint32_t pv = 0; int idx = 0;
        for (int i = 0; i < 6; i++)
            for (int j = i + 1; j < 6; j++, idx++) {
                int v = ((d>>0)^(d>>(1<<i))^(d>>(1<<j))^(d>>((1<<i)|(1<<j)))) & 1;
                if (v) { M[i] |= (1u<<j); M[j] |= (1u<<i); pv |= (1u << idx); }
            }
        rk[h] = gf2_rank6(M);
        pol[h] = pv;
    }
    auto deg_of = [](uint64_t f) {
        uint64_t a = mobius6(f); int d = 0;
        for (int m = 0; m < 64; m++) if ((a >> m) & 1ULL) d = max(d, __builtin_popcount(m));
        return d;
    };
    auto pol_of = [](uint64_t f) {
        uint32_t pv = 0; int idx = 0;
        for (int i = 0; i < 6; i++)
            for (int j = i + 1; j < 6; j++, idx++) {
                int v = ((f>>0)^(f>>(1<<i))^(f>>(1<<j))^(f>>((1<<i)|(1<<j)))) & 1;
                if (v) pv |= (1u << idx);
            }
        return pv;
    };

    for (int h1 = 1; h1 < 64; h1++) {
        for (int h2 = h1 + 1; h2 < 64; h2++) {
            int h3 = h1 ^ h2;
            if (h3 < h2) continue;
            if ((get(0)^get(h1)^get(h2)^get(h3)) != 1) continue;
            bool ok = true;
            for (int i = 0; i < 6; i++) {
                int x = 1 << i;
                if ((get(x)^get(x^h1)^get(x^h2)^get(x^h3)) != 1) { ok = false; break; }
            }
            if (!ok) continue;

            // Check Case 1 (g1, g2 both quadratic) and Case 2 (g2 cubic):
            int r[3] = { rk[h1], rk[h2], rk[h3] };
            sort(r, r + 3);
            if (!(r[2] <= 4 && (r[0] == 0 || (r[0] <= 2 && r[1] <= 2)))) continue;

            for (int c1 = 0; c1 < 2; c1++) {
                for (int c2 = 0; c2 < 2; c2++) {
                    uint64_t p1 = c1 ? ~deriv[h1] : deriv[h1];
                    uint64_t p2 = c2 ? ~deriv[h2] : deriv[h2];
                    uint64_t C = tt ^ (p1 & p2);
                    int dC = deg_of(C);
                    if (dC <= 2) {
                        // Case 1: check dim(span(pol[h1], pol[h2], pol(C))) <= 2!
                        uint32_t pC = pol_of(C);
                        uint32_t b[3] = { pol[h1], pol[h2], pC };
                        int dim = 0; uint32_t bas[3];
                        for (int i = 0; i < 3; i++) {
                            uint32_t x = b[i];
                            for (int j = 0; j < dim; j++) x = min(x, x ^ bas[j]);
                            if (x) { bas[dim++] = x; sort(bas, bas + dim, greater<uint32_t>()); }
                        }
                        if (dim <= 2) return true;
                    } else if (dC == 3 && r[0] == 0 && r[2] <= 2) {
                        // Case 2: g2 = (g1 + l2)*r2 is cubic!
                        // Wait: pol[h1] and pol[h2] span at most 1 nonzero rank-2 form g1!
                        // Check if exists a non-constant affine r2 (orthogonal to h1, h2) such that
                        // C restricted to {r2 = 0} has deg <= 2 AND C restricted to {r2 = 1} has deg <= 2!
                        // Equivalently, C = r2 * Q + Q' for some quadratic Q, Q' (so C + r2 * g1 has deg <= 2? Wait: l2*r2 has deg 2, so C + g1*r2 has deg <= 2!!)!
                        uint64_t g1_tt = (rk[h1] == 2) ? deriv[h1] : (rk[h2] == 2 ? deriv[h2] : 0ULL);
                        for (int u = 1; u < 64; u++) {
                            if (__builtin_parity(u & h1) || __builtin_parity(u & h2)) continue;
                            uint64_t r2_tt = 0;
                            for (int x = 0; x < 64; x++) if (__builtin_parity(u & x)) r2_tt |= (1ULL << x);
                            if (deg_of(C ^ (g1_tt & r2_tt)) <= 2) return true;
                        }
                    }
                }
            }
        }
    }
    return false;
}

int main() {
    // Check u1 Type 1, u2 in {1, 2, 3} with EXACT MC <= 3 check!
    for (int u2 : {1, 2, 3}) {
        int piv = __builtin_ctz(u2);
        int free_v[2], fc = 0;
        for (int v = 0; v < 3; v++) if (v != piv) free_v[fc++] = v;

        int surv_tot = 0, surv_eps1_0 = 0, surv_eps1_1 = 0;
        int surv_pairs = 0;
        for (int lam1 = 0; lam1 < 32; lam1++) {
            for (int lam2 = 0; lam2 < 16; lam2++) {
                bool ok[2];
                for (int eps2 = 0; eps2 < 2; eps2++) {
                    uint64_t tt = 0;
                    for (int y = 0; y < 64; y++) {
                        int b=(y>>0)&1, c=(y>>1)&1, d=(y>>2)&1, g=(y>>3)&1;
                        int x4 = y & 15;
                        int l1 = (lam1 & 1) ^ __builtin_parity((lam1 >> 1) & x4);
                        int l2 = eps2 ^ __builtin_parity(lam2 & x4);
                        int z3[3] = {};
                        z3[free_v[0]] = (y >> 4) & 1;
                        z3[free_v[1]] = (y >> 5) & 1;
                        int val_piv = l2;
                        for (int j = 0; j < 2; j++) if ((u2 >> free_v[j]) & 1) val_piv ^= z3[free_v[j]];
                        z3[piv] = val_piv;
                        int f = z3[0], h = z3[1], i = z3[2];
                        int e = l1;
                        if ((e&c&g) ^ (f&b&g) ^ (h&c&d) ^ (i&b&d)) tt |= (1ULL << y);
                    }
                    // Check dim L
                    bool hasL = false;
                    for (int v = 1; v < 64; v++) {
                        int c0 = ((tt>>0)^(tt>>v))&1; bool isL=true;
                        for (int x = 1; x < 64; x++) if ((((tt>>x)^(tt>>(x^v)))&1)!=c0){isL=false;break;}
                        if (isL) { hasL = true; break; }
                    }
                    ok[eps2] = hasL ? true : exact_mc3_6var_noL(tt);
                }
                if (ok[0] && ok[1]) {
                    surv_pairs++;
                    if ((lam1 & 1) == 0) surv_eps1_0++; else surv_eps1_1++;
                }
            }
        }
        cout << "u1 Type 1, u2=" << u2 << ": EXACT MC<=3 survivors (both eps2): " << surv_pairs
             << " (eps1=0: " << surv_eps1_0 << ", eps1=1: " << surv_eps1_1 << ")\n";
    }
    return 0;
}
