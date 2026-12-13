#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// EXACT ZERO-LOOPHOLE TEST OF MC(det_3|_{a=0}) >= 6!!
//
// In Subcase (0, 5) of a 5-AND circuit for F = e*cg + f*bg + h*cd + i*bd:
//   Step 1: Kill Gate 1 (eps1 = 0) by setting u1 . z = lam1(x) (affine in x = (b,c,d,g)).
//           By GL_2(b,c) x GL_2(d,g) symmetry, u1 is EITHER:
//             Type 1 (rank 1): e = lam1(x)
//             Type 2 (rank 2): e + i = lam1(x)   (i.e. e = i + lam1(x))
//           Now g1 == 0 identically, leaving a 4-AND circuit (g2, g3, g4, g5) on 7 vars (x; f, h, i)!
//   Step 2: Since Subcase (1, 3) is ALREADY PROVED IMPOSSIBLE, ALL 4 gates (g2, g3, g4, g5) depend on z' = (f, h, i)!
//           In particular, g2 is the FIRST gate of the 4-AND circuit, so its inputs are AFFINE in (x; f, h, i),
//           and at least one factor has nonzero z'-vector u2 in F_2^3 \ {0} (7 possible choices for u2!).
//           Setting u2 . z' = lam2(x) + eps2 kills g2 (to 0 for eps2=0, and to an affine function for eps2=1)!
//           THEREFORE, for BOTH eps2 = 0 AND eps2 = 1, the remaining 6-variable function
//             F''_{eps2}(b, c, d, g; z''_1, z''_2)
//           MUST HAVE MC(F''_{eps2}) <= 3!!
//
// Test ALL 2 types of u1 * ALL 7 nonzero u2 * ALL 16 linear parts of lam1 * ALL 16 linear parts of lam2 * 2 consts of lam1!
// (Total = 2 * 7 * 16 * 16 * 2 = 7,168 pairs (F''_0, F''_1)!)
// For EACH 6-var function G, test our NECESSARY CONDITION FOR MC(G) <= 3:
//   - If dim L(G) == 0 (6 essential vars): by Last-Gate Kernel Theorem (n=6, k=3), MUST exist 2-plane P={0,h1,h2,h3}
//     with: (a) D_{h1}D_{h2} G == 1 identically, AND
//           (b) qMC(D_{h1} G, D_{h2} G) <= 2 (at least two of {D_{h1}, D_{h2}, D_{h3}} have polar rank <= 2, max <= 4), AND
//           (c) exists c1, c2 in {0,1} with deg(G + (D_{h1} G + c1)*(D_{h2} G + c2)) <= 2!
//               (Wait: check (c)! Since (g1,g2) are ONLY TWO GATES, g1 is quadratic, and g2 could be cubic ONLY IF
//                g2 = (g1 + l2) r2 — wait: if D_{h1} G and D_{h2} G are computed by (g1, g2) and at least ONE has rank 4,
//                then BOTH g1 and g2 MUST be quadratic (rank 2 each)! What if BOTH D_{h1}G and D_{h2}G have rank <= 2?
//                Check even WITHOUT (c) first — let's print counts with (a)+(b) alone AND with (a)+(b)+(c)!)
//   - If dim L(G) >= 1 (<= 5 essential vars): mark as surviving (we'll inspect any survivor!).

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

static inline int deg6(uint64_t tt) {
    uint64_t a = mobius6(tt);
    int d = 0;
    for (int m = 0; m < 64; m++) if ((a >> m) & 1ULL) d = max(d, __builtin_popcount(m));
    return d;
}

// Returns: 0 = KILLED (MC >= 4 proved!), 1 = survived with dim L == 0, 2 = survived with dim L >= 1
int check_mc3_6var(uint64_t tt, bool use_deg_check) {
    auto get = [&](int x) { return (int)((tt >> x) & 1ULL); };
    // Check dim L(tt)
    for (int v = 1; v < 64; v++) {
        int c0 = get(0) ^ get(v);
        bool is_lin = true;
        for (int x = 1; x < 64; x++) if ((get(x) ^ get(x ^ v)) != c0) { is_lin = false; break; }
        if (is_lin) return 2;
    }
    // dim L == 0! Precompute derivatives and polar ranks
    uint64_t deriv[64] = {};
    int rk[64] = {};
    for (int h = 1; h < 64; h++) {
        uint64_t d = 0;
        for (int x = 0; x < 64; x++) if (get(x) ^ get(x ^ h)) d |= (1ULL << x);
        deriv[h] = d;
        uint8_t M[6] = {};
        for (int i = 0; i < 6; i++)
            for (int j = i + 1; j < 6; j++) {
                int v = ((d>>0)^(d>>(1<<i))^(d>>(1<<j))^(d>>((1<<i)|(1<<j)))) & 1;
                if (v) { M[i] |= (1u<<j); M[j] |= (1u<<i); }
            }
        rk[h] = gf2_rank6(M);
    }
    // Check all 2-planes P = {0, h1, h2, h3} with D_{h1}D_{h2} f == 1!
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
            // Necessary for qMC(D_{h1}, D_{h2}) <= 2 (note: by zero_slack_rigidity + deg2_product_polar_rank_le_2,
            // ANY 2-AND circuit computing two quadratics D_{h1}, D_{h2} has qMC <= 2?
            // Wait: if dim(span(D_{h1}, D_{h2}) mod Aff) == 2, zero_slack_rigidity gives qMC <= 2 -> at least 2 of rank <= 2, max <= 4!
            // If dim == 1 (e.g. one of D_{h1}, D_{h2}, D_{h3} is affine -> rank 0!), then 2 gates can compute up to rank 4!
            // Notice: in BOTH cases, sorting {rk[h1], rk[h2], rk[h3]} MUST satisfy r[0] <= 2, r[1] <= 2, r[2] <= 4!!
            // Wait: what if dim == 1 and rk = (0, 4, 4)?! Then r[0]=0, r[1]=4, r[2]=4! Wait: CAN 2 gates compute (0, 4, 4)?
            // YES! g1 + g2 has rank 4, and the other derivative is affine (rank 0)!
            // So exact rank condition for MC(D_{h1}, D_{h2}) <= 2 is:
            //   max(rk) <= 4 AND (r[0] == 0 OR (r[0] <= 2 && r[1] <= 2))!
            int r[3] = { rk[h1], rk[h2], rk[h3] };
            sort(r, r + 3);
            bool qmc2_ok = (r[2] <= 4) && (r[0] == 0 || (r[0] <= 2 && r[1] <= 2));
            if (!qmc2_ok) continue;
            if (!use_deg_check) return 1;
            // Also check (c): if r[2] == 4 (at least one rank-4 deriv), then g1, g2 MUST both be quadratic!
            // Wait: if g1, g2 are both quadratic, then f + (D_{h1}f + c1)(D_{h2}f + c2) MUST have deg <= 2!
            // What if r[2] <= 2? Then g2 could be cubic (if D_{h1}, D_{h2} only use g1!), in which case deg <= 3!
            if (r[2] <= 2) return 1;
            bool deg_ok = false;
            for (int c1 = 0; c1 < 2; c1++)
                for (int c2 = 0; c2 < 2; c2++) {
                    uint64_t p1 = c1 ? ~deriv[h1] : deriv[h1];
                    uint64_t p2 = c2 ? ~deriv[h2] : deriv[h2];
                    if (deg6(tt ^ (p1 & p2)) <= 2) deg_ok = true;
                }
            if (deg_ok) return 1;
        }
    }
    return 0; // KILLED!!
}

int main() {
    // Vars of 6-var function: b=0, c=1, d=2, g=3, z1=4, z2=5
    for (int u1_type = 1; u1_type <= 2; u1_type++) {
        cout << "=== u1 Type " << u1_type << (u1_type==1 ? " (e = lam1)" : " (e = i + lam1)") << " ===\n";
        // For each nonzero u2 in 1..7 (bit 0=f, bit 1=h, bit 2=i):
        for (int u2 = 1; u2 < 8; u2++) {
            int piv = __builtin_ctz(u2); // eliminate variable piv of (f=0, h=1, i=2)
            int free_v[2], fc = 0;
            for (int v = 0; v < 3; v++) if (v != piv) free_v[fc++] = v;

            int surv_no_deg = 0, surv_with_deg = 0, surv_dimL = 0;
            for (int lam1 = 0; lam1 < 32; lam1++) { // 1 const + 4 linear bits
                for (int lam2 = 0; lam2 < 16; lam2++) { // 4 linear bits; eps2 sweeps const bit!
                    uint64_t tt[2] = {};
                    for (int eps2 = 0; eps2 < 2; eps2++) {
                        for (int y = 0; y < 64; y++) {
                            int b=(y>>0)&1, c=(y>>1)&1, d=(y>>2)&1, g=(y>>3)&1;
                            int x4 = y & 15;
                            int l1 = (lam1 & 1) ^ __builtin_parity((lam1 >> 1) & x4);
                            int l2 = eps2 ^ __builtin_parity(lam2 & x4);
                            int z3[3] = {};
                            z3[free_v[0]] = (y >> 4) & 1;
                            z3[free_v[1]] = (y >> 5) & 1;
                            // u2 . z3 = l2 => z3[piv] = l2 ^ sum_{j!=piv} u2_j z3[j]
                            int val_piv = l2;
                            for (int j = 0; j < 2; j++) if ((u2 >> free_v[j]) & 1) val_piv ^= z3[free_v[j]];
                            z3[piv] = val_piv;
                            int f = z3[0], h = z3[1], i = z3[2];
                            int e = (u1_type == 1) ? l1 : (i ^ l1);
                            int Fval = (e & c & g) ^ (f & b & g) ^ (h & c & d) ^ (i & b & d);
                            if (Fval) tt[eps2] |= (1ULL << y);
                        }
                    }
                    int r0a = check_mc3_6var(tt[0], false);
                    int r1a = check_mc3_6var(tt[1], false);
                    if (r0a && r1a) surv_no_deg++;
                    int r0b = check_mc3_6var(tt[0], true);
                    int r1b = check_mc3_6var(tt[1], true);
                    if (r0b && r1b) surv_with_deg++;
                    if (r0b == 2 && r1b == 2) surv_dimL++;
                }
            }
            cout << "  u2=" << u2 << " (elim " << "fhi"[piv] << "): surv(no_deg)=" << surv_no_deg
                 << ", surv(with_deg)=" << surv_with_deg << ", both_dimL>=1=" << surv_dimL << "\n";
        }
        cout << "\n";
    }
    return 0;
}
