#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// Test the LAST TWO micro-corners of MC(det3_rk2_a+e=1) >= 6 (which completes MC(det_3) >= 7!!):
//
// Micro-corner #2 (Subcase B2 with rk(D_{h1} f) = 4 and g3 non-quadratic):
//   For each of the 16 D_{h1}D_{h2}f = 1 planes of det3_rk2_a+e=1, and each h1 in P\{0} with rk(D_{h1} f) == 4,
//   and each c in {0, 1}, and each P-invariant non-constant affine form (u . x = eps, u in P^perp \ {0}):
//   Check if f agrees with SOME quadratic function on {D_{h1} f = c} \cap {u . x = eps}!!
//   (AND check the even stronger necessary condition: on {D_{h1} f = c}, f agrees with (g1 * r3 + quad) where
//    r3 is P-invariant affine AND g1 is a P-invariant rank-2 wedge such that rk(D_{h1} f + g1) == 2!!
//    First check just the weaker hyperplane test {D_{h1}f=c} \cap {u.x=eps} -> if even THAT is 0, we win effortlessly!)
//
// Micro-corner #1 (Subcase B2 / B4 with h1 = e_i, the unique rank-2 direction!):
//   Recall in B2/B4 with h1 = e_i (D_{e_i} f = bd):
//   We had (b + c0) * R5 = bd + aff (or (d + c0) * R5 = bd + aff),
//   where R5 is computed by (g1, g2, g3) (all independent of i!), AND D_{h2}(R5) = 1!
//   Also on {R5 = alpha_4}, f = span(g1, g2, g3, Aff) (which is INDEPENDENT of i!!).
//   Wait: on {b = 1 - c0}, R5 is affine (d + lam(a,c,f,g,h))!
//   So on the codim-2 slice S = {b = 1 - c0} \cap {d = lam(a,c,f,g,h) + alpha_4}, R5 == alpha_4,
//   AND therefore on S, f MUST BE:
//     (a) independent of i (mod constant) -> forces bd == const on S!
//         - If c0 = 0 (b = 1): bd = d, so d must be CONSTANT on S -> forces lam == const! So S = {b = 1, d = 0} or {b = 1, d = 1}!
//         - If c0 = 1 (b = 0): bd = 0 already, so S = {b = 0, d = lam(a,c,f,g,h)} (ANY affine lam)!
//     (b) AND wait: what about on {b = 1, d = 0} or {b = 1, d = 1}?!
//         Check MC(f|_{b=1, d=0}) and MC(f|_{b=1, d=1}) (Wait: 6 vars (a,c,f,g,h,i), or 5 vars without i)!
//   Wait: ALSO check {b = 0} directly! On {b = 0}, f = h(af + cd) + g((a+1)c) ALREADY has MC >= 4!
//   And in B2/B4 with c0 = 1 (so (b + 1) * R5 = bd + aff):
//     Wait: (b + 1) * R5 = bd + aff => on {b = 1}, 0 = d + aff (IMPOSSIBLE! d is non-constant on {b = 1}, wait: bd + aff CAN be 0 on {b = 1} if aff = d!!)!
//     AHA! If aff = d, then bd + d = (b + 1) * d, so (b + 1) * R5 = (b + 1) * d => on {b = 0}, R5 = d!!
//     So for BOTH c0 = 0 (b = 1) AND c0 = 1 (b = 0):
//       - If c0 = 0: on {b = 1}, R5 = d + const!
//       - If c0 = 1: on {b = 0}, R5 = d + const!
//     Let's check MC of f on ALL FOUR codim-2 slices {b = 0/1, d = 0/1}, AND ALSO check {R5 = 0/1} when b*R5 = bd + aff!

struct TT {
    uint64_t w[4];
    TT() { memset(w, 0, sizeof(w)); }
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline bool get(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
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

int main() {
    TT tt;
    for (int x = 0; x < 256; x++) {
        int a[9];
        a[0]=(x>>0)&1; a[1]=(x>>1)&1; a[2]=(x>>2)&1; a[3]=(x>>3)&1;
        a[4]=a[0]^1;
        a[5]=(x>>4)&1; a[6]=(x>>5)&1; a[7]=(x>>6)&1; a[8]=(x>>7)&1;
        if (det3_eval(a)) tt.set(x);
    }
    TT deriv[256];
    uint8_t PM[256][8];
    for (int h = 1; h < 256; h++) {
        for (int x = 0; x < 256; x++) if (tt.get(x)^tt.get(x^h)) deriv[h].set(x);
        memset(PM[h], 0, 8);
        for (int i = 0; i < 8; i++)
            for (int j = i + 1; j < 8; j++)
                if (deriv[h].get(0)^deriv[h].get(1<<i)^deriv[h].get(1<<j)^deriv[h].get((1<<i)|(1<<j))) {
                    PM[h][i]|=(1u<<j); PM[h][j]|=(1u<<i);
                }
    }
    vector<int> mons;
    for (int m = 0; m < 256; m++) if (__builtin_popcount(m) <= 2) mons.push_back(m);

    // Precompute monomial evaluation per x
    uint64_t xrow[256] = {};
    for (int x = 0; x < 256; x++) {
        uint64_t row = 0;
        for (int j = 0; j < 37; j++) if ((x & mons[j]) == mons[j]) row |= (1ULL << j);
        if (tt.get(x)) row |= (1ULL << 37);
        xrow[x] = row;
    }

    auto quad_consistent = [&](const vector<int>& pts) -> bool {
        vector<uint64_t> basis;
        for (int x : pts) {
            uint64_t row = xrow[x];
            for (uint64_t b : basis) {
                int pb = 63 - __builtin_clzll(b & ((1ULL << 37) - 1));
                if ((row >> pb) & 1) row ^= b;
            }
            if ((row & ((1ULL << 37) - 1)) == 0) {
                if ((row >> 37) & 1) return false;
            } else basis.push_back(row);
        }
        return true;
    };

    // Test Micro-corner #2!
    cout << "=== Micro-corner #2: B2 with rk(D_{h1}f)=4 & cubic g3 on all 16 D_{h1}D_{h2}f=1 planes of rk2_1 ===\n";
    int mc2_weak_hits = 0, mc2_exact_hits = 0;
    for (int h1 = 1; h1 < 256; h1++) {
        for (int h2 = h1 + 1; h2 < 256; h2++) {
            int h3 = h1 ^ h2;
            if (h3 < h2) continue;
            if ((tt.get(0)^tt.get(h1)^tt.get(h2)^tt.get(h3)) != 1) continue;
            bool ok = true;
            for (int i = 0; i < 8; i++)
                if ((tt.get(1<<i)^tt.get((1<<i)^h1)^tt.get((1<<i)^h2)^tt.get((1<<i)^h3)) != 1) { ok=false; break; }
            if (!ok) continue;

            // Collect P-invariant non-zero u
            vector<int> perp;
            for (int u = 1; u < 256; u++)
                if (__builtin_parity(u & h1) == 0 && __builtin_parity(u & h2) == 0) perp.push_back(u);

            int hs[3] = {h1, h2, h3};
            for (int t = 0; t < 3; t++) {
                int ha = hs[t];
                if (gf2_rank8(PM[ha]) != 4) continue;
                for (int c = 0; c < 2; c++) {
                    for (int u : perp) {
                        // On {D_ha f = c}, f = r3 * g1 + quad => BOTH {u.x = 0} AND {u.x = 1} must be quadratic!!
                        // (Because when r3 = u.x + eps, on {r3 = 0}, f = quad; on {r3 = 1}, f = g1 + quad = STILL quad!!)
                        vector<int> pts0, pts1;
                        for (int x = 0; x < 256; x++) if (deriv[ha].get(x) == c) {
                            if (__builtin_parity(u & x) == 0) pts0.push_back(x);
                            else pts1.push_back(x);
                        }
                        bool q0 = quad_consistent(pts0);
                        bool q1 = quad_consistent(pts1);
                        if (q0 || q1) mc2_weak_hits++;
                        if (q0 && q1) mc2_exact_hits++;
                    }
                }
            }
        }
    }
    cout << "  Weak hits (q0 OR q1): " << mc2_weak_hits << ", EXACT hits (q0 AND q1): " << mc2_exact_hits << "\n\n";

    // Test Micro-corner #1:
    // On rk2_1, if h1 = e_i in B2 or B4:
    // Wait: we proved (b + c0) * R5 = bd + aff (or (d + c0) * R5 = bd + aff)!
    // Look at the FOUR cases: (var = b or d), (c0 = 0 or 1)!
    // For example, if b * R5 = bd + aff:
    //   - On {b = 1}, R5 = d + aff_0 (where aff_0 is affine on {b = 1})!
    //   -Wait: what about on {b = 0}? On {b = 0}, 0 = aff|_{b=0} -> so aff MUST be a multiple of b (or const=0 on b=0)!
    //   Wait: actually bd + aff = b * R5 means: on {b = 0}, aff == 0! So aff = c_1 * b (or 0)!
    //   THEREFORE: b * R5 = b * (d + c_1) => ON {b = 1}, R5 == d + c_1 (EXACTLY d + const!!)!
    //   Wait: check that!! If b * R5 = bd + aff, restricting to {b = 0} gives 0 = aff|_{b=0}, so aff = c_1 * b!
    //   Therefore on {b = 1}, R5 = d + c_1!!
    //   NOW LOOK AT f ON {b = 1, d = c_1 + alpha_4} (where R5 == alpha_4, killing g4 + g5 -> f = span(g1, g2, g3, Aff)!)
    //   WAIT A SECOND!! ON {b = 1, d = 1}, f = i + h(af + c) + g((a+1)c + f) DEPENDS ON i (linearly: + i)!
    //   Wait: + i IS AFFINE! So f|_S = i + (stuff in a,c,f,g,h) CAN be computed by (g1, g2, g3) + Aff!
    //   Let's check the EXACT MC of f restricted to ALL FOUR slices {b=0/1, d=0/1}!!
    //   AND ALSO remember: in B2/B4 with h1 = e_i:
    //     - In B4: D_{e_i}(g4 + L5) = R5 + b + c' (and D_{h2}(R5) = 1, D_{h2}(b) = 0, so D_{h2}(D_{e_i}(g4+L5)) = 1 = c4)!
    //     - In B2: D_{e_i}(g4 + L5) = b + c' (so D_{e_i}(g4) = b + c'' -> g4 = (i + ...)(b + ...) OR ...)!
    //   First, print the exact ANF and MC of f on {b=0,d=0}, {b=0,d=1}, {b=1,d=0}, {b=1,d=1}!
    cout << "=== Micro-corner #1: Checking {b, d} slices of det3_rk2_a+e=1 ===\n";
    // f = i*bd + h*(af + cd) + g*((a+1)*c + bf)
    // (b=0, d=0): h*af + g*(a+1)*c   [5 vars a,c,f,g,h -> afh + acg + cg]
    // (b=0, d=1): h*(af + c) + g*(a+1)*c = afh + acg + ch + cg [5 vars]
    // (b=1, d=0): h*af + g*((a+1)*c + f) = afh + acg + fg + cg [5 vars]
    // (b=1, d=1): i + afh + acg + ch + fg + cg [5 vars + linear i]
    // WAIT A SECOND!! ALL FOUR HAVE ONLY 5 NONLINEAR VARS (a, c, f, g, h), AND THEIR CUBIC PART IS IDENTICAL:
    //   afh + acg = a*(fh + cg)!!
    // WHICH HAS MC = 3 (fh, cg, a*(fh+cg))!!
    // SO {b=1, d=0/1} ALONE DOES NOT RULE OUT 3 GATES!
    // WAIT A SECOND!! CHECK IF f|_{b=1, d=0} = afh + acg + fg + cg ACTUALLY HAS MC = 3 OR MC = 4!
    // Try: g1 = f*(h + ...)? Wait: afh + acg + fg + cg = a*(fh + cg) + g*(f + c) = (a*f + g)*(h + c)? No!
    // Let's check EXACT MC of all 4 slices on 5 vars (a=0, c=1, f=2, g=3, h=4)!
    for (int bv = 0; bv < 2; bv++) {
        for (int dv = 0; dv < 2; dv++) {
            uint32_t t5 = 0;
            for (int y = 0; y < 32; y++) {
                int a=(y>>0)&1, c=(y>>1)&1, f=(y>>2)&1, g=(y>>3)&1, h=(y>>4)&1;
                int v = (h & ((a&f) ^ (c&dv))) ^ (g & (((a^1)&c) ^ (bv&f)));
                if (v) t5 |= (1u << y);
            }
            // Check derivative polar ranks on 5 vars!
            map<int,int> hist;
            for (int dh = 1; dh < 32; dh++) {
                uint8_t M[5] = {};
                for (int i = 0; i < 5; i++)
                    for (int j = i + 1; j < 5; j++) {
                        int v = ((t5>>0)^(t5>>dh)^(t5>>(1<<i))^(t5>>(dh^(1<<i)))
                                ^(t5>>(1<<j))^(t5>>(dh^(1<<j)))^(t5>>((1<<i)|(1<<j)))^(t5>>(dh^(1<<i)^(1<<j)))) & 1;
                        if (v) { M[i]|=(1u<<j); M[j]|=(1u<<i); }
                    }
                // rank of 5x5
                int rk = 0; uint8_t r[5]; memcpy(r, M, 5);
                for (int col=0; col<5; col++) {
                    int piv=-1; for(int i=rk;i<5;i++) if((r[i]>>col)&1){piv=i;break;}
                    if(piv==-1)continue; swap(r[rk],r[piv]);
                    for(int i=0;i<5;i++) if(i!=rk && ((r[i]>>col)&1)) r[i]^=r[rk];
                    rk++;
                }
                hist[rk]++;
            }
            cout << "  (b=" << bv << ", d=" << dv << "): deriv rk hist:";
            for (auto [k, v] : hist) cout << " rk" << k << ":" << v;
            cout << "\n";
        }
    }
    return 0;
}
