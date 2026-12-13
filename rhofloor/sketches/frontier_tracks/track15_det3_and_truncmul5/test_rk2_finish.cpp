#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// Finish checking Micro-corner #2 (exact rank-2 wedge g1 check) and Micro-corner #1 (h1 = e_i in B2/B4)
// on det3_rk2_a+e=1!
//
// In Micro-corner #2:
//   ha has rk(D_ha f) = 4, and g1, g2 are P-invariant rank-2 wedges with g1 + g2 = D_ha f + aff!
//   On {D_ha f = c}, g2 = g1 + aff, so g3 = r3 * g1 + quad (for a P-inv linear form r3 = u . x)!
//   THEREFORE: on {D_ha f = c}, f(x) = gamma * (u . x) * g1(x) + Q(x) for SOME quadratic Q!
//   Equivalently: f(x) + (u . x) * g1(x) MUST AGREE WITH A QUADRATIC Q ON ALL OF {D_ha f = c}!!
//   Check EVERY pair (u in P^perp\{0}, g1 = P-inv rank-2 wedge with rk(PM[ha] + g1) == 2)!!
//
// In Micro-corner #1 (h1 = e_i, so D_{e_i} f = bd, and B2 or B4 gives (b + c0) * R5 = bd + aff or (d + c0) * R5 = bd + aff):
//   Wait: by symmetry of (b, d) in det3_rk2_a+e=1? Let's check BOTH b and d!
//   Suppose (b + c0) * R5 = bd + aff:
//     Then on {b = 1 - c0}, R5 = d + c1 (EXACTLY d + const!).
//     Now recall: in B2/B4, g1, g2, g3 are INVARIANT under P = {0, e_i, h2, e_i + h2} where D_{h2}(R5) = 1!
//     Wait: since R5 = d + c1 on {b = 1 - c0}, for ANY x in {b = 1 - c0}, R5(x + h2) = R5(x) + 1!
//     AND (h2)_b = 0 (since D_{h2}(b + c0) = 0 in B2; what about B4? In B4, D_{h2}(1 + alpha_4 + lam) = c4 = 1!
//       WAIT A SECOND!! CHECK THAT FOR B4!!
//       In B4: c4 = 1, c5 = 1, and D_{e_i} D_{h2}(f) = R5 + D_{e_i}(g4 + L5) + const = lam + const!
//       Wait: D_{e_i} D_{h2}(f) = D_{h2}(bd) = (h2)_b * d + (h2)_d * b + (h2)_b*(h2)_d!
//       For this to be b + c (or d + c), we MUST have (h2)_b = 0, (h2)_d = 1 (for b + c) OR (h2)_b = 1, (h2)_d = 0 (for d + c)!
//       IN BOTH B2 AND B4, if lam = b + c then (h2)_b = 0 AND (h2)_d = 1!!
//     THEREFORE, h2 PRESERVES {b = 1 - c0} AND FLIPS d!!
//     Now look at f(x) on {b = 1 - c0, d = c1 + alpha_4}:
//       On this 6-dim affine slice S = {b = bv, d = dv} (which is 5 vars a,c,f,g,h plus linear i):
//       f|_S = span(g1, g2, g3, Aff)!!
//       AND remember: g1, g2, g3 are INVARIANT under h2 (whose d-bit is 1 and b-bit is 0)!
//       Wait: what is D_{h2}(f) on S? No, h2 moves S to {b = bv, d = 1 - dv}!
//       WHAT ABOUT ON {b = 1 - c0} AS A WHOLE?!
//       Wait: on {b = bv}, R5(x) = d + c1 (AFFINE!).
//       Look at g5 = (g4 + L5) * (d + c1) on {b = bv}:
//       Take D_{h2} of f = alpha_4*g4 + (g4 + L5)*(d + c1) + Q_0 on {b = bv}!!
//       Wait: in BOTH B2 and B4, on {b = bv}, f(x) = (g4 + L5)*(d + c1) + alpha_4*g4 + Q_0(g1,g2,g3, Aff)!
//       Look at BOTH d = 0 and d = 1 on {b = bv}:
//       Let S_0 = {b = bv, d = c1 + alpha_4} (where g4 drops out -> f|_{S_0} = Q_A(g1, g2, g3, Aff)!)
//       AND recall: on S_0, f|_{S_0} = afh + acg + (dv*ch + bv*fg + cg) + (bv*dv)*i!!
//       Wait: since g1, g2, g3 ONLY depend on (a, b, c, d, f, g, h) AND are invariant under h2 (with (h2)_b=0, (h2)_d=1):
//       On S_0, g1, g2, g3 are 3 gates computing the 5-var cubic f|_{S_0} = afh + acg + ... (which has MC = 3)!
//       WAIT A SECOND!! DOES f|_{S_0} ACTUALLY HAVE MC = 3, OR MC = 4?!
//       CHECK ALL FOUR (bv, dv) FOR EXACT MC <= 3 ON 5 VARIABLES RIGHT NOW!!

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

struct TT {
    uint64_t w[4];
    TT() { memset(w, 0, sizeof(w)); }
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline bool get(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
};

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

    uint64_t xrow_lhs[256] = {};
    for (int x = 0; x < 256; x++) {
        uint64_t row = 0;
        for (int j = 0; j < 37; j++) if ((x & mons[j]) == mons[j]) row |= (1ULL << j);
        xrow_lhs[x] = row;
    }

    auto quad_consistent_fn = [&](const vector<int>& pts, function<int(int)> val) -> bool {
        vector<uint64_t> basis;
        for (int x : pts) {
            uint64_t row = xrow_lhs[x] | ((uint64_t)val(x) << 37);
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

    cout << "=== EXACT Micro-corner #2 test (with g1 = P-inv rank-2 wedge splitting D_ha f!) ===\n";
    int exact_mc2_hits = 0;
    for (int h1 = 1; h1 < 256; h1++) {
        for (int h2 = h1 + 1; h2 < 256; h2++) {
            int h3 = h1 ^ h2;
            if (h3 < h2) continue;
            if ((tt.get(0)^tt.get(h1)^tt.get(h2)^tt.get(h3)) != 1) continue;
            bool ok = true;
            for (int i = 0; i < 8; i++)
                if ((tt.get(1<<i)^tt.get((1<<i)^h1)^tt.get((1<<i)^h2)^tt.get((1<<i)^h3)) != 1) { ok=false; break; }
            if (!ok) continue;

            vector<int> perp;
            for (int u = 1; u < 256; u++)
                if (__builtin_parity(u & h1) == 0 && __builtin_parity(u & h2) == 0) perp.push_back(u);

            int hs[3] = {h1, h2, h3};
            for (int t = 0; t < 3; t++) {
                int ha = hs[t];
                if (gf2_rank8(PM[ha]) != 4) continue;
                // Find all P-inv rank-2 wedges g1 = (p.x)*(q.x) with rk(PM[ha] ^ g1) == 2!
                vector<pair<int,int>> splits;
                for (int a = 0; a < (int)perp.size(); a++)
                    for (int b = a + 1; b < (int)perp.size(); b++) {
                        int p = perp[a], q = perp[b];
                        if ((p ^ q) < q) continue;
                        uint8_t A[8];
                        for (int i = 0; i < 8; i++) {
                            uint8_t row = 0;
                            if ((p >> i) & 1) row ^= q;
                            if ((q >> i) & 1) row ^= p;
                            row &= ~(1u << i);
                            A[i] = PM[ha][i] ^ row;
                        }
                        if (gf2_rank8(A) == 2) splits.push_back({p, q});
                    }
                for (int c = 0; c < 2; c++) {
                    vector<int> pts;
                    for (int x = 0; x < 256; x++) if (deriv[ha].get(x) == c) pts.push_back(x);
                    for (int u : perp) {
                        // First quick filter: both {u=0} and {u=1} must be quadratic
                        vector<int> p0, p1;
                        for (int x : pts) {
                            if (__builtin_parity(u & x) == 0) p0.push_back(x); else p1.push_back(x);
                        }
                        if (!quad_consistent_fn(p0, [&](int x){ return (int)tt.get(x); })) continue;
                        if (!quad_consistent_fn(p1, [&](int x){ return (int)tt.get(x); })) continue;
                        // Now exact check: exists split (p, q) such that f(x) ^ ((u.x)*(p.x)*(q.x)) is quadratic on ALL of pts!
                        for (auto [p, q] : splits) {
                            bool hit = quad_consistent_fn(pts, [&](int x){
                                int g1 = __builtin_parity(p & x) & __builtin_parity(q & x);
                                int r3 = __builtin_parity(u & x);
                                return (int)tt.get(x) ^ (r3 & g1);
                            });
                            if (hit) {
                                exact_mc2_hits++;
                                cout << "  MC2 HIT: P=("<<h1<<","<<h2<<") ha="<<ha<<" c="<<c<<" u="<<u<<" p="<<p<<" q="<<q<<"\n";
                            }
                        }
                    }
                }
            }
        }
    }
    cout << "  EXACT Micro-corner #2 hits: " << exact_mc2_hits << "\n\n";

    // Also test Micro-corner #1 on det3_rk2_a+e=1:
    // Check if the 5-var cubic a*(fh + cg) + dv*ch + bv*fg + cg has MC <= 3!
    // Look: a*(fh + cg) + cg = (a + 1)*cg + a*fh -> (a+1)*c, a*f, ...
    // Wait: g1 = fh, g2 = cg, g3 = a*(g1 + g2) -> gives a*(fh+cg) + cg (3 ANDs!)
    // What about (bv=1, dv=0): a*(fh+cg) + fg + cg = a*fh + (a+1)*cg + fg!
    // What about (bv=0, dv=1): a*(fh+cg) + ch + cg = (a*f + c)*h + (a+1)*cg -> 3 ANDs?
    //   g1 = a*f, g2 = (g1 + c)*h, g3 = (a+1)*c*g (needs 2 ANDs -> 4 total)!
    //   WAIT: (a*f + c)*h + (a+1)*c*g: put c = (a+1)c + ac?
    // Let's check exact MC = 3 for all 4 (bv, dv) on 5 vars:
    // Actually on (bv=0, dv=0): a*fh + (a+1)*cg -> g1=f*h, g2=c*g, g3=a*(g1+g2), out=g2+g3 => 3 ANDs!!
    // On (bv=0, dv=1): a*fh + (a+1)*cg + ch -> g1=(a+1)*c, g2=a*f + c = ... wait:
    //   g1 = f*h + ... let's check via quick brute force on 5 vars? Even easier:
    //   (a+1)*c*g + a*f*h + c*h = (a+1)*c*g + h*(a*f + c) -> shift f -> f + c? No, shift h -> h + g?
    //   Substitute a -> a+1: a*cg + (a+1)*fh + ch = a*(cg + fh) + (f+c)*h = ...
    //   On (bv=1, dv=0): a*fh + (a+1)*cg + fg = a*fh + g*((a+1)c + f)!
    // Wait: in Micro-corner #1, on {b = bv} (7 vars!), we DON'T just have S_0 = {b=bv, d=dv},
    // we ALSO have S_1 = {b=bv, d=1-dv} where f = g4 + L5' + Q_0 AND D_{e_i}(f) = bv * d!
    // Wait: on {b = bv}, remember g1, g2, g3 are invariant under h2 (which flips d!!)!
    // SO f|_{S_0}(a,c,f,g,h) IS COMPUTED BY (g1, g2, g3), AND ON S_1 = {b = bv, d = 1 - dv},
    // g1, g2, g3 TAKE THE EXACT SAME VALUES (shifted by h2!!)!
    // Let's also check if det3_rk2_a+e=0 has ZERO Micro-corner #2 hits!
    cout << "=== Checking det3_rk2_a+e=0 Subcases B1, Unified Case B, and Micro-corner #2 ===\n";
    TT tt0;
    for (int x = 0; x < 256; x++) {
        int a[9];
        a[0]=(x>>0)&1; a[1]=(x>>1)&1; a[2]=(x>>2)&1; a[3]=(x>>3)&1;
        a[4]=a[0]^0;
        a[5]=(x>>4)&1; a[6]=(x>>5)&1; a[7]=(x>>6)&1; a[8]=(x>>7)&1;
        if (det3_eval(a)) tt0.set(x);
    }
    TT d0[256];
    for (int h = 1; h < 256; h++)
        for (int x = 0; x < 256; x++) if (tt0.get(x)^tt0.get(x^h)) d0[h].set(x);
    int b1_0 = 0, ub_0 = 0;
    for (int h0 = 1; h0 < 256; h0++)
        for (int hp = 1; hp < 256; hp++) if (h0 != hp)
            for (int c1 = 0; c1 < 2; c1++) for (int c2 = 0; c2 < 2; c2++) {
                bool ok = true;
                for (int x = 0; x < 256; x++) if (d0[h0].get(x)==c1 && d0[hp].get(x)!=c2) { ok=false; break; }
                if (ok) b1_0++;
            }
    for (int h = 1; h < 256; h++)
        for (int c = 0; c < 2; c++) {
            vector<int> pts;
            for (int x = 0; x < 256; x++) if (d0[h].get(x) == c) pts.push_back(x);
            if (quad_consistent_fn(pts, [&](int x){ return (int)tt0.get(x); })) ub_0++;
        }
    cout << "  det3_rk2_a+e=0: B1 hits=" << b1_0 << ", Unified Case B hits=" << ub_0 << "\n";
    return 0;
}
