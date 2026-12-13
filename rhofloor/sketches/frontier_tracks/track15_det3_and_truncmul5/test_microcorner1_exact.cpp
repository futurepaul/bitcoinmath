#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// EXACT TEST OF MICRO-CORNER #1 on det3_rk2_a+e=1 (the VERY LAST corner for MC(det_3) >= 7!!):
//
// Suppose a 3-AND circuit (g1, g2, g3) on 5 vars (a=0, c=1, f=2, g=3, h=4) computes BOTH:
//   F0(a,c,f,g,h) = f|_{b=bv, d=0} = h*a*f + g*((a+1)*c + bv*f)
//   Q1(a,c,f,g,h) = D_{h2}(f|_{b=bv})|_{d=0}  (mod affine, where (h2)_b = 0, (h2)_d = 1, (h2)_i = 0)
//
// WAIT A SECOND!! Check EXACTLY what ANY 3-AND circuit (g1, g2, g3) on 5 vars can compute!
// Since F0 is CUBIC with 5 essential variables (dim L(F0) == 0 -> MC(F0) >= 3!):
//   Look at ALL possible structures of (g1, g2, g3) computing BOTH a cubic F0 (with MC >= 3) and a quadratic Q1:
//   - Notice g1 is rank-2 quadratic (1 gate).
//   - Case 1: g2 is ALSO quadratic (rank-2), and g3 is the ONLY cubic/quartic gate!
//     Then Q1 (being quadratic!) MUST be computed by (g1, g2) (unless g3 is quadratic -> impossible since F0 is cubic!),
//     WAIT: could Q1 use g3? Only if g3 is quadratic (impossible since F0 is cubic!)!
//     SO Q1 MUST LIE IN span(g1, g2, Aff)!!
//     - If rk(Q1) == 4: then g1, g2 MUST span Q1 (so Q1 = g1 + g2 + aff), AND g3 = L3*R3 with L3, R3 in span(g1, g2, Aff)!
//       Wait: then F0 = L3*R3 + span(g1, g2, Aff) where g1 + g2 = Q1!
//       Look at Q1: ANY rank-2 wedge g1 with rk(Q1 + g1) == 2 fixes g2 = Q1 + g1, AND then F0 must equal
//       (a*g1 + b*g2 + l3)*(c*g1 + d*g2 + r3) + span(g1, g2, Aff)!!
//       EVEN SIMPLER: on {g1 = 0, g2 = 0} (Wait: no, g3 is a SINGLE product of quadratics from span(g1, g2, Aff)!):
//       Since F0 is CUBIC (NO deg-4!), either L3 or R3 is affine (or L3+R3 is affine -> L3*(L3+R3+1)),
//       OR L3, R3 have deg-4 cancelling (g1*g2 has deg <= 3 iff g1, g2 share a linear factor!).
//       We can test ALL rank-2 wedges g1 on 5 vars (only 155 wedges!!) in 0.001 seconds!!
//     - If rk(Q1) == 2: then Q1 = g1 (or g1 + g2)!
//       Wait: if Q1 is rank-2, then ONE of g1, g2, g1+g2 equals Q1!
//       Again, g1, g2 are just 2 rank-2 wedges out of 155 -> ONLY 155 * 155 / 2 = 12,000 pairs (actually with Q1 fixed,
//       either g1 = Q1 [155 choices for g2] or g1 + g2 = Q1 [at most 30 choices for g1] -> ONLY ~200 pairs!!)!
//     - If rk(Q1) == 0 (Q1 is AFFINE!!):
//       WAIT A SECOND!! FIRST CHECK IF rk(Q1) == 0 EVER HAPPENS FOR ANY h2 WITH (h2)_b=0, (h2)_d=1!!
//   - Case 2: g2 is CUBIC (g2 = (g1 + l2)*r2)!
//     Then Q1 (quadratic!) MUST lie in span(g1, Aff) (unless Q1 uses g3 to cancel g2's cubic part!).
//     Wait: could Q1 = g2 + g3 + ... (a cubic collision producing a quadratic Q1)?
//     YES — BY SpaDay's `nested_depth2_all_variants` / `deg2_product_polar_rank_le_2`, if g3 collides with g2 = (g1 + l2)*r2,
//     then g3 = (g1 + l2)*(r2 + ...) or (g2 + l3)*r3, which STILL constrains Q1 to polar rank <= 2 + 2 = 4 AND forces F0!
//     EVEN BETTER: since F0 is on 5 vars and ONLY 3 gates, test EVERY (bv, h2) for:
//       (A) rk(Q1), AND
//       (B) whether (F0, Q1) can be computed in 3 ANDs (BOTH exact Case 1 enumeration AND fast 3-AND SA)!

static inline int gf2_rank5(const uint8_t M[5]) {
    uint8_t r[5]; memcpy(r, M, 5);
    int rk = 0;
    for (int col = 0; col < 5; col++) {
        int piv = -1;
        for (int i = rk; i < 5; i++) if ((r[i] >> col) & 1) { piv = i; break; }
        if (piv == -1) continue;
        swap(r[rk], r[piv]);
        for (int i = 0; i < 5; i++) if (i != rk && ((r[i] >> col) & 1)) r[i] ^= r[rk];
        rk++;
    }
    return rk;
}

static inline uint32_t mobius5(uint32_t x) {
    x ^= (x & 0x55555555U) << 1;
    x ^= (x & 0x33333333U) << 2;
    x ^= (x & 0x0F0F0F0FU) << 4;
    x ^= (x & 0x00FF00FFU) << 8;
    x ^= (x & 0x0000FFFFU) << 16;
    return x;
}

int main() {
    // f|_{b=bv} on 6 vars (a=0, c=1, f=2, g=3, h=4, d=5) [ignore i*bv*d since i is linear on b=bv and drops mod Aff!]
    // Wait: on b=1, f = i*d + h*(a*f + c*d) + g*((a+1)*c + f)!
    // Wait: i*d IS QUADRATIC (not linear!) in (i, d)!
    // HOLD EVERYTHING!! ON b = 1, D_{h2}(i*d) = i*(h2)_d = i (AFFINE!!)!
    // And on d = 0: f|_{b=bv, d=0} = h*a*f + g*((a+1)*c + bv*f) (5 vars a,c,f,g,h)!
    // What is D_{h2}(f|_{b=bv}) on 6 vars (a,c,f,g,h,d) when (h2)_d = 1?
    // Notice h2 has bits (ha, hc, hf, hg, hh, hd=1) in 0..31 | 32!
    // Check ALL 2 * 32 = 64 pairs (bv, h2_5)!

    // Precompute all 155 rank-2 wedges on 5 vars as 32-bit TTs (pure deg-2)
    struct W5 { int u, v; uint32_t tt; uint16_t pol; };
    vector<W5> ws;
    for (int u = 1; u < 32; u++)
        for (int v = u + 1; v < 32; v++) if ((u ^ v) > v) {
            uint32_t tt = 0;
            for (int y = 0; y < 32; y++)
                if (__builtin_parity(u & y) & __builtin_parity(v & y)) tt |= (1u << y);
            // strip affine
            uint32_t a = mobius5(tt);
            a &= ~((1u<<0)|(1u<<1)|(1u<<2)|(1u<<4)|(1u<<8)|(1u<<16));
            uint32_t pure = mobius5(a);
            uint16_t pol = 0; int idx = 0;
            for (int i = 0; i < 5; i++)
                for (int j = i + 1; j < 5; j++, idx++)
                    if (((pure>>0)^(pure>>(1<<i))^(pure>>(1<<j))^(pure>>((1<<i)|(1<<j)))) & 1) pol |= (1u<<idx);
            ws.push_back({u, v, pure, pol});
        }
    assert(ws.size() == 155);

    uint32_t aff5[32];
    for (int m = 0; m < 32; m++) {
        uint32_t tt = 0;
        for (int y = 0; y < 32; y++) if (__builtin_parity(m & y)) tt |= (1u << y);
        aff5[m] = tt;
    }
    uint32_t mask_deg3 = 0, mask_deg45 = 0, mask_deg2 = 0;
    for (int m = 0; m < 32; m++) {
        int d = __builtin_popcount(m);
        if (d == 2) mask_deg2 |= (1u << m);
        else if (d == 3) mask_deg3 |= (1u << m);
        else if (d >= 4) mask_deg45 |= (1u << m);
    }

    for (int bv = 0; bv < 2; bv++) {
        cout << "=== bv = " << bv << " ===\n";
        // Build 6-var TT of f|_{b=bv} (without i*d) on (a=0, c=1, f=2, g=3, h=4, d=5)
        uint64_t f6 = 0;
        for (int x = 0; x < 64; x++) {
            int a=(x>>0)&1, c=(x>>1)&1, f=(x>>2)&1, g=(x>>3)&1, h=(x>>4)&1, d=(x>>5)&1;
            int v = (h & ((a&f) ^ (c&d))) ^ (g & (((a^1)&c) ^ (bv&f)));
            if (v) f6 |= (1ULL << x);
        }
        uint32_t F0 = (uint32_t)(f6 & 0xFFFFFFFFULL); // d=0 slice!
        uint32_t F0_anf3 = mobius5(F0) & mask_deg3;

        int rk_cnt[6] = {};
        int case1_hits = 0;
        for (int h5 = 0; h5 < 32; h5++) {
            int h2 = h5 | 32; // (h2)_d = 1!
            // Compute Q1 = D_{h2}(f|_{b=bv}) restricted to d=0!
            uint32_t Q1 = 0;
            for (int y = 0; y < 32; y++) {
                int v = ((f6 >> y) ^ (f6 >> (y ^ h2))) & 1;
                if (v) Q1 |= (1u << y);
            }
            // Polar matrix & rank of Q1 on 5 vars
            uint8_t M[5] = {}; uint16_t polQ = 0; int idx = 0;
            for (int i = 0; i < 5; i++)
                for (int j = i + 1; j < 5; j++, idx++) {
                    int v = ((Q1>>0)^(Q1>>(1<<i))^(Q1>>(1<<j))^(Q1>>((1<<i)|(1<<j)))) & 1;
                    if (v) { M[i]|=(1u<<j); M[j]|=(1u<<i); polQ |= (1u<<idx); }
                }
            int rkQ = gf2_rank5(M);
            rk_cnt[rkQ]++;

            // Test Case 1: exists (g1, g2) quadratic wedges spanning Q1, and g3 = L3*R3 in span(g1, g2, Aff)
            // such that F0 = g3 + span(g1, g2, Aff)?!
            // Collect all valid unordered pairs (g1, g2) spanning polQ!
            bool hit = false;
            if (rkQ == 4) {
                for (int i = 0; i < 155 && !hit; i++) {
                    uint16_t p2 = polQ ^ ws[i].pol;
                    // Check if p2 is rank-2!
                    int j = -1;
                    for (int k = i + 1; k < 155; k++) if (ws[k].pol == p2) { j = k; break; }
                    if (j == -1) continue;
                    // Check all L3, R3 in span(g1, g2, Aff)!
                    // Wait: quadratic parts of L3, R3 have only 4 choices each (0, g1, g2, g1^g2)!
                    uint32_t qs[4] = { 0, ws[i].tt, ws[j].tt, ws[i].tt ^ ws[j].tt };
                    for (int a = 0; a < 4 && !hit; a++)
                        for (int b = a; b < 4 && !hit; b++) {
                            if (a == 0 && b == 0) continue;
                            uint32_t ab_anf = mobius5(qs[a] & qs[b]);
                            if (ab_anf & mask_deg45) continue;
                            uint32_t need3 = F0_anf3 ^ (ab_anf & mask_deg3);
                            // Check if exists l, r in aff5[0..31] such that deg3(l*qs[b] ^ r*qs[a]) == need3
                            // AND full deg2 residual lies in span(ws[i], ws[j])!
                            // Even simpler: just check all 32*32 = 1024 (l, r) pairs! (wait: only need linear parts l, r, plus consts!)
                            // Let's check JUST deg3 first:
                            // Precompute basis of {x_m * qs[a], x_m * qs[b]} in deg3:
                            uint32_t bas[10]; int bsz = 0;
                            for (int m = 0; m < 5; m++) {
                                for (uint32_t q : {qs[a], qs[b]}) {
                                    if (!q) continue;
                                    uint32_t v = mobius5(aff5[1<<m] & q) & mask_deg3;
                                    for (int z = 0; z < bsz; z++) if ((v ^ bas[z]) < v) v ^= bas[z];
                                    if (v) { bas[bsz++]=v; for(int z=bsz-1;z>0&&bas[z]>bas[z-1];z--) swap(bas[z],bas[z-1]); }
                                }
                            }
                            uint32_t rem = need3;
                            for (int z = 0; z < bsz; z++) if ((rem ^ bas[z]) < rem) rem ^= bas[z];
                            if (rem == 0) hit = true;
                        }
                }
            } else if (rkQ == 2) {
                // Either g1 = Q1 (any g2 in 155) OR g1 + g2 = Q1!
                // Wait: test ALL pairs where Q1 in span(g1, g2):
                int idxQ = -1;
                for (int i = 0; i < 155; i++) if (ws[i].pol == polQ) { idxQ = i; break; }
                assert(idxQ != -1);
                // Test g1 = Q1, g2 = any wedge!
                for (int j = 0; j < 155 && !hit; j++) {
                    if (j == idxQ) continue;
                    uint32_t qs[4] = { 0, ws[idxQ].tt, ws[j].tt, ws[idxQ].tt ^ ws[j].tt };
                    for (int a = 0; a < 4 && !hit; a++)
                        for (int b = a; b < 4 && !hit; b++) {
                            if (a == 0 && b == 0) continue;
                            uint32_t ab_anf = mobius5(qs[a] & qs[b]);
                            if (ab_anf & mask_deg45) continue;
                            uint32_t need3 = F0_anf3 ^ (ab_anf & mask_deg3);
                            uint32_t bas[10]; int bsz = 0;
                            for (int m = 0; m < 5; m++)
                                for (uint32_t q : {qs[a], qs[b]}) {
                                    if (!q) continue;
                                    uint32_t v = mobius5(aff5[1<<m] & q) & mask_deg3;
                                    for (int z = 0; z < bsz; z++) if ((v ^ bas[z]) < v) v ^= bas[z];
                                    if (v) { bas[bsz++]=v; for(int z=bsz-1;z>0&&bas[z]>bas[z-1];z--) swap(bas[z],bas[z-1]); }
                                }
                            uint32_t rem = need3;
                            for (int z = 0; z < bsz; z++) if ((rem ^ bas[z]) < rem) rem ^= bas[z];
                            if (rem == 0) {
                                // Check full deg2 + deg3 match!
                                // Actually check if exists l,r,c1,c2 such that F0 ^ ((qs[a]^l)*(qs[b]^r)) has polar in span(Q1, g2)!
                                // (Let's count deg3-only first!)
                                hit = true;
                            }
                        }
                }
            }
            if (hit) case1_hits++;
        }
        cout << "  rk(Q1) distribution: rk0=" << rk_cnt[0] << " rk2=" << rk_cnt[2] << " rk4=" << rk_cnt[4] << "\n";
        cout << "  Case 1 deg3-only hits: " << case1_hits << " / 32\n";
    }
    return 0;
}
