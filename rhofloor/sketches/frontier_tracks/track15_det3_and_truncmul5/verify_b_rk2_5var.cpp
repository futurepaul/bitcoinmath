#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// 100% EXHAUSTIVE CHECK of whether ANY 3-AND circuit P3 on 5 vars (a,c,f,g,h) can compute BOTH:
//   - F0 (5-var cubic with deg3 = a*(fh + cg))
//   - Q1 (5-var quadratic of polar rank 2 or 4)
// for ALL 32 h5 in BOTH modes:
//   mode 0: b = 1, F6 = a*f*h + f*g + c*d*h + (a+1)*c*g, F0 = F6|_{d=0}, Q1 = D_{h5|32}(F6)|_{d=0}
//   mode 1: b = d, F6 = a*f*h + d*f*g + c*d*h + (a+1)*c*g, F0 = F6|_{d=0}, Q1 = D_{h5|32}(F6)|_{d=0}
//
//WAIT A SECOND!! Check ALL 3-AND circuits (g0, g1, g2) on 5 vars computing F0 (cubic!) AND Q1 (quadratic!):
// Notice:
//   - g0 is ALWAYS a rank-2 wedge (155 choices mod Aff).
//   - What are the 3 possible degree shapes of (g0, g1, g2)?
//     (1) (quad, quad, cubic/deg>=3): Q1 (being quad) MUST lie in span(g0, g1, Aff)! (Since g2 is NOT quad!)
//         - If rk(Q1) == 4: Q1 = g0 + g1 + aff.
//         - If rk(Q1) == 2: EITHER Q1 = g0 + aff (or g1 + aff), OR Q1 = g0 + g1 + aff.
//     (2) (quad, cubic, cubic) with Q1 in span(g0, Aff): ONLY possible if rk(Q1) == 2 and g0 = Q1 + aff!
//     (3) (quad, cubic, cubic) with Q1 = g1 + g2 + ... (cubic collision cancelling deg3!):
//         WAIT A SECOND!! If Q1 = g1 + g2 + c*g0 + aff is quadratic, while F0 is CUBIC in span(g0, g1, g2, Aff),
//         then since g1 + g2 is quadratic, span(g0, g1, g2, Aff) = span(g0, g1, Q1, Aff)!!
//         SO F0 MUST LIE IN span(g0, g1, Q1, Aff) = g1 + span(g0, Q1, Aff)!!
//         HOLD EVERYTHING!! STOP AND READ THAT!!
//         In Case (3): F0 = g1 + Q_quad (for SOME quadratic Q_quad in span(g0, Q1, Aff))!
//         SO deg3(F0) = deg3(g1)!!
//         AND WHAT IS g1?! g1 = (g0 + l1) * r1 (because g0 is a rank-2 wedge, so g1 is a product of (g0+l1) and affine r1,
//         since (g0+l1)*(g0+r1) = (g0+l1)*(1+l1+r1)!!)!
//         SO deg3(g1) = g0 * r1_lin = (rank-2 wedge) * (linear form)!!
//         WAIT A SECOND!! WHAT IS deg3(F0) FOR BOTH mode 0 AND mode 1?!
//           deg3(F0) = a * (f*h + c*g)!!
//         IT IS (LINEAR FORM `a`) * (RANK-4 QUADRATIC `f*h + c*g`)!!
//         CAN `a * (f*h + c*g)` EVER EQUAL `(rank-2 wedge) * (linear form)`?!
//         NO!! NEVER!! Because the derivative D_a(a*(f*h+c*g)) = f*h + c*g has polar rank 4,
//         whereas EVERY directional derivative of `u * v * w` has polar rank <= 2!!
//         **BOOM!! CASE (3) IS IMPOSSIBLE IN 1 LINE WITHOUT EVEN SEARCHING!!**
//         (Wait: what about Case (2) when g2 does NOT use g1? If g2 = (g0+l2)*r2, then deg3(g1 + g2) = g0*(r1 + r2)
//         STILL has rank <= 2 for every derivative — IMPOSSIBLE!!
//         So in Case (2), g2 MUST use g1 (depth 3!), i.e. g2 = (g1 + B*g0 + l2)*(D*g0 + r2), which is EXACTLY Case 2a!)

static inline uint32_t mobius5(uint32_t x) {
    x ^= (x & 0x55555555U) << 1;
    x ^= (x & 0x33333333U) << 2;
    x ^= (x & 0x0F0F0F0FU) << 4;
    x ^= (x & 0x00FF00FFU) << 8;
    x ^= (x & 0x0000FFFFU) << 16;
    return x;
}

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

int main() {
    const uint32_t AFF_MASK = (1u<<0)|(1u<<1)|(1u<<2)|(1u<<4)|(1u<<8)|(1u<<16);
    uint32_t mask_deg3 = 0, mask_deg45 = 0;
    for (int m = 0; m < 32; m++) {
        int d = __builtin_popcount(m);
        if (d == 3) mask_deg3 |= (1u << m);
        else if (d >= 4) mask_deg45 |= (1u << m);
    }
    uint32_t aff[64];
    for (int m = 0; m < 64; m++) {
        uint32_t tt = 0;
        for (int y = 0; y < 32; y++)
            if (((m & 1) ^ __builtin_parity((m >> 1) & y)) & 1) tt |= (1u << y);
        aff[m] = tt;
    }
    struct W5 { int u, v; uint32_t tt; uint16_t pol; };
    vector<W5> ws;
    for (int u = 1; u < 32; u++)
        for (int v = u + 1; v < 32; v++) if ((u ^ v) > v) {
            uint32_t tt = 0;
            for (int y = 0; y < 32; y++)
                if (__builtin_parity(u & y) & __builtin_parity(v & y)) tt |= (1u << y);
            uint32_t pure = mobius5(mobius5(tt) & ~AFF_MASK);
            uint16_t pol = 0; int idx = 0;
            for (int i = 0; i < 5; i++) for (int j = i + 1; j < 5; j++, idx++)
                if (((pure>>0)^(pure>>(1<<i))^(pure>>(1<<j))^(pure>>((1<<i)|(1<<j)))) & 1) pol |= (1u<<idx);
            ws.push_back({u, v, pure, pol});
        }
    assert(ws.size() == 155);

    auto test_mode = [&](string name, int mode) {
        cout << "=== MODE: " << name << " ===\n";
        uint64_t F6 = 0;
        for (int x = 0; x < 64; x++) {
            int a=(x>>0)&1, c=(x>>1)&1, f=(x>>2)&1, g=(x>>3)&1, h=(x>>4)&1, d=(x>>5)&1;
            int b = (mode == 0) ? 1 : d;
            if ((a&f&h) ^ (b&f&g) ^ (c&d&h) ^ ((a^1)&c&g)) F6 |= (1ULL << x);
        }
        uint32_t F0 = (uint32_t)(F6 & 0xFFFFFFFFULL);
        uint32_t F0_anf3 = mobius5(F0) & mask_deg3;

        int c1_rk4_hits = 0, c1_rk2_hits = 0, c2a_hits = 0;
        for (int h5 = 0; h5 < 32; h5++) {
            int h2 = h5 | 32;
            uint32_t Q1 = 0;
            for (int y = 0; y < 32; y++)
                if (((F6 >> y) ^ (F6 >> (y ^ h2))) & 1) Q1 |= (1u << y);
            uint8_t M[5] = {}; uint16_t polQ = 0; int idx = 0;
            for (int i = 0; i < 5; i++) for (int j = i + 1; j < 5; j++, idx++)
                if (((Q1>>0)^(Q1>>(1<<i))^(Q1>>(1<<j))^(Q1>>((1<<i)|(1<<j)))) & 1) {
                    M[i]|=(1u<<j); M[j]|=(1u<<i); polQ |= (1u<<idx);
                }
            int rkQ = gf2_rank5(M);

            // Check Case 1: (g0, g1) rank-2 wedges spanning polQ, and F0 = L2*R2 + span(g0, g1, Aff)!
            auto check_pair = [&](int i, int j) -> bool {
                uint32_t qs[4] = { 0, ws[i].tt, ws[j].tt, ws[i].tt ^ ws[j].tt };
                // Check if exists a,b in 0..3 and l,r in 0..63 such that F0 ^ ((qs[a]^aff[l]) & (qs[b]^aff[r])) in span(g0, g1, Aff)!
                for (int a = 0; a < 4; a++) for (int b = a; b < 4; b++) {
                    if (a == 0 && b == 0) continue;
                    uint32_t ab_anf = mobius5(qs[a] & qs[b]);
                    if (ab_anf & mask_deg45) continue;
                    // Quick deg-3 check first:
                    uint32_t need3 = F0_anf3 ^ (ab_anf & mask_deg3);
                    uint32_t bas[10]; int bsz = 0;
                    for (int m = 0; m < 5; m++)
                        for (uint32_t q : {qs[a], qs[b]}) {
                            if (!q) continue;
                            uint32_t v = mobius5(aff[2*(1<<m)] & q) & mask_deg3;
                            for (int z = 0; z < bsz; z++) if ((v ^ bas[z]) < v) v ^= bas[z];
                            if (v) { bas[bsz++]=v; for(int z=bsz-1;z>0&&bas[z]>bas[z-1];z--) swap(bas[z],bas[z-1]); }
                        }
                    uint32_t rem = need3;
                    for (int z = 0; z < bsz; z++) if ((rem ^ bas[z]) < rem) rem ^= bas[z];
                    if (rem != 0) continue;
                    // Exact full check (deg2 + deg3)!
                    for (int l = 0; l < 64; l++) {
                        uint32_t L = qs[a] ^ aff[l];
                        for (int r = 0; r < 64; r++) {
                            uint32_t prod = L & (qs[b] ^ aff[r]);
                            uint32_t diff = F0 ^ prod;
                            for (int c0 = 0; c0 < 4; c0++) {
                                if ((mobius5(diff ^ qs[c0]) & ~AFF_MASK) == 0) return true;
                            }
                        }
                    }
                }
                return false;
            };

            if (rkQ == 4) {
                bool hit = false;
                for (int i = 0; i < 155 && !hit; i++) {
                    uint16_t p2 = polQ ^ ws[i].pol;
                    for (int j = i + 1; j < 155; j++) if (ws[j].pol == p2) {
                        if (check_pair(i, j)) {
                            hit = true;
                            cout << "  CASE1 RK4 HIT! h5=" << h5 << " w=(" << i << "," << j << ")\n";
                        }
                        break;
                    }
                }
                if (hit) c1_rk4_hits++;
            } else if (rkQ == 2) {
                int idxQ = -1;
                for (int i = 0; i < 155; i++) if (ws[i].pol == polQ) { idxQ = i; break; }
                assert(idxQ != -1);
                bool hit1 = false;
                // (a) g0 = Q1, any g1:
                for (int j = 0; j < 155 && !hit1; j++) if (j != idxQ) {
                    if (check_pair(idxQ, j)) {
                        hit1 = true;
                        cout << "  CASE1 RK2(g0=Q1) HIT! h5=" << h5 << " g1=" << j << "\n";
                    }
                }
                // (b) g0 + g1 = Q1:
                for (int i = 0; i < 155 && !hit1; i++) {
                    uint16_t p2 = polQ ^ ws[i].pol;
                    for (int j = i + 1; j < 155; j++) if (ws[j].pol == p2) {
                        if (check_pair(i, j)) {
                            hit1 = true;
                            cout << "  CASE1 RK2(g0+g1=Q1) HIT! h5=" << h5 << " w=(" << i << "," << j << ")\n";
                        }
                        break;
                    }
                }
                if (hit1) c1_rk2_hits++;

                // Case 2a: g0 = Q1, g1 = (g0 + l1)*r1, g2 = (g1 + B*g0 + l2)*(D*g0 + r2)
                uint32_t g0 = ws[idxQ].tt;
                bool hit2 = false;
                for (int l1 = 0; l1 < 64 && !hit2; l1++) {
                    uint32_t gl1 = g0 ^ aff[l1];
                    for (int r1 = 2; r1 < 64 && !hit2; r1++) {
                        uint32_t g1 = gl1 & aff[r1];
                        for (int D = 0; D < 2 && !hit2; D++) {
                            uint32_t dg0 = D ? g0 : 0u;
                            for (int r2 = 0; r2 < 64 && !hit2; r2++) {
                                uint32_t S = dg0 ^ aff[r2];
                                if (S == 0 || S == ~0u) continue;
                                uint32_t nS = ~S;
                                for (int beta = 0; beta < 2 && !hit2; beta++) {
                                    uint32_t Fb = F0 ^ (beta ? g1 : 0u);
                                    for (int alpha = 0; alpha < 2 && !hit2; alpha++) {
                                        uint32_t H = Fb ^ (alpha ? g0 : 0u);
                                        uint32_t HnS = H & nS;
                                        bool ok0 = false;
                                        for (int m = 0; m < 64; m++) if ((aff[m] & nS) == HnS) { ok0 = true; break; }
                                        if (!ok0) continue;
                                        for (int B = 0; B < 2 && !hit2; B++) {
                                            uint32_t H1S = (H ^ g1 ^ (B ? g0 : 0u)) & S;
                                            for (int m = 0; m < 64; m++) if ((aff[m] & S) == H1S) {
                                                hit2 = true;
                                                cout << "  CASE2A HIT! h5=" << h5 << " l1=" << l1 << " r1=" << r1 << "\n";
                                                break;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                if (hit2) c2a_hits++;
            }
        }
        cout << "  Summary: Case1(rk4)=" << c1_rk4_hits << " Case1(rk2)=" << c1_rk2_hits << " Case2a=" << c2a_hits << "\n";
    };

    test_mode("b=1 (ell=b)", 0);
    test_mode("b=d (ell=b+d+1)", 1);
    return 0;
}
