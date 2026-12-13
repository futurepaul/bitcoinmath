#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// Exact exhaustive test of Subcase 2a of Micro-corner #1 (the VERY LAST micro-corner for MC(det_3) >= 7!!):
// For bv in {0, 1}, for each of the 4 h5 in 0..31 where rk(Q1) == 2:
//   g1 = Q1 (fixed rank-2 quadratic on 5 vars a,c,f,g,h, up to affine!).
//   g2 = (g1 + l2) * r2  (all 32 choices of affine l2 * all 31 non-const affine r2 -> 992 choices!
//                         Actually also allow g2 = (g1 + l2)*(g1 + r2) = (g1 + l2)*(1 + l2 + r2), same family!
//                         Note: l2 and r2 can include constant bit 0..63, wait: aff on 5 vars has 64 functions!)
//   g3 = (a*g2 + b*g1 + l3) * (c*g2 + d*g1 + r3)
//   Check if F0 = (h*a*f + g*((a+1)*c + bv*f)) EVER equals gamma*g3 + beta*g2 + alpha*g1 + aff!!
//
// WAIT A SECOND!! Check how fast this is!
// Fix g1 (pure deg-2 of Q1; adding affine to g1 is absorbed into l2, l3, r3!).
// Wait: g2 = (g1 + l2) * r2!
// Notice that for F0 = g3 + beta*g2 + alpha*g1 + aff, we want F0 + beta*g2 + alpha*g1 = L3 * R3 + aff
// where L3, R3 in span(g2, g1, Aff)!
// Even faster: check if there exists ANY (l2, r2) [64 * 64 = 4096] and ANY (a,b,c,d in {0,1}) and (l3, r3 in 0..63)
// Wait: for fixed g1, g2 (at most 4096):
//   L3 = A*g2 + B*g1 + l3, R3 = C*g2 + D*g1 + r3!
//   Notice we can normalize:
//     - (A, C) in {(0,0), (1,0), (1,1)} -> if (1,1), (g2 + X)(g2 + Y) = (g2 + X)(1 + X + Y) -> reduces to (1,0)!!
//     - If (A, C) = (0, 0): g3 doesn't use g2, so g3 = (B*g1 + l3)*(D*g1 + r3) -> reduces to (B,D) in {(1,0)} = (g1+l3)*r3!
//       Then deg_3(g2) + deg_3(g3) = g1*(r2 + r3) = lin * (rank-2), NEVER equal to a*(fh + cg) (lin * rank-4)!!
//       WAIT A SECOND!! STOP AND CHECK THAT!!
//       If (A, C) = (0, 0), then g2 = (g1 + l2)*r2 and g3 = (g1 + l3)*r3 BOTH have deg_3 divisible by g1 (rank 2)!
//       So beta*g2 + g3 has deg_3 = g1*(beta*r2 + r3) (rank 2!), NEVER equal to a*(fh + cg) (rank 4!)!!
//     - SO WE MUST HAVE (A, C) = (1, 0) (WLOG): g3 = (g2 + B*g1 + l3) * (D*g1 + r3)!!
//   NOW CHECK ALL 4096 (l2, r2) * 4 (B, D) * 64 (r3):
//     Wait: g3 = (g2 + B*g1 + l3) * S  where S = D*g1 + r3!
//     Then F0 + beta*g2 + alpha*g1 + (g2 + B*g1)*S = l3 * S + aff!!
//     Look at the RIGHT-HAND SIDE: l3 * S + aff!
//     Wait: on {S = 0}, l3 * S = 0, so (F0 + beta*g2 + alpha*g1 + (g2 + B*g1)*S)|_{S = 0} MUST BE AFFINE!!
//     Actually checking l3 * S + aff is just checking if (F0 ^ beta*g2 ^ alpha*g1 ^ ((g2^B*g1)&S)) ^ (l3 & S) is affine
//     for ANY l3 in 0..63 — wait, even faster: on {S = 0}, F0 ^ beta*g2 ^ alpha*g1 MUST BE AFFINE!
//     AND on {S = 1}, (F0 ^ beta*g2 ^ alpha*g1 ^ g2 ^ B*g1) = (l3 + aff)|_{S = 1} MUST ALSO BE AFFINE!!
//     HOLD EVERYTHING!! GENIUS!!
//     FOR ANY FUNCTION H = F0 ^ beta*g2 ^ alpha*g1 AND ANY S = D*g1 ^ r3:
//       H = (g2 ^ B*g1 ^ l3) * S + aff
//       <==>  H|_{S = 0} agrees with some affine A_0  AND  (H ^ g2 ^ B*g1)|_{S = 1} agrees with some affine A_1!!
//     Let's just test ALL 64 (l2) * 64 (r2) * 4 (B,D) * 64 (r3) * 2 (beta) * 2 (alpha) -> wait:
//     Notice B and alpha can be absorbed into l2? No, keep all of them!
//     4096 * 4 * 64 * 4 = 4,194,304 checks per Q1 — with 32-bit bitmasks, checking if a 32-bit masked TT is affine
//     takes 5 nanoseconds -> 4M checks = 0.02 SECONDS!!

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
    uint32_t aff[64];
    for (int m = 0; m < 64; m++) {
        uint32_t tt = 0;
        for (int y = 0; y < 32; y++)
            if (((m & 1) ^ __builtin_parity((m >> 1) & y)) & 1) tt |= (1u << y);
        aff[m] = tt;
    }
    // Check if a 32-bit TT f is affine (deg <= 1): mobius5(f) only has bits in {0, 1, 2, 4, 8, 16}!
    const uint32_t AFF_MASK = (1u<<0)|(1u<<1)|(1u<<2)|(1u<<4)|(1u<<8)|(1u<<16);
    auto is_aff = [&](uint32_t f) { return (mobius5(f) & ~AFF_MASK) == 0; };

    // Wait: we want to check if exists l3 in 0..63 such that (H ^ ((g2 ^ B*g1 ^ aff[l3]) & S)) is affine!
    // Equivalently, exists A0 in aff[0..63] such that (H & ~S) == (A0 & ~S)
    // AND exists A1 in aff[0..63] such that ((H ^ g2 ^ B*g1) & S) == (A1 & S)!!
    // Check in 2 tiny loops of 64 (or precompute? 64 is ~20 ns!)

    for (int bv = 0; bv < 2; bv++) {
        uint64_t f6 = 0;
        for (int x = 0; x < 64; x++) {
            int a=(x>>0)&1, c=(x>>1)&1, f=(x>>2)&1, g=(x>>3)&1, h=(x>>4)&1, d=(x>>5)&1;
            int v = (h & ((a&f) ^ (c&d))) ^ (g & (((a^1)&c) ^ (bv&f)));
            if (v) f6 |= (1ULL << x);
        }
        uint32_t F0 = (uint32_t)(f6 & 0xFFFFFFFFULL);

        for (int h5 = 0; h5 < 32; h5++) {
            int h2 = h5 | 32;
            uint32_t Q1 = 0;
            for (int y = 0; y < 32; y++)
                if (((f6 >> y) ^ (f6 >> (y ^ h2))) & 1) Q1 |= (1u << y);
            uint8_t M[5] = {};
            for (int i = 0; i < 5; i++)
                for (int j = i + 1; j < 5; j++)
                    if (((Q1>>0)^(Q1>>(1<<i))^(Q1>>(1<<j))^(Q1>>((1<<i)|(1<<j)))) & 1) {
                        M[i]|=(1u<<j); M[j]|=(1u<<i);
                    }
            if (gf2_rank5(M) != 2) continue;

            // Pure deg-2 part of Q1
            uint32_t g1 = mobius5(mobius5(Q1) & ~AFF_MASK);
            int hits = 0;
            // Loop over g2 = (g1 ^ aff[l2]) & aff[r2] (r2 non-const -> r2 >= 2)
            for (int l2 = 0; l2 < 64; l2++) {
                uint32_t gl2 = g1 ^ aff[l2];
                for (int r2 = 2; r2 < 64; r2++) {
                    uint32_t g2 = gl2 & aff[r2];
                    // Try all S = (D ? g1 : 0) ^ aff[r3]
                    for (int D = 0; D < 2; D++) {
                        uint32_t dg1 = D ? g1 : 0u;
                        for (int r3 = 0; r3 < 64; r3++) {
                            uint32_t S = dg1 ^ aff[r3];
                            if (S == 0 || S == ~0u) continue;
                            uint32_t nS = ~S;
                            // Try all beta, alpha in {0, 1}
                            for (int beta = 0; beta < 2; beta++) {
                                uint32_t Fb = F0 ^ (beta ? g2 : 0u);
                                for (int alpha = 0; alpha < 2; alpha++) {
                                    uint32_t H = Fb ^ (alpha ? g1 : 0u);
                                    uint32_t HnS = H & nS;
                                    bool ok0 = false;
                                    for (int m = 0; m < 64; m++) if ((aff[m] & nS) == HnS) { ok0 = true; break; }
                                    if (!ok0) continue;
                                    for (int B = 0; B < 2; B++) {
                                        uint32_t H1S = (H ^ g2 ^ (B ? g1 : 0u)) & S;
                                        bool ok1 = false;
                                        for (int m = 0; m < 64; m++) if ((aff[m] & S) == H1S) { ok1 = true; break; }
                                        if (ok1) {
                                            hits++;
                                            if (hits <= 2) {
                                                cout << "  HIT bv="<<bv<<" h5="<<h5<<" l2="<<l2<<" r2="<<r2
                                                     <<" D="<<D<<" r3="<<r3<<" beta="<<beta<<" alpha="<<alpha<<" B="<<B<<"\n";
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            cout << "bv=" << bv << " h5=" << h5 << " (rk2 Q1): Case 2a hits = " << hits << "\n" << flush;
        }
    }
    return 0;
}
