#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// Inspect WHY all 7,168 pairs (u1_type, u2, lam1, lam2) fail MC <= 3 in det3_rk1_a=0!!
// Look for a TINY, SUPER-CLEAN ANALYTICAL (or 10-case) certificate for Lean 4!
// Specifically, check:
//   For each (u1_type, u2), WHICH single eps2 in {0, 1} is killed? Does ONE fixed shift (or simple property of D_{h1}D_{h2}f = 1)
//   kill it uniformly? Wait: remember for any 6-var G = R(x) + z1*T1(x) + z2*T2(x):
//   What are ALL 2-planes P = {0, h1, h2, h3} with D_{h1}D_{h2} G = 1?!
//   Let's print them for sample (lam1, lam2) across each (u1_type, u2)!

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

int main() {
    // Wait: why not ALSO test the r=2 Last-Gate Kernel directly on det3_rk1_a=0 (n=8, k=5),
    // JUST LIKE we did for tr=0 and rk2_1? No, z-elimination is ALREADY 0!
    // Check HOW MANY distinct 6-var functions (mod affine!) occur across all 7,168 pairs!
    // Even better: check WHY each of the 14 (u1_type, u2) cases died!
    for (int u1_type = 1; u1_type <= 2; u1_type++) {
        for (int u2 = 1; u2 < 8; u2++) {
            int piv = __builtin_ctz(u2);
            int free_v[2], fc = 0;
            for (int v = 0; v < 3; v++) if (v != piv) free_v[fc++] = v;

            // Count for each eps2: how many (lam1, lam2) have dim L >= 1, how many have ANY D_{h1}D_{h2}f = 1 plane,
            // AND how many have ANY D_{h1}D_{h2}f = 1 plane with qMC<=2!
            int max_c1_planes_both = 0;
            int cnt_zero_c1_either = 0; // either eps2=0 or eps2=1 has ZERO D_{h1}D_{h2}=1 planes (with dimL=0)!
            int cnt_fail_dimL0 = 0;     // how many pairs have BOTH eps2 with dimL==0
            int cnt_kill_by_no_c1_or_qmc = 0;
            int cnt_need_deg = 0;
            int cnt_need_case2 = 0;
            for (int lam1 = 0; lam1 < 32; lam1++) {
                for (int lam2 = 0; lam2 < 16; lam2++) {
                    bool killed_simple[2] = {false, false};
                    bool hasL[2] = {false, false};
                    int c1_cnt[2] = {0, 0};
                    int qmc_cnt[2] = {0, 0};
                    for (int eps2 = 0; eps2 < 2; eps2++) {
                        uint64_t tt = 0;
                        for (int y = 0; y < 64; y++) {
                            int b=(y>>0)&1, c=(y>>1)&1, d=(y>>2)&1, g=(y>>3)&1;
                            int x4 = y & 15;
                            int l1 = (lam1 & 1) ^ __builtin_parity((lam1 >> 1) & x4);
                            int l2 = eps2 ^ __builtin_parity(lam2 & x4);
                            int z3[3] = {};
                            z3[free_v[0]] = (y >> 4) & 1; z3[free_v[1]] = (y >> 5) & 1;
                            int vp = l2;
                            for (int j = 0; j < 2; j++) if ((u2 >> free_v[j]) & 1) vp ^= z3[free_v[j]];
                            z3[piv] = vp;
                            int e = (u1_type == 1) ? l1 : (z3[2] ^ l1);
                            if ((e&c&g) ^ (z3[0]&b&g) ^ (z3[1]&c&d) ^ (z3[2]&b&d)) tt |= (1ULL << y);
                        }
                        auto get = [&](int x){ return (int)((tt>>x)&1ULL); };
                        for (int v = 1; v < 64; v++) {
                            int c0 = get(0)^get(v); bool ok=true;
                            for (int x = 1; x < 64; x++) if ((get(x)^get(x^v))!=c0){ok=false;break;}
                            if (ok) { hasL[eps2] = true; break; }
                        }
                        if (hasL[eps2]) continue;
                        int rk[64] = {};
                        for (int h = 1; h < 64; h++) {
                            uint64_t d = 0;
                            for (int x = 0; x < 64; x++) if (get(x)^get(x^h)) d |= (1ULL << x);
                            uint8_t M[6] = {};
                            for (int i = 0; i < 6; i++)
                                for (int j = i + 1; j < 6; j++)
                                    if (((d>>0)^(d>>(1<<i))^(d>>(1<<j))^(d>>((1<<i)|(1<<j)))) & 1) { M[i]|=(1u<<j); M[j]|=(1u<<i); }
                            rk[h] = gf2_rank6(M);
                        }
                        for (int h1 = 1; h1 < 64; h1++)
                            for (int h2 = h1 + 1; h2 < 64; h2++) if ((h1^h2) > h2) {
                                int h3 = h1 ^ h2;
                                if ((get(0)^get(h1)^get(h2)^get(h3)) != 1) continue;
                                bool ok = true;
                                for (int i = 0; i < 6; i++)
                                    if ((get(1<<i)^get((1<<i)^h1)^get((1<<i)^h2)^get((1<<i)^h3)) != 1) { ok=false; break; }
                                if (!ok) continue;
                                c1_cnt[eps2]++;
                                int r[3] = {rk[h1], rk[h2], rk[h3]};
                                sort(r, r+3);
                                if (r[2] <= 4 && (r[0] == 0 || (r[0] <= 2 && r[1] <= 2))) qmc_cnt[eps2]++;
                            }
                        if (qmc_cnt[eps2] == 0) killed_simple[eps2] = true;
                    }
                    if (!hasL[0] && !hasL[1]) cnt_fail_dimL0++;
                    if ((!hasL[0] && c1_cnt[0] == 0) || (!hasL[1] && c1_cnt[1] == 0)) cnt_zero_c1_either++;
                    if (killed_simple[0] || killed_simple[1]) cnt_kill_by_no_c1_or_qmc++;
                }
            }
            cout << "T" << u1_type << " u2=" << u2 << ": both_dimL0=" << cnt_fail_dimL0
                 << "/512, killed_by_zero_c1=" << cnt_zero_c1_either
                 << "/512, killed_by_c1+qmc=" << cnt_kill_by_no_c1_or_qmc << "/512\n";
        }
    }
    return 0;
}
