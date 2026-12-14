#include <bits/stdc++.h>
using namespace std;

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
    // 5 vars: a=0, c=1, f=2, g=3, h=4.
    // Target rank-4 quadratic: P_target = f*h + c*g -> edges (2,4) and (1,3)!
    uint8_t PT[5] = {};
    PT[2] |= (1<<4); PT[4] |= (1<<2);
    PT[1] |= (1<<3); PT[3] |= (1<<1);

    for (int mode = 0; mode < 2; mode++) {
        cout << "=== MODE " << (mode==0 ? "b=1" : "b=d") << " ===\n";
        uint64_t F6 = 0;
        for (int x = 0; x < 64; x++) {
            int a=(x>>0)&1, c=(x>>1)&1, f=(x>>2)&1, g=(x>>3)&1, h=(x>>4)&1, d=(x>>5)&1;
            int b = (mode == 0) ? 1 : d;
            if ((a&f&h) ^ (b&f&g) ^ (c&d&h) ^ ((a^1)&c&g)) F6 |= (1ULL << x);
        }
        int eq_PT = 0, split_PT = 0, div_a = 0, rk2_cnt = 0;
        for (int h5 = 0; h5 < 32; h5++) {
            int h2 = h5 | 32;
            uint32_t Q1 = 0;
            for (int y = 0; y < 32; y++)
                if (((F6 >> y) ^ (F6 >> (y ^ h2))) & 1) Q1 |= (1u << y);
            uint8_t M[5] = {}, S[5] = {};
            for (int i = 0; i < 5; i++) for (int j = i + 1; j < 5; j++)
                if (((Q1>>0)^(Q1>>(1<<i))^(Q1>>(1<<j))^(Q1>>((1<<i)|(1<<j)))) & 1) {
                    M[i]|=(1u<<j); M[j]|=(1u<<i);
                }
            for (int i = 0; i < 5; i++) S[i] = M[i] ^ PT[i];
            int rkM = gf2_rank5(M), rkS = gf2_rank5(S);
            bool is_eq = true, is_div_a = true;
            for (int i = 0; i < 5; i++) if (M[i] != PT[i]) is_eq = false;
            for (int i = 1; i < 5; i++) if (M[i] & ~1u) is_div_a = false;
            if (is_eq) { eq_PT++; cout << "  EQ_PT: h5=" << h5 << "\n"; }
            if (rkM == 2 && rkS == 2) { split_PT++; cout << "  SPLIT_PT: h5=" << h5 << "\n"; }
            if (is_div_a) { div_a++; cout << "  DIV_A: h5=" << h5 << "\n"; }
            if (rkM == 2) {
                rk2_cnt++;
                cout << "  rk(Q1)=2 at h5=" << h5 << " (rk(Q1+PT)=" << rkS << "): ";
                const char* vn = "acfgh";
                for (int i=0;i<5;i++) for (int j=i+1;j<5;j++) if ((M[i]>>j)&1) cout << vn[i] << vn[j] << "+";
                cout << "\n";
            }
        }
        cout << "  eq_PT=" << eq_PT << " split_PT=" << split_PT << " div_a=" << div_a << " rk2=" << rk2_cnt << "\n";
    }
    return 0;
}
