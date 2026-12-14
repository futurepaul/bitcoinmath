#include <bits/stdc++.h>
using namespace std;

// Check on 4 vars {c=1, f=2, g=3, h=4} (i.e. RESTRICTING polarMat to the 4x4 block {1,2,3,4} x {1,2,3,4}!!):
// Notice: adding a*L to Q_M does NOT change the 4x4 block {1,2,3,4} x {1,2,3,4} of polarMat(Q_M)!!
// SO IF Q_M = B0 + B1 (two rank-2 wedges on 5 vars), then RESTRICTED TO {1,2,3,4} (a=0):
//   (Q_M)|_{a=0} = f*h + c*g = (B0)|_{a=0} + (B1)|_{a=0}!!
//   AND (Q1)|_{a=0} MUST BE IN {0, (B0)|_{a=0}, (B1)|_{a=0}, f*h + c*g}!!
//   SO ON THE 4x4 BLOCK {1,2,3,4}:
//     EITHER polarMat(Q1)|_{a=0} == 0  (div_a!)
//     OR polarMat(Q1)|_{a=0} == f*h + c*g  (eq_PT mod a!)
//     OR rk4(Q1|_{a=0}) == 2 AND rk4((Q1 + f*h + c*g)|_{a=0}) == 2  (split_PT mod a!)!!
// CHECK ALL 32 h5 FOR BOTH b=1 AND b=d ON THE 4x4 BLOCK {a=0} RIGHT NOW!!

static inline int rk4(uint8_t M[4]) {
    uint8_t r[4]; memcpy(r, M, 4);
    int rk = 0;
    for (int c=0;c<4;c++) {
        int piv=-1; for (int i=rk;i<4;i++) if ((r[i]>>c)&1){piv=i;break;}
        if (piv==-1) continue;
        swap(r[rk], r[piv]);
        for (int i=0;i<4;i++) if (i!=rk && ((r[i]>>c)&1)) r[i]^=r[rk];
        rk++;
    }
    return rk;
}

int main() {
    // 4 vars {c=0, f=1, g=2, h=3} -> f*h + c*g has edges (1,3) and (0,2)
    uint8_t PT[4] = {};
    PT[1] |= (1<<3); PT[3] |= (1<<1);
    PT[0] |= (1<<2); PT[2] |= (1<<0);

    for (int mode = 0; mode < 2; mode++) {
        cout << "=== MODE " << (mode==0 ? "b=1" : "b=d") << " (4x4 block a=0!) ===\n";
        uint64_t F6 = 0;
        for (int x = 0; x < 64; x++) {
            int a=(x>>0)&1, c=(x>>1)&1, f=(x>>2)&1, g=(x>>3)&1, h=(x>>4)&1, d=(x>>5)&1;
            int b = (mode == 0) ? 1 : d;
            if ((a&f&h) ^ (b&f&g) ^ (c&d&h) ^ ((a^1)&c&g)) F6 |= (1ULL << x);
        }
        int z0=0, eq=0, sp=0;
        for (int h5 = 0; h5 < 32; h5++) {
            int h2 = h5 | 32;
            uint32_t Q1 = 0;
            for (int y = 0; y < 32; y++)
                if (((F6 >> y) ^ (F6 >> (y ^ h2))) & 1) Q1 |= (1u << y);
            uint8_t M[4] = {}, S[4] = {};
            for (int i=0;i<4;i++) for (int j=i+1;j<4;j++)
                if (((Q1>>0)^(Q1>>(1<<(i+1)))^(Q1>>(1<<(j+1)))^(Q1>>((1<<(i+1))|(1<<(j+1))))) & 1) {
                    M[i]|=(1u<<j); M[j]|=(1u<<i);
                }
            for (int i=0;i<4;i++) S[i] = M[i] ^ PT[i];
            int rM = rk4(M), rS = rk4(S);
            if (rM == 0) { z0++; cout << "  ZERO4 h5=" << h5 << "\n"; }
            if (rS == 0) { eq++; cout << "  EQ_PT4 h5=" << h5 << "\n"; }
            if (rM == 2 && rS == 2) { sp++; cout << "  SPLIT_PT4 h5=" << h5 << "\n"; }
        }
        cout << "  zero4=" << z0 << " eq_PT4=" << eq << " split_PT4=" << sp << "\n";
    }
    return 0;
}
