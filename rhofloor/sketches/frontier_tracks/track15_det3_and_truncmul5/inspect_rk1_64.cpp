#include <bits/stdc++.h>
#include <cassert>
using namespace std;

int quad_rank6(uint64_t q) {
    int M[6]={0};
    for (int i=0;i<6;i++) for (int j=0;j<6;j++) {
        int v = ((q>>((1<<i)^(1<<j)))^ (q>>(1<<i)) ^ (q>>(1<<j)) ^ q) & 1;
        if (v) M[i] |= (1<<j);
    }
    int rk=0;
    for (int col=0;col<6;col++) {
        int piv=-1;
        for (int r=rk;r<6;r++) if ((M[r]>>col)&1) { piv=r; break; }
        if (piv==-1) continue;
        swap(M[rk], M[piv]);
        for (int r=0;r<6;r++) if (r!=rk && ((M[r]>>col)&1)) M[r]^=M[rk];
        rk++;
    }
    return rk;
}
uint64_t deriv6(uint64_t f, int h) {
    uint64_t d = 0;
    for (int x=0;x<64;x++) if (((f>>(x^h))^(f>>x))&1) d |= (1ULL<<x);
    return d;
}
bool has_deg3_le(uint64_t f) {
    uint64_t a = f;
    for (int i=0;i<6;i++) for (int m=0;m<64;m++) if (m&(1<<i)) a ^= ((a>>(m^(1<<i)))&1ULL)<<m;
    for (int m=0;m<64;m++) if (__builtin_popcount(m) >= 3 && ((a>>m)&1)) return false;
    return true;
}
bool passes_mc3(uint64_t f, bool& hasL) {
    hasL = false;
    for (int h=1;h<64;h++) if (quad_rank6(deriv6(f, h)) == 0) { hasL = true; return true; }
    for (int h1=1;h1<64;h1++) {
        uint64_t d1 = deriv6(f, h1);
        int r1 = quad_rank6(d1);
        for (int h2=h1+1;h2<64;h2++) {
            int h3 = h1^h2; if (h3 < h2) continue;
            if (deriv6(d1, h2) != ~0ULL) continue;
            uint64_t d2 = deriv6(f, h2), d3 = deriv6(f, h3);
            int r2 = quad_rank6(d2), r3 = quad_rank6(d3);
            if (min({r1, r2, r3}) > 2 || max({r1, r2, r3}) > 4) continue;
            for (int c1=0;c1<2;c1++) for (int c2=0;c2<2;c2++) {
                uint64_t q = f ^ ((c1 ? ~d1 : d1) & (c2 ? ~d2 : d2));
                if (has_deg3_le(q)) return true;
            }
        }
    }
    return false;
}

int main() {
    auto eval7 = [](int type, int eps1, int x7) -> int {
        int b=(x7>>0)&1, c=(x7>>1)&1, d=(x7>>2)&1, g=(x7>>3)&1;
        int f=(x7>>4)&1, h=(x7>>5)&1, i=(x7>>6)&1;
        int res = (eps1 & c & g) ^ (f & b & g) ^ (h & c & d) ^ (i & b & d);
        if (type == 2) res ^= (i & c & g);
        return res;
    };
    int surv = 0, no_hasL = 0;
    for (int type=1; type<=2; type++)
    for (int eps1=0; eps1<2; eps1++)
    for (int u2=1; u2<8; u2++) {
        int p = (u2&1) ? 0 : ((u2&2) ? 1 : 2);
        vector<int> rem; for (int j=0;j<3;j++) if (j!=p) rem.push_back(j);
        for (int lam=0; lam<16; lam++) {
            uint64_t tt[2] = {0, 0};
            for (int c2=0; c2<2; c2++) {
                for (int x6=0; x6<64; x6++) {
                    int x4 = x6 & 15;
                    int zrem[2] = {(x6>>4)&1, (x6>>5)&1};
                    int z[3] = {0,0,0};
                    z[rem[0]] = zrem[0]; z[rem[1]] = zrem[1];
                    int val = c2 ^ (__builtin_parity(lam & x4));
                    for (int j=0;j<2;j++) if ((u2>>rem[j])&1) val ^= zrem[j];
                    z[p] = val;
                    int x7 = x4 | (z[0]<<4) | (z[1]<<5) | (z[2]<<6);
                    if (eval7(type, eps1, x7)) tt[c2] |= (1ULL << x6);
                }
            }
            bool hL0, hL1;
            bool ok0 = passes_mc3(tt[0], hL0);
            bool ok1 = passes_mc3(tt[1], hL1);
            if (ok0 && ok1) {
                surv++;
                if (!hL0 || !hL1) no_hasL++;
                if (surv <= 20)
                    cout << "surv: type=" << type << " eps1=" << eps1 << " u2=" << u2
                         << " lam=" << lam << " (b=" << (lam&1) << ",c=" << ((lam>>1)&1)
                         << ",d=" << ((lam>>2)&1) << ",g=" << ((lam>>3)&1) << ") hL0=" << hL0 << " hL1=" << hL1 << "\n";
            }
        }
    }
    cout << "Total surv=" << surv << ", without both hasL=" << no_hasL << "\n";
    // Check ALL 64: are they EXACTLY type=1 ∧ ((u2=1 ∧ lam_d=0) ∨ (u2=2 ∧ lam_b=0))? Wait check!
    int check_exact = 0;
    for (int type=1; type<=2; type++)
    for (int eps1=0; eps1<2; eps1++)
    for (int u2=1; u2<8; u2++) {
        int p = (u2&1) ? 0 : ((u2&2) ? 1 : 2);
        vector<int> rem; for (int j=0;j<3;j++) if (j!=p) rem.push_back(j);
        for (int lam=0; lam<16; lam++) {
            uint64_t tt[2] = {0, 0};
            for (int c2=0; c2<2; c2++) {
                for (int x6=0; x6<64; x6++) {
                    int x4 = x6 & 15;
                    int zrem[2] = {(x6>>4)&1, (x6>>5)&1};
                    int z[3] = {0,0,0};
                    z[rem[0]] = zrem[0]; z[rem[1]] = zrem[1];
                    int val = c2 ^ (__builtin_parity(lam & x4));
                    for (int j=0;j<2;j++) if ((u2>>rem[j])&1) val ^= zrem[j];
                    z[p] = val;
                    int x7 = x4 | (z[0]<<4) | (z[1]<<5) | (z[2]<<6);
                    if (eval7(type, eps1, x7)) tt[c2] |= (1ULL << x6);
                }
            }
            bool hL0, hL1;
            bool ok0 = passes_mc3(tt[0], hL0);
            bool ok1 = passes_mc3(tt[1], hL1);
            if (ok0 && ok1) {
                // Check: type==1 and ((u2==1 && !(lam&4) && !(lam&2)) || (u2==2 && !(lam&1) && !(lam&8)))?
                bool pred = (type==1) && ((u2==1 && (lam&4)==0 && (lam&2)==0) || (u2==2 && (lam&1)==0 && (lam&8)==0));
                if (!pred) cout << "UNEXPECTED: type=" << type << " eps1=" << eps1 << " u2=" << u2 << " lam=" << lam << "\n";
                else check_exact++;
            }
        }
    }
    cout << "check_exact=" << check_exact << " / " << surv << "\n";
    return 0;
}
