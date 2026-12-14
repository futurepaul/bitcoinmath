#include <bits/stdc++.h>
using namespace std;

int rk2_eval(int x) {
    int a=(x>>0)&1, b=(x>>1)&1, c=(x>>2)&1, d=(x>>3)&1, f=(x>>4)&1, g=(x>>5)&1, h=(x>>6)&1, i=(x>>7)&1;
    return (b&d&i) ^ (a&f&h) ^ (b&f&g) ^ (c&d&h) ^ ((a^1)&c&g);
}

int main() {
    int f[256], d48[256];
    for (int x=0;x<256;x++) f[x] = rk2_eval(x);
    for (int x=0;x<256;x++) d48[x] = f[x^48]^f[x];
    vector<int> mons;
    for (int m=0;m<256;m++) if (__builtin_popcount(m)<=2) mons.push_back(m);
    uint64_t xrow[256]={};
    for (int x=0;x<256;x++) {
        uint64_t r=0; for (int j=0;j<37;j++) if ((x&mons[j])==mons[j]) r|=(1ULL<<j);
        xrow[x]=r;
    }
    auto quad_ok = [&](const vector<int>& pts) {
        vector<uint64_t> bas;
        for (int x : pts) {
            uint64_t r = xrow[x] | ((uint64_t)f[x] << 37);
            for (uint64_t b : bas) {
                int pb = 63 - __builtin_clzll(b & ((1ULL<<37)-1));
                if ((r>>pb)&1) r ^= b;
            }
            if ((r & ((1ULL<<37)-1)) == 0) { if ((r>>37)&1) return false; }
            else bas.push_back(r);
        }
        return true;
    };
    // Check ALL 255 nonzero u (WITHOUT EVEN assuming u . 48 == 0!!) on {D_48 = c}!
    cout << "=== ALL 255 nonzero u on {D_48 = c}: which u make f quad on BOTH u=0 and u=1? ===\n";
    for (int c=0;c<2;c++) {
        vector<int> surv;
        for (int u=1;u<256;u++) {
            vector<int> p0, p1;
            for (int x=0;x<256;x++) if (d48[x]==c) {
                if (__builtin_parity(u&x)==0) p0.push_back(x); else p1.push_back(x);
            }
            if (quad_ok(p0) && quad_ok(p1)) surv.push_back(u);
        }
        cout << "  c=" << c << ": " << surv.size() << " survivors out of ALL 255 u: ";
        for (int u : surv) cout << u << "(u.48=" << __builtin_parity(u&48) << ") ";
        cout << "\n";
    }
    return 0;
}
