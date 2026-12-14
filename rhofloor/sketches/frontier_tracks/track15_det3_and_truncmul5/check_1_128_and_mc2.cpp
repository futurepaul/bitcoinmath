#include <bits/stdc++.h>
using namespace std;

int rk2_eval(int x) {
    int a=(x>>0)&1, b=(x>>1)&1, c=(x>>2)&1, d=(x>>3)&1, f=(x>>4)&1, g=(x>>5)&1, h=(x>>6)&1, i=(x>>7)&1;
    return (b&d&i) ^ (a&f&h) ^ (b&f&g) ^ (c&d&h) ^ ((a^1)&c&g);
}

int main() {
    // 1. Check ALL 15 unordered splits W1 + W2 = c*g + f*h on 4 vars {c=0, f=1, g=2, h=3}!
    // Wait: on 8 vars (a=0,b=1,c=2,d=3,f=4,g=5,h=6,i=7):
    //   c=bit2, f=bit4, g=bit5, h=bit6.
    //   g0 = b*d (bits 1, 3).
    //   For EACH split W1 = u1^v1, W2 = u2^v2 with W1 + W2 = c^g + f^h:
    //   Look for a 3-var subspace (3 basis vectors e1, e2, e3 in F_2^8) where:
    //     - W1, W2, and b^d ALL vanish on span(e1, e2, e3) (i.e. 3 pairs evaluate to 0!)
    //     - det3_rk2_a1 restricted to span(e1, e2, e3) has deg 3 (i.e. D_{e1}D_{e2}D_{e3} f = 1)!
    auto wedge4 = [](int u, int v) -> int {
        int m = 0; int idx = 0;
        for (int i=0;i<4;i++) for (int j=i+1;j<4;j++,idx++) {
            int val = (((u>>i)&1)&((v>>j)&1)) ^ (((v>>i)&1)&((u>>j)&1));
            if (val) m |= (1<<idx);
        }
        return m;
    };
    int target = wedge4(1<<0, 1<<2) ^ wedge4(1<<1, 1<<3); // c^g + f^h
    vector<tuple<int,int,int>> w4;
    for (int u=1;u<16;u++) for (int v=u+1;v<16;v++) if ((u^v)>v) w4.push_back({u,v,wedge4(u,v)});
    int cnt = 0, killed = 0;
    // Map 4-bit mask (c,f,g,h) to 8-bit mask (a,b,c,d,f,g,h,i):
    auto lift4 = [](int m4) {
        int r = 0;
        if (m4&1) r |= (1<<2); // c
        if (m4&2) r |= (1<<4); // f
        if (m4&4) r |= (1<<5); // g
        if (m4&8) r |= (1<<6); // h
        return r;
    };
    cout << "=== Checking all splits W1 + W2 = c*g + f*h for (1, 128) ===\n";
    for (size_t i=0;i<w4.size();i++) {
        for (size_t j=i+1;j<w4.size();j++) {
            if ((get<2>(w4[i]) ^ get<2>(w4[j])) != target) continue;
            cnt++;
            int u1=lift4(get<0>(w4[i])), v1=lift4(get<1>(w4[i]));
            int u2=lift4(get<0>(w4[j])), v2=lift4(get<1>(w4[j]));
            // Check 4 simple vanishing subspaces of g0=bd, g1=u1*v1, g2=u2*v2:
            // Actually search linear subspaces killed by {b or d, u1 or v1, u2 or v2}!
            // Look for 3 vectors e1, e2, e3 in {d=0} or {b=0} with u1/v1=0 and u2/v2=0!
            bool found = false;
            int found_c[3] = {};
            for (int c0 : {1<<1, 1<<3}) // kill b or d
            for (int c1 : {u1, v1, u1^v1})
            for (int c2 : {u2, v2, u2^v2}) {
                // Find basis of ker(c0, c1, c2) (dim 5 in F2^8) and check if f restricted to ker is cubic!
                // Simply collect all x in ker and test if any triple (e1,e2,e3) in ker has D_{e1}D_{e2}D_{e3} f = 1!
                vector<int> ker;
                for (int x=1;x<256;x++)
                    if (!__builtin_parity(x&c0) && !__builtin_parity(x&c1) && !__builtin_parity(x&c2))
                        ker.push_back(x);
                // Find basis of ker (5 vectors)
                vector<int> bas;
                for (int x : ker) {
                    int y = x;
                    for (int b : bas) if ((y^b) < y) y ^= b;
                    if (y) { bas.push_back(y); sort(bas.rbegin(), bas.rend()); }
                }
                // Check all C(5,3) triples of basis vectors!
                for (size_t p=0;p<bas.size() && !found;p++)
                for (size_t q=p+1;q<bas.size() && !found;q++)
                for (size_t r=q+1;r<bas.size() && !found;r++) {
                    int e1=bas[p], e2=bas[q], e3=bas[r];
                    int s = rk2_eval(0)^rk2_eval(e1)^rk2_eval(e2)^rk2_eval(e3)
                          ^ rk2_eval(e1^e2)^rk2_eval(e1^e3)^rk2_eval(e2^e3)^rk2_eval(e1^e2^e3);
                    if (s) { found = true; found_c[0]=c0; found_c[1]=c1; found_c[2]=c2; }
                }
            }
            cout << "  split #" << cnt << " (" << get<0>(w4[i]) << "^" << get<1>(w4[i])
                 << " + " << get<0>(w4[j]) << "^" << get<1>(w4[j]) << "): killed=" << found
                 << " by ker(" << found_c[0] << "," << found_c[1] << "," << found_c[2] << ")\n";
            if (found) killed++;
        }
    }
    cout << "TOTAL splits=" << cnt << ", killed by 3-var subspace=" << killed << "\n";

    // 2. Also inspect the 2 surviving m1 values on (48, 68) ha=48 in Micro-corner #2!
    cout << "\n=== Micro-corner #2: inspect m1_surv on (48, 68), ha=48 ===\n";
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
    for (int c=0;c<2;c++) {
        for (int u=1;u<256;u++) {
            if (__builtin_parity(u&48) || __builtin_parity(u&68)) continue;
            vector<int> p0, p1;
            for (int x=0;x<256;x++) if (d48[x]==c) {
                if (__builtin_parity(u&x)==0) p0.push_back(x); else p1.push_back(x);
            }
            if (quad_ok(p0) && quad_ok(p1)) {
                cout << "  ha=48 c=" << c << " surviving m1=" << u << "\n";
            }
        }
    }
    return 0;
}
