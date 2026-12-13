#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
using namespace std;

// CRITICAL FEASIBILITY TEST FOR MC(det_3) >= 7!!
// We ALREADY proved MC(det3_rk3_tr=0) >= 6!!
// Now test the other two orbits:
//   1) Orbit 2 (det3_rk2_a+e=1, n=8, k=5):
//      - Check Subcase B1 ({D_{h0}f = c1} <= {D_{h'}f = c2})
//      - Check Unified Case B killer (f agrees with a quadratic on {D_h f = c})
//      - Check Case A on the 25 planes containing the unique rank-2 direction h = e_i ((2,4,4) and (2,4,6))!
//      - Check MC(det3_rk2_a+e=1|_{b=0}), |_{b=1}, |_{d=0}, |_{d=1} >= 4 (killing h1=e_i in B2/B3/B4!)
//   2) Orbit 1 (det3_rk1_a=0, n=8, k=5):
//      - Test whether F1 = (lam(x) + eps)*cg + f*bg + h*cd + i*bd (7 vars!) has a 4-AND circuit!
//      - Test whether F2 = (lam(x) + eps)*cg + f*bg + h*cd + i*(bd+cg) (7 vars!) has a 4-AND circuit!
//      (If NEITHER F1 nor F2 has a 4-AND circuit for ANY affine lam(x), then MC(det3_rk1_a=0) = 6!!)

struct TT {
    uint64_t w[4];
    TT() { memset(w, 0, sizeof(w)); }
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline bool get(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    inline void ixor(const TT& o) { for (int i = 0; i < 4; i++) w[i] ^= o.w[i]; }
    static inline TT bit_and(const TT& a, const TT& b) {
        TT r; for (int i = 0; i < 4; i++) r.w[i] = a.w[i] & b.w[i]; return r;
    }
    TT mobius(int n) const {
        TT r = *this;
        int nw = max(1, 1 << max(0, n - 6));
        for (int i = 0; i < nw; i++) {
            uint64_t x = r.w[i];
            if (n >= 1) x ^= (x & 0x5555555555555555ULL) << 1;
            if (n >= 2) x ^= (x & 0x3333333333333333ULL) << 2;
            if (n >= 3) x ^= (x & 0x0F0F0F0F0F0F0F0FULL) << 4;
            if (n >= 4) x ^= (x & 0x00FF00FF00FF00FFULL) << 8;
            if (n >= 5) x ^= (x & 0x0000FFFF0000FFFFULL) << 16;
            if (n >= 6) x ^= (x & 0x00000000FFFFFFFFULL) << 32;
            r.w[i] = x;
        }
        for (int b = 6; b < n; b++) {
            int step = 1 << (b - 6);
            for (int i = 0; i < nw; i += 2 * step)
                for (int j = 0; j < step; j++)
                    r.w[i + step + j] ^= r.w[i + j];
        }
        return r;
    }
};

static inline int gf2_rank(const uint16_t* rows, int n) {
    uint16_t r[16]; memcpy(r, rows, n * sizeof(uint16_t));
    int rk = 0;
    for (int col = 0; col < n; col++) {
        int piv = -1;
        for (int i = rk; i < n; i++) if ((r[i] >> col) & 1) { piv = i; break; }
        if (piv == -1) continue;
        swap(r[rk], r[piv]);
        for (int i = 0; i < n; i++) if (i != rk && ((r[i] >> col) & 1)) r[i] ^= r[rk];
        rk++;
    }
    return rk;
}

static int det3_eval(int a[9]) {
    return (a[0]*(a[4]*a[8] ^ a[5]*a[7]) ^
            a[1]*(a[3]*a[8] ^ a[5]*a[6]) ^
            a[2]*(a[3]*a[7] ^ a[4]*a[6])) & 1;
}

// 1. Check rk2_a+e=1 Case B & slices b=0,1, d=0,1
void test_rk2_1() {
    cout << "=== TEST 1: det3_rk2_a+e=1 (n=8, k=5) ===\n";
    TT tt;
    for (int x = 0; x < 256; x++) {
        int a[9];
        a[0]=(x>>0)&1; a[1]=(x>>1)&1; a[2]=(x>>2)&1; a[3]=(x>>3)&1;
        a[4]=a[0]^1;
        a[5]=(x>>4)&1; a[6]=(x>>5)&1; a[7]=(x>>6)&1; a[8]=(x>>7)&1;
        if (det3_eval(a)) tt.set(x);
    }
    TT deriv[256];
    uint16_t PM[256][16] = {};
    for (int h = 1; h < 256; h++) {
        for (int x = 0; x < 256; x++) if (tt.get(x) ^ tt.get(x ^ h)) deriv[h].set(x);
        for (int i = 0; i < 8; i++)
            for (int j = i + 1; j < 8; j++) {
                int v = deriv[h].get(0)^deriv[h].get(1<<i)^deriv[h].get(1<<j)^deriv[h].get((1<<i)|(1<<j));
                if (v) { PM[h][i] |= (1u<<j); PM[h][j] |= (1u<<i); }
            }
    }
    // Check Subcase B1: {D_{h0}f = c1} <= {D_{h'}f = c2}
    int b1_hits = 0;
    for (int h0 = 1; h0 < 256; h0++)
        for (int hp = 1; hp < 256; hp++) if (h0 != hp)
            for (int c1 = 0; c1 < 2; c1++)
                for (int c2 = 0; c2 < 2; c2++) {
                    bool ok = true;
                    for (int x = 0; x < 256; x++)
                        if (deriv[h0].get(x) == c1 && deriv[hp].get(x) != c2) { ok = false; break; }
                    if (ok) b1_hits++;
                }
    cout << "  [Subcase B1] {D_{h0}f=c1} <= {D_{h'}f=c2}: " << b1_hits << "\n";

    // Check Unified Case B killer: f agrees with SOME quadratic on {D_h f = c}
    vector<int> mons;
    for (int m = 0; m < 256; m++) if (__builtin_popcount(m) <= 2) mons.push_back(m);
    int b2_hits = 0, b2_non_ei = 0;
    for (int h = 1; h < 256; h++) {
        int rkh = gf2_rank(PM[h], 8);
        for (int c = 0; c < 2; c++) {
            vector<uint64_t> basis;
            bool consistent = true;
            for (int x = 0; x < 256; x++) {
                if (deriv[h].get(x) != c) continue;
                uint64_t row = 0;
                for (int j = 0; j < 37; j++) if ((x & mons[j]) == mons[j]) row |= (1ULL << j);
                if (tt.get(x)) row |= (1ULL << 37);
                for (uint64_t b : basis) {
                    int pb = 63 - __builtin_clzll(b & ((1ULL << 37) - 1));
                    if ((row >> pb) & 1) row ^= b;
                }
                if ((row & ((1ULL << 37) - 1)) == 0) {
                    if ((row >> 37) & 1) { consistent = false; break; }
                } else basis.push_back(row);
            }
            if (consistent) {
                b2_hits++;
                if (rkh > 2) b2_non_ei++;
                cout << "    Quad-on-{D_h f = c} hit: h=" << h << " (rk=" << rkh << ") c=" << c << "\n";
            }
        }
    }
    cout << "  [Unified Case B Killer] total hits: " << b2_hits << " (with rk > 2: " << b2_non_ei << ")\n";

    // Check Last-Gate Kernel on the 6-var slices {b=0}, {b=1}, {d=0}, {d=1} of det3_rk2_a+e=1!
    // Wait: vars of rk2_1 are a=0, b=1, c=2, d=3, f=4, g=5, h=6, i=7!
    // On b=0: i drops out! Leaving 6 vars (a,c,d,f,g,h): f = afh + cdh + (a+1)cg!
    // Check if MC(afh + cdh + (a+1)cg) >= 4 (using Last-Gate Kernel on n=6, k=3!!)!
    for (int var : {1, 3}) { // b=1, d=3
        for (int val = 0; val < 2; val++) {
            // Collect essential vars on var=val
            // Build 7-var TT, check dim L!
            uint64_t tt7[2] = {};
            int vmap[8], id = 0;
            for (int i = 0; i < 8; i++) vmap[i] = (i == var) ? -1 : id++;
            for (int x = 0; x < 128; x++) {
                int X = (val << var);
                for (int i = 0; i < 8; i++) if (i != var && ((x >> vmap[i]) & 1)) X |= (1 << i);
                if (tt.get(X)) tt7[x >> 6] |= (1ULL << (x & 63));
            }
            auto get7 = [&](int x) { return (int)((tt7[x>>6] >> (x&63)) & 1ULL); };
            int lin_cnt = 0;
            for (int v = 1; v < 128; v++) {
                int c0 = get7(0) ^ get7(v);
                bool ok = true;
                for (int x = 1; x < 128; x++) if ((get7(x) ^ get7(x^v)) != c0) { ok = false; break; }
                if (ok) lin_cnt++;
            }
            // If lin_cnt == 0 => 7 essential vars => MC >= 4 IMMEDIATELY (since 2*3 = 6 < 7)!!
            // If lin_cnt == 1 => 6 essential vars => check D_{h1}D_{h2}f = 1 on the 6-var quotient!!
            int ess = 7 - __builtin_ctz(lin_cnt + 1);
            int c1_planes = 0, c1_qmc2 = 0;
            if (ess == 6) {
                // Find the 1 linear structure vector v0, project to 6 vars
                int v0 = 0;
                for (int v = 1; v < 128; v++) {
                    int c0 = get7(0) ^ get7(v);
                    bool ok = true;
                    for (int x = 1; x < 128; x++) if ((get7(x) ^ get7(x^v)) != c0) { ok = false; break; }
                    if (ok) { v0 = v; break; }
                }
                int drop = __builtin_ctz(v0);
                uint64_t tt6 = 0;
                for (int y = 0; y < 64; y++) {
                    int x = 0, p = 0;
                    for (int i = 0; i < 7; i++) if (i != drop) { if ((y >> p) & 1) x |= (1 << i); p++; }
                    if (get7(x)) tt6 |= (1ULL << y);
                }
                auto get6 = [&](int y) { return (int)((tt6 >> y) & 1ULL); };
                for (int h1 = 1; h1 < 64; h1++)
                    for (int h2 = h1 + 1; h2 < 64; h2++) if ((h1 ^ h2) > h2) {
                        int h3 = h1 ^ h2;
                        if ((get6(0)^get6(h1)^get6(h2)^get6(h3)) != 1) continue;
                        bool ok = true;
                        for (int i = 0; i < 6; i++) {
                            int y = 1 << i;
                            if ((get6(y)^get6(y^h1)^get6(y^h2)^get6(y^h3)) != 1) { ok = false; break; }
                        }
                        if (!ok) continue;
                        c1_planes++;
                        // Check if polar ranks of D_{h1}, D_{h2}, D_{h3} allow qMC <= 2 (at least two of rank <= 2, max <= 4)!
                        int hs[3] = {h1, h2, h3}, rks[3];
                        for (int t = 0; t < 3; t++) {
                            uint16_t M[16] = {};
                            for (int i = 0; i < 6; i++)
                                for (int j = i + 1; j < 6; j++) {
                                    int w = get6(0)^get6(hs[t])^get6(1<<i)^get6(hs[t]^(1<<i))
                                          ^ get6(1<<j)^get6(hs[t]^(1<<j))^get6((1<<i)|(1<<j))^get6(hs[t]^(1<<i)^(1<<j));
                                    if (w) { M[i] |= (1u<<j); M[j] |= (1u<<i); }
                                }
                            rks[t] = gf2_rank(M, 6);
                        }
                        sort(rks, rks + 3);
                        if (rks[0] <= 2 && rks[1] <= 2 && rks[2] <= 4) c1_qmc2++;
                    }
            }
            cout << "  Slice " << (var==1?"b":"d") << "=" << val << ": essential_vars=" << ess
                 << (ess==7 ? " => MC >= 4 INSTANTLY!!" :
                    (" => D_{h1}D_{h2}f=1 planes=" + to_string(c1_planes) + " (qMC<=2: " + to_string(c1_qmc2) + ")")) << "\n";
        }
    }
    cout << "\n";
}

// 2. Test F1 and F2 on 7 vars (from det3_rk1_a=0 Gate-1 kill) at k=4!
//    First check: can F1_0 = f*bg + h*cd + i*bd (or F1_1 = cg + f*bg + h*cd + i*bd, or F2_0 = f*bg + h*cd + i*(bd+cg))
//    be computed in 4 AND gates?!
//    Wait: check with our calibrated SA AND check Last-Gate Kernel!
void test_rk1_a0_f1_f2() {
    cout << "=== TEST 2: Testing 4-AND circuits for F1 and F2 (7-var Gate-1 slices of det3_rk1_a=0) ===\n";
    // Vars: b=0, c=1, d=2, g=3, f=4, h=5, i=6 (N=128, 2 uint64_ts!)
    auto test_func = [](string name, function<int(int)> eval_f) {
        uint64_t T[2] = {};
        for (int x = 0; x < 128; x++) if (eval_f(x)) T[x>>6] |= (1ULL << (x&63));
        auto mobius7 = [](uint64_t a[2]) {
            uint64_t r[2] = {a[0], a[1]};
            for (int i = 0; i < 2; i++) {
                uint64_t x = r[i];
                x ^= (x & 0x5555555555555555ULL) << 1;
                x ^= (x & 0x3333333333333333ULL) << 2;
                x ^= (x & 0x0F0F0F0F0F0F0F0FULL) << 4;
                x ^= (x & 0x00FF00FF00FF00FFULL) << 8;
                x ^= (x & 0x0000FFFF0000FFFFULL) << 16;
                x ^= (x & 0x00000000FFFFFFFFULL) << 32;
                r[i] = x;
            }
            r[1] ^= r[0];
            // strip affine: 0, 1, 2, 4, 8, 16, 32, 64
            r[0] &= ~((1ULL<<0)|(1ULL<<1)|(1ULL<<2)|(1ULL<<4)|(1ULL<<8)|(1ULL<<16)|(1ULL<<32));
            r[1] &= ~(1ULL<<0);
            return pair<uint64_t,uint64_t>{r[0], r[1]};
        };
        auto [t0, t1] = mobius7(T);
        uint64_t inp[8][2] = {};
        for (int x = 0; x < 128; x++) {
            inp[0][x>>6] |= (1ULL << (x&63));
            for (int i = 0; i < 7; i++) if ((x>>i)&1) inp[1+i][x>>6] |= (1ULL << (x&63));
        }
        atomic<bool> found{false};
        int best_e = 999;
        string sol;
        #pragma omp parallel for schedule(dynamic, 1)
        for (int rep = 0; rep < 256; rep++) {
            if (found.load(memory_order_relaxed)) continue;
            mt19937_64 rng(44001 + rep * 1000003ULL);
            uint32_t L[4], R[4];
            uint64_t wtt[12][2], ganf[4][2];
            for (int i = 0; i < 8; i++) { wtt[i][0]=inp[i][0]; wtt[i][1]=inp[i][1]; }
            auto rs = [&](int mw) {
                uint32_t m = 0; int c = 1 + rng()%2;
                for (int i = 0; i < c; i++) m ^= (1u << (1 + rng()%(mw-1)));
                return m ? m : (1u << (1 + rng()%(mw-1)));
            };
            for (int t = 0; t < 4; t++) { L[t]=rs(8+t); R[t]=rs(8+t); }
            auto eval = [&](int st, uint32_t& bO) {
                for (int t = st; t < 4; t++) {
                    uint64_t l0=0,l1=0,r0=0,r1=0;
                    uint32_t lm=L[t], rm=R[t];
                    while(lm){int b=__builtin_ctz(lm); lm&=lm-1; l0^=wtt[b][0]; l1^=wtt[b][1];}
                    while(rm){int b=__builtin_ctz(rm); rm&=rm-1; r0^=wtt[b][0]; r1^=wtt[b][1];}
                    wtt[8+t][0] = l0 & r0; wtt[8+t][1] = l1 & r1;
                    auto [a0, a1] = mobius7(wtt[8+t]);
                    ganf[t][0]=a0; ganf[t][1]=a1;
                }
                uint64_t c0=t0, c1=t1;
                int be = __builtin_popcountll(c0) + __builtin_popcountll(c1);
                bO = 0; uint32_t cm = 0;
                for (int g = 1; g < 16; g++) {
                    int bit = __builtin_ctz(g);
                    c0 ^= ganf[bit][0]; c1 ^= ganf[bit][1]; cm ^= (1u<<bit);
                    int e = __builtin_popcountll(c0) + __builtin_popcountll(c1);
                    if (e < be) { be = e; bO = cm; }
                }
                return be;
            };
            uint32_t bO=0; int ce = eval(0, bO); int lbe = ce;
            for (int step = 0; step < 30000; step++) {
                if ((step & 1023)==0 && found.load(memory_order_relaxed)) break;
                if (ce == 0) {
                    bool exp = false;
                    if (found.compare_exchange_strong(exp, true)) {
                        const char* nm[7]={"b","c","d","g","f","h","i"};
                        auto fm=[&](uint32_t m){string s; for(int j=0;j<12;j++) if((m>>j)&1){if(!s.empty())s+="^"; s+=(j==0?"1":j<=7?nm[j-1]:"g"+to_string(j-8));} return s;};
                        ostringstream oss;
                        oss << "  *** SOLVED " << name << " IN k=4 ANDs!! ***\n";
                        for(int t=0;t<4;t++) oss<<"    g"<<t<<"=("<<fm(L[t])<<")&("<<fm(R[t])<<")\n";
                        oss<<"    O="<<fm(bO<<8)<<"\n";
                        sol = oss.str();
                    }
                    break;
                }
                if (ce < lbe) lbe = ce;
                double temp = 5.0 * pow(0.1 / 5.0, (double)(step % 7500) / 7500.0);
                int t = rng()%4, mw = 8+t;
                uint32_t oL=L[t], oR=R[t];
                uint64_t sw[4][2], sa[4][2];
                for(int i=t;i<4;i++){sw[i-t][0]=wtt[8+i][0];sw[i-t][1]=wtt[8+i][1];sa[i-t][0]=ganf[i][0];sa[i-t][1]=ganf[i][1];}
                int mv = rng()%8;
                if (mv < 5) { int w=rng()%mw; if(rng()&1) L[t]^=(1u<<w); else R[t]^=(1u<<w); }
                else if (mv < 7) { if(rng()&1) L[t]=rs(mw); else R[t]=rs(mw); }
                else { L[t]=rs(mw); R[t]=rs(mw); }
                uint32_t nO=0; int ne = eval(t, nO);
                if (ne <= ce || exp(-(ne-ce)/temp) > (double)(rng()%1000000)/1000000.0) { ce=ne; bO=nO; }
                else { L[t]=oL; R[t]=oR; for(int i=t;i<4;i++){wtt[8+i][0]=sw[i-t][0];wtt[8+i][1]=sw[i-t][1];ganf[i][0]=sa[i-t][0];ganf[i][1]=sa[i-t][1];} }
            }
            #pragma omp critical
            { if (lbe < best_e) best_e = lbe; }
        }
        if (found.load()) cout << sol << flush;
        else cout << "  [" << name << " k=4] NOT solved (best_anf_err=" << best_e << ")\n" << flush;
    };
    // b=0, c=1, d=2, g=3, f=4, h=5, i=6
    test_func("F1_0 = f*bg + h*cd + i*bd", [](int x){
        int b=(x>>0)&1,c=(x>>1)&1,d=(x>>2)&1,g=(x>>3)&1,f=(x>>4)&1,h=(x>>5)&1,i=(x>>6)&1;
        return (f&b&g) ^ (h&c&d) ^ (i&b&d);
    });
    test_func("F1_1 = cg + f*bg + h*cd + i*bd", [](int x){
        int b=(x>>0)&1,c=(x>>1)&1,d=(x>>2)&1,g=(x>>3)&1,f=(x>>4)&1,h=(x>>5)&1,i=(x>>6)&1;
        return (c&g) ^ (f&b&g) ^ (h&c&d) ^ (i&b&d);
    });
    test_func("F2_0 = f*bg + h*cd + i*(bd+cg)", [](int x){
        int b=(x>>0)&1,c=(x>>1)&1,d=(x>>2)&1,g=(x>>3)&1,f=(x>>4)&1,h=(x>>5)&1,i=(x>>6)&1;
        return (f&b&g) ^ (h&c&d) ^ (i & ((b&d)^(c&g)));
    });
    test_func("F2_1 = cg + f*bg + h*cd + i*(bd+cg)", [](int x){
        int b=(x>>0)&1,c=(x>>1)&1,d=(x>>2)&1,g=(x>>3)&1,f=(x>>4)&1,h=(x>>5)&1,i=(x>>6)&1;
        return (c&g) ^ (f&b&g) ^ (h&c&d) ^ (i & ((b&d)^(c&g)));
    });
}

int main() {
    test_rk2_1();
    test_rk1_a0_f1_f2();
    return 0;
}
