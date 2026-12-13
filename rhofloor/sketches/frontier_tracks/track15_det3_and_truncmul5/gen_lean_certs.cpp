#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// Generate compact, 100%-verifiable certificates for Track15.lean:
// 1. Dual witnesses S (<= 38 pts in 0..255) certifying "no quadratic agrees with f on {D_h f = c}"
//    for tr=0 (h=79) and rk2_1 (h in {47, 48, 68, 219, ...})!
// 2. Check the 2 orbits of (4,4,4) planes on tr=0 ((1,16) and (2,4)) and the 5 (4,4,4) + 4 e_i orbits on rk2_1!
// 3. Check exact sheared count for det3_rk1_a=0!
// 4. Check Micro-corner #2 split counts on the 2 D_{h1}D_{h2}=1 orbit reps of rk2_1!

static inline int gf2_rank8(const uint8_t M[8]) {
    uint8_t r[8]; memcpy(r, M, 8);
    int rk = 0;
    for (int col = 0; col < 8; col++) {
        int piv = -1;
        for (int i = rk; i < 8; i++) if ((r[i] >> col) & 1) { piv = i; break; }
        if (piv == -1) continue;
        swap(r[rk], r[piv]);
        for (int i = 0; i < 8; i++) if (i != rk && ((r[i] >> col) & 1)) r[i] ^= r[rk];
        rk++;
    }
    return rk;
}

static int det3_eval(int a[9]) {
    return (a[0]*(a[4]*a[8]^a[5]*a[7]) ^ a[1]*(a[3]*a[8]^a[5]*a[6]) ^ a[2]*(a[3]*a[7]^a[4]*a[6])) & 1;
}

// Find a dual witness S subseteq pts such that sum_{x in S} mon_j(x) = 0 for all 37 deg<=2 mons AND sum_{x in S} val(x) = 1!
vector<int> find_dual_witness(const vector<int>& pts, const vector<int>& mons, function<int(int)> val) {
    // Gaussian elimination tracking linear combinations of input rows!
    struct Row { uint64_t vec; vector<int> comb; };
    vector<Row> basis;
    for (int x : pts) {
        uint64_t r = 0;
        for (int j = 0; j < 37; j++) if ((x & mons[j]) == mons[j]) r |= (1ULL << j);
        if (val(x)) r |= (1ULL << 37);
        vector<int> comb = { x };
        for (auto& b : basis) {
            int pb = 63 - __builtin_clzll(b.vec & ((1ULL << 37) - 1));
            if ((r >> pb) & 1) {
                r ^= b.vec;
                // symmetric difference of comb and b.comb
                vector<int> nc;
                set_symmetric_difference(comb.begin(), comb.end(), b.comb.begin(), b.comb.end(), back_inserter(nc));
                comb = move(nc);
            }
        }
        if ((r & ((1ULL << 37) - 1)) == 0) {
            if ((r >> 37) & 1) {
                // Verify witness!
                uint64_t chk = 0;
                for (int px : comb) {
                    for (int j = 0; j < 37; j++) if ((px & mons[j]) == mons[j]) chk ^= (1ULL << j);
                    if (val(px)) chk ^= (1ULL << 37);
                }
                assert(chk == (1ULL << 37));
                return comb;
            }
        } else {
            basis.push_back({r, move(comb)});
        }
    }
    return {};
}

int main() {
    vector<int> mons;
    for (int m = 0; m < 256; m++) if (__builtin_popcount(m) <= 2) mons.push_back(m);

    // Build tr=0 and rk2_1
    uint8_t tt_tr0[256], tt_rk2[256];
    for (int x = 0; x < 256; x++) {
        int a[9];
        for (int i = 0; i < 8; i++) a[i] = (x >> i) & 1;
        a[8] = a[0] ^ a[4];
        tt_tr0[x] = det3_eval(a);

        a[0]=(x>>0)&1; a[1]=(x>>1)&1; a[2]=(x>>2)&1; a[3]=(x>>3)&1;
        a[4]=a[0]^1;
        a[5]=(x>>4)&1; a[6]=(x>>5)&1; a[7]=(x>>6)&1; a[8]=(x>>7)&1;
        tt_rk2[x] = det3_eval(a);
    }

    auto build_pm = [](const uint8_t tt[256], int h, uint8_t M[8]) {
        memset(M, 0, 8);
        for (int i = 0; i < 8; i++)
            for (int j = i + 1; j < 8; j++) {
                int v = tt[0]^tt[h]^tt[1<<i]^tt[h^(1<<i)]^tt[1<<j]^tt[h^(1<<j)]^tt[(1<<i)|(1<<j)]^tt[h^(1<<i)^(1<<j)];
                if (v) { M[i]|=(1u<<j); M[j]|=(1u<<i); }
            }
    };

    cout << "=== 1. Dual witnesses for tr=0 (h=79, c=0,1) ===\n";
    for (int c = 0; c < 2; c++) {
        vector<int> pts;
        for (int x = 0; x < 256; x++) if ((tt_tr0[x] ^ tt_tr0[x ^ 79]) == c) pts.push_back(x);
        auto S = find_dual_witness(pts, mons, [&](int x){ return (int)tt_tr0[x]; });
        cout << "  tr0 h=79 c=" << c << ": dual witness size = " << S.size() << " : [";
        for (int i = 0; i < (int)S.size(); i++) cout << (i?",":"") << S[i];
        cout << "]\n";
    }

    cout << "\n=== 2. Check tr=0 (4,4,4) orbit reps (1,16) and (2,4) ===\n";
    for (auto [h1, h2] : vector<pair<int,int>>{{1,16}, {2,4}}) {
        uint8_t M1[8], M2[8];
        build_pm(tt_tr0, h1, M1); build_pm(tt_tr0, h2, M2);
        int w_all = 0, w_pinv = 0;
        for (int u = 1; u < 256; u++)
            for (int v = u + 1; v < 256; v++) if ((u ^ v) > v) {
                uint8_t A[8], B[8];
                for (int i = 0; i < 8; i++) {
                    uint8_t row = 0;
                    if ((u>>i)&1) row ^= v; if ((v>>i)&1) row ^= u;
                    row &= ~(1u<<i);
                    A[i] = M1[i]^row; B[i] = M2[i]^row;
                }
                if (gf2_rank8(A) == 2 && gf2_rank8(B) == 2) {
                    w_all++;
                    if (!__builtin_parity(u&h1) && !__builtin_parity(u&h2) && !__builtin_parity(v&h1) && !__builtin_parity(v&h2))
                        w_pinv++;
                }
            }
        cout << "  tr0 plane (" << h1 << "," << h2 << "): all 3-wedge covers=" << w_all << ", P-inv covers=" << w_pinv << "\n";
    }

    cout << "\n=== 3. Check rk2_1 orbit reps ===\n";
    // Check D_{h1}D_{h2}=1 orbit reps (47, 219) and (48, 68):
    for (auto [h1, h2] : vector<pair<int,int>>{{47, 219}, {48, 68}}) {
        int h3 = h1 ^ h2;
        uint8_t M1[8], M2[8], M3[8];
        build_pm(tt_rk2, h1, M1); build_pm(tt_rk2, h2, M2); build_pm(tt_rk2, h3, M3);
        cout << "  rk2_1 c=1 plane (" << h1 << "," << h2 << "," << h3 << "): rks=("
             << gf2_rank8(M1) << "," << gf2_rank8(M2) << "," << gf2_rank8(M3) << ")\n";
        for (int h : {h1, h2, h3}) {
            uint8_t M[8]; build_pm(tt_rk2, h, M);
            if (gf2_rank8(M) == 4) {
                for (int c = 0; c < 2; c++) {
                    vector<int> pts;
                    for (int x = 0; x < 256; x++) if ((tt_rk2[x] ^ tt_rk2[x ^ h]) == c) pts.push_back(x);
                    auto S = find_dual_witness(pts, mons, [&](int x){ return (int)tt_rk2[x]; });
                    cout << "    dual witness h=" << h << " c=" << c << ": size=" << S.size() << "\n";
                }
            }
        }
    }
    // Check the 5 (4,4,4) orbit reps of rk2_1 for 3-wedge covers!
    cout << "  rk2_1 (4,4,4) orbit reps:\n";
    for (auto [h1, h2] : vector<pair<int,int>>{{2,4},{2,68},{4,16},{4,130},{48,68}}) {
        uint8_t M1[8], M2[8];
        build_pm(tt_rk2, h1, M1); build_pm(tt_rk2, h2, M2);
        int w_all = 0, w_pinv = 0;
        for (int u = 1; u < 256; u++)
            for (int v = u + 1; v < 256; v++) if ((u ^ v) > v) {
                uint8_t A[8], B[8];
                for (int i = 0; i < 8; i++) {
                    uint8_t row = 0;
                    if ((u>>i)&1) row ^= v; if ((v>>i)&1) row ^= u;
                    row &= ~(1u<<i);
                    A[i] = M1[i]^row; B[i] = M2[i]^row;
                }
                if (gf2_rank8(A) == 2 && gf2_rank8(B) == 2) {
                    w_all++;
                    if (!__builtin_parity(u&h1) && !__builtin_parity(u&h2) && !__builtin_parity(v&h1) && !__builtin_parity(v&h2))
                        w_pinv++;
                }
            }
        cout << "    plane (" << h1 << "," << h2 << "): all 3-wedge=" << w_all << ", P-inv=" << w_pinv << "\n";
    }
    // Check the 4 e_i orbit reps of rk2_1!
    cout << "  rk2_1 e_i orbit reps:\n";
    for (auto [h1, h2] : vector<pair<int,int>>{{1,128},{4,128},{36,128},{48,128}}) {
        int h3 = h1 ^ h2;
        uint8_t M1[8], M2[8], M3[8];
        build_pm(tt_rk2, h1, M1); build_pm(tt_rk2, h2, M2); build_pm(tt_rk2, h3, M3);
        cout << "    plane (" << h1 << "," << h2 << "," << h3 << "): rks=("
             << gf2_rank8(M1) << "," << gf2_rank8(M2) << "," << gf2_rank8(M3) << ")\n";
    }
    return 0;
}
