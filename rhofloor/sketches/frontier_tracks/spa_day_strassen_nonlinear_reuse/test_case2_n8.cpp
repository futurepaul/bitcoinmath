#include <bits/stdc++.h>
using namespace std;

// CRITICAL TEST FOR THE EXACT PROOF OF SLACK-1 RIGIDITY!
// Question: Let P1, Q1, P2, Q2 be deg<=2 Boolean functions on F_2^n (n = 6, 8) such that:
//   1) h = P1 & Q1 has deg(h) >= 3,
//   2) q = (P1 & Q1) ^ (P2 & Q2) has deg(q) <= 2,
//   3) (The ONLY Case 2 not already killed by >1/2 bias!):
//      ALL FOUR regions of (P1, Q1) have weight EXACTLY 2^(n-2), i.e., r11=r10=r01=r00=1/4!
// Check: Can ALL FOUR of {q, q^P2, q^Q2, q^P2^Q2} have polar_rank >= 4?!
// Remember: our 4-line Fourier proof ALREADY proves that if r_ij < 1/4 for ANY (i,j),
// then picking q_* in {0, P1, Q1, P1^Q1} gives STRICT > 1/2 bias, so
// min_{s in span(P2,Q2)} polar_rank(q ^ q_* ^ s) <= 2 ALWAYS!!
// So Case 2 (r11=r10=r01=r00=1/4) is THE ONLY CASE LEFT IN THE ENTIRE UNIVERSE!!

struct TT8 {
    uint64_t w[4];
    TT8() { w[0]=w[1]=w[2]=w[3]=0; }
    void ixor(const TT8& o) { for (int i=0;i<4;i++) w[i]^=o.w[i]; }
    static TT8 band(const TT8& a, const TT8& b) { TT8 r; for (int i=0;i<4;i++) r.w[i]=a.w[i]&b.w[i]; return r; }
    int pop() const { int s=0; for(int i=0;i<4;i++) s+=__builtin_popcountll(w[i]); return s; }
    TT8 mobius() const {
        TT8 r = *this;
        for (int i=0;i<4;i++) {
            uint64_t x = r.w[i];
            x ^= (x & 0x5555555555555555ULL) << 1;
            x ^= (x & 0x3333333333333333ULL) << 2;
            x ^= (x & 0x0F0F0F0F0F0F0F0FULL) << 4;
            x ^= (x & 0x00FF00FF00FF00FFULL) << 8;
            x ^= (x & 0x0000FFFF0000FFFFULL) << 16;
            x ^= (x & 0x00000000FFFFFFFFULL) << 32;
            r.w[i] = x;
        }
        r.w[1] ^= r.w[0]; r.w[3] ^= r.w[2];
        r.w[2] ^= r.w[0]; r.w[3] ^= r.w[1];
        return r;
    }
};

TT8 DEG3P_8;
void init_mask() {
    for (int m = 0; m < 256; m++)
        if (__builtin_popcount(m) >= 3) DEG3P_8.w[m >> 6] |= (1ULL << (m & 63));
}

int polar_rank8(const TT8& tt) {
    TT8 a = tt.mobius();
    uint8_t r[8] = {};
    for (int i = 0; i < 8; i++)
        for (int j = i + 1; j < 8; j++) {
            int idx = (1<<i)|(1<<j);
            if ((a.w[idx>>6] >> (idx&63)) & 1) { r[i]|=(1<<j); r[j]|=(1<<i); }
        }
    int rk = 0;
    for (int c = 0; c < 8; c++) {
        int piv = -1;
        for (int i = rk; i < 8; i++) if ((r[i]>>c)&1) { piv=i; break; }
        if (piv == -1) continue;
        swap(r[rk], r[piv]);
        for (int i = 0; i < 8; i++) if (i != rk && ((r[i]>>c)&1)) r[i] ^= r[rk];
        rk++;
    }
    return rk;
}

string fmt8(const TT8& tt) {
    TT8 a = tt.mobius();
    string s;
    for (int m = 0; m < 256; m++) if ((a.w[m>>6]>>(m&63))&1) {
        if (!s.empty()) s += " + ";
        if (m == 0) s += "1";
        else for (int i = 0; i < 8; i++) if ((m>>i)&1) s += "x" + to_string(i);
    }
    return s.empty() ? "0" : s;
}

int main() {
    init_mask();
    vector<TT8> bas;
    for (int m = 0; m < 256; m++) if (__builtin_popcount(m) <= 2) {
        TT8 tt;
        for (int x = 0; x < 256; x++) if ((x & m) == m) tt.w[x>>6] |= (1ULL<<(x&63));
        bas.push_back(tt);
    }
    int B = bas.size(); // 37
    mt19937_64 rng(12345);

    auto rand_bal_deg2 = [&]() {
        while (true) {
            TT8 t;
            int cnt = 1 + (rng() % 5);
            for (int z = 0; z < cnt; z++) t.ixor(bas[rng() % B]);
            if (t.pop() == 128) return t;
        }
    };

    // Test exact linear collisions P1*Q1 + P2*Q2 = q (deg<=2) where (P1, Q1) has all 4 weights == 64!
    int case2_tested = 0, fail_q0 = 0, fail_all4 = 0;
    for (int trial = 0; trial < 3000; trial++) {
        TT8 Q1 = rand_bal_deg2();
        TT8 Q2 = rand_bal_deg2();
        // Solve sum c_i (bas[i] & Q1)_hi + sum d_j (bas[j] & Q2)_hi = 0
        vector<pair<int, TT8>> rref;
        vector<pair<uint64_t, uint64_t>> comb, kern;
        for (int idx = 0; idx < 2 * B; idx++) {
            TT8 prod = (idx < B) ? TT8::band(bas[idx], Q1) : TT8::band(bas[idx - B], Q2);
            TT8 hi = TT8::band(prod.mobius(), DEG3P_8);
            pair<uint64_t, uint64_t> c = {0, 0};
            if (idx < 64) c.first = 1ULL << idx; else c.second = 1ULL << (idx - 64);
            for (size_t r = 0; r < rref.size(); r++) {
                int pb = rref[r].first;
                if ((hi.w[pb>>6] >> (pb&63)) & 1) {
                    hi.ixor(rref[r].second);
                    c.first ^= comb[r].first; c.second ^= comb[r].second;
                }
            }
            int fb = -1;
            for (int w = 0; w < 4; w++) if (hi.w[w]) { fb = (w<<6) + __builtin_ctzll(hi.w[w]); break; }
            if (fb != -1) { rref.push_back({fb, hi}); comb.push_back(c); }
            else kern.push_back(c);
        }
        auto check = [&](pair<uint64_t, uint64_t> c) {
            TT8 P1, P2;
            for (int i = 0; i < B; i++) {
                if ((i < 64 ? ((c.first>>i)&1) : ((c.second>>(i-64))&1))) P1.ixor(bas[i]);
                int j = i + B;
                if ((j < 64 ? ((c.first>>j)&1) : ((c.second>>(j-64))&1))) P2.ixor(bas[i]);
            }
            TT8 h = TT8::band(P1, Q1);
            TT8 hi = TT8::band(h.mobius(), DEG3P_8);
            if (!(hi.w[0]|hi.w[1]|hi.w[2]|hi.w[3])) return;
            // Check if all 4 regions of (P1, Q1) == 64!
            if (P1.pop() != 128 || h.pop() != 64) return;
            case2_tested++;
            TT8 q = h; q.ixor(TT8::band(P2, Q2));
            // Check q_* = 0 first: min polar rank of {q, q^P2, q^Q2, q^P2^Q2}
            TT8 s2[4] = {q, q, q, q};
            s2[1].ixor(P2); s2[2].ixor(Q2); s2[3].ixor(P2); s2[3].ixor(Q2);
            int mr = 8;
            for (int i = 0; i < 4; i++) mr = min(mr, polar_rank8(s2[i]));
            if (mr >= 4) {
                fail_q0++;
                // Check if ANY of q_* in {0, P1, Q1, P1^Q1} works!
                bool any4 = false;
                TT8 qs_list[4];
                qs_list[1] = P1; qs_list[2] = Q1; qs_list[3] = P1; qs_list[3].ixor(Q1);
                for (int t = 0; t < 4; t++) {
                    for (int i = 0; i < 4; i++) {
                        TT8 z = s2[i]; z.ixor(qs_list[t]);
                        if (polar_rank8(z) <= 2) { any4 = true; break; }
                    }
                    if (any4) break;
                }
                if (!any4) {
                    fail_all4++;
                    if (fail_all4 <= 3) {
                        cout << "*** CASE 2 COUNTEREXAMPLE TO q_* in {0, P1, Q1, P1+Q1}!! ***" << endl;
                        cout << "  P1 = " << fmt8(P1) << endl;
                        cout << "  Q1 = " << fmt8(Q1) << endl;
                        cout << "  P2 = " << fmt8(P2) << endl;
                        cout << "  Q2 = " << fmt8(Q2) << endl;
                        cout << "  q  = " << fmt8(q) << endl;
                    }
                }
            }
        };
        for (size_t i = 0; i < kern.size(); i++) {
            check(kern[i]);
            if (i + 1 < kern.size()) check({kern[i].first^kern[i+1].first, kern[i].second^kern[i+1].second});
        }
    }
    cout << "Case 2 (all 4 weights=64 on n=8): tested=" << case2_tested
         << " | fail_q0=" << fail_q0 << " | fail_all4=" << fail_all4 << endl;
    return 0;
}
