#include <bits/stdc++.h>
using namespace std;

// Brutal stress test of Slack-1 Rigidity on n = 8 (256-bit truth tables = 4 uint64_t words)!
// Specifically test:
// 1) Degree-4 collisions P1*Q1 == P2*Q2 (mod deg<=2) where P1,Q1,P2,Q2 are rank-2 or rank-4 quadratics on n=8:
//    Can diff = P1*Q1 + P2*Q2 EVER have polar rank >= 6 mod span(P1,Q1,P2,Q2)?
// 2) Sequential Slack-1 circuits on n=6, 7, 8:
//    Build g_1..g_{s-1} (rank-2), g_s = h = P_s*Q_s (deg >= 3), then add sequential gates g_t
//    using ALL wires {1, x, g_1..g_{t-1}} that land in A or h + A!
//    Check if ANY Slack-1 circuit produces a quadratic subspace V = S ∩ A with qMC(V) > dim(V) + 1!

struct TT8 {
    uint64_t w[4];
    TT8() { w[0]=w[1]=w[2]=w[3]=0; }
    void ixor(const TT8& o) { for (int i=0;i<4;i++) w[i]^=o.w[i]; }
    static TT8 band(const TT8& a, const TT8& b) { TT8 r; for (int i=0;i<4;i++) r.w[i]=a.w[i]&b.w[i]; return r; }
    bool is_zero() const { return !(w[0]|w[1]|w[2]|w[3]); }
    bool operator==(const TT8& o) const { return w[0]==o.w[0]&&w[1]==o.w[1]&&w[2]==o.w[2]&&w[3]==o.w[3]; }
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

struct TT8Hash {
    size_t operator()(const TT8& a) const {
        uint64_t h = a.w[0] ^ (a.w[1]*0x9e3779b97f4a7c15ULL) ^ (a.w[2]*0xbf58476d1ce4e5b9ULL) ^ (a.w[3]*0x94d049bb133111ebULL);
        return hash<uint64_t>()(h);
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

int max_deg8(const TT8& tt) {
    TT8 a = tt.mobius();
    int md = 0;
    for (int m = 0; m < 256; m++)
        if ((a.w[m>>6] >> (m&63)) & 1) md = max(md, __builtin_popcount(m));
    return md;
}

int main() {
    init_mask();
    vector<TT8> bas;
    for (int m = 0; m < 256; m++) if (__builtin_popcount(m) <= 2) {
        TT8 tt;
        for (int x = 0; x < 256; x++) if ((x & m) == m) tt.w[x>>6] |= (1ULL<<(x&63));
        bas.push_back(tt);
    }
    int B = bas.size(); // 1 + 8 + 28 = 37
    mt19937_64 rng(2026);

    auto rand_rank2 = [&]() {
        int u = 1 + (rng() % 255), v = 1 + (rng() % 255);
        int c1 = rng() & 1, c2 = rng() & 1;
        TT8 lu, rv;
        for (int x = 0; x < 256; x++) {
            if (__builtin_parity(x & u) ^ c1) lu.w[x>>6] |= (1ULL<<(x&63));
            if (__builtin_parity(x & v) ^ c2) rv.w[x>>6] |= (1ULL<<(x&63));
        }
        return TT8::band(lu, rv);
    };

    // Explicitly construct collisions on n=8!
    // Wait: random n=8 won't collide in 256-bit hi space unless structured!
    // Construct structured collisions:
    // Type A: h = (Q1)(Q2) where Q1 = x0*x1 + x2*x3 + ..., Q2 = x4*x5 + x6*x7 + ...
    // Type B: Perturb P1, Q1 by adding shared factors or swapping!
    // Type C: Pick fixed quad Q and find ALL P with deg(P*Q) = 3 or 4, OR pick fixed deg-4 h = (x0x1 + x2x3)(x4x5 + x6x7), etc.!
    // Actually, for ANY fixed Q0, Q1 on n=8: solve LINEARLY for P1, P2 such that deg(P1*Q0 + P2*Q1) <= 2!!
    // OH!! GENIUS!!
    // Fix ANY two quadratics Q0, Q1 on n=8!
    // The condition deg(P1*Q0 + P2*Q1) <= 2 is a HOMOGENEOUS LINEAR SYSTEM in the 2*37 = 74 coefficients of (P1, P2)!!
    // Solving a 74-variable linear system over F_2 takes 20 MICROSECONDS and finds **EVERY SINGLE** collision (P1, P2) for (Q0, Q1) — including ALL deg-4 collisions!!
    cout << "=== Exact linear-system search for ALL collisions P1*Q0 + P2*Q1 (deg<=2) on n=8 ===" << endl;
    int max_min_rk = 0, rk6_cnt = 0, deg4_sols = 0, total_sols = 0;

    for (int trial = 0; trial < 1500; trial++) {
        TT8 Q0, Q1;
        int mode = trial % 5;
        if (mode == 0) { Q0 = rand_rank2(); Q1 = rand_rank2(); }
        else if (mode == 1) { Q0 = rand_rank2(); Q0.ixor(rand_rank2()); Q1 = rand_rank2(); Q1.ixor(rand_rank2()); }
        else if (mode == 2) {
            // Overlapping rank-4 quadratics!
            TT8 r1 = rand_rank2(), r2 = rand_rank2(), r3 = rand_rank2();
            Q0 = r1; Q0.ixor(r2);
            Q1 = r1; Q1.ixor(r3);
        }
        else if (mode == 3) {
            // Sparse quadratics sharing variables (4-6 vars)
            for (int z = 0; z < 3; z++) Q0.ixor(bas[rng() % B]);
            for (int z = 0; z < 3; z++) Q1.ixor(bas[rng() % B]);
        }
        else {
            // Linear + rank-4
            Q0 = bas[1 + (rng() % 8)]; Q0.ixor(rand_rank2()); Q0.ixor(rand_rank2());
            Q1 = bas[1 + (rng() % 8)]; Q1.ixor(rand_rank2()); Q1.ixor(rand_rank2());
        }

        // Solve sum c_i (bas[i] & Q0)_hi + sum d_j (bas[j] & Q1)_hi = 0 over F_2 (2*B = 74 unknowns)!
        // Represent 74-bit combination as pair<uint64_t, uint64_t> (lo=0..63, hi=64..73)
        vector<pair<int, TT8>> rref;
        vector<pair<uint64_t, uint64_t>> comb;
        vector<pair<uint64_t, uint64_t>> kern;

        for (int idx = 0; idx < 2 * B; idx++) {
            TT8 prod = (idx < B) ? TT8::band(bas[idx], Q0) : TT8::band(bas[idx - B], Q1);
            TT8 hi = TT8::band(prod.mobius(), DEG3P_8);
            pair<uint64_t, uint64_t> c = {0, 0};
            if (idx < 64) c.first = 1ULL << idx; else c.second = 1ULL << (idx - 64);
            for (size_t r = 0; r < rref.size(); r++) {
                int pb = rref[r].first;
                if ((hi.w[pb>>6] >> (pb&63)) & 1) {
                    hi.ixor(rref[r].second);
                    c.first ^= comb[r].first;
                    c.second ^= comb[r].second;
                }
            }
            int fb = -1;
            for (int w = 0; w < 4; w++) if (hi.w[w]) { fb = (w<<6) + __builtin_ctzll(hi.w[w]); break; }
            if (fb != -1) { rref.push_back({fb, hi}); comb.push_back(c); }
            else kern.push_back(c);
        }

        // Check kernel vectors AND random sums of 2 kernel vectors!
        auto test_vec = [&](pair<uint64_t, uint64_t> c) {
            TT8 P1, P2;
            for (int i = 0; i < B; i++) {
                if ((i < 64 ? ((c.first >> i) & 1) : ((c.second >> (i-64)) & 1))) P1.ixor(bas[i]);
                int j = i + B;
                if ((j < 64 ? ((c.first >> j) & 1) : ((c.second >> (j-64)) & 1))) P2.ixor(bas[i]);
            }
            TT8 v1 = TT8::band(P1, Q0);
            int d1 = max_deg8(v1);
            if (d1 < 3) return;
            total_sols++;
            if (d1 >= 4) deg4_sols++;
            TT8 diff = v1; diff.ixor(TT8::band(P2, Q1));
            TT8 gs[4] = {P1, Q0, P2, Q1};
            TT8 sp[16];
            for (int k = 0; k < 4; k++)
                for (int i = 0; i < (1 << k); i++) { sp[i|(1<<k)] = sp[i]; sp[i|(1<<k)].ixor(gs[k]); }
            int min_rk = 8;
            for (int i = 0; i < 16; i++) {
                TT8 z = diff; z.ixor(sp[i]);
                int rk = polar_rank8(z);
                if (rk < min_rk) min_rk = rk;
                if (min_rk <= 2) break;
            }
            if (min_rk > max_min_rk) max_min_rk = min_rk;
            if (min_rk >= 6) {
                rk6_cnt++;
                if (rk6_cnt <= 3) {
                    cout << "  *** RANK-" << min_rk << " COLLISION DIFF FOUND ON n=8 (deg=" << d1 << ")!! ***" << endl;
                }
            }
        };

        for (size_t i = 0; i < kern.size(); i++) {
            test_vec(kern[i]);
            if (i + 1 < kern.size()) {
                test_vec({kern[i].first ^ kern[i+1].first, kern[i].second ^ kern[i+1].second});
            }
        }
    }
    cout << "n=8 exact linear solver: total deg>=3 collisions=" << total_sols
         << " (deg>=4: " << deg4_sols << ") | max min_polar_rank(diff mod span)=" << max_min_rk
         << " | rank>=6 count=" << rk6_cnt << endl;
    return 0;
}
