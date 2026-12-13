#include <bits/stdc++.h>
using namespace std;

// Test on n=6 (64-bit truth tables) and n=7 (128-bit truth tables):
// 1) If deg(P1*Q1 + P2*Q2) <= 2 (P1,Q1,P2,Q2 deg<=2), what is the MAX over all collisions of
//    min_{s in span(P1,Q1,P2,Q2)} polar_rank(P1*Q1 + P2*Q2 + s)??
//    If it's ALWAYS <= 4, then 2 colliding gates can NEVER beat depth-1 qMC (2 gates = rank 4)!
//    What if 3 colliding gates P1*Q1 == P2*Q2 == P3*Q3 (mod deg<=2) exist?
//    Can span(P1..Q3, P1*Q1+P2*Q2, P1*Q1+P3*Q3) have qMC > dim + 1 (Slack-1 violation)?!

static inline uint64_t mobius64(uint64_t x, int n) {
    if (n >= 1) x ^= (x & 0x5555555555555555ULL) << 1;
    if (n >= 2) x ^= (x & 0x3333333333333333ULL) << 2;
    if (n >= 3) x ^= (x & 0x0F0F0F0F0F0F0F0FULL) << 4;
    if (n >= 4) x ^= (x & 0x00FF00FF00FF00FFULL) << 8;
    if (n >= 5) x ^= (x & 0x0000FFFF0000FFFFULL) << 16;
    if (n >= 6) x ^= (x & 0x00000000FFFFFFFFULL) << 32;
    return x;
}

uint64_t DEG3P_6 = 0;

int polar_rank6(uint64_t tt) {
    uint64_t a = mobius64(tt, 6);
    uint8_t r[6] = {};
    for (int i = 0; i < 6; i++)
        for (int j = i + 1; j < 6; j++)
            if ((a >> ((1<<i)|(1<<j))) & 1) { r[i] |= (1<<j); r[j] |= (1<<i); }
    int rk = 0;
    for (int c = 0; c < 6; c++) {
        int piv = -1;
        for (int i = rk; i < 6; i++) if ((r[i] >> c) & 1) { piv = i; break; }
        if (piv == -1) continue;
        swap(r[rk], r[piv]);
        for (int i = 0; i < 6; i++) if (i != rk && ((r[i] >> c) & 1)) r[i] ^= r[rk];
        rk++;
    }
    return rk;
}

string fmt_anf6(uint64_t tt) {
    uint64_t a = mobius64(tt, 6);
    string s;
    for (int m = 0; m < 64; m++) if ((a >> m) & 1) {
        if (!s.empty()) s += " + ";
        if (m == 0) s += "1";
        else for (int i = 0; i < 6; i++) if ((m >> i) & 1) s += "x" + to_string(i);
    }
    return s.empty() ? "0" : s;
}

int main() {
    for (int i = 0; i < 64; i++) if (__builtin_popcount(i) >= 3) DEG3P_6 |= (1ULL << i);
    vector<uint64_t> bas;
    for (int m = 0; m < 64; m++) if (__builtin_popcount(m) <= 2) {
        uint64_t tt = 0;
        for (int x = 0; x < 64; x++) if ((x & m) == m) tt |= (1ULL << x);
        bas.push_back(tt);
    }
    int B = bas.size(); // 22
    mt19937_64 rng(777);

    auto rand_rank2 = [&]() {
        int u = 1 + (rng() % 63), v = 1 + (rng() % 63);
        int c1 = rng() & 1, c2 = rng() & 1;
        uint64_t lu = 0, rv = 0;
        for (int x = 0; x < 64; x++) {
            if (__builtin_parity(x & u) ^ c1) lu |= (1ULL << x);
            if (__builtin_parity(x & v) ^ c2) rv |= (1ULL << x);
        }
        return lu & rv;
    };
    auto rand_sparse = [&]() {
        uint64_t tt = 0;
        int cnt = 1 + (rng() % 5);
        for (int z = 0; z < cnt; z++) tt ^= bas[rng() % B];
        return tt;
    };

    // Test 1: Collisions P1*Q1 == P2*Q2 (mod deg<=2) -> check min polar rank of diff mod span(P1,Q1,P2,Q2)!
    unordered_map<uint64_t, vector<tuple<uint64_t,uint64_t,uint64_t>>> buckets;
    buckets.reserve(500000);
    int max_min_rk = 0;
    int rk6_cnt = 0;
    long long pairs_checked = 0;
    for (int t = 0; t < 400000; t++) {
        uint64_t P, Q;
        int mode = t % 4;
        if (mode == 0) { P = rand_sparse(); Q = rand_sparse(); }
        else if (mode == 1) { P = rand_rank2() ^ rand_rank2(); Q = rand_rank2() ^ rand_rank2(); }
        else if (mode == 2) { P = rand_rank2() ^ rand_rank2() ^ rand_rank2(); Q = rand_sparse(); }
        else { P = rand_rank2() ^ rand_rank2(); Q = rand_sparse(); }
        uint64_t v = P & Q;
        uint64_t hi = mobius64(v, 6) & DEG3P_6;
        if (!hi) continue;
        auto& b = buckets[hi];
        for (auto& [P1, Q1, v1] : b) {
            pairs_checked++;
            uint64_t diff = v ^ v1;
            uint64_t sp[16] = {0};
            uint64_t gs[4] = {P, Q, P1, Q1};
            for (int k = 0; k < 4; k++)
                for (int i = 0; i < (1 << k); i++) sp[i | (1 << k)] = sp[i] ^ gs[k];
            int min_rk = 6;
            for (int i = 0; i < 16; i++) {
                int rk = polar_rank6(diff ^ sp[i]);
                if (rk < min_rk) min_rk = rk;
                if (min_rk <= 2) break;
            }
            if (min_rk > max_min_rk) max_min_rk = min_rk;
            if (min_rk >= 6) {
                rk6_cnt++;
                if (rk6_cnt <= 3) {
                    cout << "*** RANK-6 DIFF FOUND ON n=6!! ***" << endl;
                    cout << "  P1   = " << fmt_anf6(P1) << endl;
                    cout << "  Q1   = " << fmt_anf6(Q1) << endl;
                    cout << "  P2   = " << fmt_anf6(P) << endl;
                    cout << "  Q2   = " << fmt_anf6(Q) << endl;
                    cout << "  diff = " << fmt_anf6(diff) << endl;
                }
            }
        }
        if (b.size() < 24) b.push_back({P, Q, v});
    }
    cout << "Pairs checked: " << pairs_checked << " | max min_polar_rank(diff mod span) = " << max_min_rk
         << " | rank-6 count = " << rk6_cnt << endl;
    return 0;
}
