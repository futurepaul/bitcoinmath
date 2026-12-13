#include <bits/stdc++.h>
using namespace std;

// Fast test of CQ1 and CQ2 on n = 5 (32-bit truth tables) and n = 6 (64-bit truth tables)!
// CQ1: P1, Q1, P2, Q2 deg<=2, deg(P1 & Q1) >= 3, deg((P1 & Q1) ^ (P2 & Q2)) <= 2.
//      Is (P1 & Q1) ^ (P2 & Q2) ALWAYS in span(P1, Q1, P2, Q2) + D + {rank<=2}?
// CQ2: h = P1 & Q1 (deg >= 3), P2, Q2 deg<=2, deg((h ^ P2) & Q2) <= 2.
//      Is (h ^ P2) & Q2 ALWAYS in span(P1, Q1, P2, Q2) + D + {rank<=2}?

static inline uint64_t mobius64(uint64_t x, int n) {
    if (n >= 1) x ^= (x & 0x5555555555555555ULL) << 1;
    if (n >= 2) x ^= (x & 0x3333333333333333ULL) << 2;
    if (n >= 3) x ^= (x & 0x0F0F0F0F0F0F0F0FULL) << 4;
    if (n >= 4) x ^= (x & 0x00FF00FF00FF00FFULL) << 8;
    if (n >= 5) x ^= (x & 0x0000FFFF0000FFFFULL) << 16;
    if (n >= 6) x ^= (x & 0x00000000FFFFFFFFULL) << 32;
    return x;
}

uint64_t DEG3P_MASK[7];

void init_masks() {
    for (int n = 4; n <= 6; n++) {
        uint64_t m = 0;
        for (int i = 0; i < (1 << n); i++)
            if (__builtin_popcount(i) >= 3) m |= (1ULL << i);
        DEG3P_MASK[n] = m;
    }
}

static inline bool is_deg_le_2(uint64_t tt, int n) {
    return (mobius64(tt, n) & DEG3P_MASK[n]) == 0;
}

static inline bool is_rank_le_2(uint64_t tt, int n) {
    uint64_t a = mobius64(tt, n);
    uint8_t row[6] = {};
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if ((a >> ((1<<i)|(1<<j))) & 1) {
                row[i] |= (1 << j);
                row[j] |= (1 << i);
            }
    uint8_t u = 0, v = 0;
    for (int i = 0; i < n; i++) {
        uint8_t r = row[i];
        if (!r) continue;
        if (!u) u = r;
        else if (r == u) continue;
        else if (!v) v = r;
        else if (r == v || r == (u ^ v)) continue;
        else return false;
    }
    return true;
}

string fmt_anf(uint64_t tt, int n) {
    uint64_t a = mobius64(tt, n);
    string s;
    for (int m = 0; m < (1 << n); m++) if ((a >> m) & 1) {
        if (!s.empty()) s += " + ";
        if (m == 0) s += "1";
        else {
            for (int i = 0; i < n; i++) if ((m >> i) & 1) s += "x" + to_string(i);
        }
    }
    return s.empty() ? "0" : s;
}

void test_n(int n, int trials_cq1, int trials_cq2) {
    cout << "=== Testing CQ1 & CQ2 on n=" << n << " ===" << endl;
    // Build basis of deg<=2 functions on n vars!
    vector<uint64_t> bas;
    int N = 1 << n;
    for (int m = 0; m < N; m++) {
        if (__builtin_popcount(m) <= 2) {
            uint64_t tt = 0;
            for (int x = 0; x < N; x++) if ((x & m) == m) tt |= (1ULL << x);
            bas.push_back(tt);
        }
    }
    int B = bas.size(); // n=5: 1+5+10=16! n=6: 1+6+15=22!
    mt19937_64 rng(42 + n);

    auto rand_deg2 = [&]() {
        uint64_t mask = rng() & ((1ULL << B) - 1);
        uint64_t tt = 0;
        for (int i = 0; i < B; i++) if ((mask >> i) & 1) tt ^= bas[i];
        return tt;
    };
    auto rand_sparse_deg2 = [&]() {
        uint64_t tt = 0;
        int cnt = 1 + (rng() % 5);
        for (int z = 0; z < cnt; z++) tt ^= bas[rng() % B];
        return tt;
    };
    auto rand_rank2 = [&]() {
        int u = 1 + (rng() % (N - 1));
        int v = 1 + (rng() % (N - 1));
        int c1 = rng() & 1, c2 = rng() & 1;
        uint64_t lu = 0, rv = 0;
        for (int x = 0; x < N; x++) {
            if ((__builtin_parity(x & u) ^ c1)) lu |= (1ULL << x);
            if ((__builtin_parity(x & v) ^ c2)) rv |= (1ULL << x);
        }
        return lu & rv;
    };

    // Bucket random products P & Q by their deg>=3 ANF part!
    unordered_map<uint64_t, vector<tuple<uint64_t, uint64_t, uint64_t>>> buckets;
    buckets.reserve(trials_cq1);
    int cq1_hits = 0, cq1_counter = 0;
    for (int t = 0; t < trials_cq1; t++) {
        uint64_t P, Q;
        int mode = t % 4;
        if (mode == 0) { P = rand_deg2(); Q = rand_deg2(); }
        else if (mode == 1) { P = rand_sparse_deg2(); Q = rand_sparse_deg2(); }
        else if (mode == 2) { P = rand_rank2() ^ (rng() & 1 ? rand_rank2() : 0); Q = rand_sparse_deg2(); }
        else { P = rand_rank2() ^ rand_rank2(); Q = rand_rank2() ^ rand_rank2(); }
        uint64_t v = P & Q;
        uint64_t hi = mobius64(v, n) & DEG3P_MASK[n];
        if (!hi) continue;
        auto& b = buckets[hi];
        for (auto& [P1, Q1, v1] : b) {
            cq1_hits++;
            uint64_t diff = v ^ v1;
            // Check if ANY of diff ^ span(P, Q, P1, Q1) has rank <= 2!
            uint64_t sp[16] = {0};
            uint64_t gs[4] = {P, Q, P1, Q1};
            for (int k = 0; k < 4; k++)
                for (int i = 0; i < (1 << k); i++) sp[i | (1 << k)] = sp[i] ^ gs[k];
            bool ok = false;
            for (int i = 0; i < 16; i++) if (is_rank_le_2(diff ^ sp[i], n)) { ok = true; break; }
            if (!ok) {
                cq1_counter++;
                if (cq1_counter <= 3) {
                    cout << "  *** CQ1 COUNTEREXAMPLE ON n=" << n << "!! ***" << endl;
                    cout << "    P1   = " << fmt_anf(P1, n) << endl;
                    cout << "    Q1   = " << fmt_anf(Q1, n) << endl;
                    cout << "    P2   = " << fmt_anf(P, n) << endl;
                    cout << "    Q2   = " << fmt_anf(Q, n) << endl;
                    cout << "    diff = " << fmt_anf(diff, n) << endl;
                }
            }
        }
        if (b.size() < 32) b.push_back({P, Q, v});
    }
    cout << "  CQ1: tested " << cq1_hits << " deg>=3 collisions, counterexamples = " << cq1_counter << endl;

    // Test CQ2: pick h = P1 & Q1 (deg >= 3), then try to find P2, Q2 with deg((h ^ P2) & Q2) <= 2!
    // Notice: if we pick P2, Q2 such that (h & Q2) ^ (P2 & Q2) has deg <= 2,
    // equivalently (h ^ P2) & Q2 is deg <= 2!
    // How to generate LOTS of hits for CQ2?
    // Notice (h ^ P2) & Q2 = Q2 & (h ^ P2) has deg <= 2 when Q2 is a low-weight deg<=2 (like rank 2!) or shares factors with P1, Q1!
    // Even better: for fixed h = P1 & Q1, enumerate 5000 choices of Q2 (including rank-2 and sparse),
    // and check if h & Q2 is in buckets (so P2 * Q2 cancels it? Wait: for fixed Q2, P2 ranges over deg2,
    // and P2 * Q2 has the same hi as h & Q2 iff (h ^ P2) & Q2 has deg <= 2!).
    // On n = 5, |deg2| = 65536! For a fixed Q2, we can test ALL 65536 P2's in 0.5 ms? Even better:
    // linear system over F_2!! (h ^ P2) & Q2 has deg <= 2 is LINEAR IN P2 (for fixed h and Q2)!!
    // OMG!! GENIUS!!
    // For fixed h and Q2, the map P2 -> deg>=3 part of (P2 & Q2) is F_2-LINEAR on the B-dimensional space of deg<=2 functions!!
    // So we can solve for ALL P2 such that deg((h ^ P2) & Q2) <= 2 in O(B^2) = 1 MICROSECOND!!
    int cq2_sols = 0, cq2_counter = 0;
    for (int t = 0; t < trials_cq2; t++) {
        uint64_t P1 = (t & 1) ? rand_sparse_deg2() : (rand_rank2() ^ rand_rank2());
        uint64_t Q1 = (t & 2) ? rand_sparse_deg2() : rand_rank2();
        uint64_t h = P1 & Q1;
        if (is_deg_le_2(h, n)) continue;
        // Try several Q2's (random deg<=2, rank-2, sparse, and combinations of P1, Q1!)
        for (int qrep = 0; qrep < 10; qrep++) {
            uint64_t Q2;
            if (qrep == 0) Q2 = rand_rank2();
            else if (qrep == 1) Q2 = rand_sparse_deg2();
            else if (qrep == 2) Q2 = P1 ^ rand_sparse_deg2();
            else if (qrep == 3) Q2 = Q1 ^ rand_sparse_deg2();
            else Q2 = rand_deg2();
            uint64_t rhs = mobius64(h & Q2, n) & DEG3P_MASK[n];
            // Solve sum_i c_i * (mobius(bas[i] & Q2) & DEG3P) = rhs over F_2!
            vector<pair<int, uint64_t>> rref_vec;
            vector<uint32_t> rref_comb;
            vector<uint32_t> kernel;
            for (int i = 0; i < B; i++) {
                uint64_t col = mobius64(bas[i] & Q2, n) & DEG3P_MASK[n];
                uint32_t c = (1u << i);
                for (int r = 0; r < (int)rref_vec.size(); r++) {
                    if ((col >> rref_vec[r].first) & 1) { col ^= rref_vec[r].second; c ^= rref_comb[r]; }
                }
                if (col) {
                    rref_vec.push_back({63 - __builtin_clzll(col), col});
                    rref_comb.push_back(c);
                } else {
                    kernel.push_back(c);
                }
            }
            // Reduce rhs
            uint32_t sol = 0;
            uint64_t rem = rhs;
            for (int r = 0; r < (int)rref_vec.size(); r++) {
                if ((rem >> rref_vec[r].first) & 1) { rem ^= rref_vec[r].second; sol ^= rref_comb[r]; }
            }
            if (rem != 0) continue; // no solution P2!
            // Test sol and sol ^ kernel vectors!
            auto check_sol = [&](uint32_t cmask) {
                uint64_t P2 = 0;
                for (int i = 0; i < B; i++) if ((cmask >> i) & 1) P2 ^= bas[i];
                uint64_t g = (h ^ P2) & Q2;
                cq2_sols++;
                uint64_t sp[16] = {0};
                uint64_t gs[4] = {P1, Q1, P2, Q2};
                for (int k = 0; k < 4; k++)
                    for (int i = 0; i < (1 << k); i++) sp[i | (1 << k)] = sp[i] ^ gs[k];
                bool ok = false;
                for (int i = 0; i < 16; i++) if (is_rank_le_2(g ^ sp[i], n)) { ok = true; break; }
                if (!ok) {
                    cq2_counter++;
                    if (cq2_counter <= 3) {
                        cout << "  *** CQ2 COUNTEREXAMPLE ON n=" << n << "!! ***" << endl;
                        cout << "    P1 = " << fmt_anf(P1, n) << endl;
                        cout << "    Q1 = " << fmt_anf(Q1, n) << endl;
                        cout << "    P2 = " << fmt_anf(P2, n) << endl;
                        cout << "    Q2 = " << fmt_anf(Q2, n) << endl;
                        cout << "    g  = " << fmt_anf(g, n) << endl;
                    }
                }
            };
            check_sol(sol);
            for (int k = 0; k < min((int)kernel.size(), 8); k++) check_sol(sol ^ kernel[k]);
        }
    }
    cout << "  CQ2: tested " << cq2_sols << " exact solutions, counterexamples = " << cq2_counter << endl;
}

int main() {
    init_masks();
    test_n(5, 200000, 10000);
    test_n(6, 200000, 10000);
    return 0;
}
