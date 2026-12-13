#include <bits/stdc++.h>
using namespace std;

// Test the Static q_* Conjecture on n = 6 (both r>=3 buckets AND exhaustive over all deg<=2 q_*)!
// Static q_* Conjecture:
// Given ANY deg>=3 Boolean function h on F_2^n, does there exist a SINGLE quadratic q_* (deg <= 2)
// such that for EVERY pair (P, Q) of deg<=2 functions with deg(P*Q + h) <= 2:
//   min_{s in span(P, Q)} polar_rank((P*Q + h) + q_* + s) <= 2 ??
//
// Also test a slightly weaker (still SUFFICIENT for Slack-1 Rigidity!) version:
// Does EVERY bucket of r colliding pairs (P_1,Q_1)...(P_r,Q_r) have a SINGLE q_* such that
//   for all j = 1..r, min_{s in span(P_j, Q_j)} polar_rank(q_j + q_* + s) <= 2 ??
// Note: we can even allow s in span(P_1,Q_1,...,P_j,Q_j) in the sequential circuit,
// so if the STATIC version (s in span(P_j, Q_j) ONLY!) already holds with ZERO counterexamples, THAT IS INSANE!!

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

static inline uint16_t pack_quad6(uint64_t tt) {
    uint64_t a = mobius64(tt, 6);
    uint16_t pk = 0; int bit = 0;
    for (int i = 0; i < 6; i++)
        for (int j = i + 1; j < 6; j++) {
            if ((a >> ((1<<i)|(1<<j))) & 1) pk |= (1u << bit);
            bit++;
        }
    return pk;
}

bool IS_RANK_LE_2[32768];

void init_tables() {
    for (int i = 0; i < 64; i++) if (__builtin_popcount(i) >= 3) DEG3P_6 |= (1ULL << i);
    for (int pk = 0; pk < 32768; pk++) {
        uint8_t row[6] = {};
        int bit = 0;
        for (int i = 0; i < 6; i++)
            for (int j = i + 1; j < 6; j++) {
                if ((pk >> bit) & 1) { row[i] |= (1<<j); row[j] |= (1<<i); }
                bit++;
            }
        uint8_t u = 0, v = 0;
        bool ok = true;
        for (int i = 0; i < 6; i++) {
            uint8_t r = row[i];
            if (!r) continue;
            if (!u) u = r;
            else if (r == u) continue;
            else if (!v) v = r;
            else if (r == v || r == (u ^ v)) continue;
            else { ok = false; break; }
        }
        IS_RANK_LE_2[pk] = ok;
    }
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
    init_tables();
    vector<uint64_t> bas;
    for (int m = 0; m < 64; m++) if (__builtin_popcount(m) <= 2) {
        uint64_t tt = 0;
        for (int x = 0; x < 64; x++) if ((x & m) == m) tt |= (1ULL << x);
        bas.push_back(tt);
    }
    int B = bas.size(); // 22
    mt19937_64 rng(314159);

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

    // Collect rich buckets of colliding products P*Q on n=6!
    unordered_map<uint64_t, vector<array<uint16_t, 3>>> buckets; // {pack(P), pack(Q), pack(P*Q)}
    buckets.reserve(500000);
    for (int t = 0; t < 1500000; t++) {
        uint64_t P, Q;
        int mode = t % 5;
        if (mode == 0) { P = rand_sparse(); Q = rand_sparse(); }
        else if (mode == 1) { P = rand_rank2(); Q = rand_rank2(); }
        else if (mode == 2) { P = rand_rank2() ^ rand_rank2(); Q = rand_rank2(); }
        else if (mode == 3) { P = rand_rank2() ^ rand_rank2(); Q = rand_rank2() ^ rand_rank2(); }
        else { P = rand_rank2() ^ bas[rng()%7]; Q = rand_sparse(); }
        uint64_t v = P & Q;
        uint64_t hi = mobius64(v, 6) & DEG3P_6;
        if (!hi) continue;
        auto& b = buckets[hi];
        if (b.size() < 40) {
            b.push_back({pack_quad6(P), pack_quad6(Q), pack_quad6(v)});
        }
    }

    int multi_buckets = 0, big_buckets = 0, fail_static = 0, fail_q0 = 0;
    int max_bsize = 0;
    for (auto& [hi, b] : buckets) {
        if (b.size() < 3) continue;
        multi_buckets++;
        if ((int)b.size() > max_bsize) max_bsize = b.size();
        if (b.size() >= 10) big_buckets++;

        // First check q_* = 0!
        auto works = [&](uint16_t qs) {
            for (auto& e : b) {
                uint16_t p = e[0], q = e[1], v = e[2] ^ qs;
                if (!(IS_RANK_LE_2[v] || IS_RANK_LE_2[v^p] || IS_RANK_LE_2[v^q] || IS_RANK_LE_2[v^p^q]))
                    return false;
            }
            return true;
        };
        if (works(0)) continue;
        fail_q0++;
        // Check ALL 32768 possible q_* in Alt_6(F_2)!!
        // Optimization: q_* MUST satisfy works on e = b[0], so q_* is in {b[0][2] ^ s ^ r2} (only 4 * 652 = 2608 candidates!!)!
        bool found_qs = false;
        // Just check all 32768 (takes 30 us per failed-q0 bucket!)
        for (int qs = 1; qs < 32768; qs++) {
            if (works(qs)) { found_qs = true; break; }
        }
        if (!found_qs) {
            fail_static++;
            if (fail_static <= 3) {
                cout << "*** STATIC q_* FAILED ON BUCKET (size=" << b.size() << ", hi=" << hex << hi << dec << ")!! ***" << endl;
                // Print first 6 pairs!
                for (size_t i = 0; i < min(b.size(), (size_t)8); i++) {
                    cout << "  pair " << i << ": P_pk=" << hex << b[i][0] << " Q_pk=" << b[i][1] << " V_pk=" << b[i][2] << dec << endl;
                }
            }
        }
    }
    cout << "Tested " << multi_buckets << " buckets (size>=3, max_size=" << max_bsize << ", size>=10: " << big_buckets << ")" << endl;
    cout << "  q_*=0 failed: " << fail_q0 << " | ALL 32768 q_* failed: " << fail_static << endl;
    return 0;
}
