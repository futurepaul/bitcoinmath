#include <bits/stdc++.h>
using namespace std;
using u128 = unsigned __int128;

// Fast qMC (depth-1 quadratic circuit) optimizer directly in Lambda^2(F_2^n) (n <= 12)!
// Every gate t is a pair of linear masks (u_t, v_t) in [1, 2^n - 1], producing wedge(u_t, v_t) (a 66-bit vector in u128)!
// Energy = sum_j popcount(target[j] ^ sum_{t in O[j]} gate[t]) in Lambda^2(F_2^n)!
// Wait: EVEN BETTER energy = exact number of target outputs missing from span(gates),
// PLUS minimum Hamming weight of the reduced target residuals modulo RREF(gates)!!
// THINK ABOUT THAT:
// If target[j] is reduced mod RREF(gates), residual == 0 iff target[j] is in span(gates)!!
// And popcount(target[j] mod gates) is small (~2-10 bits out of 36-66 bits) and drops smoothly to 0!!

static inline int pop128(u128 x) {
    return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x >> 64));
}

static inline int msb128(u128 x) {
    uint64_t hi = (uint64_t)(x >> 64);
    if (hi) return 64 + (63 - __builtin_clzll(hi));
    return 63 - __builtin_clzll((uint64_t)x);
}

static inline u128 wedge_pack(int n, uint16_t u, uint16_t v) {
    u128 pk = 0;
    int bit = 0;
    for (int i = 0; i < n; i++) {
        uint16_t ui = (u >> i) & 1;
        uint16_t vi = (v >> i) & 1;
        for (int j = i + 1; j < n; j++) {
            uint16_t c = (ui & ((v >> j) & 1)) ^ (vi & ((u >> j) & 1));
            if (c) pk |= ((u128)1 << bit);
            bit++;
        }
    }
    return pk;
}

static inline u128 pairs_pack(int n, const vector<pair<int,int>>& ps) {
    uint16_t row[12] = {};
    for (auto [i, j] : ps) if (i != j) { row[i] ^= (1u << j); row[j] ^= (1u << i); }
    u128 pk = 0;
    int bit = 0;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) {
            if ((row[i] >> j) & 1) pk |= ((u128)1 << bit);
            bit++;
        }
    return pk;
}

string fmt_vec(int n, uint16_t u) {
    string s;
    for (int i = 0; i < n; i++) if ((u >> i) & 1) {
        if (!s.empty()) s += "+";
        s += "x" + to_string(i);
    }
    return s.empty() ? "0" : s;
}

struct QMCProblem {
    string name;
    int n;
    vector<u128> targets;
};

// Score with explicit O (fast!) + periodic exact RREF solve!
// Wait: with n <= 12, Lambda^2 has <= 66 bits, k <= 16 -> RREF of k gates takes ~100 ns!
// Even better: explicit O lets Hamming distance find the TRUE minimum-weight linear combination (not pivot-biased!),
// AND RREF detects exact solutions immediately AND can re-seed O when useful!
bool search_qmc(const QMCProblem& P, int k, int restarts, int steps, uint64_t seed, bool bilinear = false, int split = 0) {
    mt19937_64 rng(seed);
    int m = P.targets.size();
    int best_err = 1e9;
    int best_miss = m;

    for (int rep = 0; rep < restarts; rep++) {
        vector<uint16_t> U(k), V(k);
        vector<u128> G(k);
        vector<uint32_t> O(m, 0);

        for (int t = 0; t < k; t++) {
            if (bilinear) {
                U[t] = 1 + (rng() % ((1 << split) - 1));
                V[t] = (1 + (rng() % ((1 << (P.n - split)) - 1))) << split;
            } else {
                // Sparse 1-2 bit vectors
                U[t] = (1u << (rng() % P.n));
                if (rng() & 1) U[t] ^= (1u << (rng() % P.n));
                V[t] = (1u << (rng() % P.n));
                if (rng() & 1) V[t] ^= (1u << (rng() % P.n));
            }
            G[t] = wedge_pack(P.n, U[t], V[t]);
        }

        // Greedy init O
        int cur_e = 0;
        for (int j = 0; j < m; j++) {
            u128 cur = P.targets[j];
            int bp = pop128(cur);
            for (int t = 0; t < k; t++) {
                int pc = pop128(cur ^ G[t]);
                if (pc < bp) { cur ^= G[t]; bp = pc; O[j] ^= (1u << t); }
            }
            cur_e += bp;
        }

        double T0 = 2.0, T1 = 0.05;
        for (int step = 0; step < steps; step++) {
            if (cur_e == 0) {
                cout << "  *** SOLVED " << P.name << " (" << (bilinear ? "bilinear" : "qMC") << ") with k=" << k
                     << " at rep=" << rep << " step=" << step << "!! ***" << endl;
                for (int t = 0; t < k; t++)
                    cout << "    g" << t << " = (" << fmt_vec(P.n, U[t]) << ") * (" << fmt_vec(P.n, V[t]) << ")" << endl;
                for (int j = 0; j < m; j++) {
                    u128 chk = 0;
                    cout << "    out" << j << " = ";
                    bool first = true;
                    for (int t = 0; t < k; t++) if ((O[j] >> t) & 1) {
                        chk ^= G[t];
                        if (!first) cout << " + ";
                        cout << "g" << t;
                        first = false;
                    }
                    cout << (chk == P.targets[j] ? " [OK]" : " [BAD]") << endl;
                }
                return true;
            }
            if (cur_e < best_err) best_err = cur_e;

            // Every 512 steps check exact span via RREF!
            if ((step & 511) == 511) {
                vector<pair<int, u128>> bas;
                vector<uint32_t> comb;
                for (int t = 0; t < k; t++) {
                    u128 x = G[t];
                    uint32_t c = (1u << t);
                    for (int r = 0; r < (int)bas.size(); r++) {
                        if ((x >> bas[r].first) & 1) { x ^= bas[r].second; c ^= comb[r]; }
                    }
                    if (x) { bas.push_back({msb128(x), x}); comb.push_back(c); }
                }
                int miss = 0;
                vector<uint32_t> exO(m, 0);
                for (int j = 0; j < m; j++) {
                    u128 x = P.targets[j];
                    uint32_t c = 0;
                    for (int r = 0; r < (int)bas.size(); r++) {
                        if ((x >> bas[r].first) & 1) { x ^= bas[r].second; c ^= comb[r]; }
                    }
                    if (x) miss++;
                    exO[j] = c;
                }
                if (miss < best_miss) best_miss = miss;
                if (miss == 0) {
                    O = exO;
                    cur_e = 0;
                    continue;
                }
            }

            double temp = T0 * pow(T1 / T0, (double)step / steps);
            if ((rng() % 10) < 4) {
                // Flip O[j] bit t
                int j = rng() % m;
                int t = rng() % k;
                u128 cur = P.targets[j];
                uint32_t om = O[j];
                while (om) { int b = __builtin_ctz(om); om &= om - 1; cur ^= G[b]; }
                int de = pop128(cur ^ G[t]) - pop128(cur);
                if (de <= 0 || exp(-de / temp) > (double)(rng() % 1000000) / 1000000.0) {
                    O[j] ^= (1u << t);
                    cur_e += de;
                }
            } else {
                // Mutate U[t] or V[t]
                int t = rng() % k;
                bool is_u = (rng() & 1);
                int bit = bilinear ? (is_u ? (rng() % split) : (split + (rng() % (P.n - split)))) : (rng() % P.n);
                uint16_t old_uv = is_u ? U[t] : V[t];
                uint16_t new_uv = old_uv ^ (1u << bit);
                u128 newG = is_u ? wedge_pack(P.n, new_uv, V[t]) : wedge_pack(P.n, U[t], new_uv);
                u128 diffG = G[t] ^ newG;
                int de = 0;
                for (int j = 0; j < m; j++) if ((O[j] >> t) & 1) {
                    u128 cur = P.targets[j];
                    uint32_t om = O[j];
                    while (om) { int b = __builtin_ctz(om); om &= om - 1; cur ^= G[b]; }
                    de += pop128(cur ^ diffG) - pop128(cur);
                }
                if (de <= 0 || exp(-de / temp) > (double)(rng() % 1000000) / 1000000.0) {
                    if (is_u) U[t] = new_uv; else V[t] = new_uv;
                    G[t] = newG;
                    cur_e += de;
                }
            }
        }
    }
    cout << "  [" << P.name << " (" << (bilinear ? "bilinear" : "qMC") << ") k=" << k
         << "] not solved (best_err=" << best_err << ", best_miss=" << best_miss << "/" << m << ")" << endl;
    return false;
}

int main() {
    // 1. TruncMul_4 (n=8, m=4; proved qMC>=8!)
    {
        QMCProblem P{"TruncMul_4", 8, {
            pairs_pack(8, {{0,4}}),
            pairs_pack(8, {{0,5},{1,4}}),
            pairs_pack(8, {{0,6},{1,5},{2,4}}),
            pairs_pack(8, {{0,7},{1,6},{2,5},{3,4}})
        }};
        cout << "=== TruncMul_4 (= CycMul_4, proved qMC>=8) ===" << endl;
        search_qmc(P, 8, 40, 150000, 101, true, 4);
        search_qmc(P, 8, 40, 150000, 102, false);
    }

    // 2. F2MM_{2,3,2} (n=12, m=4; bilinear R=11, transpose <2,2,3> has qMC=10!)
    {
        vector<u128> ts;
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < 2; j++) {
                vector<pair<int,int>> ps;
                for (int r = 0; r < 3; r++) ps.push_back({3*i+r, 6+2*r+j});
                ts.push_back(pairs_pack(12, ps));
            }
        QMCProblem P{"F2MM_{2,3,2}", 12, ts};
        cout << "=== F2MM_{2,3,2} (bilinear R=11, <2,2,3> has MC=10) ===" << endl;
        search_qmc(P, 11, 20, 200000, 201, false);
        search_qmc(P, 10, 60, 250000, 202, false);
        search_qmc(P, 9,  40, 250000, 203, false);
    }

    // 3. Sq_3 (3x3 A^2: n=9, m=8 independent!)
    {
        vector<u128> ts;
        for (int i = 0; i < 3; i++)
            for (int j = 0; j < 3; j++) {
                if (i == 2 && j == 2) continue;
                vector<pair<int,int>> ps;
                for (int k = 0; k < 3; k++) if (3*i+k != 3*k+j) ps.push_back({3*i+k, 3*k+j});
                ts.push_back(pairs_pack(9, ps));
            }
        QMCProblem P{"Sq_3", 9, ts};
        cout << "=== Sq_3 (3x3 A^2, naive=15, dim=8) ===" << endl;
        for (int k : {13, 12, 11, 10}) search_qmc(P, k, 30, 200000, 300 + k, false);
    }

    // 4. Adj_3 (3x3 adjugate: n=9, m=9!)
    {
        vector<u128> ts;
        for (int i = 0; i < 3; i++) {
            vector<int> rows; for (int r = 0; r < 3; r++) if (r != i) rows.push_back(r);
            for (int j = 0; j < 3; j++) {
                vector<int> cols; for (int c = 0; c < 3; c++) if (c != j) cols.push_back(c);
                ts.push_back(pairs_pack(9, {{3*rows[0]+cols[0], 3*rows[1]+cols[1]}, {3*rows[0]+cols[1], 3*rows[1]+cols[0]}}));
            }
        }
        QMCProblem P{"Adj_3", 9, ts};
        cout << "=== Adj_3 (3x3 adjugate, naive=18, 3xCross_3=15, dim=9) ===" << endl;
        for (int k : {14, 13, 12, 11}) search_qmc(P, k, 30, 200000, 400 + k, false);
    }

    return 0;
}
