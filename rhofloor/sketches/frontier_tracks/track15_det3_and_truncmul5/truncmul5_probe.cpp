#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
using namespace std;

// Fast probe of Target B: TruncMul_5 = F_2[t]/(t^5) (10 inputs -> 5 outputs, c_k = sum_{i+j=k} a_i b_j)
// 1. Exact polar-rank spectrum of all 31 nonzero linear combinations!
// 2. Fast 32-core SA over rank-2 wedges (depth-1 qMC) to find minimal depth-1 circuits (testing k = 12, 11, 10!)
// 3. Fast 32-core SA over unrestricted circuits (testing whether nonlinear reuse beats qMC at d = 5!)

static inline int gf2_rank10(const uint16_t M[10]) {
    uint16_t r[10];
    memcpy(r, M, sizeof(r));
    int rk = 0;
    for (int col = 0; col < 10; col++) {
        int piv = -1;
        for (int i = rk; i < 10; i++) if ((r[i] >> col) & 1) { piv = i; break; }
        if (piv == -1) continue;
        swap(r[rk], r[piv]);
        for (int i = 0; i < 10; i++) if (i != rk && ((r[i] >> col) & 1)) r[i] ^= r[rk];
        rk++;
    }
    return rk;
}

// Represent a 10x10 alternating matrix as 45-bit uint64_t
static inline uint64_t pack_alt10(const uint16_t M[10]) {
    uint64_t v = 0; int idx = 0;
    for (int i = 0; i < 10; i++)
        for (int j = i + 1; j < 10; j++, idx++)
            if ((M[i] >> j) & 1) v |= (1ULL << idx);
    return v;
}

static inline uint64_t wedge10(int u, int v) {
    uint64_t w = 0; int idx = 0;
    for (int i = 0; i < 10; i++) {
        int ui = (u >> i) & 1, vi = (v >> i) & 1;
        for (int j = i + 1; j < 10; j++, idx++) {
            if ((ui & ((v >> j) & 1)) ^ (vi & ((u >> j) & 1))) w |= (1ULL << idx);
        }
    }
    return w;
}

// Compute distance (number of target vectors NOT in span(wedges), or total Hamming residual)
// Better: Gaussian elimination of wedges into RREF basis, then count total bits of target projections mod basis!
// Wait: even smoother energy for Lambda^2 SA:
// Compute basis of wedges (size <= k), reduce each of the 5 targets mod basis ->
// Energy = 10 * (# nonzero reduced targets) + sum of popcounts of reduced targets!
// Wait: even better! Minimize dim(span(wedges U targets)) - dim(span(wedges))? That's discrete 0..5!
// Using popcount of reduced targets gives smooth gradient from ~100 down to 0!
// Let's use: energy = 8 * (codim of target in span(wedges)) + min_Hamming_dist(targets, span(wedges))
// Actually: reduce each target[r] by RREF basis of wedges (sorted by pivot bit):
// Wait: popcount of RREF remainder depends on pivot order, which is fine — even better:
// For each of the 5 targets, reduce by basis AND count #nonzero remainders (primary) + popcount (secondary)!
struct Basis45 {
    uint64_t b[45];
    int sz;
    void clear() { sz = 0; }
    bool insert(uint64_t x) {
        for (int i = 0; i < sz; i++) {
            uint64_t p = b[i];
            if ((x ^ p) < x) x ^= p;
        }
        if (!x) return false;
        b[sz++] = x;
        // Keep sorted descending so greedy reduction is canonical RREF-like
        for (int i = sz - 1; i > 0 && b[i] > b[i - 1]; i--) swap(b[i], b[i - 1]);
        return true;
    }
    uint64_t reduce(uint64_t x) const {
        for (int i = 0; i < sz; i++) {
            if ((x ^ b[i]) < x) x ^= b[i];
        }
        return x;
    }
};

string fmt_vec10(int m) {
    const char* names[10] = {"a0","a1","a2","a3","a4","b0","b1","b2","b3","b4"};
    string s;
    for (int i = 0; i < 10; i++) if ((m >> i) & 1) {
        if (!s.empty()) s += "+";
        s += names[i];
    }
    return s.empty() ? "0" : s;
}

bool hunt_qmc_trunc5(const uint64_t target[5], int k, bool bilinear_only, int restarts, int steps, uint64_t seed) {
    atomic<bool> found{false};
    int best_missing = 99;
    string sol_str;

    #pragma omp parallel for schedule(dynamic, 1)
    for (int rep = 0; rep < restarts; rep++) {
        if (found.load(memory_order_relaxed)) continue;
        mt19937_64 rng(seed + rep * 1000003ULL);
        int U[20], V[20];
        uint64_t W[20];
        for (int i = 0; i < k; i++) {
            if (bilinear_only) {
                U[i] = 1 + (rng() % 31);
                V[i] = (1 + (rng() % 31)) << 5;
            } else {
                U[i] = 1 + (rng() % 1023);
                V[i] = 1 + (rng() % 1023);
            }
            W[i] = wedge10(U[i], V[i]);
        }

        auto eval = [&](int& missing_dim) -> int {
            Basis45 B; B.clear();
            for (int i = 0; i < k; i++) B.insert(W[i]);
            Basis45 B2 = B;
            int pop_sum = 0;
            for (int t = 0; t < 5; t++) {
                uint64_t rem = B.reduce(target[t]);
                pop_sum += __builtin_popcountll(rem);
                B2.insert(target[t]);
            }
            missing_dim = B2.sz - B.sz;
            if (missing_dim == 0) return 0;
            return missing_dim * 20 + pop_sum;
        };

        int cur_miss = 5;
        int cur_e = eval(cur_miss);
        int local_best_miss = cur_miss;
        double T0 = 12.0, T1 = 0.15;

        for (int step = 0; step < steps; step++) {
            if ((step & 2047) == 0 && found.load(memory_order_relaxed)) break;
            if (cur_miss == 0) {
                bool exp = false;
                if (found.compare_exchange_strong(exp, true)) {
                    ostringstream oss;
                    oss << "  *** EUREKA!! Found " << (bilinear_only ? "BILINEAR" : "DEPTH-1 qMC")
                        << " circuit for TruncMul_5 with k=" << k << " ANDs! (rep=" << rep << " step=" << step << ") ***\n";
                    for (int i = 0; i < k; i++)
                        oss << "    m" << i << " = (" << fmt_vec10(U[i]) << ") * (" << fmt_vec10(V[i]) << ")\n";
                    // Solve linear combinations for c0..c4
                    // Express each target[t] as XOR of W[i] using Gauss elimination over F_2!
                    vector<pair<uint64_t, uint32_t>> rows;
                    for (int i = 0; i < k; i++) {
                        uint64_t x = W[i];
                        uint32_t mask = 1u << i;
                        for (auto& [bx, bm] : rows) {
                            if ((x ^ bx) < x) { x ^= bx; mask ^= bm; }
                        }
                        if (x) {
                            rows.push_back({x, mask});
                            for (int j = (int)rows.size() - 1; j > 0 && rows[j].first > rows[j-1].first; j--)
                                swap(rows[j], rows[j-1]);
                        }
                    }
                    for (int t = 0; t < 5; t++) {
                        uint64_t x = target[t];
                        uint32_t mask = 0;
                        for (auto& [bx, bm] : rows) {
                            if ((x ^ bx) < x) { x ^= bx; mask ^= bm; }
                        }
                        assert(x == 0);
                        oss << "    c" << t << " =";
                        for (int i = 0; i < k; i++) if ((mask >> i) & 1) oss << " m" << i;
                        oss << "\n";
                    }
                    sol_str = oss.str();
                }
                break;
            }
            if (cur_miss < local_best_miss) local_best_miss = cur_miss;
            double temp = T0 * pow(T1 / T0, (double)step / steps);
            int idx = rng() % k;
            int oldU = U[idx], oldV = V[idx];
            uint64_t oldW = W[idx];

            if (bilinear_only) {
                if (rng() & 1) U[idx] ^= (1 << (rng() % 5));
                else V[idx] ^= (1 << (5 + rng() % 5));
            } else {
                if (rng() & 1) U[idx] ^= (1 << (rng() % 10));
                else V[idx] ^= (1 << (rng() % 10));
            }
            W[idx] = wedge10(U[idx], V[idx]);
            int nm = 5;
            int ne = eval(nm);
            int de = ne - cur_e;
            if (de <= 0 || exp(-de / temp) > (double)(rng() % 1000000) / 1000000.0) {
                cur_e = ne; cur_miss = nm;
            } else {
                U[idx] = oldU; V[idx] = oldV; W[idx] = oldW;
            }
        }
        #pragma omp critical
        {
            if (local_best_miss < best_missing) best_missing = local_best_miss;
        }
    }
    if (found.load()) { cout << sol_str << flush; return true; }
    cout << "  [TruncMul_5 " << (bilinear_only ? "bilinear" : "depth1-qMC") << " k=" << k
         << "] not solved in " << restarts << " restarts (best missing_dim=" << best_missing << ")\n" << flush;
    return false;
}

int main() {
    uint16_t M[5][10] = {};
    uint64_t target[5];
    for (int c = 0; c < 5; c++) {
        for (int i = 0; i <= c; i++) {
            int j = c - i;
            M[c][i] ^= (1u << (5 + j));
            M[c][5 + j] ^= (1u << i);
        }
        target[c] = pack_alt10(M[c]);
    }
    map<int, int> hist;
    for (int mask = 1; mask < 32; mask++) {
        uint16_t C[10] = {};
        for (int c = 0; c < 5; c++) if ((mask >> c) & 1)
            for (int i = 0; i < 10; i++) C[i] ^= M[c][i];
        hist[gf2_rank10(C)]++;
    }
    cout << "=== TruncMul_5 (F_2[t]/(t^5), n=10, m=5) ===\n";
    cout << "  Polar-rank spectrum:";
    for (auto [r, cnt] : hist) cout << " rk" << r << ":" << cnt;
    cout << "\n";

    cout << "\n=== Searching Bilinear Rank R(TruncMul_5) ===\n" << flush;
    hunt_qmc_trunc5(target, 12, true, 64, 80000, 1001);
    hunt_qmc_trunc5(target, 11, true, 128, 120000, 2002);
    hunt_qmc_trunc5(target, 10, true, 256, 200000, 3003);

    cout << "\n=== Searching Commutative Depth-1 qMC(TruncMul_5) ===\n" << flush;
    hunt_qmc_trunc5(target, 11, false, 128, 150000, 4004);
    hunt_qmc_trunc5(target, 10, false, 256, 250000, 5005);

    return 0;
}
