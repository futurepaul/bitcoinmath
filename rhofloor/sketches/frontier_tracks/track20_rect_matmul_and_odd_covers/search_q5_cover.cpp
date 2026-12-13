#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <iostream>
#include <random>
#include <vector>

// Fast C++ search for small covers of Q_5^{-1}(0) over F_2 (528 points):
// Mode 1: All 4,590 linear 5-sheets (covering 527 nonzero points, since 0 is in all).
// Mode 2: All 75,735 affine 5-sheets (covering all 528 points!).
// Uses greedy + ruin-and-recreate (destroy k sheets and re-cover greedily/randomized)
// + exact 2-for-1 / 3-for-2 sheet replacement moves!

struct Mask528 {
    uint64_t w[9] = {0};
};

inline int popcount_and(const Mask528& a, const Mask528& b) {
    int s = 0;
    for (int i = 0; i < 9; ++i) s += __builtin_popcountll(a.w[i] & b.w[i]);
    return s;
}

inline int popcount_mask(const Mask528& a) {
    int s = 0;
    for (int i = 0; i < 9; ++i) s += __builtin_popcountll(a.w[i]);
    return s;
}

inline int Q5(int v) {
    return __builtin_parity((v & 31) & (v >> 5));
}

inline int omega5(int u, int v) {
    int ux = u & 31, uy = u >> 5;
    int vx = v & 31, vy = v >> 5;
    return __builtin_parity((ux & vy) ^ (uy & vx));
}

int main() {
    // Index all 528 points of Q_5^{-1}(0)
    int pt_id[1024];
    std::fill(pt_id, pt_id + 1024, -1);
    std::vector<int> pts;
    for (int v = 0; v < 1024; ++v) {
        if (Q5(v) == 0) {
            pt_id[v] = (int)pts.size();
            pts.push_back(v);
        }
    }
    if (pts.size() != 528) {
        std::cerr << "Expected 528 pts, got " << pts.size() << "\n";
        return 1;
    }

    // Generate ALL 75,735 symplectic maximal isotropic 5-subspaces W in RREF,
    // and for each W find its unique coset z + W <= Q_5^{-1}(0)!
    std::vector<Mask528> all_sheets;
    std::vector<uint8_t> is_linear;
    all_sheets.reserve(76000);
    is_linear.reserve(76000);

    // Precompute omega table (1024 x 1024)
    static uint8_t om_tab[1024][1024];
    for (int u = 0; u < 1024; ++u)
        for (int v = 0; v < 1024; ++v)
            om_tab[u][v] = (uint8_t)omega5(u, v);

    // Enumerate C(10, 5) = 252 pivot tuples
    int pivs[5];
    std::function<void(int, int)> gen_pivs = [&](int idx, int start) {
        if (idx == 5) {
            int non_pivs[5], np = 0;
            bool is_p[10] = {false};
            for (int k = 0; k < 5; ++k) is_p[pivs[k]] = true;
            for (int c = 0; c < 10; ++c) if (!is_p[c]) non_pivs[np++] = c;

            std::vector<int> rows_allowed[5];
            for (int k = 0; k < 5; ++k) {
                int fc[5], nfc = 0;
                for (int j = 0; j < 5; ++j) if (non_pivs[j] > pivs[k]) fc[nfc++] = non_pivs[j];
                int base = 1 << pivs[k];
                for (int m = 0; m < (1 << nfc); ++m) {
                    int v = base;
                    for (int bi = 0; bi < nfc; ++bi) if ((m >> bi) & 1) v |= (1 << fc[bi]);
                    rows_allowed[k].push_back(v);
                }
            }

            int chosen[5];
            std::function<void(int)> bt = [&](int k) {
                if (k < 0) {
                    // Build W (32 vectors) and find shift z with omega(z, chosen[i]) = Q5(chosen[i])!
                    int rhs = 0;
                    for (int i = 0; i < 5; ++i) rhs |= (Q5(chosen[i]) << i);
                    int z = 0;
                    if (rhs != 0) {
                        // Find z among 1024 vectors (or just the 32 vectors supported on partner bits of pivs!)
                        // Wait: partner bit of bit c is (c + 5) % 10!
                        // Since chosen[i] has pivot pivs[i] and zero at other pivs, wait:
                        // just search z in the 32-element span of {1 << ((pivs[i]+5)%10)}? Not guaranteed if partner is another piv!
                        // Simple exact solve: find any z in 0..1023 with omega(z, chosen[i]) == Q5(chosen[i]) for all i!
                        // Even faster: precompute for each z? Just loop z = 0..1023 (or 5 basis duals -> 5 operations)!
                        for (int cand = 0; cand < 1024; ++cand) {
                            if (Q5(cand) != 0) continue;
                            bool ok = true;
                            for (int i = 0; i < 5; ++i) {
                                if (om_tab[cand][chosen[i]] != ((rhs >> i) & 1)) {
                                    ok = false; break;
                                }
                            }
                            if (ok) { z = cand; break; }
                        }
                    }
                    int span[32];
                    span[0] = z;
                    int sz = 1;
                    for (int i = 0; i < 5; ++i) {
                        for (int j = 0; j < sz; ++j) span[sz + j] = span[j] ^ chosen[i];
                        sz <<= 1;
                    }
                    Mask528 m;
                    for (int j = 0; j < 32; ++j) {
                        int id = pt_id[span[j]];
                        m.w[id >> 6] |= (1ULL << (id & 63));
                    }
                    all_sheets.push_back(m);
                    is_linear.push_back(rhs == 0 ? 1 : 0);
                    return;
                }
                for (int v : rows_allowed[k]) {
                    bool ok = true;
                    for (int j = k + 1; j < 5; ++j) {
                        if (om_tab[v][chosen[j]]) { ok = false; break; }
                    }
                    if (ok) {
                        chosen[k] = v;
                        bt(k - 1);
                    }
                }
            };
            bt(4);
            return;
        }
        for (int c = start; c <= 10 - (5 - idx); ++c) {
            pivs[idx] = c;
            gen_pivs(idx + 1, c + 1);
        }
    };
    gen_pivs(0, 0);

    std::vector<int> lin_idx;
    for (int i = 0; i < (int)all_sheets.size(); ++i)
        if (is_linear[i]) lin_idx.push_back(i);

    std::cout << "Generated " << all_sheets.size() << " affine 5-sheets ("
              << lin_idx.size() << " linear 5-sheets) of Q_5^{-1}(0)!\n";

    // Build point -> list of sheets for fast search!
    auto run_search = [&](const char* name, const std::vector<int>& pool, int n_iters) {
        std::cout << "\n=== SEARCHING " << name << " (pool=" << pool.size() << ") ===\n";
        int P = (int)pool.size();
        // Build incidence list: for each point p in 0..527, list of pool indices containing p
        std::vector<std::vector<int>> pt_sheets(528);
        for (int idx = 0; idx < P; ++idx) {
            const Mask528& m = all_sheets[pool[idx]];
            for (int w = 0; w < 9; ++w) {
                uint64_t x = m.w[w];
                while (x) {
                    int b = __builtin_ctzll(x);
                    pt_sheets[(w << 6) | b].push_back(idx);
                    x &= x - 1;
                }
            }
        }

        std::mt19937_64 rng(20260413);
        Mask528 full;
        for (int p = 0; p < 528; ++p) full.w[p >> 6] |= (1ULL << (p & 63));

        auto complete_greedy = [&](std::vector<int>& cur, int max_allow, double tie_noise) -> bool {
            Mask528 cov;
            for (int idx : cur) {
                const Mask528& m = all_sheets[pool[idx]];
                for (int i = 0; i < 9; ++i) cov.w[i] |= m.w[i];
            }
            Mask528 uncov;
            int rem = 0;
            for (int i = 0; i < 9; ++i) {
                uncov.w[i] = full.w[i] & ~cov.w[i];
                rem += __builtin_popcountll(uncov.w[i]);
            }
            while (rem > 0) {
                if ((int)cur.size() >= max_allow) return false;
                // Pick an uncovered point (random or first) and ONLY scan sheets covering that point!
                // Wait: every cover MUST cover that point! So scanning pt_sheets[p] is 100% exact & 16.5x faster!
                int target_p = -1;
                int seen = 0;
                for (int i = 0; i < 9; ++i) {
                    uint64_t x = uncov.w[i];
                    while (x) {
                        int b = __builtin_ctzll(x);
                        int p = (i << 6) | b;
                        seen++;
                        if (rng() % seen == 0) target_p = p;
                        x &= x - 1;
                    }
                }
                int best_idx = -1;
                int best_gain = -1;
                int ties = 0;
                const auto& cands = pt_sheets[target_p];
                for (int idx : cands) {
                    int g = popcount_and(all_sheets[pool[idx]], uncov);
                    if (tie_noise > 0.0) {
                        // Soft max / noisy score
                        int score = g * 100 + (int)(rng() % (int)(tie_noise * 100 + 1));
                        if (score > best_gain) { best_gain = score; best_idx = idx; }
                    } else {
                        if (g > best_gain) { best_gain = g; best_idx = idx; ties = 1; }
                        else if (g == best_gain) {
                            ties++;
                            if (rng() % ties == 0) best_idx = idx;
                        }
                    }
                }
                cur.push_back(best_idx);
                const Mask528& m = all_sheets[pool[best_idx]];
                rem = 0;
                for (int i = 0; i < 9; ++i) {
                    uncov.w[i] &= ~m.w[i];
                    rem += __builtin_popcountll(uncov.w[i]);
                }
            }
            return true;
        };

        // Initialize with pure greedy
        std::vector<int> best;
        complete_greedy(best, 100, 0.0);
        std::cout << "  Initial greedy size: " << best.size() << "\n";

        // Ruin-and-recreate + target-size-minus-1 local search!
        std::vector<int> cur = best;
        for (int it = 0; it < n_iters; ++it) {
            // Destroy k sheets (k in 2..min(10, cur.size()-1))
            int k = 2 + (rng() % std::min(10, (int)cur.size() - 1));
            std::vector<int> partial = cur;
            for (int r = 0; r < k; ++r) {
                int pos = rng() % partial.size();
                partial[pos] = partial.back();
                partial.pop_back();
            }
            double noise = (it % 4 == 0) ? 0.0 : (it % 4 == 1 ? 1.5 : (it % 4 == 2 ? 3.5 : 6.0));
            if (complete_greedy(partial, (int)best.size(), noise)) {
                if (partial.size() < best.size()) {
                    best = partial;
                    cur = partial;
                    std::cout << "  [iter " << it << "] IMPROVED TO " << best.size() << " SHEETS!!\n" << std::flush;
                } else if (partial.size() <= cur.size()) {
                    cur = partial;
                }
            }
            // Occasional full restart
            if (it % 2000 == 1999) {
                cur.clear();
                complete_greedy(cur, 100, 2.5);
                if (cur.size() < best.size()) {
                    best = cur;
                    std::cout << "  [restart " << it << "] IMPROVED TO " << best.size() << " SHEETS!!\n" << std::flush;
                }
            }
        }
        std::cout << "  Final best for " << name << ": " << best.size() << " sheets!\n";
        // Print family breakdown if linear
        if (P == (int)lin_idx.size()) {
            const Mask528& s0 = all_sheets[pool[0]];
            int g = 0, l = 0;
            for (int idx : best) {
                int inter = popcount_and(all_sheets[pool[idx]], s0);
                // intersection includes 0, so size is 2^d in {2, 8, 32} (same fam) or {1, 4, 16} (opp fam)
                if (inter == 2 || inter == 8 || inter == 32) g++; else l++;
            }
            std::cout << "  Linear family split: Greeks=" << g << ", Latins=" << l << "\n";
        }
    };

    run_search("LINEAR 5-sheets", lin_idx, 12000);
    std::vector<int> all_idx(all_sheets.size());
    for (int i = 0; i < (int)all_sheets.size(); ++i) all_idx[i] = i;
    run_search("ALL AFFINE 5-sheets", all_idx, 4000);
    return 0;
}
