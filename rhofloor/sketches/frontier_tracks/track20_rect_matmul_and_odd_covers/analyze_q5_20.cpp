#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <random>
#include <vector>

// Print exact 20-sheet linear cover of Q_5^{-1}(0), analyze its geometry (Greeks/Latins,
// intersection dimensions, point multiplicities, common subspaces), AND push k = 19, 18
// with deeper WalkSAT on BOTH linear and affine 5-sheets!

inline int Q5(int v) { return __builtin_parity((v & 31) & (v >> 5)); }
inline int omega5(int u, int v) {
    return __builtin_parity(((u & 31) & (v >> 5)) ^ ((u >> 5) & (v & 31)));
}

int main() {
    int pt_id[1024];
    std::fill(pt_id, pt_id + 1024, -1);
    std::vector<int> pts;
    for (int v = 0; v < 1024; ++v) {
        if (Q5(v) == 0) {
            pt_id[v] = (int)pts.size();
            pts.push_back(v);
        }
    }

    static uint8_t om_tab[1024][1024];
    for (int u = 0; u < 1024; ++u)
        for (int v = 0; v < 1024; ++v)
            om_tab[u][v] = (uint8_t)omega5(u, v);

    std::vector<std::array<uint16_t, 32>> sheet_pts;
    std::vector<std::array<int, 5>> sheet_basis;
    std::vector<int> sheet_shift;
    std::vector<uint8_t> is_linear;
    sheet_pts.reserve(76000);
    sheet_basis.reserve(76000);
    sheet_shift.reserve(76000);
    is_linear.reserve(76000);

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
                    int rhs = 0;
                    for (int i = 0; i < 5; ++i) rhs |= (Q5(chosen[i]) << i);
                    int z = 0;
                    if (rhs != 0) {
                        for (int cand = 0; cand < 1024; ++cand) {
                            if (Q5(cand) != 0) continue;
                            bool ok = true;
                            for (int i = 0; i < 5; ++i)
                                if (om_tab[cand][chosen[i]] != ((rhs >> i) & 1)) { ok = false; break; }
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
                    std::array<uint16_t, 32> arr;
                    for (int j = 0; j < 32; ++j) arr[j] = (uint16_t)pt_id[span[j]];
                    sheet_pts.push_back(arr);
                    sheet_basis.push_back({chosen[0], chosen[1], chosen[2], chosen[3], chosen[4]});
                    sheet_shift.push_back(z);
                    is_linear.push_back(rhs == 0 ? 1 : 0);
                    return;
                }
                for (int v : rows_allowed[k]) {
                    bool ok = true;
                    for (int j = k + 1; j < 5; ++j)
                        if (om_tab[v][chosen[j]]) { ok = false; break; }
                    if (ok) { chosen[k] = v; bt(k - 1); }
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

    std::vector<int> lin_idx, all_idx;
    for (int i = 0; i < (int)sheet_pts.size(); ++i) {
        all_idx.push_back(i);
        if (is_linear[i]) lin_idx.push_back(i);
    }

    // Helper: compute intersection size of two sheets
    auto inter_sz = [&](int id1, int id2) {
        int c = 0;
        for (uint16_t p : sheet_pts[id1])
            for (uint16_t q : sheet_pts[id2])
                if (p == q) { c++; break; }
        return c;
    };

    auto search_fixed_k = [&](const char* label, const std::vector<int>& pool, int target_k, int steps, int restarts) -> std::vector<int> {
        int P = (int)pool.size();
        std::vector<std::vector<int>> pt_sheets(528);
        for (int i = 0; i < P; ++i)
            for (uint16_t p : sheet_pts[pool[i]]) pt_sheets[p].push_back(i);
        std::mt19937_64 rng(987654321ULL + target_k * 1009ULL + P);
        int global_best_uncov = 999;

        for (int r = 0; r < restarts; ++r) {
            std::vector<int> cur(target_k);
            int cnt[528] = {0};
            std::vector<uint8_t> in_cur(P, 0);
            for (int t = 0; t < target_k; ++t) {
                std::vector<int> uncov_pts;
                for (int p = 0; p < 528; ++p) if (cnt[p] == 0) uncov_pts.push_back(p);
                int pick = -1;
                if (uncov_pts.empty()) {
                    do { pick = rng() % P; } while (in_cur[pick]);
                } else {
                    int tp = uncov_pts[rng() % uncov_pts.size()];
                    const auto& cands = pt_sheets[tp];
                    int best_g = -1;
                    for (int trial = 0; trial < std::min((int)cands.size(), 120); ++trial) {
                        int c = cands[(trial < 60 && (int)cands.size() <= 120) ? trial : (rng() % cands.size())];
                        if (in_cur[c]) continue;
                        int g = 0;
                        for (uint16_t p : sheet_pts[pool[c]]) if (cnt[p] == 0) g++;
                        if (g > best_g) { best_g = g; pick = c; }
                    }
                    if (pick < 0) do { pick = rng() % P; } while (in_cur[pick]);
                }
                cur[t] = pick;
                in_cur[pick] = 1;
                for (uint16_t p : sheet_pts[pool[pick]]) cnt[p]++;
            }

            int uncov = 0;
            for (int p = 0; p < 528; ++p) if (cnt[p] == 0) uncov++;
            std::vector<int> tabu(P, 0);

            for (int step = 1; step <= steps; ++step) {
                if (uncov < global_best_uncov) {
                    global_best_uncov = uncov;
                    if (uncov == 0) {
                        std::cout << "  *** FOUND " << label << " COVER OF SIZE " << target_k << " (r=" << r << ", step=" << step << ")!! ***\n";
                        std::vector<int> res;
                        for (int idx : cur) res.push_back(pool[idx]);
                        return res;
                    }
                }
                int uniq[64];
                for (int i = 0; i < target_k; ++i) {
                    int u = 0;
                    for (uint16_t p : sheet_pts[pool[cur[i]]]) if (cnt[p] == 1) u++;
                    uniq[i] = u;
                }
                int out_pos = -1;
                if (rng() % 5 != 0) {
                    int best_sc = 9999;
                    for (int i = 0; i < target_k; ++i) {
                        int sc = uniq[i] * 4 + (rng() % 5);
                        if (sc < best_sc) { best_sc = sc; out_pos = i; }
                    }
                } else {
                    out_pos = rng() % target_k;
                }
                int out_s = cur[out_pos];
                for (uint16_t p : sheet_pts[pool[out_s]]) {
                    cnt[p]--;
                    if (cnt[p] == 0) uncov++;
                }
                in_cur[out_s] = 0;

                int uncov_list[528], nu = 0;
                for (int p = 0; p < 528; ++p) if (cnt[p] == 0) uncov_list[nu++] = p;
                int tp = uncov_list[rng() % nu];
                const auto& cands = pt_sheets[tp];

                int best_in = -1, best_gain = -1, ties = 0;
                int lim = (int)cands.size();
                int step_stride = (lim <= 300) ? 1 : (lim / 250);
                int offset = rng() % step_stride;
                for (int j = offset; j < lim; j += step_stride) {
                    int c = cands[j];
                    if (in_cur[c]) continue;
                    if (tabu[c] > step && rng() % 20 != 0) continue;
                    int g = 0;
                    for (uint16_t p : sheet_pts[pool[c]]) if (cnt[p] == 0) g++;
                    if (g > best_gain) { best_gain = g; best_in = c; ties = 1; }
                    else if (g == best_gain) {
                        ties++;
                        if (rng() % ties == 0) best_in = c;
                    }
                }
                if (best_in < 0) best_in = out_s;
                cur[out_pos] = best_in;
                in_cur[best_in] = 1;
                for (uint16_t p : sheet_pts[pool[best_in]]) {
                    if (cnt[p] == 0) uncov--;
                    cnt[p]++;
                }
                tabu[out_s] = step + 10 + (rng() % 15);
            }
        }
        std::cout << "  [" << label << "] k=" << target_k << ": min uncovered = " << global_best_uncov << "\n" << std::flush;
        return {};
    };

    auto cov20 = search_fixed_k("LINEAR", lin_idx, 20, 20000, 15);
    if (!cov20.empty()) {
        // Analyze cov20!
        int ref = lin_idx[0];
        std::vector<int> G, L;
        for (int s : cov20) {
            int ic = inter_sz(s, ref);
            if (ic == 2 || ic == 8 || ic == 32) G.push_back(s);
            else L.push_back(s);
        }
        std::cout << "\n=== ANATOMY OF THE 20-SHEET LINEAR COVER OF Q_5^{-1}(0) ===\n";
        std::cout << "  Greeks: " << G.size() << ", Latins: " << L.size() << "\n";
        std::map<int, int> gg_hist, ll_hist, gl_hist;
        for (size_t i = 0; i < G.size(); ++i)
            for (size_t j = i + 1; j < G.size(); ++j) gg_hist[inter_sz(G[i], G[j])]++;
        for (size_t i = 0; i < L.size(); ++i)
            for (size_t j = i + 1; j < L.size(); ++j) ll_hist[inter_sz(L[i], L[j])]++;
        for (int g : G) for (int l : L) gl_hist[inter_sz(g, l)]++;
        std::cout << "  G-G intersection sizes (incl 0):";
        for (auto [k, v] : gg_hist) std::cout << " " << k << ":" << v;
        std::cout << "\n  L-L intersection sizes (incl 0):";
        for (auto [k, v] : ll_hist) std::cout << " " << k << ":" << v;
        std::cout << "\n  G-L intersection sizes (incl 0):";
        for (auto [k, v] : gl_hist) std::cout << " " << k << ":" << v;
        std::cout << "\n";

        // Point multiplicity histogram!
        int cnt[528] = {0};
        for (int s : cov20) for (uint16_t p : sheet_pts[s]) cnt[p]++;
        std::map<int, int> mult_hist;
        for (int p = 1; p < 528; ++p) mult_hist[cnt[p]]++;
        std::cout << "  Nonzero point multiplicity histogram:";
        for (auto [k, v] : mult_hist) std::cout << " m=" << k << ":" << v;
        std::cout << "\n";

        // Print high-multiplicity points!
        std::cout << "  Highest-multiplicity nonzero points (m >= 4):\n";
        for (int p = 1; p < 528; ++p) {
            if (cnt[p] >= 4) {
                int v = pts[p];
                std::cout << "    v=0x" << std::hex << v << std::dec << " (x=" << (v & 31) << ", y=" << (v >> 5) << "): mult=" << cnt[p] << "\n";
            }
        }

        // Print bases of all 20 sheets!
        std::cout << "  Greeks (" << G.size() << "):\n";
        for (int s : G) {
            std::cout << "   ";
            for (int b : sheet_basis[s]) std::cout << " " << b;
            std::cout << "\n";
        }
        std::cout << "  Latins (" << L.size() << "):\n";
        for (int s : L) {
            std::cout << "   ";
            for (int b : sheet_basis[s]) std::cout << " " << b;
            std::cout << "\n";
        }
    }

    // Push HARDER on k = 19 (linear AND affine!)
    std::cout << "\n=== PUSHING HARDER ON k = 19 ===\n";
    search_fixed_k("LINEAR", lin_idx, 19, 60000, 25);
    search_fixed_k("AFFINE", all_idx, 19, 25000, 10);
    return 0;
}
