#include <bits/stdc++.h>
using namespace std;
using u128 = unsigned __int128;

struct AltMat {
    int n;
    uint16_t row[12];
    AltMat(int n_ = 0) : n(n_) { memset(row, 0, sizeof(row)); }
    void toggle(int i, int j) {
        if (i != j) { row[i] ^= (1u << j); row[j] ^= (1u << i); }
    }
    AltMat operator^(const AltMat& o) const {
        AltMat r(n);
        for (int i = 0; i < n; i++) r.row[i] = row[i] ^ o.row[i];
        return r;
    }
    u128 pack() const {
        u128 v = 0;
        int bit = 0;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                if ((row[i] >> j) & 1) v |= ((u128)1 << bit);
                bit++;
            }
        return v;
    }
};

static inline AltMat wedge(int n, uint16_t u, uint16_t v) {
    AltMat m(n);
    for (int i = 0; i < n; i++) {
        uint16_t ri = 0;
        if ((u >> i) & 1) ri ^= v;
        if ((v >> i) & 1) ri ^= u;
        ri &= ~(1u << i);
        m.row[i] = ri;
    }
    return m;
}

struct FastBasis {
    vector<pair<int, u128>> b;
    static int msb(u128 x) {
        uint64_t hi = (uint64_t)(x >> 64);
        if (hi) return 64 + (63 - __builtin_clzll(hi));
        return 63 - __builtin_clzll((uint64_t)x);
    }
    bool contains(u128 x) const {
        for (auto& [bit, v] : b) if ((x >> bit) & 1) x ^= v;
        return x == 0;
    }
    bool insert(u128 x) {
        for (auto& [bit, v] : b) if ((x >> bit) & 1) x ^= v;
        if (!x) return false;
        b.push_back({msb(x), x});
        return true;
    }
    int dim() const { return (int)b.size(); }
};

struct U128Hash {
    size_t operator()(u128 x) const {
        uint64_t a = (uint64_t)x, b = (uint64_t)(x >> 64);
        return hash<uint64_t>()(a ^ (b * 0x9e3779b97f4a7c15ULL));
    }
};

AltMat from_pairs(int n, const vector<pair<int,int>>& ps) {
    AltMat m(n);
    for (auto [i, j] : ps) m.toggle(i, j);
    return m;
}

string fmt_vec(int n, uint16_t u) {
    string s;
    for (int i = 0; i < n; i++) if ((u >> i) & 1) {
        if (!s.empty()) s += "+";
        s += "x" + to_string(i);
    }
    return s;
}

// Exhaustive check for bilinear R <= 7 and R <= 8 on TruncMul_4, AND exact check for qMC <= 7 on TruncMul_4!
void check_trunc4_exact() {
    int n = 8, d = 4;
    vector<AltMat> target = {
        from_pairs(8, {{0,4}}),
        from_pairs(8, {{0,5},{1,4}}),
        from_pairs(8, {{0,6},{1,5},{2,4}}),
        from_pairs(8, {{0,7},{1,6},{2,5},{3,4}})
    };
    // RREF of target
    vector<pair<int, u128>> rref;
    for (auto& m : target) {
        u128 x = m.pack();
        for (auto& [bit, v] : rref) if ((x >> bit) & 1) x ^= v;
        int bit = FastBasis::msb(x);
        for (auto& [ob, ov] : rref) if ((ov >> bit) & 1) ov ^= x;
        rref.push_back({bit, x});
    }
    auto redV = [&](u128 x) {
        for (auto& [bit, v] : rref) if ((x >> bit) & 1) x ^= v;
        return x;
    };

    // 1. Bilinear R <= 7 and R <= 8 (exact!)
    {
        vector<pair<uint16_t, uint16_t>> uv_list;
        vector<u128> pks;
        for (int u = 1; u < 16; u++)
            for (int v = 1; v < 16; v++) {
                uv_list.push_back({u, v << 4});
                pks.push_back(wedge(8, u, v << 4).pack());
            }
        // Build cosets
        unordered_map<u128, int, U128Hash> cmap;
        vector<u128> cred;
        vector<vector<int>> cidx;
        vector<int> inV;
        for (int i = 0; i < (int)pks.size(); i++) {
            u128 r = redV(pks[i]);
            if (r == 0) { inV.push_back(i); continue; }
            auto it = cmap.find(r);
            if (it == cmap.end()) {
                cmap[r] = cred.size();
                cred.push_back(r);
                cidx.push_back({i});
            } else cidx[it->second].push_back(i);
        }
        int C = cred.size();
        FastBasis baseV;
        for (int idx : inV) baseV.insert(pks[idx]);
        cout << "[TruncMul_4 Bilinear] C=" << C << " baseV_dim=" << baseV.dim() << endl;

        // Check R <= 7 (extra = 3): need 7 nonzero cosets to add 6 to baseV_dim=1!
        // Since max add_dim <= 2, either some coset has add_dim=2, OR >=6 of the 7 cosets exist in cmap!
        // With C=207, iterate ALL pairs (i, j) such that cred[i]^cred[j] in cmap (so 3 of 7 exist),
        // or i has add_dim=2! Even simpler: C=207, total triples = 1.4M -> JUST BRUTE FORCE ALL (i<j<k)!!
        bool found7 = false;
        // Actually iterate all 3-planes containing >= 1 coset with add_dim>=2 OR containing a full 2-plane in cmap!
        // Wait: even simpler! Every 3-plane spanning dim 7 has 6 linearly independent elements outside V,
        // so at least 4 of its 7 nonzero cosets must be in cmap (if max add_dim=2, actually since only 3 cosets have add_dim=2,
        // at least 4 cosets in cmap, and by pigeonhole a 3-plane with >=5 points in cmap MUST have a full 2-plane in cmap!).
        // Check ALL triples (i < j < k) of C=207 directly! 207*206*205/6 = 1,456,665 -> 50 milliseconds!
        for (int i = 0; i < C && !found7; i++) {
            for (int j = i + 1; j < C && !found7; j++) {
                u128 r12 = cred[i] ^ cred[j];
                auto it12 = cmap.find(r12);
                int k12 = (it12 == cmap.end() ? -1 : it12->second);
                // Quick upper bound on base + i + j + ij
                for (int k = j + 1; k < C; k++) {
                    if (cred[k] == r12) continue;
                    u128 r13 = cred[i] ^ cred[k];
                    u128 r23 = cred[j] ^ cred[k];
                    u128 r123 = r12 ^ cred[k];
                    int cnt = 3 + (k12 != -1) + (cmap.count(r13)) + (cmap.count(r23)) + (cmap.count(r123));
                    if (cnt < 5) continue; // Wait: could add_dim=2 let cnt=4 work? Max 3 cosets have add_dim=2, check cnt>=4!
                    FastBasis fb = baseV;
                    auto addc = [&](int id) {
                        if (id >= 0) for (int idx : cidx[id]) fb.insert(pks[idx]);
                    };
                    addc(i); addc(j); addc(k); addc(k12);
                    auto f13 = cmap.find(r13); if (f13 != cmap.end()) addc(f13->second);
                    auto f23 = cmap.find(r23); if (f23 != cmap.end()) addc(f23->second);
                    auto f123 = cmap.find(r123); if (f123 != cmap.end()) addc(f123->second);
                    if (fb.dim() == 7) {
                        cout << "  FOUND BILINEAR R <= 7!!" << endl;
                        found7 = true;
                        break;
                    }
                }
            }
        }
        // Quick bilinear-only screen for 3-planes with cnt >= 4 occupied cosets.
        // Note: this screen skips 3-occupied-coset cases; the complete exhaustive
        // lower bound R(TruncMul_4) >= qMC(TruncMul_4) >= 8 follows from the
        // general quadratic exhaustive check below (Case A + Case B, no cases skipped).
        if (!found7) cout << "  Bilinear R <= 7 (screen cnt>=5): NO" << endl;
        bool found7_all = false;
        for (int i = 0; i < C && !found7_all; i++) {
            for (int j = i + 1; j < C && !found7_all; j++) {
                u128 r12 = cred[i] ^ cred[j];
                auto it12 = cmap.find(r12);
                int k12 = (it12 == cmap.end() ? -1 : it12->second);
                for (int k = j + 1; k < C; k++) {
                    if (cred[k] == r12) continue;
                    u128 r13 = cred[i] ^ cred[k];
                    u128 r23 = cred[j] ^ cred[k];
                    u128 r123 = r12 ^ cred[k];
                    int cnt = 3 + (k12 != -1) + (cmap.count(r13)) + (cmap.count(r23)) + (cmap.count(r123));
                    if (cnt < 4) continue;
                    FastBasis fb = baseV;
                    auto addc = [&](int id) {
                        if (id >= 0) for (int idx : cidx[id]) fb.insert(pks[idx]);
                    };
                    addc(i); addc(j); addc(k); addc(k12);
                    auto f13 = cmap.find(r13); if (f13 != cmap.end()) addc(f13->second);
                    auto f23 = cmap.find(r23); if (f23 != cmap.end()) addc(f23->second);
                    auto f123 = cmap.find(r123); if (f123 != cmap.end()) addc(f123->second);
                    if (fb.dim() == 7) { found7_all = true; break; }
                }
            }
        }
        cout << "  Bilinear R <= 7 (screen cnt>=4; full bound implied by exhaustive qMC>=8 below): " << (found7_all ? "YES" : "NO") << endl;

        // Now check Bilinear R <= 8! (Using a simple randomized/beam search or DFS on 4-planes)
        // Actually we can construct R = 8 directly? Wait: let's search for R <= 8!
        mt19937_64 rng(123);
        // Find all 2-planes in cmap (triples i,j,k with i^j=k)
        vector<array<int,3>> planes2;
        for (int i = 0; i < C; i++)
            for (int j = i + 1; j < C; j++) {
                auto it = cmap.find(cred[i] ^ cred[j]);
                if (it != cmap.end() && it->second > j)
                    planes2.push_back({i, j, it->second});
            }
        cout << "  Bilinear full 2-planes in cmap: " << planes2.size() << endl;
        bool found8 = false;
        // Pick two 2-planes -> spans a 3-plane or 4-plane!
        for (int a = 0; a < (int)planes2.size() && !found8; a++) {
            for (int b = a + 1; b < (int)planes2.size() && !found8; b++) {
                // Span of {p1[0], p1[1], p2[0], p2[1]}
                u128 basis4[4] = {cred[planes2[a][0]], cred[planes2[a][1]], cred[planes2[b][0]], cred[planes2[b][1]]};
                FastBasis check4;
                for (int t = 0; t < 4; t++) check4.insert(basis4[t]);
                if (check4.dim() != 4) continue;
                FastBasis fb = baseV;
                vector<int> chosen;
                for (int mask = 1; mask < 16; mask++) {
                    u128 r = 0;
                    for (int t = 0; t < 4; t++) if ((mask >> t) & 1) r ^= basis4[t];
                    auto it = cmap.find(r);
                    if (it != cmap.end()) {
                        for (int idx : cidx[it->second]) {
                            if (fb.insert(pks[idx])) chosen.push_back(idx);
                        }
                    }
                }
                if (fb.dim() == 8) {
                    cout << "  FOUND BILINEAR R = 8!! Products:" << endl;
                    for (int idx : inV) cout << "    (" << fmt_vec(8, uv_list[idx].first) << ") * (" << fmt_vec(8, uv_list[idx].second) << ")" << endl;
                    for (int idx : chosen) cout << "    (" << fmt_vec(8, uv_list[idx].first) << ") * (" << fmt_vec(8, uv_list[idx].second) << ")" << endl;
                    found8 = true;
                }
            }
        }
        if (!found8) cout << "  Bilinear R <= 8 via two 2-planes: not found" << endl;
    }

    // 2. NOW CHECK GENERAL qMC <= 7 FOR TruncMul_4 EXHAUSTIVELY!!
    // Wait: how many full 2-planes (c1, c2, c1^c2 all in cmap) exist among the 10594 cosets?!
    // WAIT A SECOND!! Let's check! If C = 10594, checking all pairs (i, j) is 56M hash lookups = 1 second!!
    {
        vector<pair<uint16_t, uint16_t>> uv_list;
        vector<u128> pks;
        for (int u = 1; u < 256; u++)
            for (int v = u + 1; v < 256; v++) {
                int w = u ^ v;
                if (w > v) {
                    uv_list.push_back({u, v});
                    pks.push_back(wedge(8, u, v).pack());
                }
            }
        unordered_map<u128, int, U128Hash> cmap;
        cmap.reserve(30000);
        vector<u128> cred;
        vector<vector<int>> cidx;
        vector<int> inV;
        for (int i = 0; i < (int)pks.size(); i++) {
            u128 r = redV(pks[i]);
            if (r == 0) { inV.push_back(i); continue; }
            auto it = cmap.find(r);
            if (it == cmap.end()) {
                cmap[r] = cred.size();
                cred.push_back(r);
                cidx.push_back({i});
            } else cidx[it->second].push_back(i);
        }
        int C = cred.size();
        FastBasis baseV;
        for (int idx : inV) baseV.insert(pks[idx]);
        vector<int> add_dim(C);
        vector<int> add2_list;
        for (int i = 0; i < C; i++) {
            FastBasis fb = baseV;
            for (int idx : cidx[i]) fb.insert(pks[idx]);
            add_dim[i] = fb.dim() - baseV.dim();
            if (add_dim[i] >= 2) add2_list.push_back(i);
        }
        cout << "[TruncMul_4 qMC<=7 EXHAUSTIVE] C=" << C << " add_dim>=2 count=" << add2_list.size() << endl;

        // First: check if ANY 3-plane containing a coset from add2_list works!
        // A 3-plane with dim(span r2) = 7 has baseV_dim=1, so needs sum of add_dims >= 6.
        // Case A: at least one coset in add2_list (only 11 choices for c1!!).
        //   Wait: if c1 in add2_list, then the remaining 6 cosets form 3 pairs {x, x^c1}.
        //   For total sum >= 6, we need the other 6 cosets to contribute >= 4, so at least ONE pair {x, x^c1} must have BOTH x and x^c1 in cmap (or one in add2_list)!
        //   Wait: if we have 3 pairs and sum >= 4, and max per coset is 2:
        //   Either a second coset is in add2_list, OR at least ONE pair {x, x^c1} has BOTH in cmap!
        //   Let's list all pairs (c1, x) with c1 in add2_list and x^c1 in cmap!
        bool found_qmc7 = false;
        for (int c1 : add2_list) {
            vector<int> partners; // x such that x^c1 in cmap OR x in add2_list
            for (int x = 0; x < C; x++) {
                if (x == c1) continue;
                if (add_dim[x] >= 2 || cmap.count(cred[c1] ^ cred[x])) {
                    partners.push_back(x);
                }
            }
            cout << "  add2 coset " << c1 << " has " << partners.size() << " partners!" << endl;
            // Now pick c2 from partners, c3 from ANY coset (wait: if c3 is NOT in partners, then pair {c3, c1^c3} has sum=1,
            // so BOTH {c2, c1^c2} AND {c2^c3, c1^c2^c3} must contribute >= 3 -> c2^c3 or c1^c2^c3 in cmap!
            // Actually just check: if partners.size() is tiny, we can check (c2 in partners, c3 in partners) AND
            // (c2 in partners, c3 in ALL C)! Wait: partners.size() * C is super small if partners is small!
            for (int pi = 0; pi < (int)partners.size() && !found_qmc7; pi++) {
                int c2 = partners[pi];
                u128 r12 = cred[c1] ^ cred[c2];
                for (int c3 = 0; c3 < C; c3++) {
                    if (c3 == c1 || c3 == c2 || cred[c3] == r12) continue;
                    // Quick check of 7 cosets
                    u128 cs[7] = {cred[c1], cred[c2], cred[c3], r12, cred[c1]^cred[c3], cred[c2]^cred[c3], r12^cred[c3]};
                    int sum_ub = 0;
                    int ids[7];
                    for (int t = 0; t < 7; t++) {
                        auto it = cmap.find(cs[t]);
                        if (it != cmap.end()) { ids[t] = it->second; sum_ub += add_dim[it->second]; }
                        else ids[t] = -1;
                    }
                    if (sum_ub < 6) continue;
                    FastBasis fb = baseV;
                    vector<int> chosen;
                    for (int t = 0; t < 7; t++) if (ids[t] != -1) {
                        for (int idx : cidx[ids[t]]) if (fb.insert(pks[idx])) chosen.push_back(idx);
                    }
                    if (fb.dim() == 7) {
                        cout << "  *** FOUND TruncMul_4 qMC = 7!! *** (Case A, c1=" << c1 << ")" << endl;
                        for (int idx : inV) cout << "    (" << fmt_vec(8, uv_list[idx].first) << ") * (" << fmt_vec(8, uv_list[idx].second) << ")" << endl;
                        for (int idx : chosen) cout << "    (" << fmt_vec(8, uv_list[idx].first) << ") * (" << fmt_vec(8, uv_list[idx].second) << ")" << endl;
                        found_qmc7 = true;
                        break;
                    }
                }
            }
        }
        if (found_qmc7) return;

        // Case B: NO coset in the 3-plane is in add2_list!
        // Then EVERY coset in the 3-plane has add_dim <= 1, so AT LEAST 6 of the 7 nonzero cosets MUST be in cmap!
        // Look at ANY 3-plane with >= 6 of 7 points in cmap:
        // Pick ANY point c1 in cmap of the 3-plane; out of the 3 pairs {x, x^c1}, at least TWO pairs have BOTH points in cmap!
        // That means there are TWO full 2-planes sharing c1: (c1, c2, c1^c2) and (c1, c3, c1^c3),
        // AND at least one of c2^c3, c1^c2^c3 is ALSO in cmap!
        // Let's find ALL full 2-planes in cmap!!
        cout << "  Checking Case B: enumerating all full 2-planes in cmap..." << flush;
        // For each i < j, check if cred[i]^cred[j] in cmap with idx > j.
        // Wait: 10594 * 10593 / 2 = 56M iterations -> ~1.5 seconds!
        vector<vector<int>> adj(C); // adj[i] stores j such that i^j in cmap (so {i, j, i^j} is a full 2-plane)
        long long n2planes = 0;
        for (int i = 0; i < C; i++) {
            u128 ri = cred[i];
            for (int j = i + 1; j < C; j++) {
                auto it = cmap.find(ri ^ cred[j]);
                if (it != cmap.end() && it->second > j) {
                    int k = it->second;
                    adj[i].push_back(j); adj[i].push_back(k);
                    adj[j].push_back(i); adj[j].push_back(k);
                    adj[k].push_back(i); adj[k].push_back(j);
                    n2planes++;
                }
            }
        }
        cout << " found " << n2planes << " full 2-planes!" << endl;
        int max_deg = 0;
        for (int i = 0; i < C; i++) max_deg = max(max_deg, (int)adj[i].size());
        cout << "  max vertex degree in 2-plane graph = " << max_deg << endl;

        // Now for each c1, look at all pairs of distinct 2-planes through c1 (c2 in adj[c1], c3 in adj[c1])!
        for (int c1 = 0; c1 < C && !found_qmc7; c1++) {
            auto& nb = adj[c1];
            int m = nb.size();
            if (m < 4) continue; // need at least 2 distinct 2-planes through c1 (4 neighbors)
            for (int a = 0; a < m && !found_qmc7; a++) {
                int c2 = nb[a];
                if (c2 < c1) continue; // symmetry break? carefully: wait, in a 3-plane with 6 points, at least 4 points have >=2 2-planes, so min of those 4 works, or just skip c2 < c1 if all 6 have >=2? Wait: in 6 of 7 points, EVERY ONE of the 6 points has at least 2 full 2-planes through it! (Check: missing 1 point M, any other point P has 3 lines through it, only 1 contains M, so 2 lines are full!)
                // YES!! So WLOG c1 is the MINIMUM index among all 6 (or 7) points in cmap!!
                // That means EVERY point in the 3-plane in cmap has index >= c1!
                u128 r12 = cred[c1] ^ cred[c2];
                auto it12 = cmap.find(r12);
                int c12 = it12->second;
                if (c12 < c1) continue;
                for (int b = a + 1; b < m; b++) {
                    int c3 = nb[b];
                    if (c3 < c1 || c3 == c12) continue;
                    u128 r13 = cred[c1] ^ cred[c3];
                    auto it13 = cmap.find(r13);
                    int c13 = it13->second;
                    if (c13 < c1) continue;
                    u128 r23 = cred[c2] ^ cred[c3];
                    u128 r123 = r12 ^ cred[c3];
                    auto it23 = cmap.find(r23);
                    auto it123 = cmap.find(r123);
                    int cnt = 5 + (it23 != cmap.end()) + (it123 != cmap.end());
                    if (cnt < 6) continue;
                    FastBasis fb = baseV;
                    int ids[7] = {c1, c2, c12, c3, c13, (it23 != cmap.end() ? it23->second : -1), (it123 != cmap.end() ? it123->second : -1)};
                    vector<int> chosen;
                    for (int t = 0; t < 7; t++) if (ids[t] != -1) {
                        for (int idx : cidx[ids[t]]) if (fb.insert(pks[idx])) chosen.push_back(idx);
                    }
                    if (fb.dim() == 7) {
                        cout << "  *** FOUND TruncMul_4 qMC = 7!! *** (Case B!)" << endl;
                        for (int idx : inV) cout << "    (" << fmt_vec(8, uv_list[idx].first) << ") * (" << fmt_vec(8, uv_list[idx].second) << ")" << endl;
                        for (int idx : chosen) cout << "    (" << fmt_vec(8, uv_list[idx].first) << ") * (" << fmt_vec(8, uv_list[idx].second) << ")" << endl;
                        found_qmc7 = true;
                        break;
                    }
                }
            }
        }
        if (!found_qmc7) cout << "  *** PROVED EXHAUSTIVELY: qMC(TruncMul_4) >= 8!! ***" << endl;
    }
}

int main() {
    check_trunc4_exact();
    return 0;
}
