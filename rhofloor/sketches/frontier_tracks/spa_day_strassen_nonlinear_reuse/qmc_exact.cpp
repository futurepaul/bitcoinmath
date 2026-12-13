#include <bits/stdc++.h>
using namespace std;

// Represent an n x n alternating matrix over F_2 (n <= 12) as array of n uint16_t rows
// or packed into uint64_t (for n <= 11, n*(n-1)/2 <= 55 bits! For n=12, 66 bits -> pair<uint64_t,uint64_t> or __uint128_t!)
using u128 = unsigned __int128;

struct AltMat {
    int n;
    uint16_t row[12];
    AltMat(int n_ = 0) : n(n_) { memset(row, 0, sizeof(row)); }
    void toggle(int i, int j) {
        if (i != j) {
            row[i] ^= (1u << j);
            row[j] ^= (1u << i);
        }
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
    int rank() const {
        uint16_t r[12];
        int rk = 0;
        for (int i = 0; i < n; i++) r[i] = row[i];
        for (int c = 0; c < n; c++) {
            int piv = -1;
            for (int i = rk; i < n; i++) if ((r[i] >> c) & 1) { piv = i; break; }
            if (piv == -1) continue;
            swap(r[rk], r[piv]);
            for (int i = 0; i < n; i++) if (i != rk && ((r[i] >> c) & 1)) r[i] ^= r[rk];
            rk++;
        }
        return rk;
    }
};

static inline AltMat wedge(int n, uint16_t u, uint16_t v) {
    AltMat m(n);
    for (int i = 0; i < n; i++) {
        uint16_t ri = 0;
        if ((u >> i) & 1) ri ^= v;
        if ((v >> i) & 1) ri ^= u;
        ri &= ~(1u << i); // diagonal is 0 (actually automatic since u_i v_i ^ v_i u_i = 0)
        m.row[i] = ri;
    }
    return m;
}

// Fast rank of packed u128? No, AltMat::rank is already ~30 ns!
// Even faster: check if rank == 2!
// An alternating matrix M has rank 2 iff M != 0 and for every two nonzero rows r_i, r_j,
// either r_i == r_j or there are at most 2 distinct nonzero rows?
// WAIT: an alternating matrix M has rank 2 iff its column/row space has dimension 2!
// Since row space over F_2 has 2^2 - 1 = 3 nonzero vectors: r1, r2, r1^r2!
static inline bool is_rank2(const AltMat& m) {
    uint16_t a = 0, b = 0;
    for (int i = 0; i < m.n; i++) {
        uint16_t x = m.row[i];
        if (!x) continue;
        if (!a) a = x;
        else if (x == a) continue;
        else if (!b) b = x;
        else if (x == b || x == (a ^ b)) continue;
        else return false;
    }
    return a != 0 && b != 0; // rank is always even, so if a!=0 then b must be !=0!
}

// Linear basis over u128
struct Basis128 {
    vector<u128> b;
    bool insert(u128 x) {
        for (u128 v : b) {
            // compare msb? simpler: store (msb, vec)
            x = min(x, x ^ v);
        }
        if (x) {
            b.push_back(x);
            // keep descending? just reduce
            return true;
        }
        return false;
    }
};

struct FastBasis {
    vector<pair<int, u128>> b;
    static int msb(u128 x) {
        uint64_t hi = (uint64_t)(x >> 64);
        if (hi) return 64 + (63 - __builtin_clzll(hi));
        uint64_t lo = (uint64_t)x;
        return 63 - __builtin_clzll(lo);
    }
    bool contains(u128 x) const {
        for (auto& [bit, v] : b) if ((x >> bit) & 1) x ^= v;
        return x == 0;
    }
    bool insert(u128 x) {
        for (auto& [bit, v] : b) if ((x >> bit) & 1) x ^= v;
        if (!x) return false;
        int bit = msb(x);
        b.push_back({bit, x});
        return true;
    }
    int dim() const { return (int)b.size(); }
};

// Enumerate all rank-2 alternating matrices on n variables (for n <= 8)
vector<AltMat> all_rank2(int n, bool bilinear_only = false, int split = 0) {
    vector<AltMat> res;
    vector<pair<u128, AltMat>> tmp;
    int N = 1 << n;
    if (!bilinear_only) {
        for (int u = 1; u < N; u++) {
            for (int v = u + 1; v < N; v++) {
                // Canonical rep of 2-plane {u, v, u^v}: u < v < (u^v)
                int w = u ^ v;
                if (w > v) {
                    AltMat m = wedge(n, u, v);
                    res.push_back(m);
                }
            }
        }
    } else {
        int Na = 1 << split;
        int Nb = 1 << (n - split);
        for (int u = 1; u < Na; u++) {
            for (int v = 1; v < Nb; v++) {
                res.push_back(wedge(n, u, v << split));
            }
        }
    }
    return res;
}

// Check if target subspace V (given by basis mats) has qMC <= d + extra (exact for extra <= 2, or arbitrary with DFS)
// Specifically, W = V + span(R_1, ..., R_extra) has rank-2 elements spanning W!
// Wait: every element of the rank-2 spanning set of W that lies outside V can be chosen as one of the R_i!
// Even better: to test if qMC(V) <= d + e:
// Choose e linearly independent rank-2 matrices R_1, ..., R_e modulo V such that
// dim(span(rank-2 elements in V + span(R_1..R_e))) == d + e!
bool check_exact_qmc(const string& name, int n, const vector<AltMat>& target, int extra, bool bilinear_only = false, int split = 0) {
    int d = target.size();
    auto r2 = all_rank2(n, bilinear_only, split);
    cout << "[" << name << "] n=" << n << " d=" << d << " testing " << (bilinear_only ? "bilinear R" : "qMC")
         << " <= " << (d + extra) << " (|rank2|=" << r2.size() << ")" << flush;

    // Precompute all 2^d elements of V
    vector<AltMat> V(1 << d, AltMat(n));
    for (int mask = 1; mask < (1 << d); mask++) {
        int lsb = __builtin_ctz(mask);
        V[mask] = V[mask ^ (1 << lsb)] ^ target[lsb];
    }
    FastBasis baseV;
    for (auto& m : target) baseV.insert(m.pack());

    // Filter rank-2 matrices not in V, deduplicate mod V!
    // Wait: if R1 and R2 differ by an element of V, then V + <R1> == V + <R2>!
    // THAT'S A HUGE DEDUPLICATION!!
    vector<AltMat> reps;
    unordered_set<uint64_t> seen; // hash of canonical coset rep mod V!
    // Actually reduce each r2[i].pack() modulo baseV!
    // Wait: baseV might not be RREF; let's make baseV RREF!
    vector<pair<int, u128>> rref;
    for (auto& m : target) {
        u128 x = m.pack();
        for (auto& [bit, v] : rref) if ((x >> bit) & 1) x ^= v;
        int bit = FastBasis::msb(x);
        for (auto& [ob, ov] : rref) if ((ov >> bit) & 1) ov ^= x;
        rref.push_back({bit, x});
    }
    auto reduce_mod_V = [&](u128 x) {
        for (auto& [bit, v] : rref) if ((x >> bit) & 1) x ^= v;
        return x;
    };

    // Map reduced coset -> list of rank-2 elements in that coset!
    struct Coset {
        u128 red;
        AltMat rep;
        vector<u128> r2_vecs;
    };
    map<u128, int> coset_id;
    vector<Coset> cosets;
    for (auto& m : r2) {
        u128 pk = m.pack();
        u128 red = reduce_mod_V(pk);
        if (red == 0) continue;
        auto it = coset_id.find(red);
        if (it == coset_id.end()) {
            coset_id[red] = cosets.size();
            cosets.push_back({red, m, {pk}});
        } else {
            cosets[it->second].r2_vecs.push_back(pk);
        }
    }
    cout << " (distinct cosets mod V: " << cosets.size() << ")" << endl;

    // Also collect rank-2 elements inside V itself!
    vector<u128> r2_in_V;
    for (auto& m : r2) {
        u128 pk = m.pack();
        if (reduce_mod_V(pk) == 0) r2_in_V.push_back(pk);
    }

    if (extra == 0) {
        FastBasis fb;
        for (u128 v : r2_in_V) fb.insert(v);
        bool ok = (fb.dim() == d);
        cout << "  => " << (ok ? "FOUND!" : "NO") << " (rank2 span dim in V = " << fb.dim() << ")" << endl;
        return ok;
    }

    if (extra == 1) {
        for (auto& c : cosets) {
            FastBasis fb;
            for (u128 v : r2_in_V) fb.insert(v);
            for (u128 v : c.r2_vecs) fb.insert(v);
            if (fb.dim() == d + 1) {
                cout << "  => FOUND! dim=" << fb.dim() << " (r2 in coset: " << c.r2_vecs.size() << ")" << endl;
                return true;
            }
        }
        cout << "  => NO" << endl;
        return false;
    }

    if (extra == 2) {
        // W = V + <c1, c2> has 4 cosets: V, c1, c2, c1^c2!
        // Note: if c1^c2 has rank-2 elements, it's ALSO in coset_id!
        // Sort cosets by |r2_vecs| descending? No, just iterate i < j!
        int C = cosets.size();
        // Actually we can skip pairs where |r2_in_V| + |c1| + |c2| + |c1^c2| < d + 2?
        // Wait: even simpler! Look at the max rank-2 count in any coset!
        int max_c = 0;
        for (auto& c : cosets) max_c = max(max_c, (int)c.r2_vecs.size());
        cout << "  (r2_in_V=" << r2_in_V.size() << ", max r2 in a coset=" << max_c << ")" << endl;

        // Build hash map from red -> index for O(1) lookup of c1^c2
        // u128 hash
        struct U128Hash {
            size_t operator()(u128 x) const {
                uint64_t a = (uint64_t)x, b = (uint64_t)(x >> 64);
                return hash<uint64_t>()(a ^ (b * 0x9e3779b97f4a7c15ULL));
            }
        };
        unordered_map<u128, int, U128Hash> cmap;
        cmap.reserve(C * 2);
        for (int i = 0; i < C; i++) cmap[cosets[i].red] = i;

        FastBasis base_r2V;
        for (u128 v : r2_in_V) base_r2V.insert(v);
        int base_dim = base_r2V.dim();

        // Notice: W = V + <c1, c2> needs dim(span(r2 in W)) == d + 2!
        // The 3 nonzero cosets are c1, c2, c3 = c1^c2.
        // Without loss of generality, pick c1 to be the one with MAX |r2_vecs| among the 3?
        // Even better: if c3 is NOT in cmap, then c3 has 0 rank-2 elements!
        // In that case, span(r2 in V, c1, c2) must ALREADY have dim d + 2!
        // Let's just check ALL pairs (i, j) with i < j — wait, if C ~ 10000, C^2/2 = 5e7!
        // Fast filter: if base_dim + c1.size() + c2.size() + c3.size() < d + 2, skip!
        // Even better: precompute per-coset basis dim added to base_r2V!
        vector<int> add_dim(C);
        vector<vector<u128>> coset_basis(C);
        for (int i = 0; i < C; i++) {
            FastBasis fb = base_r2V;
            for (u128 v : cosets[i].r2_vecs) {
                if (fb.insert(v)) coset_basis[i].push_back(v);
            }
            add_dim[i] = coset_basis[i].size();
        }
        int max_add = *max_element(add_dim.begin(), add_dim.end());
        cout << "  (base_r2V_dim=" << base_dim << ", max single-coset add_dim=" << max_add << ")" << endl;

        // If base_dim + 3 * max_add < d + 2, IMPOSSIBLE immediately!!
        // Actually sort cosets by add_dim descending so we only check i where add_dim[i] >= ceil((d+2-base_dim)/3)!
        int need = d + 2 - base_dim;
        vector<int> order(C);
        iota(order.begin(), order.end(), 0);
        sort(order.begin(), order.end(), [&](int a, int b) { return add_dim[a] > add_dim[b]; });

        for (int ii = 0; ii < C; ii++) {
            int i = order[ii];
            if (3 * add_dim[i] < need) break; // WLOG i has max add_dim among {c1, c2, c3}
            FastBasis fb1 = base_r2V;
            for (u128 v : coset_basis[i]) fb1.insert(v);
            int d1 = fb1.dim();
            for (int jj = ii + 1; jj < C; jj++) {
                int j = order[jj];
                if (d1 + 2 * add_dim[j] < d + 2) break;
                int d3 = 0;
                int k = -1;
                auto it = cmap.find(cosets[i].red ^ cosets[j].red);
                if (it != cmap.end()) {
                    k = it->second;
                    d3 = add_dim[k];
                }
                if (d1 + add_dim[j] + d3 < d + 2) continue;
                FastBasis fb = fb1;
                for (u128 v : coset_basis[j]) fb.insert(v);
                if (k != -1) for (u128 v : coset_basis[k]) fb.insert(v);
                if (fb.dim() == d + 2) {
                    cout << "  => FOUND! (add_dims=" << add_dim[i] << "," << add_dim[j] << "," << d3 << ")" << endl;
                    // Print the spanning rank-2 elements!
                    return true;
                }
            }
        }
        cout << "  => NO (exhaustive!)" << endl;
        return false;
    }

    if (extra == 3) {
        // Check if d + 3 is achievable via fast coset analysis!
        // First print add_dim histogram!
        int C = cosets.size();
        FastBasis base_r2V;
        for (u128 v : r2_in_V) base_r2V.insert(v);
        int base_dim = base_r2V.dim();
        vector<int> add_dim(C);
        map<int, int> hist;
        for (int i = 0; i < C; i++) {
            FastBasis fb = base_r2V;
            for (u128 v : cosets[i].r2_vecs) fb.insert(v);
            add_dim[i] = fb.dim() - base_dim;
            hist[add_dim[i]]++;
        }
        cout << "  extra=3 coset add_dim hist (base_dim=" << base_dim << "): ";
        for (auto& [k, v] : hist) cout << k << ":" << v << " ";
        cout << endl;
        // Randomized + greedy search for extra=3!
        struct U128Hash {
            size_t operator()(u128 x) const {
                uint64_t a = (uint64_t)x, b = (uint64_t)(x >> 64);
                return hash<uint64_t>()(a ^ (b * 0x9e3779b97f4a7c15ULL));
            }
        };
        unordered_map<u128, int, U128Hash> cmap;
        cmap.reserve(C * 2);
        for (int i = 0; i < C; i++) cmap[cosets[i].red] = i;

        vector<int> high;
        for (int i = 0; i < C; i++) if (add_dim[i] >= 2) high.push_back(i);
        cout << "  cosets with add_dim >= 2: " << high.size() << endl;

        // First try pairs from high + any 3rd, or random triples from high!
        mt19937_64 rng(42);
        int best_dim = 0;
        for (int trial = 0; trial < 200000; trial++) {
            int i = (!high.empty() && (trial % 2 == 0)) ? high[rng() % high.size()] : (rng() % C);
            int j = (!high.empty() && (trial % 4 != 3)) ? high[rng() % high.size()] : (rng() % C);
            int k = rng() % C;
            u128 r1 = cosets[i].red, r2v = cosets[j].red, r3 = cosets[k].red;
            if (r1 == r2v || r1 == r3 || r2v == r3 || (r1 ^ r2v) == r3) continue;
            u128 cs[7] = {r1, r2v, r3, r1^r2v, r1^r3, r2v^r3, r1^r2v^r3};
            FastBasis fb = base_r2V;
            for (int t = 0; t < 7; t++) {
                auto it = cmap.find(cs[t]);
                if (it != cmap.end()) {
                    for (u128 v : cosets[it->second].r2_vecs) fb.insert(v);
                }
            }
            if (fb.dim() > best_dim) best_dim = fb.dim();
            if (fb.dim() == d + 3) {
                cout << "  => FOUND extra=3 (qMC <= " << (d + 3) << ") on trial " << trial << "!" << endl;
                return true;
            }
        }
        cout << "  => not found in random search (best dim=" << best_dim << " / " << (d+3) << ")" << endl;
        return false;
    }
    return false;
}

AltMat from_pairs(int n, const vector<pair<int,int>>& ps) {
    AltMat m(n);
    for (auto [i, j] : ps) m.toggle(i, j);
    return m;
}

int main() {
    // 1. Cross_3
    vector<AltMat> cross3 = {
        from_pairs(6, {{1,5},{2,4}}),
        from_pairs(6, {{2,3},{0,5}}),
        from_pairs(6, {{0,4},{1,3}})
    };
    check_exact_qmc("Cross_3", 6, cross3, 1, false);
    check_exact_qmc("Cross_3", 6, cross3, 2, false);
    check_exact_qmc("Cross_3", 6, cross3, 1, true, 3);
    check_exact_qmc("Cross_3", 6, cross3, 2, true, 3);

    // 2. TruncMul_3
    vector<AltMat> trunc3 = {
        from_pairs(6, {{0,3}}),
        from_pairs(6, {{0,4},{1,3}}),
        from_pairs(6, {{0,5},{1,4},{2,3}})
    };
    check_exact_qmc("TruncMul_3", 6, trunc3, 1, false);
    check_exact_qmc("TruncMul_3", 6, trunc3, 2, false);
    check_exact_qmc("TruncMul_3", 6, trunc3, 1, true, 3);
    check_exact_qmc("TruncMul_3", 6, trunc3, 2, true, 3);

    // 3. TruncMul_4 (= CycMul_4)
    vector<AltMat> trunc4 = {
        from_pairs(8, {{0,4}}),
        from_pairs(8, {{0,5},{1,4}}),
        from_pairs(8, {{0,6},{1,5},{2,4}}),
        from_pairs(8, {{0,7},{1,6},{2,5},{3,4}})
    };
    check_exact_qmc("TruncMul_4", 8, trunc4, 1, false);
    check_exact_qmc("TruncMul_4", 8, trunc4, 2, false);
    check_exact_qmc("TruncMul_4", 8, trunc4, 3, false);
    check_exact_qmc("TruncMul_4", 8, trunc4, 2, true, 4);
    check_exact_qmc("TruncMul_4", 8, trunc4, 3, true, 4);

    // 4. F2MM_2 (calibration: known qMC = R = MC = 7)
    vector<AltMat> f2mm2;
    for (int i = 0; i < 2; i++)
        for (int j = 0; j < 2; j++) {
            vector<pair<int,int>> ps;
            for (int r = 0; r < 2; r++) ps.push_back({2*i+r, 4+2*r+j});
            f2mm2.push_back(from_pairs(8, ps));
        }
    check_exact_qmc("F2MM_2", 8, f2mm2, 2, false);
    check_exact_qmc("F2MM_2", 8, f2mm2, 3, false);

    return 0;
}
