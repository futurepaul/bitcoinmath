#include <bits/stdc++.h>
using namespace std;

// Direct stress test of:
// 1) CQ2 specifically when Q2 = 1 ^ (L1 & L2) (complement of rank-2, the ONLY weight case not killed by 3/8+3/8+3/8!)
// 2) Full Slack-1 circuits on n=6 (k=5, 6, 7 gates with dim(S/A) = 1): can qMC(S ∩ A) EVER exceed k?!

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

static inline uint32_t pack_quad6(uint64_t tt) {
    uint64_t a = mobius64(tt, 6);
    uint32_t pk = 0; int bit = 0;
    for (int i = 0; i < 6; i++)
        for (int j = i + 1; j < 6; j++) {
            if ((a >> ((1<<i)|(1<<j))) & 1) pk |= (1u << bit);
            bit++;
        }
    return pk;
}

static inline bool is_rank_le_2_pk(uint32_t pk) {
    uint8_t row[6] = {};
    int bit = 0;
    for (int i = 0; i < 6; i++)
        for (int j = i + 1; j < 6; j++) {
            if ((pk >> bit) & 1) { row[i] |= (1<<j); row[j] |= (1<<i); }
            bit++;
        }
    uint8_t u = 0, v = 0;
    for (int i = 0; i < 6; i++) {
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

struct Basis32 {
    uint32_t b[20]; int piv[20], sz = 0;
    bool insert(uint32_t x) {
        for (int i = 0; i < sz; i++) if ((x >> piv[i]) & 1) x ^= b[i];
        if (!x) return false;
        piv[sz] = 31 - __builtin_clz(x);
        b[sz] = x;
        sz++;
        return true;
    }
};

// Exact check if qMC(V) <= d + 1 on n=6 (V given as basis of packed quad vectors)!
bool has_qmc_le_d_plus_1(const vector<uint32_t>& target, const vector<uint32_t>& r2_pks) {
    vector<pair<int, uint32_t>> rref;
    for (uint32_t x : target) {
        for (auto& [bit, v] : rref) if ((x >> bit) & 1) x ^= v;
        if (!x) continue;
        int bit = 31 - __builtin_clz(x);
        for (auto& [ob, ov] : rref) if ((ov >> bit) & 1) ov ^= x;
        rref.push_back({bit, x});
    }
    int d = rref.size();
    auto redV = [&](uint32_t x) {
        for (auto& [bit, v] : rref) if ((x >> bit) & 1) x ^= v;
        return x;
    };
    unordered_map<uint32_t, int> cmap;
    vector<vector<uint32_t>> cvecs;
    Basis32 baseV;
    for (uint32_t pk : r2_pks) {
        uint32_t r = redV(pk);
        if (r == 0) { baseV.insert(pk); continue; }
        auto it = cmap.find(r);
        if (it == cmap.end()) {
            cmap[r] = cvecs.size();
            cvecs.push_back({pk});
        } else cvecs[it->second].push_back(pk);
    }
    if (baseV.sz == d) return true;
    for (auto& vecs : cvecs) {
        Basis32 fb = baseV;
        for (uint32_t v : vecs) fb.insert(v);
        if (fb.sz == d + 1) return true;
    }
    return false;
}

int main() {
    for (int i = 0; i < 64; i++) if (__builtin_popcount(i) >= 3) DEG3P_6 |= (1ULL << i);

    // Precompute all 651 rank-2 packed vectors on n=6
    vector<uint32_t> r2_pks;
    for (int u = 1; u < 64; u++)
        for (int v = u + 1; v < 64; v++)
            if ((u ^ v) > v) {
                uint64_t lu = 0, rv = 0;
                for (int x = 0; x < 64; x++) {
                    if (__builtin_parity(x & u)) lu |= (1ULL << x);
                    if (__builtin_parity(x & v)) rv |= (1ULL << x);
                }
                r2_pks.push_back(pack_quad6(lu & rv));
            }

    // Part 1: Test CQ2 specifically for Q2 = 1 ^ (x0 & x1)!!
    // Fix Q2 = 1 ^ (x0 & x1)! Any P1, Q1 deg<=2 gives h = P1 & Q1.
    // We want (h ^ P2) & Q2 to be deg<=2! Equivalently, h & Q2 has the same deg>=3 part as P2 & Q2!
    // Since Q2 = 1 ^ (x0 & x1), multiplying by Q2 simply zeroes out the subcube {x0=1, x1=1}!
    // Wait: h & Q2 is deg<=2 iff on the remaining 48 points, h agrees with a deg<=2 function g that vanishes on {x0=1, x1=1}!
    // Equivalently, P1 & Q1 restricted to {x0=0} has deg<=2 AND restricted to {x1=0} has deg<=2!
    // Let's test 200,000 pairs (P1, Q1) specifically constructed so P1|_{x0=0} and P1|_{x1=0} are simple!
    vector<uint64_t> bas;
    for (int m = 0; m < 64; m++) if (__builtin_popcount(m) <= 2) {
        uint64_t tt = 0;
        for (int x = 0; x < 64; x++) if ((x & m) == m) tt |= (1ULL << x);
        bas.push_back(tt);
    }
    int B = bas.size(); // 22
    uint64_t x0 = bas[1], x1 = bas[2], Q2 = ~0ULL ^ (x0 & x1);

    // Precompute linear system for P2 -> deg>=3 part of (P2 & Q2)
    vector<pair<int, uint64_t>> rref_vec;
    vector<uint32_t> rref_comb;
    vector<uint32_t> kernel;
    for (int i = 0; i < B; i++) {
        uint64_t col = mobius64(bas[i] & Q2, 6) & DEG3P_6;
        uint32_t c = (1u << i);
        for (int r = 0; r < (int)rref_vec.size(); r++)
            if ((col >> rref_vec[r].first) & 1) { col ^= rref_vec[r].second; c ^= rref_comb[r]; }
        if (col) { rref_vec.push_back({63 - __builtin_clzll(col), col}); rref_comb.push_back(c); }
        else kernel.push_back(c);
    }
    cout << "Q2 = 1 + x0*x1: kernel dim = " << kernel.size() << endl;

    mt19937_64 rng(999);
    // Generate P1, Q1 that are linear combinations of x0*y, x1*y, and affine (so P1*Q1 often vanishes deg>=3 on Q2!)
    vector<uint64_t> spec_bas;
    for (int m = 0; m < 64; m++) {
        int pc = __builtin_popcount(m);
        if (pc <= 1 || (pc == 2 && (m & 3))) {
            uint64_t tt = 0;
            for (int x = 0; x < 64; x++) if ((x & m) == m) tt |= (1ULL << x);
            spec_bas.push_back(tt);
        }
    }
    int cq2_hits = 0, cq2_ce = 0;
    for (int t = 0; t < 200000; t++) {
        uint64_t P1 = 0, Q1 = 0;
        for (uint64_t v : spec_bas) {
            if (rng() % 3 == 0) P1 ^= v;
            if (rng() % 3 == 0) Q1 ^= v;
        }
        uint64_t h = P1 & Q1;
        if ((mobius64(h, 6) & DEG3P_6) == 0) continue;
        uint64_t rhs = mobius64(h & Q2, 6) & DEG3P_6;
        uint32_t sol = 0;
        uint64_t rem = rhs;
        for (int r = 0; r < (int)rref_vec.size(); r++)
            if ((rem >> rref_vec[r].first) & 1) { rem ^= rref_vec[r].second; sol ^= rref_comb[r]; }
        if (rem != 0) continue;
        // Check sol!
        uint64_t P2 = 0;
        for (int i = 0; i < B; i++) if ((sol >> i) & 1) P2 ^= bas[i];
        uint64_t g = (h ^ P2) & Q2;
        cq2_hits++;
        uint32_t gpk = pack_quad6(g);
        uint32_t pks[4] = {pack_quad6(P1), pack_quad6(Q1), pack_quad6(P2), pack_quad6(Q2)};
        uint32_t sp[16] = {0};
        for (int k = 0; k < 4; k++)
            for (int i = 0; i < (1 << k); i++) sp[i | (1 << k)] = sp[i] ^ pks[k];
        bool ok = false;
        for (int i = 0; i < 16; i++) if (is_rank_le_2_pk(gpk ^ sp[i])) { ok = true; break; }
        if (!ok) {
            cq2_ce++;
            if (cq2_ce <= 3) {
                cout << "  *** CQ2 COUNTEREXAMPLE FOR Q2=1+x0*x1!! ***" << endl;
                cout << "    P1 = " << fmt_anf6(P1) << endl;
                cout << "    Q1 = " << fmt_anf6(Q1) << endl;
                cout << "    P2 = " << fmt_anf6(P2) << endl;
                cout << "    g  = " << fmt_anf6(g) << endl;
            }
        }
    }
    cout << "Part 1 (CQ2 with Q2=1+x0*x1): hits=" << cq2_hits << " counterexamples=" << cq2_ce << endl;

    // Part 2: Test FULL SLACK-1 RIGIDITY on r >= 3 colliding gates!
    // Bucket P*Q by deg>=3 part; for every bucket with >= 3 pairs, form V = span(all P_i, Q_i, diff_ij)
    // Wait: we want the circuit to have ONLY k = dim(V) + 1 gates!!
    // Suppose we start with a base subspace A0 spanned by s rank-2 gates R_1..R_s (s in {2, 3, 4}),
    // then add r colliding gates g_j = P_j * Q_j (P_j, Q_j in A0 + D) all with the SAME deg>=3 part h!
    // Wait: then total gates = s + r, and dim(S ∩ A) = s + (r - 1) = (s + r) - 1 (SLACK 1!!)!
    // Check if qMC(S ∩ A) > s + r!!
    cout << "=== Part 2: Stress-testing FULL Slack-1 Rigidity (s rank-2 gates + r colliding gates) ===" << endl;
    int slack1_tested = 0, slack1_ce = 0;
    for (int trial = 0; trial < 500; trial++) {
        // Pick s = 3 or 4 random rank-2 gates on n=6 (or structured overlapping ones!)
        int s = (trial % 2 == 0) ? 3 : 4;
        vector<uint64_t> A0_gens;
        // Include 1 and x0..x5
        for (int i = 0; i < 7; i++) A0_gens.push_back(bas[i]);
        vector<uint32_t> R_pks;
        for (int z = 0; z < s; z++) {
            int u = 1 + (rng() % 63), v = 1 + (rng() % 63);
            if (u == v) v ^= 1;
            uint64_t lu = 0, rv = 0;
            for (int x = 0; x < 64; x++) {
                if (__builtin_parity(x & u)) lu |= (1ULL << x);
                if (__builtin_parity(x & v)) rv |= (1ULL << x);
            }
            uint64_t g = lu & rv;
            A0_gens.push_back(g);
            R_pks.push_back(pack_quad6(g));
        }
        // Sample elements of A0 = span(A0_gens) (size 2^(7+s) <= 2048!)
        int dimA0 = A0_gens.size();
        vector<uint64_t> A0_elems(1 << dimA0, 0);
        for (int mask = 1; mask < (1 << dimA0); mask++) {
            int b = __builtin_ctz(mask);
            A0_elems[mask] = A0_elems[mask ^ (1 << b)] ^ A0_gens[b];
        }
        // Sample 4000 random products P*Q with P, Q in A0 and bucket by deg>=3 part!
        unordered_map<uint64_t, vector<uint64_t>> bkts;
        for (int q = 0; q < 4000; q++) {
            uint64_t P = A0_elems[rng() % A0_elems.size()];
            uint64_t Q = A0_elems[rng() % A0_elems.size()];
            uint64_t v = P & Q;
            uint64_t hi = mobius64(v, 6) & DEG3P_6;
            if (!hi) continue;
            auto& b = bkts[hi];
            if (b.size() < 8) b.push_back(v);
        }
        for (auto& [hi, vs] : bkts) {
            if (vs.size() < 3) continue;
            // Form diffs = vs[i] ^ vs[0] (all deg<=2!), keep linearly independent ones beyond R_pks!
            vector<uint32_t> target = R_pks;
            Basis32 tb;
            for (uint32_t pk : R_pks) tb.insert(pk);
            int init_d = tb.sz;
            int added = 0;
            for (size_t i = 1; i < vs.size(); i++) {
                uint32_t dpk = pack_quad6(vs[i] ^ vs[0]);
                if (tb.insert(dpk)) {
                    target.push_back(dpk);
                    added++;
                }
            }
            if (added < 2) continue; // need >= 2 new quadratic outputs (r >= 3 gates)!
            // Total gates used = init_d + (added + 1) = target.size() + 1 = SLACK 1!
            slack1_tested++;
            if (!has_qmc_le_d_plus_1(target, r2_pks)) {
                slack1_ce++;
                cout << "  *** SLACK-1 RIGIDITY COUNTEREXAMPLE!! d=" << target.size()
                     << " MC<=" << (target.size() + 1) << " qMC>=" << (target.size() + 2) << "!! ***" << endl;
                return 0;
            }
        }
    }
    cout << "Part 2 (Full Slack-1 Rigidity): tested " << slack1_tested
         << " multi-collision Slack-1 circuits, counterexamples = " << slack1_ce << endl;
    return 0;
}
