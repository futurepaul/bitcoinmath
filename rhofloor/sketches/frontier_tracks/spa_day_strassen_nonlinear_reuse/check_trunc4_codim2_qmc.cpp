#include <bits/stdc++.h>
using namespace std;

// Check exact qMC <= 5 (extra=1 when d=4!) on ALL 127 hyperplanes K of each of the 12 orbits H of TruncMul_4!
// Wait: on n=6, |rank2| = 651! Checking extra=1 takes ~20 microseconds per (H, K)!!
// 12 * 127 = 1524 checks -> 0.03 SECONDS TOTAL!!

struct AltMat {
    int n;
    uint16_t row[8];
    AltMat(int n_ = 0) : n(n_) { memset(row, 0, sizeof(row)); }
    void toggle(int i, int j) { if (i != j) { row[i] ^= (1u<<j); row[j] ^= (1u<<i); } }
    uint32_t pack() const {
        uint32_t v = 0; int bit = 0;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                if ((row[i] >> j) & 1) v |= (1u << bit);
                bit++;
            }
        return v;
    }
};

AltMat restrict_mat(const AltMat& M, int L) {
    int n = M.n;
    int p = __builtin_ctz(L);
    int cols[8], idx = 0;
    for (int j = 0; j < n; j++) if (j != p) cols[idx++] = j;
    AltMat R(n - 1);
    for (int a = 0; a < n - 1; a++) {
        for (int b = a + 1; b < n - 1; b++) {
            int la = (L >> cols[a]) & 1;
            int lb = (L >> cols[b]) & 1;
            int val = ((M.row[cols[a]] >> cols[b]) & 1)
                    ^ (la ? ((M.row[p] >> cols[b]) & 1) : 0)
                    ^ (lb ? ((M.row[cols[a]] >> p) & 1) : 0);
            if (val) R.toggle(a, b);
        }
    }
    return R;
}

AltMat wedge6(int u, int v) {
    AltMat m(6);
    for (int i = 0; i < 6; i++) {
        uint16_t ri = 0;
        if ((u >> i) & 1) ri ^= v;
        if ((v >> i) & 1) ri ^= u;
        m.row[i] = ri & ~(1u << i);
    }
    return m;
}

struct Basis32 {
    int b[20], piv[20], sz = 0;
    bool insert(uint32_t x) {
        for (int i = 0; i < sz; i++) if ((x >> piv[i]) & 1) x ^= b[i];
        if (!x) return false;
        piv[sz] = 31 - __builtin_clz(x);
        b[sz] = x;
        sz++;
        return true;
    }
};

int exact_qmc6(const vector<AltMat>& mats, const vector<uint32_t>& r2_pks, int& out_d) {
    // RREF of mats
    vector<pair<int, uint32_t>> rref;
    for (auto& m : mats) {
        uint32_t x = m.pack();
        for (auto& [bit, v] : rref) if ((x >> bit) & 1) x ^= v;
        if (!x) continue;
        int bit = 31 - __builtin_clz(x);
        for (auto& [ob, ov] : rref) if ((ov >> bit) & 1) ov ^= x;
        rref.push_back({bit, x});
    }
    int d = rref.size();
    out_d = d;
    auto redV = [&](uint32_t x) {
        for (auto& [bit, v] : rref) if ((x >> bit) & 1) x ^= v;
        return x;
    };

    unordered_map<uint32_t, int> cmap;
    vector<uint32_t> cred;
    vector<vector<uint32_t>> cvecs;
    Basis32 baseV;
    for (uint32_t pk : r2_pks) {
        uint32_t r = redV(pk);
        if (r == 0) { baseV.insert(pk); continue; }
        auto it = cmap.find(r);
        if (it == cmap.end()) {
            cmap[r] = cred.size();
            cred.push_back(r);
            cvecs.push_back({pk});
        } else cvecs[it->second].push_back(pk);
    }
    if (baseV.sz == d) return d;
    int C = cred.size();
    for (int i = 0; i < C; i++) {
        Basis32 fb = baseV;
        for (uint32_t v : cvecs[i]) fb.insert(v);
        if (fb.sz == d + 1) return d + 1;
    }
    return d + 2; // >= d + 2!
}

AltMat from_pairs8(const vector<pair<int,int>>& ps) {
    AltMat m(8);
    for (auto [i, j] : ps) m.toggle(i, j);
    return m;
}

int main() {
    vector<uint32_t> r2_pks;
    for (int u = 1; u < 64; u++)
        for (int v = u + 1; v < 64; v++)
            if ((u ^ v) > v) r2_pks.push_back(wedge6(u, v).pack());

    vector<AltMat> trunc4 = {
        from_pairs8({{0,4}}),
        from_pairs8({{0,5},{1,4}}),
        from_pairs8({{0,6},{1,5},{2,4}}),
        from_pairs8({{0,7},{1,6},{2,5},{3,4}})
    };
    vector<pair<string, int>> reps = {
        {"a3+b2 (64)", (1<<3)|(1<<6)},
        {"a3+b3 (64)", (1<<3)|(1<<7)},
        {"a3+b1 (32)", (1<<3)|(1<<5)},
        {"a3    (16)", (1<<3)},
        {"a3+b0 (16)", (1<<3)|(1<<4)},
        {"a2+b1 (16)", (1<<2)|(1<<5)},
        {"a2+b2 (16)", (1<<2)|(1<<6)},
        {"a2    ( 8)", (1<<2)},
        {"a2+b0 ( 8)", (1<<2)|(1<<4)},
        {"a1    ( 4)", (1<<1)},
        {"a1+b0 ( 4)", (1<<1)|(1<<4)},
        {"a1+b1 ( 4)", (1<<1)|(1<<5)},
    };
    cout << "=== Exact (dim, qMC) across all 127 hyperplanes K of each TruncMul_4 orbit H ===" << endl;
    for (auto& [lbl, L] : reps) {
        vector<AltMat> H_mats;
        for (auto& M : trunc4) H_mats.push_back(restrict_mat(M, L));
        map<pair<int,int>, int> hist;
        for (int K = 1; K < 128; K++) {
            vector<AltMat> K_mats;
            for (auto& M : H_mats) K_mats.push_back(restrict_mat(M, K));
            int d = 0;
            int q = exact_qmc6(K_mats, r2_pks, d);
            hist[{d, q}]++;
        }
        cout << "  " << lbl << ": ";
        for (auto& [kv, cnt] : hist) cout << "(d=" << kv.first << ",qMC" << (kv.second == kv.first + 2 ? ">=" : "=") << kv.second << "):" << cnt << " ";
        cout << endl;
    }
    return 0;
}
