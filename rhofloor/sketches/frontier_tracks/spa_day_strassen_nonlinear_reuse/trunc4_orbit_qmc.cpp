#include <bits/stdc++.h>
using namespace std;
using u128 = unsigned __int128;

// Check exact qMC <= 6 on all 14 hyperplane orbits of TruncMul_4 (n=7 variables, d=4 outputs -> extra=2!)
// On n=7, |rank2| = 127*126/6 = 2667!! Checking extra=2 (qMC <= 6) takes < 5 milliseconds per orbit!!

struct AltMat {
    int n;
    uint16_t row[8];
    AltMat(int n_ = 0) : n(n_) { memset(row, 0, sizeof(row)); }
    void toggle(int i, int j) { if (i != j) { row[i] ^= (1u<<j); row[j] ^= (1u<<i); } }
    AltMat operator^(const AltMat& o) const {
        AltMat r(n);
        for (int i = 0; i < n; i++) r.row[i] = row[i] ^ o.row[i];
        return r;
    }
    uint64_t pack() const {
        uint64_t v = 0; int bit = 0;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                if ((row[i] >> j) & 1) v |= (1ULL << bit);
                bit++;
            }
        return v;
    }
};

AltMat wedge7(uint16_t u, uint16_t v) {
    AltMat m(7);
    for (int i = 0; i < 7; i++) {
        uint16_t ri = 0;
        if ((u >> i) & 1) ri ^= v;
        if ((v >> i) & 1) ri ^= u;
        m.row[i] = ri & ~(1u << i);
    }
    return m;
}

AltMat restrict8to7(const AltMat& M, int L) {
    int p = __builtin_ctz(L);
    int cols[7], idx = 0;
    for (int j = 0; j < 8; j++) if (j != p) cols[idx++] = j;
    // S[orig][new]
    AltMat R(7);
    for (int a = 0; a < 7; a++) {
        for (int b = a + 1; b < 7; b++) {
            // (e_{cols[a]} + L[cols[a]] e_p)^T M (e_{cols[b]} + L[cols[b]] e_p)
            int la = (L >> cols[a]) & 1;
            int lb = (L >> cols[b]) & 1;
            int val = ((M.row[cols[a]] >> cols[b]) & 1)
                    ^ (la ? ((M.row[p] >> cols[b]) & 1) : 0)
                    ^ (lb ? ((M.row[cols[a]] >> p) & 1) : 0);
            // note M[p,p] = 0
            if (val) R.toggle(a, b);
        }
    }
    return R;
}

struct Basis64 {
    vector<pair<int, uint64_t>> b;
    bool insert(uint64_t x) {
        for (auto& [bit, v] : b) if ((x >> bit) & 1) x ^= v;
        if (!x) return false;
        b.push_back({63 - __builtin_clzll(x), x});
        return true;
    }
    int dim() const { return b.size(); }
};

int check_qmc_7vars(const string& label, const vector<AltMat>& mats) {
    // RREF of mats
    vector<pair<int, uint64_t>> rref;
    for (auto& m : mats) {
        uint64_t x = m.pack();
        for (auto& [bit, v] : rref) if ((x >> bit) & 1) x ^= v;
        if (!x) continue;
        int bit = 63 - __builtin_clzll(x);
        for (auto& [ob, ov] : rref) if ((ov >> bit) & 1) ov ^= x;
        rref.push_back({bit, x});
    }
    int d = rref.size();
    auto redV = [&](uint64_t x) {
        for (auto& [bit, v] : rref) if ((x >> bit) & 1) x ^= v;
        return x;
    };

    vector<uint64_t> pks;
    for (int u = 1; u < 128; u++)
        for (int v = u + 1; v < 128; v++)
            if ((u ^ v) > v) pks.push_back(wedge7(u, v).pack());

    unordered_map<uint64_t, int> cmap;
    vector<uint64_t> cred;
    vector<vector<uint64_t>> cvecs;
    Basis64 baseV;
    for (uint64_t pk : pks) {
        uint64_t r = redV(pk);
        if (r == 0) { baseV.insert(pk); continue; }
        auto it = cmap.find(r);
        if (it == cmap.end()) {
            cmap[r] = cred.size();
            cred.push_back(r);
            cvecs.push_back({pk});
        } else cvecs[it->second].push_back(pk);
    }
    int C = cred.size();
    int bdim = baseV.dim();
    if (bdim == d) { cout << "  " << label << ": dim=" << d << " qMC=" << d << endl; return d; }

    // Check extra = 1
    vector<vector<uint64_t>> cbas(C);
    vector<int> add_dim(C);
    for (int i = 0; i < C; i++) {
        Basis64 fb = baseV;
        for (uint64_t v : cvecs[i]) if (fb.insert(v)) cbas[i].push_back(v);
        add_dim[i] = cbas[i].size();
        if (bdim + add_dim[i] == d + 1) {
            cout << "  " << label << ": dim=" << d << " qMC=" << (d + 1) << endl;
            return d + 1;
        }
    }

    // Check extra = 2 (qMC <= d + 2)!
    vector<int> order(C);
    iota(order.begin(), order.end(), 0);
    sort(order.begin(), order.end(), [&](int a, int b) { return add_dim[a] > add_dim[b]; });
    int need = d + 2 - bdim;
    for (int ii = 0; ii < C; ii++) {
        int i = order[ii];
        if (3 * add_dim[i] < need) break;
        Basis64 fb1 = baseV;
        for (uint64_t v : cbas[i]) fb1.insert(v);
        int d1 = fb1.dim();
        for (int jj = ii + 1; jj < C; jj++) {
            int j = order[jj];
            if (d1 + 2 * add_dim[j] < d + 2) break;
            auto it = cmap.find(cred[i] ^ cred[j]);
            int k = (it == cmap.end() ? -1 : it->second);
            int d3 = (k == -1 ? 0 : add_dim[k]);
            if (d1 + add_dim[j] + d3 < d + 2) continue;
            Basis64 fb = fb1;
            for (uint64_t v : cbas[j]) fb.insert(v);
            if (k != -1) for (uint64_t v : cbas[k]) fb.insert(v);
            if (fb.dim() == d + 2) {
                cout << "  " << label << ": dim=" << d << " qMC=" << (d + 2) << endl;
                return d + 2;
            }
        }
    }
    cout << "  " << label << ": dim=" << d << " qMC >= " << (d + 3) << "!!" << endl;
    return d + 3;
}

AltMat from_pairs8(const vector<pair<int,int>>& ps) {
    AltMat m(8);
    for (auto [i, j] : ps) m.toggle(i, j);
    return m;
}

int main() {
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
        {"a0    ( 2)", (1<<0)},
        {"a0+b0 ( 1)", (1<<0)|(1<<4)},
    };
    cout << "=== Exact qMC of all 14 hyperplane orbits of TruncMul_4 ===" << endl;
    for (auto& [lbl, L] : reps) {
        vector<AltMat> rm;
        for (auto& M : trunc4) rm.push_back(restrict8to7(M, L));
        check_qmc_7vars(lbl, rm);
    }
    return 0;
}
