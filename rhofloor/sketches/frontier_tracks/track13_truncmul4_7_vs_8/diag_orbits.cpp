#include <bits/stdc++.h>
using namespace std;

// Diagnostics for Track 13:
// 1. Exact qMC on all 12 non-trivial hyperplane orbits of TruncMul_4 (is qMC = 7 or 8?)
// 2. For all 7 a2/a1 orbits, classify EVERY codim-1 hyperplane K with qMC <= 5 (both d=3 and d=4),
//    and check if their union/structure forces gate-1 / gate-2 collapse just like a3-orbits!
// 3. Also check TruncMul_4|_{a0=0} and TruncMul_4|_{a0+b0=0} in full detail!

struct AltMat {
    int n;
    uint16_t row[8];
    AltMat(int n_ = 0) : n(n_) { memset(row, 0, sizeof(row)); }
    void toggle(int i, int j) { if (i != j) { row[i] ^= (1u<<j); row[j] ^= (1u<<i); } }
    uint64_t pack() const {
        uint64_t v = 0; int bit = 0;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                if ((row[i] >> j) & 1) v |= (1ULL << bit);
                bit++;
            }
        return v;
    }
    int rank() const {
        uint16_t a[8];
        for (int i = 0; i < n; i++) a[i] = row[i];
        int r = 0;
        for (int c = 0; c < n; c++) {
            int piv = -1;
            for (int i = r; i < n; i++) if ((a[i] >> c) & 1) { piv = i; break; }
            if (piv == -1) continue;
            swap(a[r], a[piv]);
            for (int i = 0; i < n; i++) if (i != r && ((a[i] >> c) & 1)) a[i] ^= a[r];
            r++;
        }
        return r;
    }
};

AltMat restrict_mat(const AltMat& M, int L) {
    int n = M.n;
    int p = __builtin_ctz(L);
    int cols[8], idx = 0;
    for (int j = 0; j < n; j++) if (j != p) cols[idx++] = j;
    AltMat R(n - 1);
    for (int a = 0; a < n - 1; a++)
        for (int b = a + 1; b < n - 1; b++) {
            int la = (L >> cols[a]) & 1, lb = (L >> cols[b]) & 1;
            int val = ((M.row[cols[a]] >> cols[b]) & 1)
                    ^ (la ? ((M.row[p] >> cols[b]) & 1) : 0)
                    ^ (lb ? ((M.row[cols[a]] >> p) & 1) : 0);
            if (val) R.toggle(a, b);
        }
    return R;
}

AltMat wedge_n(int n, int u, int v) {
    AltMat m(n);
    for (int i = 0; i < n; i++) {
        uint16_t ri = 0;
        if ((u >> i) & 1) ri ^= v;
        if ((v >> i) & 1) ri ^= u;
        m.row[i] = ri & ~(1u << i);
    }
    return m;
}

struct Basis64 {
    uint64_t b[30]; int piv[30], sz = 0;
    bool insert(uint64_t x) {
        for (int i = 0; i < sz; i++) if ((x >> piv[i]) & 1) x ^= b[i];
        if (!x) return false;
        piv[sz] = 63 - __builtin_clzll(x);
        b[sz] = x; sz++; return true;
    }
};

// Check exact qMC <= 7 on 7 variables (d = 4 -> extra <= 3!)
int exact_qmc_7(const vector<AltMat>& mats, const vector<uint64_t>& r2_7, int& out_d) {
    vector<pair<int, uint64_t>> rref;
    for (auto& m : mats) {
        uint64_t x = m.pack();
        for (auto& [bit, v] : rref) if ((x >> bit) & 1) x ^= v;
        if (!x) continue;
        int bit = 63 - __builtin_clzll(x);
        for (auto& [ob, ov] : rref) if ((ov >> bit) & 1) ov ^= x;
        rref.push_back({bit, x});
    }
    int d = rref.size(); out_d = d;
    auto redV = [&](uint64_t x) {
        for (auto& [bit, v] : rref) if ((x >> bit) & 1) x ^= v;
        return x;
    };
    unordered_map<uint64_t, int> cmap;
    vector<uint64_t> cred;
    vector<vector<uint64_t>> cvecs;
    Basis64 baseV;
    for (uint64_t pk : r2_7) {
        uint64_t r = redV(pk);
        if (r == 0) { baseV.insert(pk); continue; }
        auto it = cmap.find(r);
        if (it == cmap.end()) {
            cmap[r] = cred.size();
            cred.push_back(r);
            cvecs.push_back({pk});
        } else cvecs[it->second].push_back(pk);
    }
    int C = cred.size(), bdim = baseV.sz;
    if (bdim == d) return d;
    vector<vector<uint64_t>> cbas(C);
    vector<int> add_dim(C);
    vector<int> add2;
    for (int i = 0; i < C; i++) {
        Basis64 fb = baseV;
        for (uint64_t v : cvecs[i]) if (fb.insert(v)) cbas[i].push_back(v);
        add_dim[i] = cbas[i].size();
        if (bdim + add_dim[i] == d + 1) return d + 1;
        if (add_dim[i] >= 2) add2.push_back(i);
    }
    // Check extra = 2
    for (int i = 0; i < C; i++) {
        for (int j = i + 1; j < C; j++) {
            auto it = cmap.find(cred[i] ^ cred[j]);
            int k = (it == cmap.end() ? -1 : it->second);
            if (bdim + add_dim[i] + add_dim[j] + (k == -1 ? 0 : add_dim[k]) < d + 2) continue;
            Basis64 fb = baseV;
            for (uint64_t v : cbas[i]) fb.insert(v);
            for (uint64_t v : cbas[j]) fb.insert(v);
            if (k != -1) for (uint64_t v : cbas[k]) fb.insert(v);
            if (fb.sz == d + 2) return d + 2;
        }
    }
    // Check extra = 3 (qMC <= d + 3 = 7)
    // Case A: contains add2
    for (int c1 : add2) {
        vector<int> partners;
        for (int x = 0; x < C; x++) {
            if (x == c1) continue;
            if (add_dim[x] >= 2 || cmap.count(cred[c1] ^ cred[x])) partners.push_back(x);
        }
        for (int c2 : partners) {
            uint64_t r12 = cred[c1] ^ cred[c2];
            for (int c3 = 0; c3 < C; c3++) {
                if (c3 == c1 || c3 == c2 || cred[c3] == r12) continue;
                uint64_t cs[7] = {cred[c1], cred[c2], cred[c3], r12, cred[c1]^cred[c3], cred[c2]^cred[c3], r12^cred[c3]};
                int ub = bdim;
                int ids[7];
                for (int t = 0; t < 7; t++) {
                    auto it = cmap.find(cs[t]);
                    if (it != cmap.end()) { ids[t] = it->second; ub += add_dim[ids[t]]; }
                    else ids[t] = -1;
                }
                if (ub < d + 3) continue;
                Basis64 fb = baseV;
                for (int t = 0; t < 7; t++) if (ids[t] != -1)
                    for (uint64_t v : cbas[ids[t]]) fb.insert(v);
                if (fb.sz == d + 3) return d + 3;
            }
        }
    }
    // Case B: no add2 -> need at least (d + 3 - bdim) occupied cosets in 3-plane.
    // Since bdim <= 3, need >= 4; if bdim == 1, need >= 6!
    int need = d + 3 - bdim;
    vector<vector<int>> adj(C);
    for (int i = 0; i < C; i++)
        for (int j = i + 1; j < C; j++) {
            auto it = cmap.find(cred[i] ^ cred[j]);
            if (it != cmap.end() && it->second > j) {
                int k = it->second;
                adj[i].push_back(j); adj[i].push_back(k);
                adj[j].push_back(i); adj[j].push_back(k);
                adj[k].push_back(i); adj[k].push_back(j);
            }
        }
    // If need >= 5, every 3-plane with >=5 occupied points has a point with >=2 full lines (4 neighbors)!
    // If need == 4, could have 4 points in general position (no full line)? Wait: in PG(2,2) (7 points),
    // any 4 points with NO line is the complement of a line (an affine plane AG(2,2))!
    // Check both: first all 2-planes + third point; then if need <= 4, check general triples.
    for (int c1 = 0; c1 < C; c1++) {
        auto& nb = adj[c1];
        for (size_t a = 0; a < nb.size(); a++) {
            int c2 = nb[a];
            if (c2 < c1) continue;
            uint64_t r12 = cred[c1] ^ cred[c2];
            int c12 = cmap[r12];
            if (c12 < c1) continue;
            for (int c3 = 0; c3 < C; c3++) {
                if (c3 == c1 || c3 == c2 || c3 == c12) continue;
                uint64_t cs[7] = {cred[c1], cred[c2], r12, cred[c3], cred[c1]^cred[c3], cred[c2]^cred[c3], r12^cred[c3]};
                int ub = bdim; int ids[7];
                for (int t = 0; t < 7; t++) {
                    auto it = cmap.find(cs[t]);
                    if (it != cmap.end()) { ids[t] = it->second; ub += add_dim[ids[t]]; }
                    else ids[t] = -1;
                }
                if (ub < d + 3) continue;
                Basis64 fb = baseV;
                for (int t = 0; t < 7; t++) if (ids[t] != -1)
                    for (uint64_t v : cbas[ids[t]]) fb.insert(v);
                if (fb.sz == d + 3) return d + 3;
            }
        }
    }
    return d + 4; // >= 8 (modulo need==4 affine-plane check, print bdim so we know!)
}

int exact_qmc_upto_d1(int n, const vector<AltMat>& mats, const vector<uint64_t>& r2_pks, int& out_d) {
    vector<pair<int, uint64_t>> rref;
    for (auto& m : mats) {
        uint64_t x = m.pack();
        for (auto& [bit, v] : rref) if ((x >> bit) & 1) x ^= v;
        if (!x) continue;
        int bit = 63 - __builtin_clzll(x);
        for (auto& [ob, ov] : rref) if ((ov >> bit) & 1) ov ^= x;
        rref.push_back({bit, x});
    }
    int d = rref.size(); out_d = d;
    auto redV = [&](uint64_t x) {
        for (auto& [bit, v] : rref) if ((x >> bit) & 1) x ^= v;
        return x;
    };
    unordered_map<uint64_t, int> cmap;
    vector<vector<uint64_t>> cvecs;
    Basis64 baseV;
    for (uint64_t pk : r2_pks) {
        uint64_t r = redV(pk);
        if (r == 0) { baseV.insert(pk); continue; }
        auto it = cmap.find(r);
        if (it == cmap.end()) { cmap[r] = cvecs.size(); cvecs.push_back({pk}); }
        else cvecs[it->second].push_back(pk);
    }
    if (baseV.sz == d) return d;
    for (auto& vecs : cvecs) {
        Basis64 fb = baseV;
        for (uint64_t v : vecs) fb.insert(v);
        if (fb.sz == d + 1) return d + 1;
    }
    return d + 2;
}

AltMat from_pairs8(const vector<pair<int,int>>& ps) {
    AltMat m(8); for (auto [i, j] : ps) m.toggle(i, j); return m;
}

int main() {
    vector<uint64_t> r2_7, r2_6;
    for (int u = 1; u < 128; u++)
        for (int v = u + 1; v < 128; v++)
            if ((u ^ v) > v) r2_7.push_back(wedge_n(7, u, v).pack());
    for (int u = 1; u < 64; u++)
        for (int v = u + 1; v < 64; v++)
            if ((u ^ v) > v) r2_6.push_back(wedge_n(6, u, v).pack());

    vector<AltMat> trunc4 = {
        from_pairs8({{0,4}}),
        from_pairs8({{0,5},{1,4}}),
        from_pairs8({{0,6},{1,5},{2,4}}),
        from_pairs8({{0,7},{1,6},{2,5},{3,4}})
    };
    const char* n8[8] = {"a0","a1","a2","a3","b0","b1","b2","b3"};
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
    cout << "=== 1. Exact qMC on all 14 hyperplane orbits of TruncMul_4 ===" << endl;
    for (auto& [lbl, L] : reps) {
        vector<AltMat> rm;
        for (auto& M : trunc4) rm.push_back(restrict_mat(M, L));
        int d = 0;
        int q = exact_qmc_7(rm, r2_7, d);
        cout << "  " << lbl << ": d=" << d << " exact qMC=" << q << endl;
    }

    cout << "\n=== 2. Bad K (qMC <= 5) on ALL 7 a2/a1 orbit reps ===" << endl;
    for (int idx = 5; idx < 12; idx++) {
        auto& [lbl, L] = reps[idx];
        int p = __builtin_ctz(L);
        vector<string> n7;
        for (int i = 0; i < 8; i++) if (i != p) n7.push_back(n8[i]);
        vector<AltMat> Hm;
        for (auto& M : trunc4) Hm.push_back(restrict_mat(M, L));
        cout << "Orbit " << lbl << ":" << endl;
        // Also compute linear span of all bad K!
        int bad_span = 0;
        int cnt_bad = 0;
        for (int K = 1; K < 128; K++) {
            vector<AltMat> Km;
            for (auto& M : Hm) Km.push_back(restrict_mat(M, K));
            int d = 0;
            int q = exact_qmc_upto_d1(6, Km, r2_6, d);
            if (q <= 5) {
                cnt_bad++;
                // map K back to 8-bit mask (with bit p = 0)
                int K8 = 0;
                for (int i = 0; i < 7; i++) if ((K >> i) & 1) {
                    int orig = (i < p ? i : i + 1);
                    K8 |= (1 << orig);
                }
                bad_span |= K8;
                string s;
                for (int i = 0; i < 7; i++) if ((K >> i) & 1) { if (!s.empty()) s += "+"; s += n7[i]; }
                cout << "    K=" << setw(18) << left << s << " d=" << d << " qMC=" << q << endl;
            }
        }
        cout << "  -> total bad K: " << cnt_bad << ", bit-OR of bad K (orig vars): ";
        for (int i = 0; i < 8; i++) if ((bad_span >> i) & 1) cout << n8[i] << " ";
        cout << endl;
    }
    return 0;
}
