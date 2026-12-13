#include <bits/stdc++.h>
using namespace std;

// 1. Print exact qMC on hyperplane orbits of F2MM_2 (just to see if Slack-1 Rigidity gives a 5-line proof of F2MM_2 = 7!)
// 2. Print WHICH exact hyperplanes K on TruncMul_4|_{a2=0} and TruncMul_4|_{a1=0} have qMC <= 5!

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

    // 1. Check ALL 255 hyperplanes of F2MM_2!
    vector<AltMat> f2mm2;
    for (int i = 0; i < 2; i++)
        for (int j = 0; j < 2; j++)
            f2mm2.push_back(from_pairs8({{2*i, 4+j}, {2*i+1, 4+2+j}}));
    map<pair<int,int>, int> f2hist;
    for (int L = 1; L < 256; L++) {
        vector<AltMat> rm;
        for (auto& M : f2mm2) rm.push_back(restrict_mat(M, L));
        int d = 0;
        int q = exact_qmc_upto_d1(7, rm, r2_7, d);
        f2hist[{d, q}]++;
    }
    cout << "=== ALL 255 hyperplanes of F2MM_2 (d, qMC) ===" << endl;
    for (auto& [kv, cnt] : f2hist)
        cout << "  (d=" << kv.first << ", qMC" << (kv.second == kv.first + 2 ? ">=" : "=") << kv.second << "): " << cnt << endl;

    // 2. Print WHICH K have qMC <= 5 on TruncMul_4|_{a2=0} and TruncMul_4|_{a1=0}!
    vector<AltMat> trunc4 = {
        from_pairs8({{0,4}}),
        from_pairs8({{0,5},{1,4}}),
        from_pairs8({{0,6},{1,5},{2,4}}),
        from_pairs8({{0,7},{1,6},{2,5},{3,4}})
    };
    const char* n8[8] = {"a0","a1","a2","a3","b0","b1","b2","b3"};
    for (auto [name, L] : vector<pair<string,int>>{{"a2=0", 1<<2}, {"a1=0", 1<<1}}) {
        int p = __builtin_ctz(L);
        vector<string> n7;
        for (int i = 0; i < 8; i++) if (i != p) n7.push_back(n8[i]);
        vector<AltMat> Hm;
        for (auto& M : trunc4) Hm.push_back(restrict_mat(M, L));
        cout << "=== TruncMul_4|_{" << name << "}: K with qMC <= 5 ===" << endl;
        for (int K = 1; K < 128; K++) {
            vector<AltMat> Km;
            for (auto& M : Hm) Km.push_back(restrict_mat(M, K));
            int d = 0;
            int q = exact_qmc_upto_d1(6, Km, r2_6, d);
            if (q <= 5) {
                string s;
                for (int i = 0; i < 7; i++) if ((K >> i) & 1) { if (!s.empty()) s += "+"; s += n7[i]; }
                cout << "  K=" << setw(16) << left << s << " d=" << d << " qMC=" << q << endl;
            }
        }
    }
    return 0;
}
