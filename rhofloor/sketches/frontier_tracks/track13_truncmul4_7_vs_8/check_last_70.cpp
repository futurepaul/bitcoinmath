#include <bits/stdc++.h>
using namespace std;

// Inspect the ONLY 70 / 620 codim-2 subspaces of the 5 a3-orbits NOT killed by:
//   Rule 1: rk2 = 1 AND both6_mod_c0 >= 2  (kills 540 / 620!)
//   Rule 2: all 8 elements of an affine 3-plane have rk = 6  (kills 10 / 620!)
// Check for EACH of the 70 survivors:
//   (a) Which wt(p) in {1..5} survive pure weight distribution + subspace/sum constraints on ker(p)?
//   (b) What is the exact rank / colspace / Jordan obstruction?

struct AltMat {
    int n;
    uint16_t row[8];
    AltMat(int n_ = 0) : n(n_) { memset(row, 0, sizeof(row)); }
    void toggle(int i, int j) { if (i != j) { row[i] ^= (1u<<j); row[j] ^= (1u<<i); } }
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

AltMat from_pairs8(const vector<pair<int,int>>& ps) {
    AltMat m(8); for (auto [i, j] : ps) m.toggle(i, j); return m;
}

// Check if ANY linear injection L: F2^4 -> ker(p) (for ANY nonzero p in F2^5) satisfies
// rk[c] <= 2 * popcount(L(c)) for ALL c in 1..15!!
// WAIT A SECOND!! CHECK THAT PURELY COMBINATORIAL CONDITION ON F2^4 -> F2^5 FIRST!!
bool exists_compatible_parity_map(const int rk[16], vector<int>& good_wps) {
    good_wps.clear();
    // Canonical representatives of nonzero p in F2^5 by weight wp = 1..5:
    int ps[5] = {1, 3, 7, 15, 31};
    // Precompute ker(p) basis for each wp
    for (int wi = 0; wi < 5; wi++) {
        int p = ps[wi];
        vector<int> ker;
        for (int v = 0; v < 32; v++) if (__builtin_parity(v & p) == 0) ker.push_back(v);
        // An invertible linear map L: F2^4 -> ker(p) is determined by 4 linearly indep vectors b0,b1,b2,b3 in ker(p)!
        // Better: recurse over choosing L(e0), L(e1), L(e2), L(e3) in ker(p) satisfying rk[c] <= 2*wt(L(c))!
        bool found = false;
        int img[16] = {0};
        function<void(int)> dfs = [&](int d) {
            if (found) return;
            if (d == 4) { found = true; return; }
            int bit = 1 << d;
            for (int v : ker) {
                if (v == 0) continue;
                // Check linear indep and rank bound for all masks with bit set!
                bool ok = true;
                for (int prev = 0; prev < bit; prev++) {
                    int w = img[prev] ^ v;
                    if (w == 0) { ok = false; break; }
                    if (rk[prev | bit] > 2 * __builtin_popcount(w)) { ok = false; break; }
                }
                if (!ok) continue;
                for (int prev = 0; prev < bit; prev++) img[prev | bit] = img[prev] ^ v;
                dfs(d + 1);
                if (found) return;
            }
        };
        dfs(0);
        if (found) good_wps.push_back(wi + 1);
    }
    return !good_wps.empty();
}

int main() {
    vector<AltMat> trunc4 = {
        from_pairs8({{0,4}}),
        from_pairs8({{0,5},{1,4}}),
        from_pairs8({{0,6},{1,5},{2,4}}),
        from_pairs8({{0,7},{1,6},{2,5},{3,4}})
    };
    vector<pair<string, int>> reps = {
        {"a3+b2", (1<<3)|(1<<6)},
        {"a3+b3", (1<<3)|(1<<7)},
        {"a3+b1", (1<<3)|(1<<5)},
        {"a3",    (1<<3)},
        {"a3+b0", (1<<3)|(1<<4)},
    };
    int killed_by_linear_rk_map = 0;
    int surv = 0;
    map<pair<tuple<int,int,int>, vector<int>>, int> surv_types;
    for (auto& [lbl, L] : reps) {
        vector<AltMat> Hm;
        for (auto& M : trunc4) Hm.push_back(restrict_mat(M, L));
        for (int K = 1; K < 128; K++) {
            if (K == (1<<0) || K == (1<<3) || K == ((1<<0)|(1<<3))) continue;
            vector<AltMat> Km;
            for (auto& M : Hm) Km.push_back(restrict_mat(M, K));
            int rk[16] = {0};
            int c2 = 0, c4 = 0, c6 = 0;
            for (int mask = 1; mask < 16; mask++) {
                AltMat S(6);
                for (int k = 0; k < 4; k++) if ((mask >> k) & 1)
                    for (int i = 0; i < 6; i++) S.row[i] ^= Km[k].row[i];
                rk[mask] = S.rank();
                if (rk[mask] == 2) c2++; else if (rk[mask] == 4) c4++; else if (rk[mask] == 6) c6++;
            }
            vector<int> good_wps;
            if (!exists_compatible_parity_map(rk, good_wps)) {
                killed_by_linear_rk_map++;
            } else {
                surv++;
                surv_types[{{c2, c4, c6}, good_wps}]++;
            }
        }
    }
    cout << "Killed by PURE F2^4 -> ker(p) rank-bound compatibility: " << killed_by_linear_rk_map << " / 620!!" << endl;
    cout << "Survivors: " << surv << " / 620" << endl;
    for (auto& [key, cnt] : surv_types) {
        auto [c2, c4, c6] = key.first;
        cout << "  rk=(" << c2 << "," << c4 << "," << c6 << ") surviving wt(p)=";
        for (int w : key.second) cout << w << ",";
        cout << " : " << cnt << " subspaces" << endl;
    }
    return 0;
}
