#include <bits/stdc++.h>
using namespace std;

// Inspect the polar-rank spectra AND exact reason why qMC >= 6 on all 5 * 124 = 620
// codimension-2 subspaces H ∩ K of the 5 a3-orbits (K not in span(a0, b0))!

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
    // Check ALL 124 K's for each rep:
    // Record (rk2_count, rk4_count, rk6_count) AND check whether PURE SPECTRUM kills qMC <= 5 via parity check!
    // Remember: if qMC <= 5 and d = 4, there is a linear injection L: F2^4 -> F2^5 with image = ker(p) for some nonzero p in F2^5.
    // Let wt(p) in {1, 2, 3, 4, 5}!
    // Count how many vectors of weight 1, 2, 3, 4, 5 exist in ker(p):
    //   wt(p)=1: (wt1:4, wt2:6, wt3:4, wt4:1, wt5:0)  -> at least 4 elements of rk<=2!
    //   wt(p)=2: (wt1:3, wt2:4, wt3:4, wt4:3, wt5:1)  -> at least 3 elements of rk<=2, and rk6 <= 8 (wt>=3 count = 8)!
    //   wt(p)=3: (wt1:2, wt2:4, wt3:6, wt4:3, wt5:0)  -> at least 2 elements of rk<=2, and rk6 <= 9!
    //   wt(p)=4: (wt1:1, wt2:6, wt3:4, wt4:3, wt5:1)  -> at least 1 element of rk<=2, and rk6 <= 8 (wt>=3 count = 8)!
    //   wt(p)=5: (wt1:0, wt2:10, wt3:0, wt4:5, wt5:0) -> rk6 = 0? Wait: wt4 has rk<=8, so wt>=3 count = 5!
    // WHOA!! WAIT A SECOND!! STOP AND LOOK AT `wt >= 3` COUNT IN ALL FIVE PARITY CASES!!
    //   wt(p)=1: #{wt >= 3} = 5
    //   wt(p)=2: #{wt >= 3} = 8
    //   wt(p)=3: #{wt >= 3} = 9
    //   wt(p)=4: #{wt >= 3} = 8
    //   wt(p)=5: #{wt >= 3} = 5
    // CHECK #{rk = 6} AND #{rk = 2} ON ALL 620 SUBSPACES!!
    map<tuple<int,int,int>, int> spec_hist;
    int killed_by_parity_alone = 0;
    int survivors = 0;
    for (auto& [lbl, L] : reps) {
        int p = __builtin_ctz(L);
        vector<AltMat> Hm;
        for (auto& M : trunc4) Hm.push_back(restrict_mat(M, L));
        for (int K = 1; K < 128; K++) {
            // Skip a0, b0, a0+b0 (indices of a0 and b0 in 7-var space!)
            // Since L has bit 3 set (a3), a0 is col 0, b0 is col 3 (shifted down by 1 since bit 3 removed)!
            if (K == (1<<0) || K == (1<<3) || K == ((1<<0)|(1<<3))) continue;
            vector<AltMat> Km;
            for (auto& M : Hm) Km.push_back(restrict_mat(M, K));
            int c2 = 0, c4 = 0, c6 = 0;
            for (int mask = 1; mask < 16; mask++) {
                AltMat S(6);
                for (int k = 0; k < 4; k++) if ((mask >> k) & 1)
                    for (int i = 0; i < 6; i++) S.row[i] ^= Km[k].row[i];
                int r = S.rank();
                if (r == 2) c2++;
                else if (r == 4) c4++;
                else if (r == 6) c6++;
            }
            spec_hist[{c2, c4, c6}]++;
            // Check which wt(p) in {1,2,3,4,5} are compatible with (c2, c4, c6):
            // Must have: #{wt=1 in ker(p)} <= c2 (since wt=1 -> rk <= 2!),
            // AND c6 <= #{wt >= 3 in ker(p)} (since rk=6 -> wt >= 3!)!
            int w1[6] = {0, 4, 3, 2, 1, 0};
            int w3p[6] = {0, 5, 8, 9, 8, 5};
            bool any_ok = false;
            for (int wp = 1; wp <= 5; wp++) {
                if (w1[wp] <= c2 && c6 <= w3p[wp]) any_ok = true;
            }
            if (!any_ok) killed_by_parity_alone++;
            else survivors++;
        }
    }
    cout << "=== Polar-rank spectra (rk2, rk4, rk6) across all 5 * 124 = 620 subspaces ===" << endl;
    for (auto& [sp, cnt] : spec_hist) {
        auto [c2, c4, c6] = sp;
        cout << "  (rk2=" << c2 << ", rk4=" << c4 << ", rk6=" << c6 << "): " << cnt << " subspaces" << endl;
    }
    cout << "Killed by PURE (rk2, rk6) parity count alone: " << killed_by_parity_alone << " / 620" << endl;
    cout << "Survivors needing closer look: " << survivors << " / 620" << endl;

    // Also check if EVERY one of the 5 a3-orbits + ALL 192 a3-hyperplanes can be handled WITHOUT even orbit splitting!
    // Check spectrum of TruncMul_4 on ALL 255 hyperplanes H, AND all (H, K) where H has a3 or b3 and K not in span(a0,b0)!
    return 0;
}
