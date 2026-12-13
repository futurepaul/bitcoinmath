#include <bits/stdc++.h>
using namespace std;

// Print ALL 30 rk6=0 survivors among the 5 * 124 = 620 (H, K) pairs on the 5 a3-orbits!
// AND verify the exact 4 rank-compatibility obstruction lemmas covering all 590 other pairs!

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
    const char* n8[8] = {"a0","a1","a2","a3","b0","b1","b2","b3"};
    vector<pair<string, int>> reps = {
        {"a3",    (1<<3)},
        {"a3+b0", (1<<3)|(1<<4)},
        {"a3+b1", (1<<3)|(1<<5)},
        {"a3+b2", (1<<3)|(1<<6)},
        {"a3+b3", (1<<3)|(1<<7)},
    };
    // Check 3 simple structural conditions on the 15 ranks rk[1..15]:
    // Cond A (kills 540): rk2 == 1 AND at least 2 cosets mod unique-rk2 have BOTH elements rk == 6!
    // Cond B (kills 10):  all 8 elements of {c3 + span(c0,c1,c2)} have rk == 6! (Actually ANY affine 3-plane of rk==6!)
    // Cond C (kills 40):  rk2 == 3 AND the 3 rk2 elements form a 2D subspace {r1, r2, r1^r2} (i.e. r1^r2 is also rk2!)
    //                     AND the 4 rk6 elements form a coset v + {0, r1, r2, r1^r2}!!
    // WAIT A SECOND!! CHECK IF COND C ACTUALLY HOLDS ON ALL 40 OF THE (3, 8, 4) SUBSPACES!!
    int cntA = 0, cntB = 0, cntC = 0, cntRem = 0;
    cout << "=== Inspecting the 30 rk6=0 survivors AND testing Cond A, B, C ===" << endl;
    for (auto& [lbl, L] : reps) {
        int p = __builtin_ctz(L); // always 3!
        vector<string> n7;
        for (int i = 0; i < 8; i++) if (i != p) n7.push_back(n8[i]);
        vector<AltMat> Hm;
        for (auto& M : trunc4) Hm.push_back(restrict_mat(M, L));
        for (int K = 1; K < 128; K++) {
            if (K == (1<<0) || K == (1<<3) || K == ((1<<0)|(1<<3))) continue;
            vector<AltMat> Km;
            for (auto& M : Hm) Km.push_back(restrict_mat(M, K));
            int rk[16] = {0};
            vector<int> rk2s, rk6s;
            for (int mask = 1; mask < 16; mask++) {
                AltMat S(6);
                for (int k = 0; k < 4; k++) if ((mask >> k) & 1)
                    for (int i = 0; i < 6; i++) S.row[i] ^= Km[k].row[i];
                rk[mask] = S.rank();
                if (rk[mask] == 2) rk2s.push_back(mask);
                if (rk[mask] == 6) rk6s.push_back(mask);
            }
            bool condA = false, condB = false, condC = false;
            if (rk2s.size() == 1) {
                int r0 = rk2s[0];
                int both6 = 0;
                for (int m = 1; m < 16; m++) if (m != r0 && (m < (m ^ r0))) {
                    if (rk[m] == 6 && rk[m ^ r0] == 6) both6++;
                }
                if (both6 >= 2) condA = true;
            }
            if (rk6s.size() == 8) {
                // Check if rk6s is an affine 3-plane (specifically mask >= 8, i.e. c3 + span(c0,c1,c2))!
                bool all_ge8 = true;
                for (int m = 8; m < 16; m++) if (rk[m] != 6) all_ge8 = false;
                if (all_ge8) condB = true;
            }
            if (rk2s.size() == 3 && rk6s.size() == 4) {
                // Check if rk2s is {r1, r2, r1^r2} AND rk6s is a coset v + {0, r1, r2, r1^r2}!
                if ((rk2s[0] ^ rk2s[1]) == rk2s[2]) {
                    int v = rk6s[0];
                    if (rk[v] == 6 && rk[v ^ rk2s[0]] == 6 && rk[v ^ rk2s[1]] == 6 && rk[v ^ rk2s[2]] == 6)
                        condC = true;
                }
            }
            if (condA) cntA++;
            else if (condB) cntB++;
            else if (condC) cntC++;
            else {
                cntRem++;
                string ks;
                for (int i = 0; i < 7; i++) if ((K >> i) & 1) { if (!ks.empty()) ks += "+"; ks += n7[i]; }
                cout << "  SURVIVOR #" << setw(2) << cntRem << ": H=" << setw(5) << left << lbl
                     << " K=" << setw(18) << left << ks << right
                     << " | rk2=" << rk2s.size() << " rk6=" << rk6s.size() << endl;
            }
        }
    }
    cout << "Summary: CondA=" << cntA << " CondB=" << cntB << " CondC=" << cntC << " Remaining=" << cntRem << endl;
    return 0;
}
