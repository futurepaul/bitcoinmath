#include <bits/stdc++.h>
using namespace std;

// 1. Check polar-rank spectra of all 4 a2-orbits and all 3 a1-orbits!
// 2. Test rank_le_2_product_strict_bias_rk2: for P, Q of quadRank <= 2 on n=6,7,8,
//    does there ALWAYS exist q_* with quadRank(q_* + a*P + b*Q) <= 2 and 2*|biasSum(P*Q + q_*)| > 2^n?
// 3. Test r=3 (rank4 * rank2) strict bias: does P*Q with quadRank(P)=4, quadRank(Q)=2
//    EVER fail to have a strict > 1/2 bias shift q_*? And what is min quadRank(q_* mod span(P,Q))?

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

// Fast Walsh-Hadamard transform on length N = 1<<n
int max_abs_walsh(const vector<uint8_t>& f) {
    int N = f.size();
    vector<int> a(N);
    for (int i = 0; i < N; i++) a[i] = f[i] ? -1 : 1;
    for (int len = 1; len < N; len <<= 1) {
        for (int i = 0; i < N; i += 2 * len) {
            for (int j = 0; j < len; j++) {
                int u = a[i + j], v = a[i + j + len];
                a[i + j] = u + v;
                a[i + j + len] = u - v;
            }
        }
    }
    int mx = 0;
    for (int x : a) mx = max(mx, abs(x));
    return mx;
}

int main() {
    vector<AltMat> trunc4 = {
        from_pairs8({{0,4}}),
        from_pairs8({{0,5},{1,4}}),
        from_pairs8({{0,6},{1,5},{2,4}}),
        from_pairs8({{0,7},{1,6},{2,5},{3,4}})
    };
    vector<pair<string, int>> reps = {
        {"a2+b1 (16)", (1<<2)|(1<<5)},
        {"a2+b2 (16)", (1<<2)|(1<<6)},
        {"a2    ( 8)", (1<<2)},
        {"a2+b0 ( 8)", (1<<2)|(1<<4)},
        {"a1    ( 4)", (1<<1)},
        {"a1+b0 ( 4)", (1<<1)|(1<<4)},
        {"a1+b1 ( 4)", (1<<1)|(1<<5)},
    };
    cout << "=== 1. Polar-rank spectra of the 7 a2/a1 orbits ===" << endl;
    for (auto& [lbl, L] : reps) {
        vector<AltMat> rm;
        for (auto& M : trunc4) rm.push_back(restrict_mat(M, L));
        map<int, int> hist;
        vector<int> rk2_masks;
        for (int mask = 1; mask < 16; mask++) {
            AltMat S(7);
            for (int k = 0; k < 4; k++) if ((mask >> k) & 1)
                for (int i = 0; i < 7; i++) S.row[i] ^= rm[k].row[i];
            int r = S.rank();
            hist[r]++;
            if (r == 2) rk2_masks.push_back(mask);
        }
        cout << "  " << lbl << ": ";
        for (auto& [r, c] : hist) cout << "rk" << r << ":" << c << " ";
        cout << " | rk2 masks:";
        for (int m : rk2_masks) cout << " " << m;
        cout << endl;
    }

    // 2. Test rank_le_2_product_strict_bias_rk2 in the DISJOINT FLATS case on n=6!
    // Specifically: P = u1*v1 + c1, Q = (u1+v1)*v2 + c2, where c1, c2 are arbitrary affine forms on F2^6!
    // Check if there ALWAYS exists a single wedge w (rank <= 2) + a*P + b*Q with max_abs_walsh(P*Q + w + a*P + b*Q) > 32 (= 2^5)!
    cout << "\n=== 2. Testing rank_le_2_product_strict_bias_rk2 (disjoint flats case, n=6) ===" << endl;
    {
        int n = 6, N = 64;
        // Fix u1 = x0, v1 = x1, u2 = x0+x1, v2 = x2 (canonical up to GL(6,2) since u1,v1,v2 indep; also check v2 in span(u1,v1)!)
        // Wait: if v2 in span(u1,v1), then u2=u1+v1 and v2=u1 -> u2*v2 = u1*(u1+v1) = u1 + u1*v1 -> Q = P + aff!
        // So the ONLY genuinely rank2*rank2 disjoint case has u1, v1, v2 linearly independent -> WLOG x0, x1, x2!
        // Test ALL affine c1, c2 (random 20000 pairs, including ALL edge cases of c1, c2 constants and overlaps)!
        mt19937 rng(42);
        // Precompute all 651 rank-2 wedges on n=6 (plus 0)
        vector<vector<uint8_t>> wedges;
        wedges.push_back(vector<uint8_t>(N, 0));
        for (int u = 1; u < 64; u++)
            for (int v = u + 1; v < 64; v++)
                if ((u ^ v) > v) {
                    vector<uint8_t> w(N);
                    for (int x = 0; x < N; x++)
                        w[x] = (__builtin_parity(u & x)) & (__builtin_parity(v & x));
                    wedges.push_back(w);
                }
        int fails = 0, tested = 0;
        for (int trial = 0; trial < 2000; trial++) {
            int c1m = rng() % 64, c1b = rng() & 1;
            int c2m = rng() % 64, c2b = rng() & 1;
            vector<uint8_t> P(N), Q(N), PQ(N);
            for (int x = 0; x < N; x++) {
                int x0 = (x>>0)&1, x1 = (x>>1)&1, x2 = (x>>2)&1;
                int c1 = __builtin_parity(c1m & x) ^ c1b;
                int c2 = __builtin_parity(c2m & x) ^ c2b;
                P[x] = (x0 & x1) ^ c1;
                Q[x] = ((x0 ^ x1) & x2) ^ c2;
                PQ[x] = P[x] & Q[x];
            }
            tested++;
            bool ok = false;
            // First try ONLY q_* = (x0 + c1) * c2 (1 wedge!) + a*P + b*Q, AND c1*c2 + a*P + b*Q, AND all wedges!
            // Quick check: first check the 2 natural 1-wedge candidates:
            // (a) c1*c2 + a*P + b*Q; (b) (x0+c1)*c2 + a*P + b*Q; (c) (x1+c1)*c2 + a*P + b*Q; (d) (x2+c2)*c1 + a*P + b*Q;
            vector<uint8_t> cand(N);
            for (int mode = 0; mode < 6 && !ok; mode++) {
                for (int a = 0; a < 2 && !ok; a++) {
                    for (int b = 0; b < 2 && !ok; b++) {
                        for (int x = 0; x < N; x++) {
                            int x0=(x>>0)&1, x1=(x>>1)&1, x2=(x>>2)&1;
                            int c1 = __builtin_parity(c1m & x) ^ c1b;
                            int c2 = __builtin_parity(c2m & x) ^ c2b;
                            int q = 0;
                            if (mode == 0) q = c1 & c2;
                            else if (mode == 1) q = (x0 ^ c1) & c2;
                            else if (mode == 2) q = (x1 ^ c1) & c2;
                            else if (mode == 3) q = (x2 ^ c2) & c1;
                            else if (mode == 4) q = (x0 ^ x1) & c1;
                            else if (mode == 5) q = (x0 ^ x1) & c2;
                            cand[x] = PQ[x] ^ q ^ (a ? P[x] : 0) ^ (b ? Q[x] : 0);
                        }
                        if (max_abs_walsh(cand) > 32) ok = true;
                    }
                }
            }
            if (!ok) {
                // Exhaustive over all 652 wedges + a*P + b*Q!
                for (auto& w : wedges) {
                    if (ok) break;
                    for (int a = 0; a < 2 && !ok; a++)
                        for (int b = 0; b < 2 && !ok; b++) {
                            for (int x = 0; x < N; x++)
                                cand[x] = PQ[x] ^ w[x] ^ (a ? P[x] : 0) ^ (b ? Q[x] : 0);
                            if (max_abs_walsh(cand) > 32) ok = true;
                        }
                }
            }
            if (!ok) {
                fails++;
                if (fails <= 3)
                    cout << "  FAIL! c1m=" << c1m << " c1b=" << c1b << " c2m=" << c2m << " c2b=" << c2b << endl;
            }
        }
        cout << "  Tested " << tested << " disjoint rank2*rank2 pairs: FAILS = " << fails << endl;
    }

    // 3. Test rank4 * rank2 strict bias on n=6 (P = x0*x1 + x2*x3 + c1, Q = u*v + c2)!
    cout << "\n=== 3. Testing rank4 * rank2 strict >1/2 bias (n=6) ===" << endl;
    {
        int n = 6, N = 64;
        mt19937 rng(777);
        int no_rk2_shift = 0, no_any_quad_shift = 0;
        vector<vector<uint8_t>> wedges;
        wedges.push_back(vector<uint8_t>(N, 0));
        for (int u = 1; u < 64; u++)
            for (int v = u + 1; v < 64; v++)
                if ((u ^ v) > v) {
                    vector<uint8_t> w(N);
                    for (int x = 0; x < N; x++)
                        w[x] = (__builtin_parity(u & x)) & (__builtin_parity(v & x));
                    wedges.push_back(w);
                }
        for (int trial = 0; trial < 300; trial++) {
            int u = 1 + rng()%63, v = 1 + rng()%63;
            if (u == v) continue;
            int c1m = rng()%64, c1b = rng()&1, c2m = rng()%64, c2b = rng()&1;
            vector<uint8_t> P(N), Q(N), PQ(N);
            for (int x = 0; x < N; x++) {
                int x0=(x>>0)&1, x1=(x>>1)&1, x2=(x>>2)&1, x3=(x>>3)&1;
                P[x] = (x0 & x1) ^ (x2 & x3) ^ __builtin_parity(c1m & x) ^ c1b;
                Q[x] = (__builtin_parity(u & x) & __builtin_parity(v & x)) ^ __builtin_parity(c2m & x) ^ c2b;
                PQ[x] = P[x] & Q[x];
            }
            bool ok_rk2 = false;
            vector<uint8_t> cand(N);
            for (auto& w : wedges) {
                if (ok_rk2) break;
                for (int a = 0; a < 2 && !ok_rk2; a++)
                    for (int b = 0; b < 2 && !ok_rk2; b++) {
                        for (int x = 0; x < N; x++)
                            cand[x] = PQ[x] ^ w[x] ^ (a ? P[x] : 0) ^ (b ? Q[x] : 0);
                        if (max_abs_walsh(cand) > 32) ok_rk2 = true;
                    }
            }
            if (!ok_rk2) no_rk2_shift++;
        }
        cout << "  Out of ~300 random rank4*rank2 on n=6, fails 1-wedge shift: " << no_rk2_shift << endl;
    }
    return 0;
}
