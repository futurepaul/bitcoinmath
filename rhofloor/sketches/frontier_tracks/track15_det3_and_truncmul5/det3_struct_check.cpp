#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
using namespace std;

// Deep structural checks on det_3 and its 6 slices:
// 1. On det3_rk3_tr=0 and det3_rk3_tr=1: check ALL D_{h1}D_{h2}f = 0 two-planes to see how many have qMC(D_{h1}f, D_{h2}f) <= 3!
// 2. On det3_rk2_a+e=1: verify exact qMC(D_{h1}f, D_{h2}f) for the 4 surviving (4,4,4) two-planes!
// 3. On det_3 (n=9): check ALL pairs of rank-1/rank-2/rank-3... wait: check whether det_3 = P1*Q1 + P2*Q2 + Q0
//    is possible for ANY quadratics P1, Q1, P2, Q2, Q0 — AND check exact 7-AND circuits for det3_rk2_a+e=0, det3_rk2_a+e=1, det3_rk3!
// 4. Print explicit 7-AND circuit for det3_rk2_a+e=0 and det3_rk2_a+e=1 (from the 4-AND cofactor witness we just discovered!!)!

struct TT {
    uint64_t w[8];
    TT() { memset(w, 0, sizeof(w)); }
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline bool get(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    inline void ixor(const TT& o, int nw) { for (int i = 0; i < nw; i++) w[i] ^= o.w[i]; }
};

static inline int gf2_rank_mat(const uint16_t* rows, int n) {
    uint16_t r[16];
    memcpy(r, rows, n * sizeof(uint16_t));
    int rk = 0;
    for (int col = 0; col < n; col++) {
        int piv = -1;
        for (int i = rk; i < n; i++) if ((r[i] >> col) & 1) { piv = i; break; }
        if (piv == -1) continue;
        swap(r[rk], r[piv]);
        for (int i = 0; i < n; i++) if (i != rk && ((r[i] >> col) & 1)) r[i] ^= r[rk];
        rk++;
    }
    return rk;
}

static int det3_eval(int a[9]) {
    return (a[0]*(a[4]*a[8] ^ a[5]*a[7]) ^
            a[1]*(a[3]*a[8] ^ a[5]*a[6]) ^
            a[2]*(a[3]*a[7] ^ a[4]*a[6])) & 1;
}

// Check if two n-var alternating matrices (M1, M2) have qMC <= 3!
// Two distinct nonzero matrices M1, M2 (span has 3 nonzero elements M1, M2, M3 = M1^M2)
// have qMC <= 3 iff there exists a rank-2 wedge w such that (M1 + w, M2 + w, M3 + w) contains
// enough rank-2 wedges... simpler:
// Let T = span(M1, M2). For 3 rank-2 wedges w1, w2, w3 to span T:
// Their images mod T span a dim <= 1 subspace {0, c}!
// So we need 3 wedges in T U (c + T) spanning T!
bool qmc2_le_3(int n, const uint16_t M1[16], const uint16_t M2[16]) {
    auto pack = [&](const uint16_t M[16]) {
        uint64_t v = 0; int idx = 0;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++, idx++)
                if ((M[i] >> j) & 1) v |= (1ULL << idx);
        return v;
    };
    uint64_t t1 = pack(M1), t2 = pack(M2);
    if (t1 == 0 || t2 == 0 || t1 == t2) {
        // dim <= 1: qMC <= 3 iff rank <= 6
        uint16_t Z[16]; memcpy(Z, t1 ? M1 : M2, 16*sizeof(uint16_t));
        return gf2_rank_mat(Z, n) <= 6;
    }
    uint64_t basis[2] = { t1, t2 };
    if (basis[0] < basis[1]) swap(basis[0], basis[1]);
    if ((basis[1] ^ basis[0]) < basis[1]) basis[1] ^= basis[0];
    if (basis[0] < basis[1]) swap(basis[0], basis[1]);
    auto canon = [&](uint64_t x) {
        if ((x ^ basis[0]) < x) x ^= basis[0];
        if ((x ^ basis[1]) < x) x ^= basis[1];
        return x;
    };
    // Any rank-2 wedge in c + T gives a bit in mask[c] (which of the 4 coset elements is rank-2)
    // Wait: we need span of rank-2 wedges in T U (c+T) to contain T!
    // Check c = 0 first:
    uint64_t elems[4] = { 0, t1, t2, t1 ^ t2 };
    // Quick rank check on T itself:
    int rkT[4];
    for (int m = 0; m < 4; m++) {
        uint16_t C[16] = {};
        for (int i = 0; i < n; i++) C[i] = ((m&1)?M1[i]:0) ^ ((m&2)?M2[i]:0);
        rkT[m] = gf2_rank_mat(C, n);
    }
    // If any element of T has rank >= 8, impossible for 3 wedges!
    if (rkT[1] >= 8 || rkT[2] >= 8 || rkT[3] >= 8) return false;
    // Count rank-2 elements inside T:
    int rk2_in_T_mask = 0;
    for (int m = 1; m < 4; m++) if (rkT[m] == 2) rk2_in_T_mask |= (1 << m);
    if (__builtin_popcount(rk2_in_T_mask) >= 2) return true; // already qMC <= 2!

    // Otherwise, we need a coset c != 0 such that the rank-2 wedges in (c + T) together with rk2_in_T_mask
    // span T!
    // Wait: in c + T, an element c + t_m is rank-2 iff t_m + w = c (where w is rank-2)!
    // So for ANY rank-2 wedge w, c = canon(w), and its offset inside T is determined by which t_m equals w ^ c!
    // Actually: if w is rank-2, does there exist w' in c + T?
    // Equivalently, TWO elements c + t_a and c + t_b are rank-2 iff w1 = c + t_a, w2 = c + t_b are rank-2 with w1 ^ w2 = t_a ^ t_b in T!
    // EVEN SIMPLER!!
    // T <= span(w1, w2, w3) with dim(T) = 2 iff EITHER:
    //   (a) Some t_m in T has rank 2 (say t1), AND t2 = w2 ^ w3 (sum of two rank-2 wedges, i.e., rank(t2) <= 4!), OR
    //   (b) NO t_m has rank 2, AND there exist 3 rank-2 wedges w1, w2, w3 with w1 ^ w2 = t1 and w1 ^ w3 = t2 (so w2 ^ w3 = t1 ^ t2)!
    // WAIT A SECOND!! CHECK (a) AND (b)!!
    // In (a): if rk(t1) = 2 and rk(t2) <= 4 (or rk(t1^t2) <= 4), then t1 is 1 wedge and t2 is <= 2 wedges -> ALWAYS qMC <= 3!!
    if (rk2_in_T_mask) {
        // Check if one of the OTHER two elements has rank <= 4
        for (int m = 1; m < 4; m++) if (!(rk2_in_T_mask & (1 << m)) && rkT[m] <= 4) return true;
        return false; // e.g. (2, 6, 6) -> FALSE!
    }
    // In (b): NO element of T has rank 2!
    // Then EVERY element of T must be a sum of 2 or 3 wedges from {w1, w2, w3}!
    // Wait: the 3 wedges w1, w2, w3 give 7 nonzero sums:
    //   3 singletons (rk 2): none can be in T!
    //   3 pairs (rk <= 4): w1^w2, w1^w3, w2^w3
    //   1 triple (rk <= 6): w1^w2^w3
    // Since T is a 2-plane (3 nonzero elements) containing NO singletons, T MUST either be:
    //   Type 1: {w1^w2, w1^w3, w2^w3} (all 3 pairs! So rk(t1), rk(t2), rk(t3) <= 4, AND w1 is a rank-2 wedge such that w1^t1 and w1^t2 are BOTH rank-2!)
    //   Type 2: {w1^w2, w3^w1^w2? No, sum of w1^w2 and w1^w2^w3 is w3 (a singleton -> impossible!)!
    //   HOLD ON!! CHECK ALL 2-PLANES IN F_2^3 AVOIDING {e1, e2, e3}!!
    //   There is ONLY ONE 2-plane in F_2^3 avoiding {e1, e2, e3}: the EVEN-WEIGHT 2-PLANE {e1+e2, e1+e3, e2+e3}!!
    //   WAIT A SECOND!! IS THAT TRUE?!
    //   Check! The 4 remaining vectors are e1+e2, e1+e3, e2+e3, e1+e2+e3.
    //   Any 2-plane containing e1+e2+e3 and e1+e2 ALSO contains (e1+e2+e3)+(e1+e2) = e3 (a singleton)!!
    //   SO TYPE 2 DOES NOT EXIST!!
    //   THEREFORE: If T has NO rank-2 element, then qMC(T) <= 3 IFF:
    //     1) ALL THREE nonzero elements of T have rank 4 (NOT 6!!), AND
    //     2) There exists a rank-2 wedge w such that rk(w + t1) == 2 AND rk(w + t2) == 2!!
    if (rkT[1] != 4 || rkT[2] != 4 || rkT[3] != 4) return false;

    // Test all rank-2 wedges w on n vars! (for n=8, only 10795 wedges — actually only wedges supported on colspace(t1) + colspace(t2)!)
    int N = 1 << n;
    for (int u = 1; u < N; u++) {
        for (int v = u + 1; v < N; v++) {
            if ((u ^ v) < v) continue;
            // Construct wedge matrix W
            uint16_t A[16], B[16];
            for (int i = 0; i < n; i++) {
                uint16_t row = 0;
                if ((u >> i) & 1) row ^= v;
                if ((v >> i) & 1) row ^= u;
                row &= ~(1u << i);
                A[i] = M1[i] ^ row;
                B[i] = M2[i] ^ row;
            }
            if (gf2_rank_mat(A, n) == 2 && gf2_rank_mat(B, n) == 2) return true;
        }
    }
    return false;
}

void analyze_slice_2planes(int type, int c_val) {
    int n = 8, N = 256;
    TT tt;
    string name = (type==1 ? "rk1_a=" : type==2 ? "rk2_a+e=" : "rk3_tr=") + to_string(c_val);
    for (int x = 0; x < N; x++) {
        int a[9];
        if (type == 1) { a[0]=c_val; for(int i=0;i<8;i++) a[i+1]=(x>>i)&1; }
        else if (type == 2) {
            a[0]=(x>>0)&1; a[1]=(x>>1)&1; a[2]=(x>>2)&1; a[3]=(x>>3)&1;
            a[4]=a[0]^c_val;
            a[5]=(x>>4)&1; a[6]=(x>>5)&1; a[7]=(x>>6)&1; a[8]=(x>>7)&1;
        } else {
            for(int i=0;i<8;i++) a[i]=(x>>i)&1;
            a[8]=a[0]^a[4]^c_val;
        }
        if (det3_eval(a)) tt.set(x);
    }
    vector<array<uint16_t, 16>> PM(N);
    for (int h = 1; h < N; h++) {
        PM[h].fill(0);
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                int v = tt.get(0)^tt.get(h)^tt.get(1<<i)^tt.get(h^(1<<i))
                      ^ tt.get(1<<j)^tt.get(h^(1<<j))^tt.get((1<<i)|(1<<j))^tt.get(h^(1<<i)^(1<<j));
                if (v) { PM[h][i] |= (1u<<j); PM[h][j] |= (1u<<i); }
            }
    }

    int c0_tot = 0, c0_qmc3 = 0, c1_tot = 0, c1_qmc3 = 0;
    map<array<int,3>, int> c0_hist, c1_hist;
    for (int h1 = 1; h1 < N; h1++) {
        for (int h2 = h1 + 1; h2 < N; h2++) {
            int h3 = h1 ^ h2;
            if (h3 < h2) continue;
            int c0 = tt.get(0)^tt.get(h1)^tt.get(h2)^tt.get(h3);
            bool ok = true;
            for (int i = 0; i < n; i++) {
                int x = 1 << i;
                if ((tt.get(x)^tt.get(x^h1)^tt.get(x^h2)^tt.get(x^h3)) != c0) { ok = false; break; }
            }
            if (!ok) continue;
            array<int,3> rks = {
                gf2_rank_mat(PM[h1].data(), n),
                gf2_rank_mat(PM[h2].data(), n),
                gf2_rank_mat(PM[h3].data(), n)
            };
            sort(rks.begin(), rks.end());
            bool q3 = qmc2_le_3(n, PM[h1].data(), PM[h2].data());
            if (c0 == 0) { c0_tot++; if (q3) c0_qmc3++; c0_hist[rks]++; }
            else { c1_tot++; if (q3) c1_qmc3++; c1_hist[rks]++; }
        }
    }
    cout << "=== " << name << " ===\n";
    cout << "  D_{h1}D_{h2}f = 0: total=" << c0_tot << ", EXACT qMC<=3: " << c0_qmc3 << "  rks:";
    for (auto& [k,v] : c0_hist) cout << " ("<<k[0]<<","<<k[1]<<","<<k[2]<<"):"<<v;
    cout << "\n";
    cout << "  D_{h1}D_{h2}f = 1: total=" << c1_tot << ", EXACT qMC<=3: " << c1_qmc3 << "  rks:";
    for (auto& [k,v] : c1_hist) cout << " ("<<k[0]<<","<<k[1]<<","<<k[2]<<"):"<<v;
    cout << "\n";
}

// Find explicit 4-AND witness for rk2 cofactors (ac+bf, af+cd, bd) on 5 vars (a=0, b=1, c=2, d=3, f=4)!
void find_rk2_7and_witness() {
    cout << "\n=== Finding explicit 4-AND witness for rk2 cofactors (ac+bf, af+cd, bd) ===\n";
    int n = 5;
    auto mk = [&](vector<pair<int,int>> pairs) {
        uint64_t v = 0;
        for (auto [p, q] : pairs) {
            int idx = 0;
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++, idx++)
                    if (i == p && j == q) v ^= (1ULL << idx);
        }
        return v;
    };
    uint64_t T[3] = { mk({{0,2},{1,4}}), mk({{0,4},{2,3}}), mk({{1,3}}) };
    // Generate all rank-2 wedges on 5 vars
    struct Wedge { int u, v; uint64_t m; };
    vector<Wedge> ws;
    for (int u = 1; u < 32; u++)
        for (int v = u + 1; v < 32; v++) if ((u ^ v) > v) {
            uint64_t m = 0; int idx = 0;
            for (int i = 0; i < 5; i++) {
                int ui=(u>>i)&1, vi=(v>>i)&1;
                for (int j = i + 1; j < 5; j++, idx++)
                    if ((ui & ((v>>j)&1)) ^ (vi & ((u>>j)&1))) m |= (1ULL << idx);
            }
            ws.push_back({u, v, m});
        }
    auto fmt5 = [&](int x) {
        const char* nm[5] = {"a","b","c","d","f"};
        string s;
        for (int i = 0; i < 5; i++) if ((x >> i) & 1) { if (!s.empty()) s += "+"; s += nm[i]; }
        return s;
    };
    // We know T[2] = bd is already a wedge! Try T[2] + 3 other wedges, or any 4 wedges via coset trick:
    unordered_map<uint64_t, vector<int>> mp;
    uint64_t basis[3] = { T[0], T[1], T[2] };
    // RREF basis
    for (int i = 0; i < 3; i++) {
        for (int j = i + 1; j < 3; j++) if (basis[j] > basis[i]) swap(basis[i], basis[j]);
        for (int j = i + 1; j < 3; j++) if ((basis[j] ^ basis[i]) < basis[j]) basis[j] ^= basis[i];
    }
    auto canon = [&](uint64_t x) {
        for (int i = 0; i < 3; i++) if ((x ^ basis[i]) < x) x ^= basis[i];
        return x;
    };
    for (int i = 0; i < (int)ws.size(); i++) mp[canon(ws[i].m)].push_back(i);
    for (auto& [c, idxs] : mp) {
        if (c == 0) continue;
        vector<int> pool = mp[0];
        pool.insert(pool.end(), idxs.begin(), idxs.end());
        // Select up to 4 independent wedges from pool spanning T
        vector<int> chosen;
        vector<uint64_t> pb;
        for (int id : pool) {
            uint64_t x = ws[id].m;
            for (uint64_t b : pb) if ((x ^ b) < x) x ^= b;
            if (x) {
                chosen.push_back(id);
                pb.push_back(x);
                for (int j = (int)pb.size()-1; j > 0 && pb[j] > pb[j-1]; j--) swap(pb[j], pb[j-1]);
            }
        }
        bool ok = true;
        for (int i = 0; i < 3; i++) {
            uint64_t x = T[i];
            for (uint64_t b : pb) if ((x ^ b) < x) x ^= b;
            if (x != 0) ok = false;
        }
        if (ok && chosen.size() <= 4) {
            cout << "  FOUND " << chosen.size() << "-AND cofactor witness!\n";
            for (int j = 0; j < (int)chosen.size(); j++) {
                auto& w = ws[chosen[j]];
                cout << "    p" << j << " = (" << fmt5(w.u) << ") * (" << fmt5(w.v) << ")\n";
            }
            // Solve for T[0], T[1], T[2]
            for (int t = 0; t < 3; t++) {
                for (int mask = 0; mask < (1 << chosen.size()); mask++) {
                    uint64_t sum = 0;
                    for (int j = 0; j < (int)chosen.size(); j++) if ((mask >> j) & 1) sum ^= ws[chosen[j]].m;
                    if (sum == T[t]) {
                        cout << "    Q" << t << " =";
                        for (int j = 0; j < (int)chosen.size(); j++) if ((mask >> j) & 1) cout << " p" << j;
                        cout << "\n";
                    }
                }
            }
            break;
        }
    }
}

int main() {
    analyze_slice_2planes(2, 1);
    analyze_slice_2planes(3, 0);
    analyze_slice_2planes(3, 1);
    find_rk2_7and_witness();
    return 0;
}
