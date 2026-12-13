#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
using namespace std;

// 1. Verify the 4 surviving (4,4,4) 2-planes of det3_rk2_a+e=1 (closing MC(det3_rk2_a+e=1) >= 5 -> MC(det_3) >= 6!).
// 2. Exhaustively classify ALL codim-3 linear subspaces S <= M_3(F_2) on which deg(det_3|_S) <= 2
//    (up to GL_3(F_2) x GL_3(F_2) symmetry!) and compute the exact polar-rank spectrum & qMC of (Q1, Q2, Q3)
//    for every single one — definitively deciding whether ANY 7-AND depth-2 (lin * quad) circuit exists for det_3!
// 3. Also test exact qMC of the 3 cofactors in det3_rk2_a+e=0 and det3_rk2_a+e=1 (finding 7-AND or 6-AND circuits for slices!).

struct TT {
    uint64_t w[8];
    TT() { memset(w, 0, sizeof(w)); }
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline bool get(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    inline void ixor(const TT& o, int nw) { for (int i = 0; i < nw; i++) w[i] ^= o.w[i]; }
    static inline TT bit_and(const TT& a, const TT& b, int nw) {
        TT r; for (int i = 0; i < nw; i++) r.w[i] = a.w[i] & b.w[i]; return r;
    }
    TT mobius(int n) const {
        TT r = *this;
        int nw = max(1, 1 << max(0, n - 6));
        for (int i = 0; i < nw; i++) {
            uint64_t x = r.w[i];
            if (n >= 1) x ^= (x & 0x5555555555555555ULL) << 1;
            if (n >= 2) x ^= (x & 0x3333333333333333ULL) << 2;
            if (n >= 3) x ^= (x & 0x0F0F0F0F0F0F0F0FULL) << 4;
            if (n >= 4) x ^= (x & 0x00FF00FF00FF00FFULL) << 8;
            if (n >= 5) x ^= (x & 0x0000FFFF0000FFFFULL) << 16;
            if (n >= 6) x ^= (x & 0x00000000FFFFFFFFULL) << 32;
            if (n < 6) x &= ((1ULL << (1 << n)) - 1ULL);
            r.w[i] = x;
        }
        for (int b = 6; b < n; b++) {
            int step = 1 << (b - 6);
            for (int i = 0; i < nw; i += 2 * step)
                for (int j = 0; j < step; j++)
                    r.w[i + step + j] ^= r.w[i + j];
        }
        return r;
    }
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

// ---------- PART 1: Check the 4 surviving (4,4,4) 2-planes on det3_rk2_a+e=1 ----------
void check_rk2_1_survivors() {
    cout << "=== PART 1: Checking all 16 D_{h1}D_{h2}f = 1 two-planes of det3_rk2_a+e=1 ===\n";
    int n = 8, N = 256, nw = 4;
    TT tt;
    for (int x = 0; x < N; x++) {
        int a[9];
        a[0]=(x>>0)&1; a[1]=(x>>1)&1; a[2]=(x>>2)&1; a[3]=(x>>3)&1;
        a[4]=a[0]^1;
        a[5]=(x>>4)&1; a[6]=(x>>5)&1; a[7]=(x>>6)&1; a[8]=(x>>7)&1;
        if (det3_eval(a)) tt.set(x);
    }
    auto get_deriv = [&](int h) {
        TT d;
        for (int x = 0; x < N; x++) if (tt.get(x) ^ tt.get(x ^ h)) d.set(x);
        return d;
    };
    auto polar_rk = [&](const TT& f) {
        uint16_t M[16] = {};
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++) {
                int v = f.get(0) ^ f.get(1<<i) ^ f.get(1<<j) ^ f.get((1<<i)|(1<<j));
                if (v) { M[i] |= (1u<<j); M[j] |= (1u<<i); }
            }
        return gf2_rank_mat(M, n);
    };
    auto poly_deg = [&](const TT& f) {
        TT a = f.mobius(n);
        int deg = 0;
        for (int m = 0; m < N; m++) if (a.get(m)) deg = max(deg, __builtin_popcount(m));
        return deg;
    };

    int cnt = 0;
    for (int h1 = 1; h1 < N; h1++) {
        for (int h2 = h1 + 1; h2 < N; h2++) {
            int h3 = h1 ^ h2;
            if (h3 < h2) continue;
            int c0 = tt.get(0) ^ tt.get(h1) ^ tt.get(h2) ^ tt.get(h3);
            if (c0 != 1) continue;
            bool ok = true;
            for (int i = 0; i < n; i++) {
                int x = 1 << i;
                if ((tt.get(x) ^ tt.get(x^h1) ^ tt.get(x^h2) ^ tt.get(x^h3)) != 1) { ok = false; break; }
            }
            if (!ok) continue;
            cnt++;
            TT d1 = get_deriv(h1), d2 = get_deriv(h2), d3 = get_deriv(h3);
            int r1 = polar_rk(d1), r2 = polar_rk(d2), r3 = polar_rk(d3);
            // Check deg(tt ^ (d1 ^ c1) & (d2 ^ c2)) for all c1, c2 in {0, 1}!
            int min_deg = 99;
            for (int c1 = 0; c1 < 2; c1++) {
                for (int c2 = 0; c2 < 2; c2++) {
                    TT p1 = d1, p2 = d2;
                    if (c1) for (int wi = 0; wi < nw; wi++) p1.w[wi] ^= ~0ULL;
                    if (c2) for (int wi = 0; wi < nw; wi++) p2.w[wi] ^= ~0ULL;
                    TT rem = TT::bit_and(p1, p2, nw);
                    rem.ixor(tt, nw);
                    min_deg = min(min_deg, poly_deg(rem));
                }
            }
            if (r1 <= 4 && r2 <= 4 && r3 <= 4) {
                cout << "  Survivor (4,4,4): h1=" << h1 << " h2=" << h2
                     << " rks=(" << r1 << "," << r2 << "," << r3 << ")"
                     << " min_deg(f + (D_{h1}f+c1)(D_{h2}f+c2)) = " << min_deg << "\n";
            }
        }
    }
    cout << "  Total D_{h1}D_{h2}f=1 planes checked: " << cnt << "\n\n";
}

// ---------- PART 2: Exhaustive codim-3 deg<=2 subspaces of det_3 ----------
// Generate GL(3, F_2) (168 matrices)
vector<array<uint8_t, 3>> gen_gl3() {
    vector<array<uint8_t, 3>> res;
    for (int r0 = 1; r0 < 8; r0++)
        for (int r1 = 1; r1 < 8; r1++) if (r1 != r0)
            for (int r2 = 1; r2 < 8; r2++) if (r2 != r0 && r2 != r1 && r2 != (r0 ^ r1))
                res.push_back({(uint8_t)r0, (uint8_t)r1, (uint8_t)r2});
    assert(res.size() == 168);
    return res;
}

// Apply A -> P * A * Q (A encoded as 9-bit mask, row r col c is bit 3*r + c)
static inline int apply_gl3(int A, const array<uint8_t, 3>& P, const array<uint8_t, 3>& Q) {
    // First B = P * A
    uint8_t Arow[3] = { (uint8_t)(A & 7), (uint8_t)((A >> 3) & 7), (uint8_t)((A >> 6) & 7) };
    uint8_t Brow[3] = {};
    for (int r = 0; r < 3; r++)
        for (int k = 0; k < 3; k++)
            if ((P[r] >> k) & 1) Brow[r] ^= Arow[k];
    // Then C = B * Q (row r of C has bit c = sum_k Brow[r]_k * Q[k]_c)
    int C = 0;
    for (int r = 0; r < 3; r++) {
        uint8_t row = 0;
        for (int k = 0; k < 3; k++) if ((Brow[r] >> k) & 1) row ^= Q[k];
        C |= ((int)row << (3 * r));
    }
    return C;
}

static inline int mat_rank3(int A) {
    uint8_t r[3] = { (uint8_t)(A & 7), (uint8_t)((A >> 3) & 7), (uint8_t)((A >> 6) & 7) };
    int rk = 0;
    for (int col = 0; col < 3; col++) {
        int piv = -1;
        for (int i = rk; i < 3; i++) if ((r[i] >> col) & 1) { piv = i; break; }
        if (piv == -1) continue;
        swap(r[rk], r[piv]);
        for (int i = 0; i < 3; i++) if (i != rk && ((r[i] >> col) & 1)) r[i] ^= r[rk];
        rk++;
    }
    return rk;
}

// Check if 3 quadratic forms on 6 vars (represented as 6x6 skew-sym matrices, 15 bits) have qMC <= 4!
// Exact check over all C(15... wait: rank-2 wedges on 6 vars = (63*62)/6 = 651!).
// Actually, check BOTH: polar-rank spectrum of the 7 nonzero linear combinations, AND exact qMC <= 4!
bool check_qmc_le_4_on_n(int n, const vector<uint16_t>& M0, const vector<uint16_t>& M1, const vector<uint16_t>& M2) {
    // Represent skew-sym nxn matrix as uint64_t of upper triangle (n*(n-1)/2 <= 36 bits for n <= 9)
    auto pack = [&](const vector<uint16_t>& M) {
        uint64_t v = 0; int idx = 0;
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++, idx++)
                if ((M[i] >> j) & 1) v |= (1ULL << idx);
        return v;
    };
    uint64_t target[3] = { pack(M0), pack(M1), pack(M2) };
    // Compute 7 nonzero combinations and their ranks
    uint64_t span7[8];
    span7[0] = 0;
    for (int mask = 1; mask < 8; mask++) {
        uint64_t v = 0;
        if (mask & 1) v ^= target[0];
        if (mask & 2) v ^= target[1];
        if (mask & 4) v ^= target[2];
        span7[mask] = v;
    }
    // Check if any nonzero target combination has rank > 8 (impossible for 4 wedges -> wait: max rank of 4 wedges is 8!)
    // Collect all rank-2 wedges u ^ v on F_2^n (for n <= 9, at most (511*510)/6 = 43435 wedges)
    // Wait: we want to know if there exist 4 rank-2 wedges w1,w2,w3,w4 whose span contains target[0], target[1], target[2]!
    // Equivalently: quotient space Q = Alt_n / span(target)!
    // In Q, w1,w2,w3,w4 span a subspace of dim <= 1 (since dim(span(w1..w4)) <= 4 and it contains a 3D space target!).
    // WAIT A SECOND!! GENIUS!!
    // If dim(target) = 3 and 4 wedges w1,w2,w3,w4 span target:
    // Projecting mod target: the images of w1,w2,w3,w4 in Alt_n / target lie in a 1D subspace {0, c}!
    // So EVERY w_i lies in target OR in c + target!!
    // Therefore: pick ANY coset c in Alt_n / target! Count how many wedges lie in target (say A) and in c + target (say B)!
    // We need 4 wedges from (target U (c + target)) that span all of target (dim 3) AND (if c != 0) hit c!
    // Wait: in fact, there are at most 8 matrices in target and 8 matrices in c + target!
    // Check if rank(A_i) == 2 for matrices in target:
    // Actually: if w in c + target has rank 2, then c = w mod target!
    // So we just bucket ALL rank-2 wedges by their canonical coset representative mod target!!
    // THAT TAKES O(#wedges) = 1 MILLISECOND!!

    // Build basis of target (up to 3 vectors) to canonicalize mod target
    uint64_t basis[3]; int dimT = 0;
    for (int i = 0; i < 3; i++) {
        uint64_t x = target[i];
        for (int j = 0; j < dimT; j++) x = min(x, x ^ basis[j]);
        if (x) { basis[dimT++] = x; sort(basis, basis + dimT, greater<uint64_t>()); }
    }
    auto canon = [&](uint64_t x) {
        for (int j = 0; j < dimT; j++) x = min(x, x ^ basis[j]);
        return x;
    };

    // Map coset -> bitmask of which elements of target (0..2^dimT - 1) have a rank-2 wedge in coset + t!
    // Actually easier: store the list of distinct elements in target U (c + target) that are rank-2!
    unordered_map<uint64_t, vector<uint64_t>> buckets;
    buckets.reserve(16384);
    int N = 1 << n;
    // Generate all rank-2 wedges u ^ v (1 <= u < v < N, u < (u^v) -> actually iterate u < v, deduplicate via u < v < u^v!)
    for (int u = 1; u < N; u++) {
        for (int v = u + 1; v < N; v++) {
            if ((u ^ v) < v) continue; // each 2-plane visited ONCE!
            uint64_t w = 0; int idx = 0;
            for (int i = 0; i < n; i++) {
                int ui = (u >> i) & 1, vi = (v >> i) & 1;
                for (int j = i + 1; j < n; j++, idx++) {
                    if ((ui & ((v >> j) & 1)) ^ (vi & ((u >> j) & 1))) w |= (1ULL << idx);
                }
            }
            uint64_t c = canon(w);
            buckets[c].push_back(w);
        }
    }
    // Deduplicate each bucket
    vector<uint64_t> zero_wedges = buckets[0];
    sort(zero_wedges.begin(), zero_wedges.end());
    zero_wedges.erase(unique(zero_wedges.begin(), zero_wedges.end()), zero_wedges.end());

    // Helper: does pool have <= 4 vectors spanning target?
    auto spans_target = [&](const vector<uint64_t>& pool) -> bool {
        // Compute dim of span of pool restricted... actually just check if target <= span(pool)!
        // Wait: if pool <= target U (c + target), then dim(span(pool)) <= dimT + 1 <= 4 ALREADY!
        // SO ANY 4 (OR FEWER!) INDEPENDENT VECTORS FROM pool SPAN target IFF target <= span(pool)!!
        uint64_t pb[64]; int pdim = 0;
        for (uint64_t x : pool) {
            for (int j = 0; j < pdim; j++) x = min(x, x ^ pb[j]);
            if (x) { pb[pdim++] = x; sort(pb, pb + pdim, greater<uint64_t>()); }
        }
        for (int i = 0; i < dimT; i++) {
            uint64_t x = basis[i];
            for (int j = 0; j < pdim; j++) x = min(x, x ^ pb[j]);
            if (x != 0) return false;
        }
        return true;
    };

    if (spans_target(zero_wedges)) return true; // qMC <= 3!
    for (auto& [c, vec] : buckets) {
        if (c == 0) continue;
        vector<uint64_t> pool = zero_wedges;
        pool.insert(pool.end(), vec.begin(), vec.end());
        if (spans_target(pool)) return true; // qMC <= 4!
    }
    return false;
}

void check_codim3_det3() {
    cout << "=== PART 2: Exhaustive codim-3 deg<=2 subspaces of det_3 (lin*quad 7-AND test!) ===\n";
    auto gl3 = gen_gl3();
    // Precompute cubic tensor T3 of det_3
    TT tt;
    for (int x = 0; x < 512; x++) {
        int a[9]; for (int i = 0; i < 9; i++) a[i] = (x >> i) & 1;
        if (det3_eval(a)) tt.set(x);
    }
    TT anf = tt.mobius(9);
    uint16_t T3[9][9] = {};
    for (int i = 0; i < 9; i++)
        for (int j = i + 1; j < 9; j++)
            for (int k = j + 1; k < 9; k++)
                if (anf.get((1<<i)|(1<<j)|(1<<k))) {
                    T3[i][j] |= (1u<<k); T3[j][i] |= (1u<<k);
                    T3[i][k] |= (1u<<j); T3[k][i] |= (1u<<j);
                    T3[j][k] |= (1u<<i); T3[k][j] |= (1u<<i);
                }
    auto eval_T3 = [&](int u, int v, int w) -> int {
        int res = 0;
        for (int i = 0; i < 9; i++) if ((u >> i) & 1)
            for (int j = 0; j < 9; j++) if ((v >> j) & 1)
                res ^= __builtin_parity(T3[i][j] & w);
        return res;
    };

    // Orbit reps of single nonzero functional l1 (under GL_3 x GL_3):
    // rk1: a (bit 0 = 1), rk2: a+e (bits 0,4 = 17), rk3: a+e+i (bits 0,4,8 = 273)
    int l1_reps[3] = { 1, 17, 273 };
    // For each l1_rep, find orbit reps of l2 (modulo stabilizer of l1_rep, AND l2 != 0, l2 != l1_rep)!
    vector<pair<int,int>> l12_reps;
    for (int r = 0; r < 3; r++) {
        int w1 = l1_reps[r];
        // Build stabilizer of w1 in GL_3 x GL_3
        vector<pair<int,int>> stab;
        for (int pi = 0; pi < 168; pi++)
            for (int qi = 0; qi < 168; qi++)
                if (apply_gl3(w1, gl3[pi], gl3[qi]) == w1)
                    stab.push_back({pi, qi});
        // Find orbits of w2 under stab (identifying w2 ~ w2 ^ w1 as same 2-plane!)
        vector<bool> vis(512, false);
        vis[0] = vis[w1] = true;
        int orb_cnt = 0;
        for (int w2 = 1; w2 < 512; w2++) {
            if (vis[w2]) continue;
            orb_cnt++;
            l12_reps.push_back({w1, w2});
            for (auto [pi, qi] : stab) {
                int img = apply_gl3(w2, gl3[pi], gl3[qi]);
                vis[img] = true;
                vis[img ^ w1] = true;
            }
        }
        cout << "  w1=" << w1 << " (rk " << mat_rank3(w1) << "): |stab|=" << stab.size()
             << ", l2 orbits (mod w1)=" << orb_cnt << "\n";
    }
    cout << "  Total (l1, l2) orbit reps: " << l12_reps.size() << " -> checking all l3 (512 each) = "
         << l12_reps.size() * 512 << " triples!\n";

    // Now test ALL triples (w1, w2, w3)!
    int hits = 0;
    int qmc4_hits = 0;
    map<string, int> hit_types;

    #pragma omp parallel for schedule(dynamic, 1)
    for (int idx = 0; idx < (int)l12_reps.size(); idx++) {
        int w1 = l12_reps[idx].first, w2 = l12_reps[idx].second;
        for (int w3 = 1; w3 < 512; w3++) {
            if (w3 == w1 || w3 == w2 || w3 == (w1 ^ w2)) continue;
            // RREF of [w1, w2, w3]
            int rows[3] = { w1, w2, w3 };
            int piv[3];
            bool indep = true;
            for (int i = 0; i < 3; i++) {
                if (rows[i] == 0) { indep = false; break; }
                piv[i] = __builtin_ctz(rows[i]);
                for (int j = 0; j < 3; j++) if (j != i && ((rows[j] >> piv[i]) & 1)) rows[j] ^= rows[i];
            }
            if (!indep) continue;
            // Basis of S = ker(w1, w2, w3) (dim 6!)
            int basis[6], d = 0;
            for (int i = 0; i < 9; i++) {
                if (i == piv[0] || i == piv[1] || i == piv[2]) continue;
                int v = (1 << i);
                for (int r = 0; r < 3; r++) if ((rows[r] >> i) & 1) v |= (1 << piv[r]);
                basis[d++] = v;
            }
            assert(d == 6);
            bool deg2 = true;
            for (int p = 0; p < 6 && deg2; p++)
                for (int q = p + 1; q < 6 && deg2; q++)
                    for (int r = q + 1; r < 6 && deg2; r++)
                        if (eval_T3(basis[p], basis[q], basis[r])) deg2 = false;
            if (!deg2) continue;

            // Found a codim-3 subspace S where det_3|_S has deg <= 2!
            // Compute the 3 quadratic forms Q0, Q1, Q2 on S (as functions of the 6 basis coords):
            // Pick dual vectors e0, e1, e2 with w_a . e_b = delta_{ab}: simply e_r = 1 << piv[r] (for RREF rows[r])!
            // Then det_3(y + u0 e0 + u1 e1 + u2 e2) has cubic coefficient of u_r equal to
            //   Q_r(y) = sum_{p < q} T3(e_r, basis[p], basis[q]) y_p y_q!
            // Wait: what about cross terms u_a u_b * (linear in y)? Those are STILL quadratic in (u, y),
            //Wait: u_a u_b * y_p IS CUBIC!
            // WAIT A SECOND!! In f = l1 Q1 + l2 Q2 + l3 Q3 + Q0, the cubic terms of f can have u_a u_b y_p AND u_0 u_1 u_2!
            // Specifically, the quadratic forms Q_a(u, y) are defined on ALL 9 variables, NOT just S!
            // Wait: their RESTRICTIONS Q_a|_S are UNIQUE (determined by T3(e_a, basis[p], basis[q])!),
            // so qMC(Q1, Q2, Q3 on F_2^9) >= qMC(Q1|_S, Q2|_S, Q3|_S on F_2^6)!!
            // CHECK qMC(Q0|_S, Q1|_S, Q2|_S) on 6 variables!
            vector<uint16_t> M[3];
            for (int r = 0; r < 3; r++) {
                M[r].assign(6, 0);
                int er = 1 << piv[r];
                for (int p = 0; p < 6; p++)
                    for (int q = p + 1; q < 6; q++)
                        if (eval_T3(er, basis[p], basis[q])) {
                            M[r][p] |= (1u << q);
                            M[r][q] |= (1u << p);
                        }
            }
            // Rank profile of the 7 combinations of M[0], M[1], M[2] on S (6 vars)
            int rks[7];
            for (int m = 1; m < 8; m++) {
                uint16_t C[6] = {};
                for (int r = 0; r < 3; r++) if ((m >> r) & 1)
                    for (int p = 0; p < 6; p++) C[p] ^= M[r][p];
                rks[m - 1] = gf2_rank_mat(C, 6);
            }
            sort(rks, rks + 7);
            // Also rank profile of the 7 nonzero normals in span(w1, w2, w3)!
            int nrks[7];
            for (int m = 1; m < 8; m++) {
                int w = ((m&1)?w1:0) ^ ((m&2)?w2:0) ^ ((m&4)?w3:0);
                nrks[m - 1] = mat_rank3(w);
            }
            sort(nrks, nrks + 7);
            bool has_qmc4 = check_qmc_le_4_on_n(6, M[0], M[1], M[2]);

            ostringstream key;
            key << "normRks=(";
            for (int i = 0; i < 7; i++) key << (i?",":"") << nrks[i];
            key << ") Q_S_rks=(";
            for (int i = 0; i < 7; i++) key << (i?",":"") << rks[i];
            key << ") qMC_S<=4:" << has_qmc4;

            #pragma omp critical
            {
                hits++;
                if (has_qmc4) qmc4_hits++;
                hit_types[key.str()]++;
            }
        }
    }
    cout << "  Total codim-3 deg<=2 hits (from orbit reps): " << hits << ", with qMC(Q|_S) <= 4: " << qmc4_hits << "\n";
    for (auto& [k, v] : hit_types) cout << "    " << k << "  [count=" << v << "]\n";
    cout << "\n";
}

// ---------- PART 3: Exact qMC of the 3 cofactors in rk2_0 and rk2_1 ----------
void check_rk2_cofactors() {
    cout << "=== PART 3: Exact qMC of 3-cofactor maps in det3_rk2_a+e=0 and det3_rk2_a+e=1 ===\n";
    // rk2_1: g((a+1)c + bf) + h(af + cd) + i(bd) on 5 vars (a=0, b=1, c=2, d=3, f=4)
    auto mk = [&](int n, vector<pair<int,int>> pairs) {
        vector<uint16_t> M(n, 0);
        for (auto [i, j] : pairs) { M[i] ^= (1u<<j); M[j] ^= (1u<<i); }
        return M;
    };
    auto M0 = mk(5, {{0,2}, {1,4}}); // ac + bf
    auto M1 = mk(5, {{0,4}, {2,3}}); // af + cd
    auto M2 = mk(5, {{1,3}});        // bd
    bool q4 = check_qmc_le_4_on_n(5, M0, M1, M2);
    cout << "  rk2_1 cofactors (ac+bf, af+cd, bd) on 5 vars: qMC <= 4 ? " << (q4 ? "YES (7-AND for rk2_1!!)" : "NO (qMC=5)") << "\n";
    // Wait: in rk2_0: a(fh + cg + i) + b(di + fg) + c(dh) -> cofactors of (g,h,i):
    // g(ac + bf) + h(af + cd) + i(a + bd) -> EXACT SAME polar matrices (ac+bf, af+cd, bd)!!
    cout << "  (Same polar matrices for rk2_0 cofactors of g,h,i!)\n";
}

int main() {
    check_rk2_1_survivors();
    check_codim3_det3();
    check_rk2_cofactors();
    return 0;
}
