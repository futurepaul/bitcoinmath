#include <bits/stdc++.h>
using namespace std;

// 1. Inspect the exact failure cases of rank4 * rank2 strict >1/2 bias on n=6,
//    AND test whether ANY (g1, g2, g3) quadratic gates can produce g4 = P4*Q4, g5 = P5*Q5, g6 = P6*Q6
//    with g4+g5 in Q2, g4+g6 in Q2 AND qMC(g1, g2, g3, g4+g5, g4+g6) >= 7!
// 2. Also check on ALL 4 a2-orbits: can ANY 3-variable or 4-variable linear subspace z give a direct substitution proof?
// 3. Check ALL 6-AND circuits on a2=0 with dim(H)=1 or dim(H)=2 via algebraic structure!

int max_abs_walsh(const vector<uint8_t>& f) {
    int N = f.size();
    vector<int> a(N);
    for (int i = 0; i < N; i++) a[i] = f[i] ? -1 : 1;
    for (int len = 1; len < N; len <<= 1)
        for (int i = 0; i < N; i += 2 * len)
            for (int j = 0; j < len; j++) {
                int u = a[i + j], v = a[i + j + len];
                a[i + j] = u + v; a[i + j + len] = u - v;
            }
    int mx = 0;
    for (int x : a) mx = max(mx, abs(x));
    return mx;
}

// Compute degree of Boolean function on n bits via Mobius transform
int anf_deg(const vector<uint8_t>& f, int n) {
    int N = 1 << n;
    vector<uint8_t> a = f;
    for (int b = 0; b < n; b++)
        for (int i = 0; i < N; i++)
            if ((i >> b) & 1) a[i] ^= a[i ^ (1 << b)];
    int d = 0;
    for (int i = 0; i < N; i++) if (a[i]) d = max(d, __builtin_popcount(i));
    return d;
}

int polar_rank(const vector<uint8_t>& f, int n) {
    // M[i][j] = f(e_i + e_j) ^ f(e_i) ^ f(e_j) ^ f(0)
    uint16_t row[10] = {0};
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) {
            int val = f[(1<<i)|(1<<j)] ^ f[1<<i] ^ f[1<<j] ^ f[0];
            if (val) { row[i] |= (1u<<j); row[j] |= (1u<<i); }
        }
    int r = 0;
    for (int c = 0; c < n; c++) {
        int piv = -1;
        for (int i = r; i < n; i++) if ((row[i] >> c) & 1) { piv = i; break; }
        if (piv == -1) continue;
        swap(row[r], row[piv]);
        for (int i = 0; i < n; i++) if (i != r && ((row[i] >> c) & 1)) row[i] ^= row[r];
        r++;
    }
    return r;
}

int main() {
    // Part 1: Find ALL colliding pairs (P4*Q4 + P5*Q5 in Q2) where P4 has rank 4, Q4 has rank 2 on n=6
    // AND P4*Q4 has NO 1-wedge strict >1/2 bias shift!
    int n = 6, N = 64;
    mt19937 rng(2026);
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
    cout << "=== 1. Inspecting rank4 * rank2 cases with NO 1-wedge strict >1/2 bias shift (n=6) ===" << endl;
    int found_fail = 0;
    for (int trial = 0; trial < 3000 && found_fail < 5; trial++) {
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
        if (!ok_rk2) {
            found_fail++;
            cout << "  Fail #" << found_fail << ": u=" << u << " v=" << v
                 << " c1m=" << c1m << " c1b=" << c1b << " c2m=" << c2m << " c2b=" << c2b
                 << " deg(PQ)=" << anf_deg(PQ, 6)
                 << " |W(P)|=" << max_abs_walsh(P) << " |W(Q)|=" << max_abs_walsh(Q) << endl;
            // Check if ANY 2-wedge shift gives strict >1/2 bias!
            int max_b = 0;
            for (int a = 0; a < 2; a++)
                for (int b = 0; b < 2; b++) {
                    for (int x = 0; x < N; x++) cand[x] = PQ[x] ^ (a?P[x]:0) ^ (b?Q[x]:0);
                    max_b = max(max_b, max_abs_walsh(cand));
                }
            cout << "    max |Walsh| with 0 wedges: " << max_b << " (need > 32)" << endl;
        }
    }

    // Part 2: Check ALL 2^7-1 subspaces z of dim 2,3,4 on a2=0 (where all outputs have z-deg <= 1)!
    cout << "\n=== 2. Checking ALL maximal z-linear subspaces on a2=0, a2+b0=0, a2+b1=0, a2+b2=0 ===" << endl;
    auto check_orbit_z = [&](const string& name, int Lmask) {
        int p = __builtin_ctz(Lmask);
        int cols[7], idx = 0;
        for (int i = 0; i < 8; i++) if (i != p) cols[idx++] = i;
        // Build 4 polar matrices M[0..3] on 7 vars
        uint8_t M[4][7][7];
        memset(M, 0, sizeof(M));
        vector<vector<pair<int,int>>> t4 = {{{0,4}}, {{0,5},{1,4}}, {{0,6},{1,5},{2,4}}, {{0,7},{1,6},{2,5},{3,4}}};
        uint8_t orig[4][8][8]; memset(orig, 0, sizeof(orig));
        for (int k = 0; k < 4; k++)
            for (auto [i, j] : t4[k]) orig[k][i][j] = orig[k][j][i] = 1;
        for (int k = 0; k < 4; k++)
            for (int a = 0; a < 7; a++)
                for (int b = 0; b < 7; b++) if (a != b) {
                    int la = (Lmask >> cols[a]) & 1, lb = (Lmask >> cols[b]) & 1;
                    M[k][a][b] = orig[k][cols[a]][cols[b]] ^ (la ? orig[k][p][cols[b]] : 0) ^ (lb ? orig[k][cols[a]][p] : 0);
                }
        // A subspace Z <= F2^7 is z-linear (totally isotropic for ALL 4 alternating forms M[0..3]) iff
        // for all u, v in Z and all k=0..3, u^T M[k] v = 0!
        // Find ALL totally isotropic 3-spaces and 4-spaces Z!
        // First find all isotropic pairs (u, v): u^T M[k] v = 0 for all k!
        auto iso = [&](int u, int v) -> bool {
            for (int k = 0; k < 4; k++) {
                int s = 0;
                for (int i = 0; i < 7; i++) if ((u >> i) & 1)
                    for (int j = 0; j < 7; j++) if ((v >> j) & 1)
                        s ^= M[k][i][j];
                if (s) return false;
            }
            return true;
        };
        // Check if Z (basis v1, v2, v3) has:
        // (a) injective derivative map T: Z -> (X*)^4 (i.e. for all z in Z\{0}, some k has M[k]*z != 0)
        // (b) AFTER arbitrary substitution z = f(x), do the 4 outputs ALWAYS remain linearly indep mod affine?
        // Wait: (b) holds iff for EVERY nonzero lambda in F2^4, the restricted map on X has (sum lambda_k c_k) NOT in the ideal generated by { (M[k]*z) for z in Z }!
        // Specifically: look at the 4-dim quotient X = F2^7 / Z!
        // Let I_lambda = span_{z in Z} (sum_k lambda_k M[k] z) <= X*!
        // On the subspace K_lambda = { x in X : l(x) = 0 for all l in I_lambda } (where ALL z-terms of sum lambda_k c_k vanish!!),
        // the substituted sum lambda_k tilde(c)_k EQUALS (sum lambda_k c_k)|_{K_lambda} (INDEPENDENT OF f(x)!!)!
        // If that restriction has nonzero polar matrix (rank >= 2), then sum lambda_k tilde(c)_k CANNOT be affine for ANY f(x)!!
        int good_z3 = 0, total_z3 = 0;
        for (int a = 1; a < 128; a++)
            for (int b = a + 1; b < 128; b++) {
                if (!iso(a, b)) continue;
                int ab = a ^ b;
                if (ab < b) continue;
                for (int c = b + 1; c < 128; c++) {
                    if (c == ab) continue;
                    if (!iso(a, c) || !iso(b, c)) continue;
                    // Check canonical rep of 3-space Z = span(a,b,c)
                    int Z[7] = {a, b, ab, c, a^c, b^c, ab^c};
                    int mn = *min_element(Z, Z + 7);
                    if (mn != a) continue;
                    total_z3++;
                    // Check T injective on Z\{0}:
                    bool inj = true;
                    for (int z : Z) {
                        bool nz = false;
                        for (int k = 0; k < 4; k++) {
                            int mv = 0;
                            for (int i = 0; i < 7; i++) {
                                int s = 0;
                                for (int j = 0; j < 7; j++) if ((z >> j) & 1) s ^= M[k][i][j];
                                if (s) mv |= (1 << i);
                            }
                            if (mv) { nz = true; break; }
                        }
                        if (!nz) { inj = false; break; }
                    }
                    if (!inj) continue;
                    // Now check: for EVERY nonzero lambda in 1..15, let M_lam = sum lam_k M[k].
                    // On W_lam = { x in F2^7 : x^T M_lam z = 0 for all z in Z } (orthogonal complement of Z wrt M_lam!),
                    // does M_lam|_{W_lam} vanish? (Note Z <= W_lam since Z is isotropic!)
                    // Wait: M_lam|_{W_lam} != 0 iff (sum lam_k tilde(c)_k) is GUARANTEED non-affine for ALL f(x)!!
                    // WAIT A SECOND!! CHECK THAT!!
                    // On W_lam = { x : for all z in Z, z^T M_lam x = 0 }, EVERY term z_i * (M_lam * z_i)(x) vanishes identically!!
                    // Because sum_k lam_k (M[k] z)(x) = (M_lam z)(x) = 0 on W_lam!!
                    // So on W_lam, sum_k lam_k tilde(c)_k(x) = sum_k lam_k c_k(x, 0) (mod affine), which is non-affine iff M_lam|_{W_lam} != 0!!
                    bool all_indep = true;
                    for (int lam = 1; lam < 16; lam++) {
                        uint8_t Ml[7][7] = {{0}};
                        for (int k = 0; k < 4; k++) if ((lam >> k) & 1)
                            for (int i = 0; i < 7; i++)
                                for (int j = 0; j < 7; j++) Ml[i][j] ^= M[k][i][j];
                        // Collect vectors in W_lam (all x in 0..127 orthogonal to a, b, c under Ml)
                        vector<int> W;
                        for (int x = 0; x < 128; x++) {
                            bool ok = true;
                            for (int z : {a, b, c}) {
                                int s = 0;
                                for (int i = 0; i < 7; i++) if ((x >> i) & 1)
                                    for (int j = 0; j < 7; j++) if ((z >> j) & 1) s ^= Ml[i][j];
                                if (s) { ok = false; break; }
                            }
                            if (ok) W.push_back(x);
                        }
                        bool non_zero = false;
                        for (int x : W) {
                            for (int y : W) {
                                int s = 0;
                                for (int i = 0; i < 7; i++) if ((x >> i) & 1)
                                    for (int j = 0; j < 7; j++) if ((y >> j) & 1) s ^= Ml[i][j];
                                if (s) { non_zero = true; break; }
                            }
                            if (non_zero) break;
                        }
                        if (!non_zero) { all_indep = false; break; }
                    }
                    if (all_indep) good_z3++;
                }
            }
        cout << "  " << name << ": isotropic 3-spaces = " << total_z3 << ", GUARANTEED MC>=7 witnesses = " << good_z3 << endl;
    };

    check_orbit_z("a1    ( 4)", (1<<1));
    check_orbit_z("a1+b0 ( 4)", (1<<1)|(1<<4));
    check_orbit_z("a1+b1 ( 4)", (1<<1)|(1<<5));
    check_orbit_z("a2    ( 8)", (1<<2));
    check_orbit_z("a2+b0 ( 8)", (1<<2)|(1<<4));
    check_orbit_z("a2+b1 (16)", (1<<2)|(1<<5));
    check_orbit_z("a2+b2 (16)", (1<<2)|(1<<6));
    return 0;
}
