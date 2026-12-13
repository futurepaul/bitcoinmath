#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// Compute exact symmetry orbits for Lean 4 formalization of ALL THREE orbits of det_3:
// 1. Orbit 3 (det3_rk3_tr=0): Aut = GL_3(F_2) conjugation (A -> P A P^-1) + transpose (A -> A^T) -> order 336!
//    Find orbits of:
//      - all 255 nonzero h in sl_3(F_2)
//      - the 8 D_{h1}D_{h2}f = 1 two-planes
//      - the 28 Case A (4,4,4) two-planes
// 2. Orbit 2 (det3_rk2_a+e=1): Aut = Stab_{GL_3 x GL_3}(E00 + E11) (order 96) + transpose -> order 192!
//    Find orbits of:
//      - all 255 nonzero h
//      - the 16 D_{h1}D_{h2}f = 1 two-planes
//      - the 12 Case A (4,4,4) two-planes
//      - the 25 Case A e_i two-planes
// 3. Orbit 1 (det3_rk1_a=0): Aut = GL_2(b,c) x GL_2(d,g) x C_2 (order 72)!
//    Check orbits of (u1, u2) and see how tiny the 6-var table is!

using M3 = array<uint8_t, 3>;

vector<M3> gen_gl3() {
    vector<M3> res;
    for (int r0 = 1; r0 < 8; r0++)
        for (int r1 = 1; r1 < 8; r1++) if (r1 != r0)
            for (int r2 = 1; r2 < 8; r2++) if (r2 != r0 && r2 != r1 && r2 != (r0 ^ r1))
                res.push_back({(uint8_t)r0, (uint8_t)r1, (uint8_t)r2});
    return res;
}

M3 mul3(M3 A, M3 B) {
    M3 C = {};
    for (int r = 0; r < 3; r++)
        for (int k = 0; k < 3; k++) if ((A[r] >> k) & 1) C[r] ^= B[k];
    return C;
}

M3 inv3(M3 A) {
    M3 I = {1, 2, 4};
    for (int col = 0; col < 3; col++) {
        int piv = -1;
        for (int i = col; i < 3; i++) if ((A[i] >> col) & 1) { piv = i; break; }
        swap(A[col], A[piv]); swap(I[col], I[piv]);
        for (int i = 0; i < 3; i++) if (i != col && ((A[i] >> col) & 1)) { A[i] ^= A[col]; I[i] ^= I[col]; }
    }
    return I;
}

M3 trans3(M3 A) {
    M3 T = {};
    for (int r = 0; r < 3; r++)
        for (int c = 0; c < 3; c++)
            if ((A[r] >> c) & 1) T[c] |= (1 << r);
    return T;
}

int to_int(M3 A) { return A[0] | (A[1] << 3) | (A[2] << 6); }
M3 from_int(int x) { return {(uint8_t)(x & 7), (uint8_t)((x >> 3) & 7), (uint8_t)((x >> 6) & 7)}; }

int det3_m(M3 A) {
    int x = to_int(A);
    int a[9]; for (int i = 0; i < 9; i++) a[i] = (x >> i) & 1;
    return (a[0]*(a[4]*a[8]^a[5]*a[7]) ^ a[1]*(a[3]*a[8]^a[5]*a[6]) ^ a[2]*(a[3]*a[7]^a[4]*a[6])) & 1;
}

static inline int gf2_rank8(const uint8_t M[8]) {
    uint8_t r[8]; memcpy(r, M, 8);
    int rk = 0;
    for (int col = 0; col < 8; col++) {
        int piv = -1;
        for (int i = rk; i < 8; i++) if ((r[i] >> col) & 1) { piv = i; break; }
        if (piv == -1) continue;
        swap(r[rk], r[piv]);
        for (int i = 0; i < 8; i++) if (i != rk && ((r[i] >> col) & 1)) r[i] ^= r[rk];
        rk++;
    }
    return rk;
}

// Encode/decode sl_3 (i = a + e): 8 bits (a,b,c,d,e,f,g,h)
M3 dec_tr0(int x) {
    int a0 = x & 1, a4 = (x >> 4) & 1;
    int full = x | ((a0 ^ a4) << 8);
    return from_int(full);
}
int enc_tr0(M3 A) { return to_int(A) & 255; }

// Encode/decode rk2_0 (e = a, linear subspace for difference vectors h!):
// bits: a=0, b=1, c=2, d=3, f=4, g=5, h=6, i=7 (e = a)
M3 dec_rk2_lin(int x) {
    int full = (x & 15) | ((x & 1) << 4) | (((x >> 4) & 15) << 5);
    return from_int(full);
}
int enc_rk2_lin(M3 A) {
    int f = to_int(A);
    return (f & 15) | (((f >> 5) & 15) << 4);
}

int main() {
    auto gl3 = gen_gl3();

    // ===== 1. Orbit 3 (tr = 0): GL_3 conjugation + transpose =====
    cout << "=== ORBIT 3: det3_rk3_tr=0 (Aut = GL_3 conj + transpose, order 336) ===\n";
    vector<array<uint8_t, 256>> aut_tr0;
    for (auto& P : gl3) {
        M3 Pi = inv3(P);
        for (int tr = 0; tr < 2; tr++) {
            array<uint8_t, 256> perm;
            for (int x = 0; x < 256; x++) {
                M3 A = dec_tr0(x);
                if (tr) A = trans3(A);
                M3 B = mul3(mul3(P, A), Pi);
                perm[x] = (uint8_t)enc_tr0(B);
            }
            aut_tr0.push_back(perm);
        }
    }
    // Orbits of nonzero h in 1..255
    vector<bool> vis(256, false);
    vector<int> h_reps;
    for (int h = 1; h < 256; h++) {
        if (vis[h]) continue;
        h_reps.push_back(h);
        int sz = 0;
        for (auto& g : aut_tr0) if (!vis[g[h]]) { vis[g[h]] = true; sz++; }
        cout << "  h-orbit rep=" << h << " (size=" << sz << ")\n";
    }
    cout << "  Total nonzero h-orbits on tr=0: " << h_reps.size() << "\n";

    // Build tr0 truth table & derivatives
    uint8_t tt_tr0[256];
    for (int x = 0; x < 256; x++) tt_tr0[x] = det3_m(dec_tr0(x));
    uint8_t PM[256][8];
    for (int h = 1; h < 256; h++) {
        memset(PM[h], 0, 8);
        for (int i = 0; i < 8; i++)
            for (int j = i + 1; j < 8; j++) {
                int v = tt_tr0[0]^tt_tr0[h]^tt_tr0[1<<i]^tt_tr0[h^(1<<i)]
                      ^ tt_tr0[1<<j]^tt_tr0[h^(1<<j)]^tt_tr0[(1<<i)|(1<<j)]^tt_tr0[h^(1<<i)^(1<<j)];
                if (v) { PM[h][i]|=(1u<<j); PM[h][j]|=(1u<<i); }
            }
    }
    // Canonical 2-plane key: sorted triple {h1, h2, h3}
    auto canon_plane = [](int h1, int h2) -> array<int, 3> {
        array<int, 3> a = {h1, h2, h1 ^ h2};
        sort(a.begin(), a.end());
        return a;
    };
    set<array<int, 3>> planes_c1, planes_caseA;
    for (int h1 = 1; h1 < 256; h1++)
        for (int h2 = h1 + 1; h2 < 256; h2++) if ((h1^h2) > h2) {
            int h3 = h1 ^ h2;
            int c0 = tt_tr0[0]^tt_tr0[h1]^tt_tr0[h2]^tt_tr0[h3];
            bool ok = true;
            for (int i = 0; i < 8; i++)
                if ((tt_tr0[1<<i]^tt_tr0[(1<<i)^h1]^tt_tr0[(1<<i)^h2]^tt_tr0[(1<<i)^h3]) != c0) { ok=false; break; }
            if (!ok) continue;
            if (c0 == 1) planes_c1.insert(canon_plane(h1, h2));
            else if (gf2_rank8(PM[h1]) == 4 && gf2_rank8(PM[h2]) == 4 && gf2_rank8(PM[h3]) == 4) {
                // Check if has P-inv 3-wedge (just check all 42 (4,4,4) planes!)
                planes_caseA.insert(canon_plane(h1, h2));
            }
        }
    auto count_plane_orbits = [&](const set<array<int,3>>& S, const vector<array<uint8_t,256>>& G, string lbl) {
        set<array<int,3>> seen;
        int orbs = 0;
        cout << "  " << lbl << " (total=" << S.size() << "): ";
        for (auto p : S) {
            if (seen.count(p)) continue;
            orbs++;
            int sz = 0;
            for (auto& g : G) {
                auto q = canon_plane(g[p[0]], g[p[1]]);
                if (S.count(q) && !seen.count(q)) { seen.insert(q); sz++; }
            }
            cout << "[rep=(" << p[0] << "," << p[1] << ") sz=" << sz << "] ";
        }
        cout << "=> " << orbs << " orbits!\n";
    };
    count_plane_orbits(planes_c1, aut_tr0, "D_{h1}D_{h2}tr0 = 1 planes");
    count_plane_orbits(planes_caseA, aut_tr0, "D_{h1}D_{h2}tr0 = 0 (4,4,4) planes");

    // ===== 2. Orbit 2 (a + e = 1): Stab_{GL_3 x GL_3}(E00 + E11) + transpose =====
    cout << "\n=== ORBIT 2: det3_rk2_a+e=1 (Aut = Stab(a+e) + transpose) ===\n";
    // Linear map A -> P A Q preserves (a+e) iff P^T (E00+E11) Q^T = E00+E11!
    // Wait: tr(W^T (P A Q)) = tr((P^T W Q^T)^T A) = tr(W^T A) iff P^T W Q^T = W (Wait: Q P^T? Let's check directly on 9 basis mats!).
    // Direct check: A -> P A Q preserves a + e iff for all 9 basis matrices E_k, (P E_k Q)_{00} + (P E_k Q)_{11} == (E_k)_{00} + (E_k)_{11}!
    // Note: if it preserves linear functional a+e, then it preserves the affine hyperplane a+e=1 AND det_3(A)!
    vector<array<uint8_t, 256>> aut_rk2_lin; // action on linear difference vectors h (a+e=0)
    for (auto& P : gl3) {
        for (auto& Q : gl3) {
            bool ok = true;
            for (int k = 0; k < 9 && ok; k++) {
                M3 B = mul3(mul3(P, from_int(1 << k)), Q);
                int lhs = (B[0] & 1) ^ ((B[1] >> 1) & 1);
                int rhs = (k == 0 || k == 4) ? 1 : 0;
                if (lhs != rhs) ok = false;
            }
            if (!ok) continue;
            for (int tr = 0; tr < 2; tr++) {
                array<uint8_t, 256> perm;
                for (int x = 0; x < 256; x++) {
                    M3 A = dec_rk2_lin(x);
                    if (tr) A = trans3(A);
                    M3 B = mul3(mul3(P, A), Q);
                    perm[x] = (uint8_t)enc_rk2_lin(B);
                }
                aut_rk2_lin.push_back(perm);
            }
        }
    }
    cout << "  |Aut(det3_rk2_a+e=1)| = " << aut_rk2_lin.size() << "\n";
    fill(vis.begin(), vis.end(), false);
    int rk2_h_orbs = 0;
    for (int h = 1; h < 256; h++) {
        if (vis[h]) continue;
        rk2_h_orbs++;
        int sz = 0;
        for (auto& g : aut_rk2_lin) if (!vis[g[h]]) { vis[g[h]] = true; sz++; }
        cout << "  h-orbit rep=" << h << " (size=" << sz << ")\n";
    }
    cout << "  Total nonzero h-orbits on rk2_1: " << rk2_h_orbs << "\n";

    // Check plane orbits on rk2_1
    uint8_t tt_rk2[256];
    for (int x = 0; x < 256; x++) {
        M3 A = dec_rk2_lin(x);
        A[1] ^= 2; // flip e -> e^1 so a+e=1!
        tt_rk2[x] = det3_m(A);
    }
    uint8_t PM2[256][8];
    for (int h = 1; h < 256; h++) {
        memset(PM2[h], 0, 8);
        for (int i = 0; i < 8; i++)
            for (int j = i + 1; j < 8; j++) {
                int v = tt_rk2[0]^tt_rk2[h]^tt_rk2[1<<i]^tt_rk2[h^(1<<i)]
                      ^ tt_rk2[1<<j]^tt_rk2[h^(1<<j)]^tt_rk2[(1<<i)|(1<<j)]^tt_rk2[h^(1<<i)^(1<<j)];
                if (v) { PM2[h][i]|=(1u<<j); PM2[h][j]|=(1u<<i); }
            }
    }
    set<array<int,3>> rk2_c1, rk2_444, rk2_ei;
    for (int h1 = 1; h1 < 256; h1++)
        for (int h2 = h1 + 1; h2 < 256; h2++) if ((h1^h2) > h2) {
            int h3 = h1 ^ h2;
            int c0 = tt_rk2[0]^tt_rk2[h1]^tt_rk2[h2]^tt_rk2[h3];
            bool ok = true;
            for (int i = 0; i < 8; i++)
                if ((tt_rk2[1<<i]^tt_rk2[(1<<i)^h1]^tt_rk2[(1<<i)^h2]^tt_rk2[(1<<i)^h3]) != c0) { ok=false; break; }
            if (!ok) continue;
            auto p = canon_plane(h1, h2);
            if (c0 == 1) rk2_c1.insert(p);
            int r1=gf2_rank8(PM2[h1]), r2=gf2_rank8(PM2[h2]), r3=gf2_rank8(PM2[h3]);
            if (r1==4 && r2==4 && r3==4) rk2_444.insert(p);
            if (h1==128 || h2==128 || h3==128) rk2_ei.insert(p);
        }
    count_plane_orbits(rk2_c1, aut_rk2_lin, "D_{h1}D_{h2}rk2_1 = 1 planes");
    count_plane_orbits(rk2_444, aut_rk2_lin, "(4,4,4) planes");
    count_plane_orbits(rk2_ei, aut_rk2_lin, "e_i-containing planes");
    return 0;
}
