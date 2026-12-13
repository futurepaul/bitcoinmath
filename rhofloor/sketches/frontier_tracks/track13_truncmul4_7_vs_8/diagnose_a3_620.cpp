#include <bits/stdc++.h>
using namespace std;

// 1. Count orbits of codim-2 subspaces W = {L1=0, L2=0} (where at least one of L1,L2 is a3-type, and W does NOT contain any nonzero element of span(a0,b0) in W^perp!)
// 2. For EVERY orbit representative W, check:
//    (a) polar-rank spectrum AND mod-c0 coset rank pairs!
//    (b) which parity weights wt(p) in {1..5} survive pure spectrum + mod-c0 cosets!
//    (c) whether a short algebraic obstruction kills EVERY surviving wt(p)!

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

// Build generators of Aut(TruncMul_4) acting on 8-bit dual vectors (row action)
vector<array<uint8_t, 8>> build_aut_gens() {
    vector<array<uint8_t, 8>> gens;
    auto mul_mat = [&](int u1, int u2, int u3) {
        uint8_t M[4][4] = {{0}};
        int u[4] = {1, u1, u2, u3};
        for (int j = 0; j < 4; j++)
            for (int i = 0; i < 4 - j; i++)
                M[i + j][j] ^= u[i];
        return array<uint8_t, 4>{
            (uint8_t)(M[0][0]|(M[0][1]<<1)|(M[0][2]<<2)|(M[0][3]<<3)),
            (uint8_t)(M[1][0]|(M[1][1]<<1)|(M[1][2]<<2)|(M[1][3]<<3)),
            (uint8_t)(M[2][0]|(M[2][1]<<1)|(M[2][2]<<2)|(M[2][3]<<3)),
            (uint8_t)(M[3][0]|(M[3][1]<<1)|(M[3][2]<<2)|(M[3][3]<<3))
        };
    };
    // Row i of G gives image of dual basis vector e_i!
    for (int u1 = 0; u1 < 2; u1++)
        for (int u2 = 0; u2 < 2; u2++)
            for (int u3 = 0; u3 < 2; u3++) {
                if (!u1 && !u2 && !u3) continue;
                auto M = mul_mat(u1, u2, u3);
                array<uint8_t, 8> Ga, Gb;
                for (int i = 0; i < 4; i++) { Ga[i] = M[i]; Ga[i+4] = 1<<(i+4); }
                for (int i = 0; i < 4; i++) { Gb[i] = 1<<i; Gb[i+4] = M[i]<<4; }
                gens.push_back(Ga); gens.push_back(Gb);
            }
    // Swap A <-> B
    gens.push_back({1<<4, 1<<5, 1<<6, 1<<7, 1<<0, 1<<1, 1<<2, 1<<3});
    // t -> t + t^2 (R2[2][1] = 1 -> e2 -> e2 + e1)
    gens.push_back({1<<0, 1<<1, (1<<2)|(1<<1), 1<<3, 1<<4, 1<<5, (1<<6)|(1<<5), 1<<7});
    // t -> t + t^3 (R3[3][1] = 1 -> e3 -> e3 + e1)
    gens.push_back({1<<0, 1<<1, 1<<2, (1<<3)|(1<<1), 1<<4, 1<<5, 1<<6, (1<<7)|(1<<5)});
    return gens;
}

uint8_t apply_G(const array<uint8_t, 8>& G, uint8_t v) {
    uint8_t r = 0;
    for (int i = 0; i < 8; i++) if ((v >> i) & 1) r ^= G[i];
    return r;
}

// Canonical key for a 2D dual subspace span(u, v) = {u, v, u^v}
uint32_t canon2(uint8_t u, uint8_t v) {
    uint8_t a[3] = {u, v, (uint8_t)(u ^ v)};
    sort(a, a + 3);
    return ((uint32_t)a[0] << 16) | ((uint32_t)a[1] << 8) | a[2];
}

string fmt8(uint8_t v) {
    const char* n8[8] = {"a0","a1","a2","a3","b0","b1","b2","b3"};
    string s;
    for (int i = 0; i < 8; i++) if ((v >> i) & 1) { if (!s.empty()) s += "+"; s += n8[i]; }
    return s;
}

int main() {
    auto gens = build_aut_gens();
    // Collect ALL 2D dual subspaces W^perp that:
    // (1) contain at least one a3-type vector (bit 3 or bit 7 set), AND
    // (2) do NOT contain a0 (1), b0 (16), or a0+b0 (17)!
    unordered_map<uint32_t, int> id_of;
    vector<pair<uint8_t, uint8_t>> reps_raw;
    for (int u = 1; u < 256; u++)
        for (int v = u + 1; v < 256; v++) {
            int w = u ^ v;
            if (w < v) continue;
            // Check (1)
            bool has_a3 = ((u|v|w) & ((1<<3)|(1<<7))) != 0;
            if (!has_a3) continue;
            // Check (2)
            if (u==1||u==16||u==17 || v==1||v==16||v==17 || w==1||w==16||w==17) continue;
            uint32_t key = canon2(u, v);
            id_of[key] = reps_raw.size();
            reps_raw.push_back({u, v});
        }
    int N = reps_raw.size();
    vector<int> par(N); iota(par.begin(), par.end(), 0);
    function<int(int)> find = [&](int x) { return par[x] == x ? x : par[x] = find(par[x]); };
    auto unite = [&](int x, int y) { x = find(x); y = find(y); if (x != y) par[max(x, y)] = min(x, y); };
    for (int i = 0; i < N; i++) {
        auto [u, v] = reps_raw[i];
        for (auto& G : gens) {
            uint8_t u2 = apply_G(G, u), v2 = apply_G(G, v);
            auto it = id_of.find(canon2(u2, v2));
            if (it != id_of.end()) unite(i, it->second);
        }
    }
    map<int, vector<int>> orbs;
    for (int i = 0; i < N; i++) orbs[find(i)].push_back(i);
    cout << "Total a3-type non-trivial codim-2 subspaces: " << N << ", in " << orbs.size() << " Aut(TruncMul_4) orbits!" << endl;

    vector<AltMat> trunc4 = {
        from_pairs8({{0,4}}),
        from_pairs8({{0,5},{1,4}}),
        from_pairs8({{0,6},{1,5},{2,4}}),
        from_pairs8({{0,7},{1,6},{2,5},{3,4}})
    };

    int orb_idx = 0;
    for (auto& [root, mems] : orbs) {
        auto [u, v] = reps_raw[root];
        // Restrict twice: first u, then mapped v
        int p = __builtin_ctz(u);
        int cols[7], idx = 0;
        for (int j = 0; j < 8; j++) if (j != p) cols[idx++] = j;
        int v7 = 0;
        int vp = (v >> p) & 1;
        for (int i = 0; i < 7; i++) {
            int bit = ((v >> cols[i]) & 1) ^ (vp ? ((u >> cols[i]) & 1) : 0);
            if (bit) v7 |= (1 << i);
        }
        vector<AltMat> Km;
        for (auto& M : trunc4) Km.push_back(restrict_mat(restrict_mat(M, u), v7));
        int rk[16];
        int c2 = 0, c4 = 0, c6 = 0;
        for (int mask = 1; mask < 16; mask++) {
            AltMat S(6);
            for (int k = 0; k < 4; k++) if ((mask >> k) & 1)
                for (int i = 0; i < 6; i++) S.row[i] ^= Km[k].row[i];
            rk[mask] = S.rank();
            if (rk[mask] == 2) c2++; else if (rk[mask] == 4) c4++; else if (rk[mask] == 6) c6++;
        }
        // Check cosets mod c0 (mask 1): pairs (2k, 2k+1) for k=1..7
        int both6 = 0, both4p = 0;
        for (int k = 1; k < 8; k++) {
            if (rk[2*k] == 6 && rk[2*k+1] == 6) both6++;
            if (rk[2*k] >= 4 && rk[2*k+1] >= 4) both4p++;
        }
        cout << "  Orb " << setw(2) << ++orb_idx << " (sz=" << setw(4) << mems.size() << ") <"
             << setw(14) << left << fmt8(u) << ", " << setw(14) << left << fmt8(v) << right
             << "> | rk=(" << c2 << "," << c4 << "," << c6 << ") both6_mod_c0=" << both6 << endl;
    }
    return 0;
}
