#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
using namespace std;

// 1. Print explicit 7-AND circuit for det3_rk3_tr=0 (and test det3_rk3_tr=1)!
// 2. Check ALL 12 hyperplane orbits of (TruncMul_4, c4~) on F_2^7 at k=7 (depth-1 qMC with arbitrary linear f1*b0 + f2*a0)!
// 3. Check on det3_rk1_a=0 (F = e*cg + f*bg + h*cd + i*bd):
//    In Subcase (0,5) of a 5-AND circuit, can ANY triple of affine functions (lam_e, lam_f, lam_h) in (b,c,d,g)
//    yield MC <= 2 for BOTH eps3=0 AND eps3=1 when shifting along ANY vector with e-coord=1?
//    Wait: even better, check ALL 16^3 = 4096 choices of (lam_e, lam_f, lam_h) — wait, affine in 4 vars has 32 choices each -> 32^3 = 32768!
//    32768 takes 0.05 SECONDS!! Let's check ALL 32768 affine triples (lam_e, lam_f, lam_h)!!

static inline uint32_t wedge7(int u, int v) {
    uint32_t w = 0; int idx = 0;
    for (int i = 0; i < 7; i++) {
        int ui=(u>>i)&1, vi=(v>>i)&1;
        for (int j = i + 1; j < 7; j++, idx++)
            if ((ui & ((v>>j)&1)) ^ (vi & ((u>>j)&1))) w |= (1u << idx);
    }
    return w;
}

struct Basis32 {
    uint32_t b[32]; int sz;
    void clear() { sz = 0; }
    bool insert(uint32_t x) {
        for (int i = 0; i < sz; i++) if ((x ^ b[i]) < x) x ^= b[i];
        if (!x) return false;
        b[sz++] = x;
        for (int i = sz - 1; i > 0 && b[i] > b[i-1]; i--) swap(b[i], b[i-1]);
        return true;
    }
    uint32_t reduce(uint32_t x) const {
        for (int i = 0; i < sz; i++) if ((x ^ b[i]) < x) x ^= b[i];
        return x;
    }
};

// 1. Explicit 4-AND witness for tr=0 cofactors (bf+ce, af+cd, bd) on (a,b,c,d,e,f)
//    AND check if (bf+ce, af+cd, bd, ae) has qMC <= 4 (would give 7-AND for tr=1!)
void part1_tr_circuits() {
    cout << "=== PART 1: Explicit 7-AND witness for det3_rk3_tr=0 (and check tr=1!) ===\n";
    int n = 6;
    auto mk = [&](vector<pair<int,int>> pairs) {
        uint64_t v = 0;
        for (auto [p, q] : pairs) {
            if (p > q) swap(p, q);
            int idx = 0;
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++, idx++)
                    if (i == p && j == q) v ^= (1ULL << idx);
        }
        return v;
    };
    uint64_t T[3] = { mk({{1,5},{2,4}}), mk({{0,5},{2,3}}), mk({{1,3}}) };
    uint64_t AE = mk({{0,4}});
    uint64_t basis[3] = { T[0], T[1], T[2] };
    for (int i = 0; i < 3; i++) {
        for (int j = i + 1; j < 3; j++) if (basis[j] > basis[i]) swap(basis[i], basis[j]);
        for (int j = i + 1; j < 3; j++) if ((basis[j] ^ basis[i]) < basis[j]) basis[j] ^= basis[i];
    }
    auto canon = [&](uint64_t x) {
        for (int i = 0; i < 3; i++) if ((x ^ basis[i]) < x) x ^= basis[i];
        return x;
    };
    struct W { int u, v; uint64_t m; };
    vector<W> ws;
    unordered_map<uint64_t, vector<int>> mp;
    for (int u = 1; u < 64; u++)
        for (int v = u + 1; v < 64; v++) if ((u ^ v) > v) {
            uint64_t m = 0; int idx = 0;
            for (int i = 0; i < 6; i++) {
                int ui=(u>>i)&1, vi=(v>>i)&1;
                for (int j = i + 1; j < 6; j++, idx++)
                    if ((ui & ((v>>j)&1)) ^ (vi & ((u>>j)&1))) m |= (1ULL << idx);
            }
            int id = ws.size(); ws.push_back({u, v, m});
            mp[canon(m)].push_back(id);
        }
    auto fmt6 = [](int x) {
        const char* nm[6] = {"a","b","c","d","e","f"};
        string s;
        for (int i = 0; i < 6; i++) if ((x>>i)&1) { if(!s.empty()) s+="+"; s+=nm[i]; }
        return s;
    };
    bool printed_tr0 = false, found_tr1 = false;
    for (auto& [c, idxs] : mp) {
        if (c == 0) continue;
        vector<int> pool = mp[0];
        pool.insert(pool.end(), idxs.begin(), idxs.end());
        vector<int> chosen; vector<uint64_t> pb;
        for (int id : pool) {
            uint64_t x = ws[id].m;
            for (uint64_t b : pb) if ((x ^ b) < x) x ^= b;
            if (x) {
                chosen.push_back(id); pb.push_back(x);
                for (int j=(int)pb.size()-1; j>0 && pb[j]>pb[j-1]; j--) swap(pb[j], pb[j-1]);
            }
        }
        bool ok = true;
        for (int i = 0; i < 3; i++) {
            uint64_t x = T[i];
            for (uint64_t b : pb) if ((x ^ b) < x) x ^= b;
            if (x != 0) ok = false;
        }
        if (ok && chosen.size() <= 4) {
            if (!printed_tr0) {
                printed_tr0 = true;
                cout << "  FOUND 4-AND cofactor witness for tr=0 (giving 7-AND circuit for det3_rk3_tr=0!!):\n";
                for (int j = 0; j < (int)chosen.size(); j++)
                    cout << "    p" << j << " = (" << fmt6(ws[chosen[j]].u) << ") * (" << fmt6(ws[chosen[j]].v) << ")\n";
                for (int t = 0; t < 3; t++) {
                    for (int m = 0; m < (1 << chosen.size()); m++) {
                        uint64_t s = 0;
                        for (int j = 0; j < (int)chosen.size(); j++) if ((m>>j)&1) s ^= ws[chosen[j]].m;
                        if (s == T[t]) {
                            cout << "    Q" << t << " =";
                            for (int j = 0; j < (int)chosen.size(); j++) if ((m>>j)&1) cout << " p" << j;
                            cout << "\n";
                        }
                    }
                }
            }
            // Check if AE is ALSO in span(pb)!
            uint64_t x = AE;
            for (uint64_t b : pb) if ((x ^ b) < x) x ^= b;
            if (x == 0) {
                found_tr1 = true;
                cout << "  *** ALSO SPANS ae!! GIVING 7-AND CIRCUIT FOR det3_rk3_tr=1!! ***\n";
                for (int j = 0; j < (int)chosen.size(); j++)
                    cout << "    p" << j << " = (" << fmt6(ws[chosen[j]].u) << ") * (" << fmt6(ws[chosen[j]].v) << ")\n";
                break;
            }
        }
    }
    if (!found_tr1) cout << "  (No 4-AND witness for (bf+ce, af+cd, bd) ALSO spans ae.)\n";
    cout << "\n";
}

// 2. Check ALL 12 hyperplane orbits of (TruncMul_4, c4~) on F_2^7 at k=7!
void part2_trunc4_c4_orbits() {
    cout << "=== PART 2: Testing k=7 depth-1 qMC on all 12 hyperplane orbits of (TruncMul_4, c4~) ===\n";
    // Vars in F_2^8: a0=0, a1=1, a2=2, a3=3, b0=4, b1=5, b2=6, b3=7
    // 12 hyperplane orbit reps (linear form w . x = 0):
    struct Orb { string name; int elim_var; int repl_mask; };
    vector<Orb> orbs = {
        {"a1=0",    1, 0},
        {"a1=b0",   1, (1<<4)},
        {"a1=b1",   1, (1<<5)},
        {"a2=0",    2, 0},
        {"a2=b0",   2, (1<<4)},
        {"a2=b1",   2, (1<<5)},
        {"a2=b2",   2, (1<<6)},
        {"a3=0",    3, 0},
        {"a3=b0",   3, (1<<4)},
        {"a3=b1",   3, (1<<5)},
        {"a3=b2",   3, (1<<6)},
        {"a3=b3",   3, (1<<7)}
    };
    // Build original 5 quadratic forms on 8 vars as pairs
    vector<vector<pair<int,int>>> F8 = {
        {{0,4}},
        {{0,5},{1,4}},
        {{0,6},{1,5},{2,4}},
        {{0,7},{1,6},{2,5},{3,4}},
        {{1,7},{2,6},{3,5}}
    };

    for (auto& orb : orbs) {
        // Map the 7 remaining vars to 0..6
        int vmap[8]; int id = 0;
        for (int i = 0; i < 8; i++) vmap[i] = (i == orb.elim_var) ? -1 : id++;
        int a0_7 = vmap[0], b0_7 = vmap[4];
        // Mask of 21 upper-triangular bits NOT touching a0_7 or b0_7
        uint32_t mask_no_a0b0 = 0;
        {
            int idx = 0;
            for (int i = 0; i < 7; i++)
                for (int j = i + 1; j < 7; j++, idx++)
                    if (i != a0_7 && j != a0_7 && i != b0_7 && j != b0_7) mask_no_a0b0 |= (1u << idx);
        }
        // Substitute elim_var -> repl_mask in each of the 5 forms!
        auto subst_var = [&](int v) -> int {
            if (v != orb.elim_var) return (1 << vmap[v]);
            int m = 0;
            for (int i = 0; i < 8; i++) if ((orb.repl_mask >> i) & 1) m |= (1 << vmap[i]);
            return m;
        };
        uint32_t T[5] = {};
        for (int c = 0; c < 5; c++) {
            for (auto [u, v] : F8[c]) {
                T[c] ^= wedge7(subst_var(u), subst_var(v));
            }
        }
        // Test k=7 depth-1 qMC with SA (both exact and +f12)!
        auto run_sa = [&](bool allow_f12) -> bool {
            atomic<bool> found{false};
            #pragma omp parallel for schedule(dynamic, 1)
            for (int rep = 0; rep < 64; rep++) {
                if (found.load(memory_order_relaxed)) continue;
                mt19937_64 rng(55001 + rep * 999983ULL + (allow_f12 ? 12345 : 0));
                int U[7], V[7]; uint32_t W[7];
                for (int i = 0; i < 7; i++) {
                    U[i] = 1 + rng() % 127; V[i] = 1 + rng() % 127;
                    W[i] = wedge7(U[i], V[i]);
                }
                auto eval = [&](int& miss) {
                    Basis32 B; B.clear();
                    for (int i = 0; i < 7; i++) B.insert(W[i]);
                    Basis32 B2 = B;
                    int pop = 0;
                    for (int c = 0; c < 4; c++) { pop += __builtin_popcount(B.reduce(T[c])); B2.insert(T[c]); }
                    int m4 = B2.sz - B.sz, m5 = 0;
                    if (!allow_f12) {
                        pop += __builtin_popcount(B.reduce(T[4]));
                        if (B2.insert(T[4])) m5 = 1;
                    } else {
                        Basis32 Bp; Bp.clear();
                        for (int i = 0; i < 7; i++) Bp.insert(W[i] & mask_no_a0b0);
                        uint32_t rem = Bp.reduce(T[4] & mask_no_a0b0);
                        pop += __builtin_popcount(rem);
                        if (rem) m5 = 1;
                    }
                    miss = m4 + m5;
                    return miss ? (miss * 16 + pop) : 0;
                };
                int cm = 5, ce = eval(cm);
                for (int step = 0; step < 30000; step++) {
                    if ((step & 1023) == 0 && found.load(memory_order_relaxed)) break;
                    if (cm == 0) { found.store(true); break; }
                    double temp = 6.0 * pow(0.1 / 6.0, (double)step / 30000.0);
                    int i = rng() % 7;
                    int oU = U[i], oV = V[i]; uint32_t oW = W[i];
                    if (rng() & 1) U[i] ^= (1 << (rng() % 7)); else V[i] ^= (1 << (rng() % 7));
                    W[i] = wedge7(U[i], V[i]);
                    int nm = 5, ne = eval(nm);
                    if (ne <= ce || exp(-(ne - ce) / temp) > (double)(rng() % 1000000) / 1000000.0) {
                        ce = ne; cm = nm;
                    } else { U[i] = oU; V[i] = oV; W[i] = oW; }
                }
            }
            return found.load();
        };
        bool ok_ex = run_sa(false);
        bool ok_f12 = run_sa(true);
        cout << "  Orbit " << setw(6) << orb.name << ": qMC<=7 (exact c4')=" << (ok_ex?"YES":"no ")
             << " | qMC<=7 (+f1*b0+f2*a0)=" << (ok_f12?"YES":"no ") << "\n" << flush;
    }
    cout << "\n";
}

// 3. Exact test of our Subcase (0,5) lemma on det3_rk1_a=0!
//    Test ALL 32^3 = 32768 affine triples (lam_e, lam_f, lam_h) on (b,c,d,g):
//    For each triple, check how many of the 8 shifts eps=(e0,f0,h0) in F_2^3 give a 5-var function
//      F_eps(b,c,d,g,i) = (lam_e + e0)*cg + (lam_f + f0)*bg + (lam_h + h0)*cd + i*bd
//    with dim L(F_eps) == 0 (5 essential vars -> MC >= 3!!), AND whether ANY pair (eps, eps ^ (1,a,b))
//    (differing in e-coord!) can BOTH have dim L >= 1!!
void part3_rk1_a0_subcase05() {
    cout << "=== PART 3: Exact check of Subcase (0,5) on det3_rk1_a=0 (all 32^3 affine triples) ===\n";
    // A 5-var function on (b=0, c=1, d=2, g=3, i=4) has 32-bit truth table!
    // Precompute 32-bit truth tables of affine functions of (b,c,d,g) (bits 0..3 of x in 0..31)
    uint32_t aff32[32] = {};
    uint32_t cg32 = 0, bg32 = 0, cd32 = 0, ibd32 = 0;
    for (int x = 0; x < 32; x++) {
        int b=(x>>0)&1, c=(x>>1)&1, d=(x>>2)&1, g=(x>>3)&1, i=(x>>4)&1;
        if (c & g) cg32 |= (1u << x);
        if (b & g) bg32 |= (1u << x);
        if (c & d) cd32 |= (1u << x);
        if (i & b & d) ibd32 |= (1u << x);
        for (int m = 0; m < 32; m++) {
            int val = (m & 1) ^ (__builtin_parity((m >> 1) & (x & 15)));
            if (val) aff32[m] |= (1u << x);
        }
    }
    auto has_lin_struct = [](uint32_t tt) -> bool {
        // Check if exists v in 1..31 such that tt[x] ^ tt[x^v] is constant!
        for (int v = 1; v < 32; v++) {
            uint32_t d = 0;
            // permute tt by x -> x^v
            int c0 = ((tt >> 0) ^ (tt >> v)) & 1;
            bool ok = true;
            for (int x = 1; x < 32; x++) {
                if ((((tt >> x) ^ (tt >> (x ^ v))) & 1) != c0) { ok = false; break; }
            }
            if (ok) return true;
        }
        return false;
    };
    // Even stronger: check exact MC <= 2 on 5 vars? Remember: dim L == 0 => MC >= 3 ALWAYS!
    // Check max number of shifts eps in 0..7 having dim L >= 1, AND check if ANY shift-direction (1, a, b)
    // has BOTH eps=0 and eps=(1,a,b) with dim L >= 1!
    int max_deg_drop = 0;
    int e_shift_both_ok = 0;
    for (int le = 0; le < 16; le++) { // ignore constant bit of le, lf, lh since eps sweeps constants!
        for (int lf = 0; lf < 16; lf++) {
            for (int lh = 0; lh < 16; lh++) {
                bool ok[8];
                int cnt = 0;
                for (int eps = 0; eps < 8; eps++) {
                    int e0 = (eps>>0)&1, f0 = (eps>>1)&1, h0 = (eps>>2)&1;
                    uint32_t tt = (aff32[(le<<1)|e0] & cg32)
                                ^ (aff32[(lf<<1)|f0] & bg32)
                                ^ (aff32[(lh<<1)|h0] & cd32)
                                ^ ibd32;
                    ok[eps] = has_lin_struct(tt);
                    if (ok[eps]) cnt++;
                }
                max_deg_drop = max(max_deg_drop, cnt);
                // Check if for ANY eps and ANY shift delta with bit 0 = 1 (e-shift!), BOTH ok[eps] and ok[eps^delta] hold!
                for (int eps = 0; eps < 8; eps++)
                    for (int delta : {1, 3, 5, 7})
                        if (ok[eps] && ok[eps ^ delta]) e_shift_both_ok++;
            }
        }
    }
    cout << "  Max #shifts eps in F_2^3 with dim L(F_eps) >= 1 (out of 8): " << max_deg_drop << " / 8\n";
    cout << "  Count of (le,lf,lh,eps,e-delta) where BOTH eps and eps^delta have dim L >= 1: " << e_shift_both_ok << "\n";
}

int main() {
    part1_tr_circuits();
    part2_trunc4_c4_orbits();
    part3_rk1_a0_subcase05();
    return 0;
}
