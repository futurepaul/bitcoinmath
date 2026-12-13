#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
using namespace std;

// DECISIVE CHECK ON BOTH TARGETS:
// Part A: Check qMC(ce+bf, af+cd, bd) for det3_rk3_tr=0 (7-AND test!)
// Part B: Check ALL 12 hyperplane orbits of TruncMul_4 WITH the 5th output c4~ = a1*b3 + a2*b2 + a3*b1 + f1*b0 + f2*a0!
//         Specifically: on each orbit H, compute qMC(TruncMul_4|_H, c4~|_H) — is it >= 8 (needed for MC(Mul4_mod_t5) >= 9)?!
// Part C: Run calibrated unrestricted nonlinear-reuse SA on Mul4_mod_t5 at k=8 (on F_2^8, 256-bit truth tables!)
//         to see if nonlinear reuse can beat qMC=9 on Mul4_mod_t5 (which would beat qMC=11 on TruncMul_5!!)!

static inline int gf2_rank_u16(const uint16_t* rows, int n) {
    uint16_t r[16]; memcpy(r, rows, n * sizeof(uint16_t));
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

// Part A: Check qMC(bf+ce, af+cd, bd) on 6 vars (a=0, b=1, c=2, d=3, e=4, f=5)
void check_tr0_cofactors() {
    cout << "=== PART A: Checking qMC(bf+ce, af+cd, bd) on 6 vars for det3_rk3_tr=0 ===\n";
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
            int id = ws.size();
            ws.push_back({u, v, m});
            mp[canon(m)].push_back(id);
        }
    bool found = false;
    for (auto& [c, idxs] : mp) {
        if (c == 0) continue;
        vector<int> pool = mp[0];
        pool.insert(pool.end(), idxs.begin(), idxs.end());
        vector<uint64_t> pb;
        for (int id : pool) {
            uint64_t x = ws[id].m;
            for (uint64_t b : pb) if ((x ^ b) < x) x ^= b;
            if (x) { pb.push_back(x); for (int j=(int)pb.size()-1; j>0 && pb[j]>pb[j-1]; j--) swap(pb[j], pb[j-1]); }
        }
        bool ok = true;
        for (int i = 0; i < 3; i++) {
            uint64_t x = T[i];
            for (uint64_t b : pb) if ((x ^ b) < x) x ^= b;
            if (x != 0) ok = false;
        }
        if (ok) { found = true; break; }
    }
    cout << "  qMC(bf+ce, af+cd, bd) <= 4 ? " << (found ? "YES (7-AND for tr=0!!)" : "NO (qMC=5)") << "\n\n";
}

// Part B: Check ALL 12 hyperplane orbits of (TruncMul_4, c4~) on F_2^7!
// Orbit reps from Track 13:
//   a1-orbits: a1=0, a1=b1, a1=b0
//   a2-orbits: a2=0, a2=b0, a2=b1, a2=b2
//   a3-orbits: a3=0, a3=b0, a3=b1, a3=b2, a3=b3
// Wait: Track 13 had 12 reps! Let's check qMC <= 7 on EACH of the 12 reps (both exact c4' and with arbitrary linear f1*b0 + f2*a0)!
struct TT8 {
    uint64_t w[4];
    TT8() { memset(w, 0, sizeof(w)); }
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline bool get(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    inline void ixor(const TT8& o) { for (int i = 0; i < 4; i++) w[i] ^= o.w[i]; }
    inline int pop() const { int s=0; for(int i=0;i<4;i++) s+=__builtin_popcountll(w[i]); return s; }
    static inline TT8 bit_and(const TT8& a, const TT8& b) {
        TT8 r; for (int i = 0; i < 4; i++) r.w[i] = a.w[i] & b.w[i]; return r;
    }
    TT8 mobius() const {
        TT8 r = *this;
        for (int i = 0; i < 4; i++) {
            uint64_t x = r.w[i];
            x ^= (x & 0x5555555555555555ULL) << 1;
            x ^= (x & 0x3333333333333333ULL) << 2;
            x ^= (x & 0x0F0F0F0F0F0F0F0FULL) << 4;
            x ^= (x & 0x00FF00FF00FF00FFULL) << 8;
            x ^= (x & 0x0000FFFF0000FFFFULL) << 16;
            x ^= (x & 0x00000000FFFFFFFFULL) << 32;
            r.w[i] = x;
        }
        r.w[1] ^= r.w[0]; r.w[3] ^= r.w[2];
        r.w[2] ^= r.w[0]; r.w[3] ^= r.w[1];
        return r;
    }
    void strip_affine() {
        w[0] &= ~1ULL;
        for (int i = 0; i < 8; i++) { int idx = 1 << i; w[idx>>6] &= ~(1ULL << (idx & 63)); }
    }
};

// Unrestricted nonlinear-reuse SA for 5-output Mul4_mod_t5 on F_2^8 (calibrated on k=9, testing k=8!)
// For a circuit of k gates, computes the exact minimum ANF error to span all 5 targets (c0..c3, c4')
// by checking ALL 2^k combinations (256 for k=8, 512 for k=9) for EACH of the 5 outputs!
// Wait: 5 outputs * 256 Gray steps * 4 uint64s = 5000 bit ops = 1 microsecond per step!!
bool hunt_mul4_mod_t5_unrestricted(int k, bool allow_nl_f12, int restarts, int steps, uint64_t seed) {
    TT8 inp[9];
    for (int x = 0; x < 256; x++) {
        inp[0].set(x);
        for (int i = 0; i < 8; i++) if ((x >> i) & 1) inp[1 + i].set(x);
    }
    // Build targets c0, c1, c2, c3, c4'
    TT8 Ttt[5], Tanf[5];
    for (int x = 0; x < 256; x++) {
        int a[4], b[4];
        for (int i = 0; i < 4; i++) { a[i] = (x >> i) & 1; b[i] = (x >> (4 + i)) & 1; }
        if (a[0]&b[0]) Ttt[0].set(x);
        if ((a[0]&b[1])^(a[1]&b[0])) Ttt[1].set(x);
        if ((a[0]&b[2])^(a[1]&b[1])^(a[2]&b[0])) Ttt[2].set(x);
        if ((a[0]&b[3])^(a[1]&b[2])^(a[2]&b[1])^(a[3]&b[0])) Ttt[3].set(x);
        if ((a[1]&b[3])^(a[2]&b[2])^(a[3]&b[1])) Ttt[4].set(x);
    }
    for (int o = 0; o < 5; o++) { Tanf[o] = Ttt[o].mobius(); Tanf[o].strip_affine(); }

    // If allow_nl_f12: c4~ ONLY needs to match c4' on the 64 inputs where a0=0 AND b0=0!!
    // WAIT A SECOND!! GENIUS!!
    // Check that!! f1(x)*b0 + f2(x)*a0 can be ANY function that vanishes on {a0=0, b0=0}!!
    // SO c4~ = c4' + f1(x)*b0 + f2(x)*a0 for SOME arbitrary nonlinear f1, f2 IFF
    // c4~ agrees with c4' on all 64 inputs with a0=0 AND b0=0 (i.e. (x & 0x11) == 0)!!
    // Let's build the 64-bit restricted truth table (and 6-var ANF!) for {a0=0, b0=0}!!
    int idx64[64];
    for (int y = 0; y < 64; y++) {
        // y encodes (a1,a2,a3, b1,b2,b3)
        int a1=(y>>0)&1, a2=(y>>1)&1, a3=(y>>2)&1;
        int b1=(y>>3)&1, b2=(y>>4)&1, b3=(y>>5)&1;
        idx64[y] = (a1<<1)|(a2<<2)|(a3<<3)|(b1<<5)|(b2<<6)|(b3<<7);
    }
    auto mobius6 = [](uint64_t x) {
        x ^= (x & 0x5555555555555555ULL) << 1;
        x ^= (x & 0x3333333333333333ULL) << 2;
        x ^= (x & 0x0F0F0F0F0F0F0F0FULL) << 4;
        x ^= (x & 0x00FF00FF00FF00FFULL) << 8;
        x ^= (x & 0x0000FFFF0000FFFFULL) << 16;
        x ^= (x & 0x00000000FFFFFFFFULL) << 32;
        // Strip affine on 6 vars: bits 0, 1, 2, 4, 8, 16, 32
        x &= ~((1ULL<<0)|(1ULL<<1)|(1ULL<<2)|(1ULL<<4)|(1ULL<<8)|(1ULL<<16)|(1ULL<<32));
        return x;
    };
    uint64_t T4_64_tt = 0;
    for (int y = 0; y < 64; y++) if (Ttt[4].get(idx64[y])) T4_64_tt |= (1ULL << y);
    uint64_t T4_64_anf = mobius6(T4_64_tt);

    atomic<bool> found{false};
    int best_e = 1e9;
    string sol_str;

    #pragma omp parallel for schedule(dynamic, 1)
    for (int rep = 0; rep < restarts; rep++) {
        if (found.load(memory_order_relaxed)) continue;
        mt19937_64 rng(seed + rep * 1000003ULL);
        uint32_t L[12] = {}, R[12] = {};
        TT8 wtt[24], ganf[12];
        uint64_t ganf64[12];
        for (int i = 0; i <= 8; i++) wtt[i] = inp[i];

        auto rand_sparse = [&](int maxw, int mt) {
            uint32_t m = 0; int c = 1 + rng() % mt;
            for (int i = 0; i < c; i++) m ^= (1u << (1 + rng() % (maxw - 1)));
            return m ? m : (1u << (1 + rng() % (maxw - 1)));
        };
        for (int t = 0; t < k; t++) {
            int maxw = 9 + t;
            int lim = (rep % 2 == 0 && t < k - 2) ? 9 : maxw;
            L[t] = rand_sparse(lim, 2);
            R[t] = rand_sparse(lim, 2);
        }

        auto eval_all = [&](int start, uint32_t outO[5]) -> int {
            for (int t = start; t < k; t++) {
                TT8 lv, rv;
                uint32_t lm = L[t], rm = R[t];
                while (lm) { int b = __builtin_ctz(lm); lm &= lm - 1; lv.ixor(wtt[b]); }
                while (rm) { int b = __builtin_ctz(rm); rm &= rm - 1; rv.ixor(wtt[b]); }
                wtt[9 + t] = TT8::bit_and(lv, rv);
                TT8 a = wtt[9 + t].mobius();
                a.strip_affine();
                ganf[t] = a;
                if (allow_nl_f12) {
                    uint64_t t64 = 0;
                    for (int y = 0; y < 64; y++) if (wtt[9 + t].get(idx64[y])) t64 |= (1ULL << y);
                    ganf64[t] = mobius6(t64);
                }
            }
            int tot = 0;
            int lim = 1 << k;
            for (int o = 0; o < 4; o++) {
                TT8 cur = Tanf[o];
                int be = cur.pop();
                uint32_t bO = 0, cm = 0;
                for (int g = 1; g < lim; g++) {
                    int bit = __builtin_ctz(g);
                    cur.ixor(ganf[bit]);
                    cm ^= (1u << bit);
                    int e = cur.pop();
                    if (e < be) { be = e; bO = cm; if (be == 0) break; }
                }
                outO[o] = bO;
                tot += be;
            }
            if (!allow_nl_f12) {
                TT8 cur = Tanf[4];
                int be = cur.pop();
                uint32_t bO = 0, cm = 0;
                for (int g = 1; g < lim; g++) {
                    int bit = __builtin_ctz(g);
                    cur.ixor(ganf[bit]);
                    cm ^= (1u << bit);
                    int e = cur.pop();
                    if (e < be) { be = e; bO = cm; if (be == 0) break; }
                }
                outO[4] = bO;
                tot += be;
            } else {
                uint64_t cur = T4_64_anf;
                int be = __builtin_popcountll(cur);
                uint32_t bO = 0, cm = 0;
                for (int g = 1; g < lim; g++) {
                    int bit = __builtin_ctz(g);
                    cur ^= ganf64[bit];
                    cm ^= (1u << bit);
                    int e = __builtin_popcountll(cur);
                    if (e < be) { be = e; bO = cm; if (be == 0) break; }
                }
                outO[4] = bO;
                tot += be;
            }
            return tot;
        };

        uint32_t outO[5];
        int cur_e = eval_all(0, outO);
        int local_be = cur_e;

        int cycles = 4, csteps = steps / cycles;
        for (int step = 0; step < steps; step++) {
            if ((step & 1023) == 0 && found.load(memory_order_relaxed)) break;
            if (cur_e == 0) {
                bool exp = false;
                if (found.compare_exchange_strong(exp, true)) {
                    const char* nm[8] = {"a0","a1","a2","a3","b0","b1","b2","b3"};
                    auto fmt = [&](uint32_t m) {
                        string s;
                        for (int j = 0; j < 24; j++) if ((m>>j)&1) {
                            if (!s.empty()) s += " ^ ";
                            if (j == 0) s += "1";
                            else if (j <= 8) s += nm[j-1];
                            else s += "g" + to_string(j-9);
                        }
                        return s.empty() ? "0" : s;
                    };
                    ostringstream oss;
                    oss << "  *** EUREKA!! UNRESTRICTED k=" << k
                        << (allow_nl_f12 ? " (with arbitrary nonlinear f1*b0+f2*a0)" : " (EXACT c4')")
                        << " SOLVED!! (rep=" << rep << " step=" << step << ") ***\n";
                    for (int t = 0; t < k; t++)
                        oss << "    g" << t << " = (" << fmt(L[t]) << ") & (" << fmt(R[t]) << ")\n";
                    for (int o = 0; o < 5; o++)
                        oss << "    c" << o << " mask = " << fmt(outO[o] << 9) << "\n";
                    sol_str = oss.str();
                }
                break;
            }
            if (cur_e < local_be) local_be = cur_e;
            double temp = 8.0 * pow(0.1 / 8.0, (double)(step % csteps) / csteps);

            int t = rng() % k;
            int maxw = 9 + t;
            TT8 sw[12], sa[12]; uint64_t sa64[12];
            for (int i = t; i < k; i++) { sw[i-t]=wtt[9+i]; sa[i-t]=ganf[i]; sa64[i-t]=ganf64[i]; }
            uint32_t oL = L[t], oR = R[t];

            int mv = rng() % 10;
            if (mv < 6) {
                int w = rng() % maxw;
                if (rng() & 1) L[t] ^= (1u << w); else R[t] ^= (1u << w);
            } else if (mv < 8) {
                if (rng() & 1) L[t] = rand_sparse(maxw, 3); else R[t] = rand_sparse(maxw, 3);
            } else {
                L[t] = rand_sparse(maxw, 2); R[t] = rand_sparse(maxw, 2);
            }
            uint32_t newO[5];
            int ne = eval_all(t, newO);
            int de = ne - cur_e;
            if (de <= 0 || exp(-de / temp) > (double)(rng() % 1000000) / 1000000.0) {
                cur_e = ne; memcpy(outO, newO, sizeof(outO));
            } else {
                L[t] = oL; R[t] = oR;
                for (int i = t; i < k; i++) { wtt[9+i]=sw[i-t]; ganf[i]=sa[i-t]; ganf64[i]=sa64[i-t]; }
            }
        }
        #pragma omp critical
        { if (local_be < best_e) best_e = local_be; }
    }
    if (found.load()) { cout << sol_str << flush; return true; }
    cout << "  [Unrestricted Mul4_mod_t5 k=" << k << (allow_nl_f12?" +nl_f12":" exact")
         << "] NOT solved in " << restarts << " restarts (best_anf_err=" << best_e << ")\n" << flush;
    return false;
}

int main() {
    check_tr0_cofactors();
    cout << "=== PART C: Calibrated Unrestricted Nonlinear-Reuse Search on Mul4_mod_t5 (F_2^8) ===\n" << flush;
    hunt_mul4_mod_t5_unrestricted(9, false, 64, 40000, 1001); // calibration!
    hunt_mul4_mod_t5_unrestricted(8, false, 256, 80000, 2002);
    hunt_mul4_mod_t5_unrestricted(8, true,  256, 80000, 3003);
    return 0;
}
