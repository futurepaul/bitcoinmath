#include <bits/stdc++.h>
#include <omp.h>
#include <cassert>
using namespace std;

// High-speed 32-core collision-aware ANF Simulated Annealing for nonlinear-reuse circuits!
// Key upgrades over naive single-bit ANF-SA:
// 1. Degree-weighted ANF objective: deg-2 residual weighted 3x, deg>=3 weighted 1x (lowers barrier to nonlinear reuse!)
// 2. Clone-and-perturb move: copies gate s -> t and tweaks 1 linear bit so deg>=3 parts IMMEDIATELY cancel!
// 3. Pair-wire flip move: flips same wire in two gates simultaneously!
// 4. Exact Gray-code optimal O[j] over all 2^k gate combinations on every evaluation!
// 5. Optional pin_g0 mode (e.g., g0 = a0*b0) and gate-0 variable restriction (no a3/b3)!

struct TT {
    uint64_t w[4]; // supports n <= 8 (256 bits)
    int nw;
    TT(int nw_ = 4) : nw(nw_) { w[0]=w[1]=w[2]=w[3]=0; }
    inline void set_bit(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline bool get_bit(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    inline int popcount() const {
        int s = 0;
        for (int i = 0; i < nw; i++) s += __builtin_popcountll(w[i]);
        return s;
    }
    inline bool is_zero() const {
        for (int i = 0; i < nw; i++) if (w[i]) return false;
        return true;
    }
    inline void ixor(const TT& o) {
        for (int i = 0; i < nw; i++) w[i] ^= o.w[i];
    }
    static inline TT bit_and(const TT& a, const TT& b) {
        TT r(a.nw);
        for (int i = 0; i < a.nw; i++) r.w[i] = a.w[i] & b.w[i];
        return r;
    }
    inline TT mobius(int n) const {
        TT r = *this;
        for (int i = 0; i < nw; i++) {
            uint64_t x = r.w[i];
            if (n >= 1) x ^= (x & 0x5555555555555555ULL) << 1;
            if (n >= 2) x ^= (x & 0x3333333333333333ULL) << 2;
            if (n >= 3) x ^= (x & 0x0F0F0F0F0F0F0F0FULL) << 4;
            if (n >= 4) x ^= (x & 0x00FF00FF00FF00FFULL) << 8;
            if (n >= 5) x ^= (x & 0x0000FFFF0000FFFFULL) << 16;
            if (n >= 6) x ^= (x & 0x00000000FFFFFFFFULL) << 32;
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
    inline void strip_affine(int n) {
        w[0] &= ~1ULL;
        for (int i = 0; i < n; i++) {
            int idx = 1 << i;
            w[idx >> 6] &= ~(1ULL << (idx & 63));
        }
    }
};

struct Problem {
    string name;
    int n, nw;
    vector<string> var_names;
    vector<TT> inputs; // 0=1, 1..n=vars
    vector<TT> targets_tt;
    vector<TT> targets_anf;
    TT deg2_mask;
    TT high_mask;
};

Problem make_problem(const string& name, int n, const vector<string>& vnames,
                     const vector<vector<uint8_t>>& tts) {
    Problem p;
    p.name = name; p.n = n; p.var_names = vnames;
    int N = 1 << n;
    p.nw = max(1, N / 64);
    p.deg2_mask = TT(p.nw);
    p.high_mask = TT(p.nw);
    for (int m = 0; m < N; m++) {
        int pc = __builtin_popcount(m);
        if (pc == 2) p.deg2_mask.set_bit(m);
        else if (pc >= 3) p.high_mask.set_bit(m);
    }
    TT one(p.nw);
    for (int x = 0; x < N; x++) one.set_bit(x);
    p.inputs.push_back(one);
    for (int i = 0; i < n; i++) {
        TT xi(p.nw);
        for (int x = 0; x < N; x++) if ((x >> i) & 1) xi.set_bit(x);
        p.inputs.push_back(xi);
    }
    for (auto& v : tts) {
        TT t(p.nw);
        for (int x = 0; x < N; x++) if (v[x]) t.set_bit(x);
        p.targets_tt.push_back(t);
        TT a = t.mobius(n);
        a.strip_affine(n);
        p.targets_anf.push_back(a);
    }
    return p;
}

string fmt_mask(uint32_t mask, const Problem& p) {
    string s;
    for (int i = 0; i < 32; i++) if ((mask >> i) & 1) {
        if (!s.empty()) s += " ^ ";
        if (i == 0) s += "1";
        else if (i <= p.n) s += p.var_names[i - 1];
        else s += "g" + to_string(i - p.n - 1);
    }
    return s.empty() ? "0" : s;
}

struct Circuit {
    int n, k, m, nw;
    uint32_t L[10], R[10], O[8];
    TT wire_tt[20];
    TT gate_anf[10];

    Circuit(const Problem& p, int k_) : n(p.n), k(k_), m(p.targets_anf.size()), nw(p.nw) {
        for (int i = 0; i < 10; i++) L[i] = R[i] = 0;
        for (int i = 0; i < 8; i++) O[i] = 0;
        for (int i = 0; i <= n; i++) wire_tt[i] = p.inputs[i];
    }

    inline void eval_from(int start_g) {
        for (int t = start_g; t < k; t++) {
            TT lv(nw), rv(nw);
            uint32_t lm = L[t], rm = R[t];
            while (lm) { int b = __builtin_ctz(lm); lm &= lm - 1; lv.ixor(wire_tt[b]); }
            while (rm) { int b = __builtin_ctz(rm); rm &= rm - 1; rv.ixor(wire_tt[b]); }
            wire_tt[1 + n + t] = TT::bit_and(lv, rv);
            TT a = wire_tt[1 + n + t].mobius(n);
            a.strip_affine(n);
            gate_anf[t] = a;
        }
    }

    inline int score_weighted(const Problem& p, int w_deg2, int w_high) {
        int tot = 0;
        int lim = 1 << k;
        for (int j = 0; j < m; j++) {
            TT cur = p.targets_anf[j];
            int best_sc = 1e9;
            uint32_t best_m = 0, cur_m = 0;
            auto sc_of = [&](const TT& t) -> int {
                int d2 = 0, hi = 0;
                for (int i = 0; i < nw; i++) {
                    d2 += __builtin_popcountll(t.w[i] & p.deg2_mask.w[i]);
                    hi += __builtin_popcountll(t.w[i] & p.high_mask.w[i]);
                }
                return w_deg2 * d2 + w_high * hi;
            };
            best_sc = sc_of(cur);
            for (int g = 1; g < lim; g++) {
                int bit = __builtin_ctz(g);
                cur.ixor(gate_anf[bit]);
                cur_m ^= (1u << bit);
                int sc = sc_of(cur);
                if (sc < best_sc) { best_sc = sc; best_m = cur_m; }
            }
            O[j] = best_m;
            tot += best_sc;
        }
        return tot;
    }
};

void print_verified(const Problem& p, const Circuit& C) {
    for (int t = 0; t < C.k; t++)
        cout << "    g" << t << " = (" << fmt_mask(C.L[t], p) << ") & (" << fmt_mask(C.R[t], p) << ")" << endl;
    for (int j = 0; j < C.m; j++) {
        TT diff = p.targets_tt[j];
        for (int t = 0; t < C.k; t++) if ((C.O[j] >> t) & 1) diff.ixor(C.wire_tt[1 + p.n + t]);
        TT danf = diff.mobius(p.n);
        uint32_t aff = 0;
        if (danf.get_bit(0)) aff |= 1u;
        for (int i = 0; i < p.n; i++) if (danf.get_bit(1 << i)) aff |= (1u << (1 + i));
        TT chk(p.nw);
        for (int i = 0; i <= p.n; i++) if ((aff >> i) & 1) chk.ixor(C.wire_tt[i]);
        for (int t = 0; t < C.k; t++) if ((C.O[j] >> t) & 1) chk.ixor(C.wire_tt[1 + p.n + t]);
        chk.ixor(p.targets_tt[j]);
        assert(chk.is_zero());
        uint32_t fullO = aff | (C.O[j] << (1 + p.n));
        cout << "    c" << j << " = " << fmt_mask(fullO, p) << "  [VERIFIED!]" << endl;
    }
}

bool hunt_parallel(const Problem& p, int k, int total_restarts, int steps_per_restart,
                   uint32_t pin_L0 = 0, uint32_t pin_R0 = 0, uint32_t g0_allowed_mask = 0) {
    atomic<bool> solved(false);
    atomic<int> global_best(1e9);
    Circuit best_sol(p, k);

    #pragma omp parallel for schedule(dynamic, 1)
    for (int rep = 0; rep < total_restarts; rep++) {
        if (solved.load(memory_order_relaxed)) continue;
        mt19937_64 rng(0x9e3779b97f4a7c15ULL * (rep + 1) + 1234567ULL * k + hash<string>()(p.name));
        int w_deg2 = (rep % 3 == 0) ? 1 : ((rep % 3 == 1) ? 3 : 2);
        int w_high = 1;

        Circuit C(p, k);
        for (int t = 0; t < k; t++) {
            if (t == 0 && pin_L0 && pin_R0) {
                C.L[0] = pin_L0; C.R[0] = pin_R0; continue;
            }
            int maxw = 1 + p.n + t;
            uint32_t lm = 0, rm = 0;
            int c1 = 1 + (rng() % 2), c2 = 1 + (rng() % 2);
            for (int z = 0; z < c1; z++) lm ^= (1u << (1 + (rng() % (maxw - 1))));
            for (int z = 0; z < c2; z++) rm ^= (1u << (1 + (rng() % (maxw - 1))));
            if (t == 0 && g0_allowed_mask) {
                lm &= g0_allowed_mask; rm &= g0_allowed_mask;
                if (!lm) lm = 1u << (1 + (rng() % p.n));
                if (!rm) rm = 1u << (1 + (rng() % p.n));
            }
            C.L[t] = lm; C.R[t] = rm;
        }
        C.eval_from(0);
        int cur_e = C.score_weighted(p, w_deg2, w_high);
        double T0 = 3.0 * w_deg2, T1 = 0.08;
        int min_t = (pin_L0 && pin_R0) ? 1 : 0;

        for (int step = 0; step < steps_per_restart; step++) {
            if ((step & 4095) == 0 && solved.load(memory_order_relaxed)) break;
            if (cur_e == 0) {
                bool expected = false;
                if (solved.compare_exchange_strong(expected, true)) {
                    #pragma omp critical
                    {
                        best_sol = C;
                        cout << "  *** SOLVED " << p.name << " with k=" << k
                             << " (rep=" << rep << ", step=" << step << ")!! ***" << endl;
                        print_verified(p, C);
                    }
                }
                break;
            }
            if (cur_e < global_best.load(memory_order_relaxed)) {
                int old = global_best.load(memory_order_relaxed);
                while (cur_e < old && !global_best.compare_exchange_weak(old, cur_e)) {}
            }

            double temp = T0 * pow(T1 / T0, (double)step / steps_per_restart);
            uint32_t oldL[10], oldR[10], oldO[8];
            TT old_tt[10], old_anf[10];
            memcpy(oldL, C.L, sizeof(oldL));
            memcpy(oldR, C.R, sizeof(oldR));
            memcpy(oldO, C.O, sizeof(oldO));

            int mv = rng() % 100;
            int start_t = k;
            if (mv < 75) {
                // Single bit flip
                int t = min_t + (rng() % (k - min_t));
                int maxw = 1 + p.n + t;
                int w = rng() % maxw;
                if (t == 0 && g0_allowed_mask && !((g0_allowed_mask >> w) & 1)) w = 1;
                if (rng() & 1) C.L[t] ^= (1u << w); else C.R[t] ^= (1u << w);
                start_t = t;
            } else if (mv < 90 && k - min_t >= 2) {
                // Clone-and-perturb move! Copy gate s -> t (s < t) and flip 1 linear bit in t!
                int t1 = min_t + (rng() % (k - min_t));
                int t2 = min_t + (rng() % (k - min_t));
                if (t1 == t2) t2 = min_t + ((t1 - min_t + 1) % (k - min_t));
                if (t1 > t2) swap(t1, t2);
                C.L[t2] = C.L[t1];
                C.R[t2] = C.R[t1];
                int w = rng() % (1 + p.n); // linear tweak!
                if (rng() & 1) C.L[t2] ^= (1u << w); else C.R[t2] ^= (1u << w);
                start_t = t2;
            } else if (k - min_t >= 2) {
                // Pair-wire flip in two gates t1 < t2!
                int t1 = min_t + (rng() % (k - min_t));
                int t2 = min_t + (rng() % (k - min_t));
                if (t1 == t2) t2 = min_t + ((t1 - min_t + 1) % (k - min_t));
                if (t1 > t2) swap(t1, t2);
                int maxw = 1 + p.n + t1;
                int w = rng() % maxw;
                if (t1 == 0 && g0_allowed_mask && !((g0_allowed_mask >> w) & 1)) w = 1;
                if (rng() & 1) C.L[t1] ^= (1u << w); else C.R[t1] ^= (1u << w);
                if (rng() & 1) C.L[t2] ^= (1u << w); else C.R[t2] ^= (1u << w);
                start_t = t1;
            } else {
                int t = min_t + (rng() % (k - min_t));
                int maxw = 1 + p.n + t;
                int w = rng() % maxw;
                if (rng() & 1) C.L[t] ^= (1u << w); else C.R[t] ^= (1u << w);
                start_t = t;
            }

            for (int i = start_t; i < k; i++) {
                old_tt[i] = C.wire_tt[1 + p.n + i];
                old_anf[i] = C.gate_anf[i];
            }
            C.eval_from(start_t);
            int new_e = C.score_weighted(p, w_deg2, w_high);
            int de = new_e - cur_e;
            if (de <= 0 || exp(-de / temp) > (double)(rng() % 1000000) / 1000000.0) {
                cur_e = new_e;
            } else {
                memcpy(C.L, oldL, sizeof(oldL));
                memcpy(C.R, oldR, sizeof(oldR));
                memcpy(C.O, oldO, sizeof(oldO));
                for (int i = start_t; i < k; i++) {
                    C.wire_tt[1 + p.n + i] = old_tt[i];
                    C.gate_anf[i] = old_anf[i];
                }
            }
        }
    }
    if (!solved.load()) {
        cout << "  [" << p.name << " k=" << k << "] NOT solved in " << total_restarts
             << " restarts (best weighted err=" << global_best.load() << ")" << endl;
    }
    return solved.load();
}

Problem restrict_trunc4(const string& label, int Lmask) {
    const char* n8[8] = {"a0","a1","a2","a3","b0","b1","b2","b3"};
    int p = __builtin_ctz(Lmask);
    vector<int> cols;
    vector<string> vnames;
    for (int i = 0; i < 8; i++) if (i != p) { cols.push_back(i); vnames.push_back(n8[i]); }
    vector<vector<uint8_t>> tts(4, vector<uint8_t>(128));
    for (int y = 0; y < 128; y++) {
        int v[8] = {0};
        int sum_p = 0;
        for (int i = 0; i < 7; i++) {
            v[cols[i]] = (y >> i) & 1;
            if ((Lmask >> cols[i]) & 1) sum_p ^= v[cols[i]];
        }
        v[p] = sum_p;
        int* a = v; int* b = v + 4;
        tts[0][y] = a[0] & b[0];
        tts[1][y] = (a[0]&b[1]) ^ (a[1]&b[0]);
        tts[2][y] = (a[0]&b[2]) ^ (a[1]&b[1]) ^ (a[2]&b[0]);
        tts[3][y] = (a[0]&b[3]) ^ (a[1]&b[2]) ^ (a[2]&b[1]) ^ (a[3]&b[0]);
    }
    return make_problem(label, 7, vnames, tts);
}

int main() {
    cout << "Running on " << omp_get_max_threads() << " OpenMP threads!" << endl;

    // 0. Sanity check: det_3|_{a=1} (n=8, m=1, known nonlinear-reuse MC=6!)
    {
        vector<uint8_t> d(256);
        for (int x = 0; x < 256; x++) {
            int b=(x>>0)&1, c=(x>>1)&1, dd=(x>>2)&1, e=(x>>3)&1, f=(x>>4)&1, g=(x>>5)&1, h=(x>>6)&1, ii=(x>>7)&1;
            d[x] = (1*(e*ii ^ f*h) ^ b*(dd*ii ^ f*g) ^ c*(dd*h ^ e*g)) & 1;
        }
        auto P = make_problem("SANITY det_3|_{a=1}", 8, {"b","c","d","e","f","g","h","i"}, {d});
        hunt_parallel(P, 6, 64, 40000);
    }

    // 1. All 7 remaining a1/a2 hyperplane orbits at k = 6!
    vector<pair<string, int>> orbits = {
        {"Trunc4|_{a1=0}",     (1<<1)},
        {"Trunc4|_{a1+b0=0}",  (1<<1)|(1<<4)},
        {"Trunc4|_{a1+b1=0}",  (1<<1)|(1<<5)},
        {"Trunc4|_{a2=0}",     (1<<2)},
        {"Trunc4|_{a2+b0=0}",  (1<<2)|(1<<4)},
        {"Trunc4|_{a2+b1=0}",  (1<<2)|(1<<5)},
        {"Trunc4|_{a2+b2=0}",  (1<<2)|(1<<6)},
    };
    cout << "\n=== Hunting 6-AND unrestricted circuits on all 7 a1/a2 orbits ===" << endl;
    for (auto& [lbl, mask] : orbits) {
        auto P = restrict_trunc4(lbl, mask);
        hunt_parallel(P, 6, 128, 60000);
    }

    // 2. Full TruncMul_4 at k = 7!
    {
        vector<vector<uint8_t>> tts(4, vector<uint8_t>(256));
        for (int x = 0; x < 256; x++) {
            int a[4], b[4];
            for (int i = 0; i < 4; i++) { a[i] = (x >> i) & 1; b[i] = (x >> (4 + i)) & 1; }
            tts[0][x] = a[0] & b[0];
            tts[1][x] = (a[0]&b[1]) ^ (a[1]&b[0]);
            tts[2][x] = (a[0]&b[2]) ^ (a[1]&b[1]) ^ (a[2]&b[0]);
            tts[3][x] = (a[0]&b[3]) ^ (a[1]&b[2]) ^ (a[2]&b[1]) ^ (a[3]&b[0]);
        }
        auto P = make_problem("TruncMul_4 (full)", 8, {"a0","a1","a2","a3","b0","b1","b2","b3"}, tts);
        cout << "\n=== Hunting 7-AND unrestricted circuits on full TruncMul_4 ===" << endl;
        // Free search (restricting g0 away from a3,b3, which is PROVED necessary!)
        // bit 0 = const, bit 1..4 = a0..a3, bit 5..8 = b0..b3 -> exclude a3 (bit 4) and b3 (bit 8)
        uint32_t no_a3b3 = 0x1FFu & ~(1u << 4) & ~(1u << 8);
        hunt_parallel(P, 7, 160, 80000, 0, 0, no_a3b3);
        // Also pinned g0 = a0 * b0 (bit 1 and bit 5)!
        auto P2 = make_problem("TruncMul_4 (g0=a0*b0)", 8, {"a0","a1","a2","a3","b0","b1","b2","b3"}, tts);
        hunt_parallel(P2, 7, 160, 80000, (1u<<1), (1u<<5), 0);
    }
    return 0;
}
