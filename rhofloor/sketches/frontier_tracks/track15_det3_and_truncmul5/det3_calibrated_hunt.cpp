#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
using namespace std;

// Calibrated high-powered 32-core circuit hunter for single-output cubic functions (det_3 & all 6 slices)!
// Fixes why naive bit-flip SA failed calibration:
// 1. Sparse gate-reset / fresh-product moves (replace gate t with (w1) & (w2) or (w1^w2) & (w3))
// 2. Hybrid energy: E = 4 * dist_aff_norm + 3 * e3 + 2 * e2 + 1 * e4 (actually pure ANF with T0=35 + gate-reset moves!)
// 3. Verify calibration FIRST: MUST solve det3_rk1_a=0 (k=6), det3_rk1_a=1 (k=6), and det_3 (k=8) before trusting negatives!

struct TT {
    uint64_t w[8];
    TT() { memset(w, 0, sizeof(w)); }
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline bool get(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    inline void ixor(const TT& o, int nw) { for (int i = 0; i < nw; i++) w[i] ^= o.w[i]; }
    inline int pop(int nw) const {
        int s = 0; for (int i = 0; i < nw; i++) s += __builtin_popcountll(w[i]); return s;
    }
    inline bool is_zero(int nw) const {
        for (int i = 0; i < nw; i++) if (w[i]) return false; return true;
    }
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
    void strip_affine(int n) {
        w[0] &= ~1ULL;
        for (int i = 0; i < n; i++) {
            int idx = 1 << i;
            w[idx >> 6] &= ~(1ULL << (idx & 63));
        }
    }
};

static int det3_eval(int a[9]) {
    return (a[0]*(a[4]*a[8] ^ a[5]*a[7]) ^
            a[1]*(a[3]*a[8] ^ a[5]*a[6]) ^
            a[2]*(a[3]*a[7] ^ a[4]*a[6])) & 1;
}

struct Target { string name; int n; TT tt; vector<string> vnames; };

Target build_det3() {
    Target T; T.name = "det_3"; T.n = 9;
    T.vnames = {"a","b","c","d","e","f","g","h","i"};
    for (int x = 0; x < 512; x++) {
        int a[9]; for (int i = 0; i < 9; i++) a[i] = (x >> i) & 1;
        if (det3_eval(a)) T.tt.set(x);
    }
    return T;
}

Target build_slice(int type, int c_val) {
    Target T; T.n = 8;
    if (type == 1) { T.name = "det3_rk1_a=" + to_string(c_val); T.vnames = {"b","c","d","e","f","g","h","i"}; }
    else if (type == 2) { T.name = "det3_rk2_a+e=" + to_string(c_val); T.vnames = {"a","b","c","d","f","g","h","i"}; }
    else { T.name = "det3_rk3_tr=" + to_string(c_val); T.vnames = {"a","b","c","d","e","f","g","h"}; }
    for (int x = 0; x < 256; x++) {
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
        if (det3_eval(a)) T.tt.set(x);
    }
    return T;
}

string fmt_mask(uint32_t mask, const vector<string>& vnames) {
    int n = vnames.size(); string s;
    for (int j = 0; j < 32; j++) if ((mask >> j) & 1) {
        if (!s.empty()) s += " ^ ";
        if (j == 0) s += "1";
        else if (j <= n) s += vnames[j - 1];
        else s += "g" + to_string(j - 1 - n);
    }
    return s.empty() ? "0" : s;
}

// Key insight: combine BOTH exact Gray-code O AND sparse gate-reset moves + variable-temperature reheating!
// Energy: weighted ANF where deg3=10, deg2=3, deg4=2, deg5+=1!
// Notice: matching 1 cubic monomial (-10) EASILY overcomes 2 deg-4 monomials (+4) or 2 deg-2 monomials (+6),
// AND sparse gate-reset jumps directly across high-energy barriers in a single step!
bool hunt_calibrated(const Target& T, int k, int restarts, int steps, uint64_t seed) {
    int n = T.n, N = 1 << n, nw = max(1, N >> 6);
    TT inputs[10];
    for (int x = 0; x < N; x++) {
        inputs[0].set(x);
        for (int i = 0; i < n; i++) if ((x >> i) & 1) inputs[1 + i].set(x);
    }
    TT target_anf = T.tt.mobius(n);
    target_anf.strip_affine(n);

    TT M2, M3, M4, M5P;
    for (int m = 0; m < N; m++) {
        int d = __builtin_popcount(m);
        if (d == 2) M2.set(m);
        else if (d == 3) M3.set(m);
        else if (d == 4) M4.set(m);
        else if (d >= 5) M5P.set(m);
    }

    auto anf_e = [&](const TT& d) -> int {
        int e2 = 0, e3 = 0, e4 = 0, e5 = 0;
        for (int i = 0; i < nw; i++) {
            e2 += __builtin_popcountll(d.w[i] & M2.w[i]);
            e3 += __builtin_popcountll(d.w[i] & M3.w[i]);
            e4 += __builtin_popcountll(d.w[i] & M4.w[i]);
            e5 += __builtin_popcountll(d.w[i] & M5P.w[i]);
        }
        return 3 * e2 + 10 * e3 + 2 * e4 + 1 * e5;
    };

    atomic<bool> found{false};
    int best_e = 1e9, best_raw = 1e9;
    string sol_str;

    #pragma omp parallel for schedule(dynamic, 1)
    for (int rep = 0; rep < restarts; rep++) {
        if (found.load(memory_order_relaxed)) continue;
        mt19937_64 rng(seed + rep * 1000003ULL);
        uint32_t L[10] = {}, R[10] = {};
        TT wtt[20], ganf[10];
        for (int i = 0; i <= n; i++) wtt[i] = inputs[i];

        auto rand_sparse = [&](int maxw, int max_terms) -> uint32_t {
            int cnt = 1 + (rng() % max_terms);
            uint32_t m = 0;
            for (int c = 0; c < cnt; c++) m ^= (1u << (1 + rng() % (maxw - 1)));
            if (rng() % 8 == 0) m ^= 1u;
            return m ? m : (1u << (1 + rng() % (maxw - 1)));
        };

        for (int t = 0; t < k; t++) {
            int maxw = 1 + n + t;
            int lim = (t < k - 2 && (rep % 3 != 2)) ? (1 + n) : maxw;
            L[t] = rand_sparse(lim, 2);
            R[t] = rand_sparse(lim, 2);
        }

        auto eval_all = [&](int start, uint32_t& bestO, int& raw_err) {
            for (int t = start; t < k; t++) {
                TT lv, rv;
                uint32_t lm = L[t], rm = R[t];
                while (lm) { int b = __builtin_ctz(lm); lm &= lm - 1; lv.ixor(wtt[b], nw); }
                while (rm) { int b = __builtin_ctz(rm); rm &= rm - 1; rv.ixor(wtt[b], nw); }
                wtt[1 + n + t] = TT::bit_and(lv, rv, nw);
                TT a = wtt[1 + n + t].mobius(n);
                a.strip_affine(n);
                ganf[t] = a;
            }
            TT cur = target_anf;
            int be = anf_e(cur);
            raw_err = cur.pop(nw);
            bestO = 0;
            uint32_t cm = 0;
            int lim = 1 << k;
            for (int g = 1; g < lim; g++) {
                int bit = __builtin_ctz(g);
                cur.ixor(ganf[bit], nw);
                cm ^= (1u << bit);
                int e = anf_e(cur);
                if (e < be) { be = e; bestO = cm; raw_err = cur.pop(nw); }
            }
            return be;
        };

        uint32_t bestO = 0; int raw_err = 0;
        int cur_e = eval_all(0, bestO, raw_err);
        int local_be = cur_e, local_br = raw_err;

        // Multi-cycle cosine/sawtooth annealing (reheating escapes local minima!)
        int cycles = 4;
        int csteps = steps / cycles;
        for (int step = 0; step < steps; step++) {
            if ((step & 1023) == 0 && found.load(memory_order_relaxed)) break;
            if (cur_e == 0) {
                TT diff = T.tt;
                for (int t = 0; t < k; t++) if ((bestO >> t) & 1) diff.ixor(wtt[1 + n + t], nw);
                TT danf = diff.mobius(n);
                uint32_t aff = 0;
                if (danf.get(0)) aff |= 1u;
                for (int i = 0; i < n; i++) if (danf.get(1 << i)) aff |= (1u << (1 + i));
                TT chk;
                for (int i = 0; i <= n; i++) if ((aff >> i) & 1) chk.ixor(wtt[i], nw);
                for (int t = 0; t < k; t++) if ((bestO >> t) & 1) chk.ixor(wtt[1 + n + t], nw);
                chk.ixor(T.tt, nw);
                assert(chk.is_zero(nw));
                bool exp = false;
                if (found.compare_exchange_strong(exp, true)) {
                    ostringstream oss;
                    oss << "  *** EUREKA!! SOLVED " << T.name << " IN k=" << k << " AND GATES!! (rep=" << rep << " step=" << step << ") ***\n";
                    for (int t = 0; t < k; t++)
                        oss << "    g" << t << " = (" << fmt_mask(L[t], T.vnames) << ") & (" << fmt_mask(R[t], T.vnames) << ")\n";
                    oss << "    out = " << fmt_mask(aff | (bestO << (1 + n)), T.vnames) << "  [VERIFIED ON ALL " << N << " INPUTS!]\n";
                    sol_str = oss.str();
                }
                break;
            }
            if (cur_e < local_be) { local_be = cur_e; local_br = raw_err; }

            double frac = (double)(step % csteps) / csteps;
            double temp = 18.0 * pow(0.2 / 18.0, frac);

            int t = rng() % k;
            int maxw = 1 + n + t;
            TT sw[10], sa[10];
            for (int i = t; i < k; i++) { sw[i - t] = wtt[1 + n + i]; sa[i - t] = ganf[i]; }
            uint32_t oldL = L[t], oldR = R[t];

            int mv = rng() % 10;
            if (mv < 5) {
                // Single bit flip
                int w = rng() % maxw;
                if (rng() & 1) L[t] ^= (1u << w); else R[t] ^= (1u << w);
            } else if (mv < 7) {
                // Swap one bit in L or R (replace a wire with another wire!)
                uint32_t& mask = (rng() & 1) ? L[t] : R[t];
                if (mask) {
                    int b1 = rng() % maxw;
                    // find a set bit near b1
                    int set_bits[32], sc = 0;
                    for (int b = 0; b < maxw; b++) if ((mask >> b) & 1) set_bits[sc++] = b;
                    int drop = set_bits[rng() % sc];
                    int add = rng() % maxw;
                    mask ^= (1u << drop) ^ (1u << add);
                } else mask = (1u << (1 + rng() % (maxw - 1)));
            } else if (mv < 9) {
                // Full sparse reset of one operand!
                if (rng() & 1) L[t] = rand_sparse(maxw, 3);
                else R[t] = rand_sparse(maxw, 3);
            } else {
                // Full sparse reset of ENTIRE gate t!
                L[t] = rand_sparse(maxw, 2);
                R[t] = rand_sparse(maxw, 2);
            }

            uint32_t newO = 0; int new_raw = 0;
            int new_e = eval_all(t, newO, new_raw);
            int de = new_e - cur_e;
            if (de <= 0 || exp(-de / temp) > (double)(rng() % 1000000) / 1000000.0) {
                cur_e = new_e; bestO = newO; raw_err = new_raw;
            } else {
                L[t] = oldL; R[t] = oldR;
                for (int i = t; i < k; i++) { wtt[1 + n + i] = sw[i - t]; ganf[i] = sa[i - t]; }
            }
        }
        #pragma omp critical
        {
            if (local_be < best_e) { best_e = local_be; best_raw = local_br; }
        }
    }
    if (found.load()) { cout << sol_str << flush; return true; }
    cout << "  [" << T.name << " k=" << k << "] not solved in " << restarts
         << " restarts (best_E=" << best_e << ", raw=" << best_raw << ")\n" << flush;
    return false;
}

int main() {
    auto det3 = build_det3();
    auto s10 = build_slice(1, 0), s11 = build_slice(1, 1);
    auto s20 = build_slice(2, 0), s21 = build_slice(2, 1);
    auto s30 = build_slice(3, 0), s31 = build_slice(3, 1);

    cout << "=== CALIBRATION TESTS (known solutions: rk1 k=6, rk2 k=7, det3 k=8) ===\n" << flush;
    hunt_calibrated(s10, 6, 128, 60000, 1001);
    hunt_calibrated(s11, 6, 128, 60000, 2002);

    cout << "\n=== TESTING SHARPER UPPER BOUNDS ON SLICES ===\n" << flush;
    hunt_calibrated(s10, 5, 256, 100000, 3001);
    hunt_calibrated(s11, 5, 256, 100000, 3002);
    hunt_calibrated(s20, 6, 256, 100000, 3003);
    hunt_calibrated(s21, 6, 256, 100000, 3004);
    hunt_calibrated(s30, 7, 256, 100000, 3005);
    hunt_calibrated(s30, 6, 256, 100000, 3006);
    hunt_calibrated(s31, 7, 256, 100000, 3007);

    cout << "\n=== TESTING FULL det_3 k=7 ===\n" << flush;
    hunt_calibrated(det3, 7, 256, 120000, 7007);
    return 0;
}
