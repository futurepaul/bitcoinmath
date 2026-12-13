#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
using namespace std;

// High-speed 32-core FWHT-based exact nonlinear distance SA hunter for det_3 & its 6 hyperplane slices!
// Key insight: For a Boolean function f on n <= 9 variables (N = 2^n <= 512),
// the exact Hamming distance from f to the nearest AFFINE function is:
//   dist_aff(f) = (N - max_u |W_f(u)|) / 2
// where W_f is the Walsh-Hadamard transform!
// Unlike ANF monomial count, dist_aff(f) is smooth under degree-4 cancellations like Schur complements!

struct TT {
    uint64_t w[8];
    TT() { memset(w, 0, sizeof(w)); }
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline bool get(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    inline void ixor(const TT& o, int nw) { for (int i = 0; i < nw; i++) w[i] ^= o.w[i]; }
    inline bool is_zero(int nw) const {
        for (int i = 0; i < nw; i++) if (w[i]) return false;
        return true;
    }
    static inline TT bit_and(const TT& a, const TT& b, int nw) {
        TT r;
        for (int i = 0; i < nw; i++) r.w[i] = a.w[i] & b.w[i];
        return r;
    }
};

// Fast FWHT returning (N - max|W|) / 2 and optionally best affine mask
static inline int fwht_dist_aff(const TT& f, int n, int* best_u = nullptr, int* best_sign = nullptr) {
    int N = 1 << n;
    int16_t a[512];
    int nw = max(1, N >> 6);
    for (int wi = 0; wi < nw; wi++) {
        uint64_t word = f.w[wi];
        int base = wi << 6;
        int lim = min(64, N - base);
        for (int b = 0; b < lim; b++) {
            a[base + b] = ((word >> b) & 1ULL) ? -1 : 1;
        }
    }
    for (int len = 1; len < N; len <<= 1) {
        for (int i = 0; i < N; i += (len << 1)) {
            int16_t* p = a + i;
            int16_t* q = p + len;
            for (int j = 0; j < len; j++) {
                int16_t u = p[j], v = q[j];
                p[j] = u + v;
                q[j] = u - v;
            }
        }
    }
    int maxW = 0, bu = 0, bs = 1;
    for (int i = 0; i < N; i++) {
        int v = a[i];
        int av = v < 0 ? -v : v;
        if (av > maxW) {
            maxW = av;
            bu = i;
            bs = (v < 0) ? 1 : 0; // if W[u] < 0, f ~ 1 ^ (u . x)
        }
    }
    if (best_u) *best_u = bu;
    if (best_sign) *best_sign = bs;
    return (N - maxW) >> 1;
}

static int det3_eval(int a[9]) {
    return (a[0]*(a[4]*a[8] ^ a[5]*a[7]) ^
            a[1]*(a[3]*a[8] ^ a[5]*a[6]) ^
            a[2]*(a[3]*a[7] ^ a[4]*a[6])) & 1;
}

struct Target {
    string name;
    int n;
    TT tt;
    vector<string> vnames;
};

Target build_det3() {
    Target T;
    T.name = "det_3";
    T.n = 9;
    T.vnames = {"a","b","c","d","e","f","g","h","i"};
    for (int x = 0; x < 512; x++) {
        int a[9];
        for (int i = 0; i < 9; i++) a[i] = (x >> i) & 1;
        if (det3_eval(a)) T.tt.set(x);
    }
    return T;
}

Target build_slice(int type, int c_val) {
    Target T;
    T.n = 8;
    if (type == 1) {
        T.name = string("det3_rk1_a=") + to_string(c_val);
        T.vnames = {"b","c","d","e","f","g","h","i"};
    } else if (type == 2) {
        T.name = string("det3_rk2_a+e=") + to_string(c_val);
        T.vnames = {"a","b","c","d","f","g","h","i"};
    } else {
        T.name = string("det3_rk3_tr=") + to_string(c_val);
        T.vnames = {"a","b","c","d","e","f","g","h"};
    }
    for (int x = 0; x < 256; x++) {
        int a[9];
        if (type == 1) {
            a[0] = c_val;
            for (int i = 0; i < 8; i++) a[i + 1] = (x >> i) & 1;
        } else if (type == 2) {
            a[0] = (x >> 0) & 1; a[1] = (x >> 1) & 1; a[2] = (x >> 2) & 1; a[3] = (x >> 3) & 1;
            a[4] = a[0] ^ c_val;
            a[5] = (x >> 4) & 1; a[6] = (x >> 5) & 1; a[7] = (x >> 6) & 1; a[8] = (x >> 7) & 1;
        } else {
            for (int i = 0; i < 8; i++) a[i] = (x >> i) & 1;
            a[8] = a[0] ^ a[4] ^ c_val;
        }
        if (det3_eval(a)) T.tt.set(x);
    }
    return T;
}

string fmt_mask(uint32_t mask, const vector<string>& vnames) {
    int n = vnames.size();
    string s;
    for (int j = 0; j < 32; j++) if ((mask >> j) & 1) {
        if (!s.empty()) s += " ^ ";
        if (j == 0) s += "1";
        else if (j <= n) s += vnames[j - 1];
        else s += "g" + to_string(j - 1 - n);
    }
    return s.empty() ? "0" : s;
}

// Note: for single output, we can ALSO fix O = (1 << (k-1)) OR check all 2^k output masks!
// Wait: checking all 2^k output masks via FWHT:
// For k=5, 32 FWHTs on N=256 takes ~10 us.
// Even faster: keep ONLY the output mask O as part of the SA state (or evaluate last-gate + Gray over subset)!
// Wait: for k=6 (64 masks) on N=256, 64 * 2000 ops = 128k ops -> ~25 us per step -> 40k steps/sec/core * 32 cores = 1.28M steps/sec!
// Even better: if we optimize O jointly (include O bitflip moves AND occasionally sweep all 2^k O masks!),
// each SA step does ONLY ONE FWHT (0.4 us!! -> 2.5M steps/sec/core = 80M steps/sec across 32 cores!!).
// Let's do: single-FWHT SA with explicit O (or exact-O sweep every 64 steps and on improvements)!
bool hunt_fwht(const Target& T, int k, int restarts, int steps, uint64_t base_seed, bool exact_O = false) {
    int n = T.n;
    int N = 1 << n;
    int nw = max(1, N >> 6);
    TT inputs[10];
    for (int x = 0; x < N; x++) {
        inputs[0].set(x);
        for (int i = 0; i < n; i++) if ((x >> i) & 1) inputs[1 + i].set(x);
    }

    atomic<bool> found{false};
    int global_best = 1e9;
    string solution_str;

    #pragma omp parallel for schedule(dynamic, 1)
    for (int rep = 0; rep < restarts; rep++) {
        if (found.load(memory_order_relaxed)) continue;
        mt19937_64 rng(base_seed + rep * 1000003ULL);
        uint32_t L[10] = {}, R[10] = {};
        TT wtt[20];
        for (int i = 0; i <= n; i++) wtt[i] = inputs[i];

        int init_type = rep % 3;
        for (int t = 0; t < k; t++) {
            int maxw = 1 + n + t;
            if (init_type == 0) {
                int lim = (t < max(1, k - 2)) ? (1 + n) : maxw;
                L[t] = (1u << (1 + rng() % (lim - 1)));
                R[t] = (1u << (1 + rng() % (lim - 1)));
                if (t >= max(1, k - 2) && t > 0) {
                    L[t] ^= (1u << (1 + n + rng() % t));
                    R[t] ^= (1u << (1 + n + rng() % t));
                }
            } else if (init_type == 1) {
                L[t] = (1u << (1 + rng() % (maxw - 1)));
                R[t] = (1u << (1 + rng() % (maxw - 1)));
                if (rng() & 1) L[t] ^= (1u << (rng() % maxw));
                if (rng() & 1) R[t] ^= (1u << (rng() % maxw));
            } else {
                // Fully random sparse
                int cL = 1 + rng() % 3, cR = 1 + rng() % 3;
                for (int c = 0; c < cL; c++) L[t] ^= (1u << (rng() % maxw));
                for (int c = 0; c < cR; c++) R[t] ^= (1u << (rng() % maxw));
            }
        }
        uint32_t O = (1u << (k - 1));
        if (k >= 2 && (rep & 1)) O |= (1u << (k - 2));

        auto eval_gates = [&](int start) {
            for (int t = start; t < k; t++) {
                TT lv, rv;
                uint32_t lm = L[t], rm = R[t];
                while (lm) { int b = __builtin_ctz(lm); lm &= lm - 1; lv.ixor(wtt[b], nw); }
                while (rm) { int b = __builtin_ctz(rm); rm &= rm - 1; rv.ixor(wtt[b], nw); }
                wtt[1 + n + t] = TT::bit_and(lv, rv, nw);
            }
        };

        auto eval_O = [&](uint32_t maskO) -> int {
            TT diff = T.tt;
            uint32_t m = maskO;
            while (m) { int b = __builtin_ctz(m); m &= m - 1; diff.ixor(wtt[1 + n + b], nw); }
            return fwht_dist_aff(diff, n);
        };

        auto sweep_best_O = [&](uint32_t& outO) -> int {
            TT cur = T.tt;
            int best = fwht_dist_aff(cur, n);
            outO = 0;
            uint32_t cm = 0;
            int lim = 1 << k;
            for (int g = 1; g < lim; g++) {
                int bit = __builtin_ctz(g);
                cur.ixor(wtt[1 + n + bit], nw);
                cm ^= (1u << bit);
                int d = fwht_dist_aff(cur, n);
                if (d < best) { best = d; outO = cm; }
            }
            return best;
        };

        eval_gates(0);
        int cur_e = exact_O ? sweep_best_O(O) : eval_O(O);
        int local_best = cur_e;
        double T0 = (n == 9) ? 16.0 : 10.0;
        double T1 = 0.25;

        for (int step = 0; step < steps; step++) {
            if ((step & 2047) == 0 && found.load(memory_order_relaxed)) break;
            if (cur_e == 0) {
                TT diff = T.tt;
                for (int t = 0; t < k; t++) if ((O >> t) & 1) diff.ixor(wtt[1 + n + t], nw);
                int bu = 0, bs = 0;
                int chk_d = fwht_dist_aff(diff, n, &bu, &bs);
                assert(chk_d == 0);
                uint32_t aff = (bs ? 1u : 0u) | ((uint32_t)bu << 1);
                TT chk;
                for (int i = 0; i <= n; i++) if ((aff >> i) & 1) chk.ixor(wtt[i], nw);
                for (int t = 0; t < k; t++) if ((O >> t) & 1) chk.ixor(wtt[1 + n + t], nw);
                chk.ixor(T.tt, nw);
                assert(chk.is_zero(nw));

                bool expected = false;
                if (found.compare_exchange_strong(expected, true)) {
                    ostringstream oss;
                    oss << "  *** EUREKA!! SOLVED " << T.name << " IN k=" << k << " AND GATES!! (rep=" << rep << " step=" << step << ") ***\n";
                    for (int t = 0; t < k; t++)
                        oss << "    g" << t << " = (" << fmt_mask(L[t], T.vnames) << ") & (" << fmt_mask(R[t], T.vnames) << ")\n";
                    oss << "    out = " << fmt_mask(aff | (O << (1 + n)), T.vnames) << "  [VERIFIED ON ALL " << N << " INPUTS!]\n";
                    solution_str = oss.str();
                }
                break;
            }
            if (cur_e < local_best) local_best = cur_e;

            double temp = T0 * pow(T1 / T0, (double)step / steps);

            if (!exact_O && (step & 255) == 255) {
                // Periodic exact-O sweep
                uint32_t bestO = O;
                int se = sweep_best_O(bestO);
                if (se <= cur_e) { cur_e = se; O = bestO; }
                continue;
            }

            if (!exact_O && (rng() % 10 == 0)) {
                // Flip a bit in O
                int b = rng() % k;
                uint32_t nO = O ^ (1u << b);
                int ne = eval_O(nO);
                int de = ne - cur_e;
                if (de <= 0 || exp(-de / temp) > (double)(rng() % 1000000) / 1000000.0) {
                    O = nO; cur_e = ne;
                }
                continue;
            }

            int t = rng() % k;
            int maxw = 1 + n + t;
            TT sw[10];
            for (int i = t; i < k; i++) sw[i - t] = wtt[1 + n + i];
            uint32_t oldL = L[t], oldR = R[t], oldO = O;

            int mv = rng() % 12;
            if (mv < 8) {
                int w = rng() % maxw;
                if (rng() & 1) L[t] ^= (1u << w); else R[t] ^= (1u << w);
            } else if (mv < 10) {
                int w1 = rng() % maxw, w2 = rng() % maxw;
                uint32_t m = (1u << w1) ^ (1u << w2);
                if (!m) m = (1u << w1);
                if (rng() & 1) L[t] ^= m; else R[t] ^= m;
            } else if (mv == 10) {
                int w1 = rng() % maxw, w2 = rng() % maxw;
                L[t] ^= (1u << w1); R[t] ^= (1u << w2);
            } else {
                // Swap L[t] and R[t] or change a bit + flip O[t]
                int w = rng() % maxw;
                if (rng() & 1) L[t] ^= (1u << w); else R[t] ^= (1u << w);
                if (!exact_O) O ^= (1u << t);
            }

            eval_gates(t);
            uint32_t newO = O;
            int ne = exact_O ? sweep_best_O(newO) : eval_O(O);
            int de = ne - cur_e;
            if (de <= 0 || exp(-de / temp) > (double)(rng() % 1000000) / 1000000.0) {
                cur_e = ne; O = newO;
            } else {
                L[t] = oldL; R[t] = oldR; O = oldO;
                for (int i = t; i < k; i++) wtt[1 + n + i] = sw[i - t];
            }
        }
        #pragma omp critical
        {
            if (local_best < global_best) global_best = local_best;
        }
    }
    if (found.load()) {
        cout << solution_str << flush;
        return true;
    } else {
        cout << "  [" << T.name << " k=" << k << "] not solved in " << restarts
             << " restarts (best dist_aff=" << global_best << ")" << endl;
        return false;
    }
}

int main() {
    auto det3 = build_det3();
    vector<Target> slices = {
        build_slice(1, 0), build_slice(1, 1),
        build_slice(2, 0), build_slice(2, 1),
        build_slice(3, 0), build_slice(3, 1)
    };

    cout << "=== Calibration: k=6 on det3_rk1_a=0 and det3_rk1_a=1 ===\n" << flush;
    hunt_fwht(slices[0], 6, 128, 120000, 1001, false);
    hunt_fwht(slices[1], 6, 128, 120000, 2002, false);

    cout << "\n=== Hunting k=5, k=6 on ALL 6 hyperplane slices ===\n" << flush;
    for (int i = 0; i < 6; i++) {
        bool ok5 = hunt_fwht(slices[i], 5, 256, 200000, 3000 + i * 100, false);
        if (!ok5 && i >= 2) {
            bool ok6 = hunt_fwht(slices[i], 6, 256, 200000, 4000 + i * 100, false);
            if (!ok6) hunt_fwht(slices[i], 7, 128, 150000, 5000 + i * 100, false);
        }
    }

    cout << "\n=== Hunting k=7 (and k=8 calibration) on full det_3 ===\n" << flush;
    hunt_fwht(det3, 8, 128, 150000, 8008, false);
    hunt_fwht(det3, 7, 512, 300000, 7007, false);
    hunt_fwht(det3, 7, 512, 300000, 7777, false);
    return 0;
}
