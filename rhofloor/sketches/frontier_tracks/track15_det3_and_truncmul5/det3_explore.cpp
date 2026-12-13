#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
using namespace std;

// 512-bit truth table for 9-variable Boolean functions (also handles <=8 vars by using low 2^n bits)
struct TT {
    uint64_t w[8];
    TT() { memset(w, 0, sizeof(w)); }
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline bool get(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    inline void ixor(const TT& o, int nw) { for (int i = 0; i < nw; i++) w[i] ^= o.w[i]; }
    inline int pop(int nw) const {
        int s = 0;
        for (int i = 0; i < nw; i++) s += __builtin_popcountll(w[i]);
        return s;
    }
    inline bool is_zero(int nw) const {
        for (int i = 0; i < nw; i++) if (w[i]) return false;
        return true;
    }
    static inline TT bit_and(const TT& a, const TT& b, int nw) {
        TT r;
        for (int i = 0; i < nw; i++) r.w[i] = a.w[i] & b.w[i];
        return r;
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

static int gf2_rank_mat(vector<uint32_t> rows) {
    int r = 0;
    for (int col = 0; col < 16; col++) {
        int piv = -1;
        for (int i = r; i < (int)rows.size(); i++)
            if ((rows[i] >> col) & 1) { piv = i; break; }
        if (piv == -1) continue;
        swap(rows[r], rows[piv]);
        for (int i = 0; i < (int)rows.size(); i++)
            if (i != r && ((rows[i] >> col) & 1)) rows[i] ^= rows[r];
        r++;
    }
    return r;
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

// Build hyperplane slice of det_3:
// type 1: a = c_val (vars: b,c,d,e,f,g,h,i)
// type 2: e = a ^ c_val (vars: a,b,c,d,f,g,h,i)
// type 3: i = a ^ e ^ c_val (vars: a,b,c,d,e,f,g,h)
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
            a[0] = (x >> 0) & 1;
            a[1] = (x >> 1) & 1;
            a[2] = (x >> 2) & 1;
            a[3] = (x >> 3) & 1;
            a[4] = a[0] ^ c_val;
            a[5] = (x >> 4) & 1;
            a[6] = (x >> 5) & 1;
            a[7] = (x >> 6) & 1;
            a[8] = (x >> 7) & 1;
        } else {
            for (int i = 0; i < 8; i++) a[i] = (x >> i) & 1;
            a[8] = a[0] ^ a[4] ^ c_val;
        }
        if (det3_eval(a)) T.tt.set(x);
    }
    return T;
}

void analyze_target(const Target& T) {
    int n = T.n;
    int N = 1 << n;
    int nw = max(1, N / 64);
    TT anf = T.tt.mobius(n);
    int wt = T.tt.pop(nw);
    int deg = 0, c2 = 0, c3 = 0;
    for (int m = 0; m < N; m++) {
        if (anf.get(m)) {
            int d = __builtin_popcount(m);
            deg = max(deg, d);
            if (d == 2) c2++;
            if (d == 3) c3++;
        }
    }
    // FWHT for nonlinearity
    vector<int> W(N);
    for (int x = 0; x < N; x++) W[x] = T.tt.get(x) ? -1 : 1;
    for (int len = 1; len < N; len <<= 1)
        for (int i = 0; i < N; i += 2 * len)
            for (int j = 0; j < len; j++) {
                int u = W[i + j], v = W[i + j + len];
                W[i + j] = u + v;
                W[i + j + len] = u - v;
            }
    int maxW = 0;
    for (int x = 0; x < N; x++) maxW = max(maxW, abs(W[x]));
    int nl = (N - maxW) / 2;

    // Derivative polar-rank spectrum & dimension of derivative space mod Aff
    map<int, int> rk_hist;
    // Basis of polar matrices of D_h(f) as bitvectors of length n*(n-1)/2
    vector<uint64_t> basis;
    for (int h = 1; h < N; h++) {
        vector<uint32_t> M(n, 0);
        uint64_t vec = 0;
        int idx = 0;
        for (int i = 0; i < n; i++) {
            for (int j = i + 1; j < n; j++) {
                int v = T.tt.get(0) ^ T.tt.get(h) ^ T.tt.get(1<<i) ^ T.tt.get(h^(1<<i))
                      ^ T.tt.get(1<<j) ^ T.tt.get(h^(1<<j)) ^ T.tt.get((1<<i)|(1<<j)) ^ T.tt.get(h^(1<<i)^(1<<j));
                if (v) {
                    M[i] |= (1u << j);
                    M[j] |= (1u << i);
                    vec |= (1ULL << idx);
                }
                idx++;
            }
        }
        int r = gf2_rank_mat(M);
        rk_hist[r]++;
        // insert vec into basis
        uint64_t x = vec;
        for (uint64_t b : basis) x = min(x, x ^ b);
        if (x) {
            basis.push_back(x);
            sort(basis.rbegin(), basis.rend());
        }
    }
    cout << "=== " << T.name << " (n=" << n << ") ===\n";
    cout << "  wt=" << wt << "/" << N << ", deg=" << deg << ", #deg2=" << c2 << ", #deg3=" << c3
         << ", max|W|=" << maxW << ", NL=" << nl << ", dim(span{polar(D_h f)})=" << basis.size() << "\n";
    cout << "  polar_rank(D_h f) hist:";
    for (auto [r, cnt] : rk_hist) cout << " rk" << r << ":" << cnt;
    cout << "\n";
    cout << "  ANF deg>=2: ";
    bool first = true;
    for (int m = 0; m < N; m++) if (anf.get(m) && __builtin_popcount(m) >= 2) {
        if (!first) cout << " + ";
        first = false;
        for (int i = 0; i < n; i++) if ((m >> i) & 1) cout << T.vnames[i];
    }
    cout << "\n";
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

// Multi-threaded weighted ANF + FWHT hybrid SA hunter
bool hunt_target(const Target& T, int k, int total_restarts, int steps, uint64_t base_seed, int mode = 0) {
    int n = T.n;
    int N = 1 << n;
    int nw = max(1, N / 64);
    TT inputs[10];
    for (int x = 0; x < N; x++) {
        inputs[0].set(x);
        for (int i = 0; i < n; i++) if ((x >> i) & 1) inputs[1 + i].set(x);
    }
    TT target_anf = T.tt.mobius(n);
    target_anf.strip_affine(n);

    TT M2, M3, M4P;
    for (int m = 0; m < N; m++) {
        int d = __builtin_popcount(m);
        if (d == 2) M2.set(m);
        else if (d == 3) M3.set(m);
        else if (d >= 4) M4P.set(m);
    }

    auto energy_fn = [&](const TT& diff_anf) -> int {
        int e2 = 0, e3 = 0, e4 = 0;
        for (int i = 0; i < nw; i++) {
            e2 += __builtin_popcountll(diff_anf.w[i] & M2.w[i]);
            e3 += __builtin_popcountll(diff_anf.w[i] & M3.w[i]);
            e4 += __builtin_popcountll(diff_anf.w[i] & M4P.w[i]);
        }
        if (mode == 0) return 2 * e2 + 6 * e3 + 1 * e4;
        if (mode == 1) return 1 * e2 + 4 * e3 + 2 * e4;
        return 3 * e2 + 8 * e3 + 1 * e4;
    };

    atomic<bool> found{false};
    int global_best_e = 1e9;
    int global_best_raw = 1e9;
    string solution_str;

    #pragma omp parallel for schedule(dynamic, 1)
    for (int rep = 0; rep < total_restarts; rep++) {
        if (found.load(memory_order_relaxed)) continue;
        mt19937_64 rng(base_seed + rep * 1000003ULL);
        vector<uint32_t> L(k, 0), R(k, 0);
        vector<TT> wtt(1 + n + k), ganf(k);
        for (int i = 0; i <= n; i++) wtt[i] = inputs[i];

        // Diverse initialization strategies
        int init_type = rep % 4;
        for (int t = 0; t < k; t++) {
            int maxw = 1 + n + t;
            if (init_type == 0) {
                // Depth-2 biased: first k-2 gates mostly quadratic, last 2 mix
                int lim = (t < max(1, k - 2)) ? (1 + n) : maxw;
                L[t] = (1u << (1 + rng() % (lim - 1)));
                if (rng() & 1) L[t] ^= (1u << (1 + rng() % (lim - 1)));
                R[t] = (1u << (1 + rng() % (lim - 1)));
                if (rng() & 1) R[t] ^= (1u << (1 + rng() % (lim - 1)));
            } else if (init_type == 1) {
                // Fully unrestricted random sparse
                int cntL = 1 + rng() % 3, cntR = 1 + rng() % 3;
                for (int c = 0; c < cntL; c++) L[t] ^= (1u << (rng() % maxw));
                for (int c = 0; c < cntR; c++) R[t] ^= (1u << (rng() % maxw));
            } else if (init_type == 2) {
                // Balanced quad x quad: first k-2 linear, last 2 mix early gates
                int lim = (t < max(1, k - 3)) ? (1 + n) : maxw;
                L[t] = (1u << (1 + rng() % (lim - 1)));
                if (t >= max(1, k - 3) && t > 0) L[t] |= (1u << (1 + n + rng() % t));
                R[t] = (1u << (1 + rng() % (lim - 1)));
                if (t >= max(1, k - 3) && t > 0) R[t] |= (1u << (1 + n + rng() % t));
            } else {
                // Chain / depth-3 allowed
                L[t] = (1u << (1 + rng() % (maxw - 1)));
                R[t] = (1u << (1 + rng() % (maxw - 1)));
                if (rng() % 3 == 0) L[t] ^= (1u << (rng() % maxw));
                if (rng() % 3 == 0) R[t] ^= (1u << (rng() % maxw));
            }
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
            int be = energy_fn(cur);
            raw_err = cur.pop(nw);
            bestO = 0;
            uint32_t cm = 0;
            int lim = 1 << k;
            for (int g = 1; g < lim; g++) {
                int bit = __builtin_ctz(g);
                cur.ixor(ganf[bit], nw);
                cm ^= (1u << bit);
                int e = energy_fn(cur);
                if (e < be) { be = e; bestO = cm; raw_err = cur.pop(nw); }
            }
            return be;
        };

        uint32_t bestO = 0;
        int raw_err = 0;
        int cur_e = eval_all(0, bestO, raw_err);
        int local_best_e = cur_e, local_best_raw = raw_err;
        double T0 = 6.0, T1 = 0.15;

        for (int step = 0; step < steps; step++) {
            if ((step & 1023) == 0 && found.load(memory_order_relaxed)) break;
            if (cur_e == 0) {
                // Verify exact!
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

                bool expected = false;
                if (found.compare_exchange_strong(expected, true)) {
                    ostringstream oss;
                    oss << "  *** EUREKA!! SOLVED " << T.name << " IN k=" << k << " AND GATES!! (rep=" << rep << " step=" << step << ") ***\n";
                    for (int t = 0; t < k; t++)
                        oss << "    g" << t << " = (" << fmt_mask(L[t], T.vnames) << ") & (" << fmt_mask(R[t], T.vnames) << ")\n";
                    oss << "    out = " << fmt_mask(aff | (bestO << (1 + n)), T.vnames) << "  [VERIFIED ON ALL " << N << " INPUTS!]\n";
                    solution_str = oss.str();
                }
                break;
            }
            if (cur_e < local_best_e) { local_best_e = cur_e; local_best_raw = raw_err; }

            double temp = T0 * pow(T1 / T0, (double)step / steps);
            int t = rng() % k;
            int maxw = 1 + n + t;
            int move_type = rng() % 10;

            TT sw[10], sa[10];
            for (int i = t; i < k; i++) { sw[i - t] = wtt[1 + n + i]; sa[i - t] = ganf[i]; }
            uint32_t oldL = L[t], oldR = R[t];

            if (move_type < 7) {
                // Single bit flip
                int w = rng() % maxw;
                if (rng() & 1) L[t] ^= (1u << w); else R[t] ^= (1u << w);
            } else if (move_type < 9) {
                // Double bit flip in same operand
                int w1 = rng() % maxw, w2 = rng() % maxw;
                uint32_t mchg = (1u << w1) ^ (1u << w2);
                if (mchg == 0) mchg = (1u << w1);
                if (rng() & 1) L[t] ^= mchg; else R[t] ^= mchg;
            } else {
                // Simultaneous 1-bit flip in both L and R
                int w1 = rng() % maxw, w2 = rng() % maxw;
                L[t] ^= (1u << w1);
                R[t] ^= (1u << w2);
            }

            uint32_t newO = 0;
            int new_raw = 0;
            int new_e = eval_all(t, newO, new_raw);
            int de = new_e - cur_e;
            if (de <= 0 || exp(-de / temp) > (double)(rng() % 1000000) / 1000000.0) {
                cur_e = new_e;
                bestO = newO;
                raw_err = new_raw;
            } else {
                L[t] = oldL; R[t] = oldR;
                for (int i = t; i < k; i++) { wtt[1 + n + i] = sw[i - t]; ganf[i] = sa[i - t]; }
            }
        }
        #pragma omp critical
        {
            if (local_best_e < global_best_e) {
                global_best_e = local_best_e;
                global_best_raw = local_best_raw;
            }
        }
    }
    if (found.load()) {
        cout << solution_str << flush;
        return true;
    } else {
        cout << "  [" << T.name << " k=" << k << " mode=" << mode << "] not solved in " << total_restarts
             << " restarts (best_E=" << global_best_e << ", best_raw=" << global_best_raw << ")" << endl;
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
    analyze_target(det3);
    for (auto& s : slices) analyze_target(s);

    cout << "\n=== Hunting small circuits for all 6 hyperplane slices of det_3 ===\n" << flush;
    for (auto& s : slices) {
        bool ok5 = hunt_target(s, 5, 128, 80000, 10001, 0);
        if (!ok5) ok5 = hunt_target(s, 5, 128, 80000, 20002, 1);
        if (!ok5) {
            bool ok6 = hunt_target(s, 6, 128, 80000, 30003, 0);
            if (!ok6) hunt_target(s, 6, 128, 80000, 40004, 1);
        }
    }

    cout << "\n=== Hunting 7-AND circuits for full det_3 ===\n" << flush;
    bool ok7 = hunt_target(det3, 7, 256, 100000, 70007, 0);
    if (!ok7) ok7 = hunt_target(det3, 7, 256, 100000, 80008, 1);
    if (!ok7) hunt_target(det3, 7, 256, 100000, 90009, 2);

    return 0;
}
