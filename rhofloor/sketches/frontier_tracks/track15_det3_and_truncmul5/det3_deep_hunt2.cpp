#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
using namespace std;

// Focused hunt on:
// 1. det3_rk3_tr=0 and det3_rk3_tr=1 at k=7 (we saw best_E=4 on tr=1! Does tr=0/1 have a 7-AND circuit?!)
// 2. det3_rk2_a+e=0 and det3_rk2_a+e=1 at k=6
// 3. det_3 at k=7 (both random and seeded from rk1_1 6-AND Schur circuit and rk2 7-AND circuit!)
// Also prints the best near-miss circuits so we can inspect them algebraically!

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

string fmt_anf(const TT& anf, int n, const vector<string>& vnames) {
    int N = 1 << n; string s; int cnt = 0;
    for (int m = 0; m < N; m++) if (anf.get(m)) {
        if (++cnt > 12) { s += " + ..."; break; }
        if (!s.empty()) s += " + ";
        if (m == 0) s += "1";
        else for (int i = 0; i < n; i++) if ((m >> i) & 1) s += vnames[i];
    }
    return s.empty() ? "0" : s;
}

bool hunt_deep(const Target& T, int k, int restarts, int steps, uint64_t seed, bool seed_schur = false) {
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
    string best_info, sol_str;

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

        if (seed_schur && n == 9 && k >= 7 && (rep % 2 == 0)) {
            // Seed from det_3|_{a=1} = (e+bd)(i+cg) + (f+cd)(h+bg), plus 1 extra gate!
            L[0]=(1u<<2); R[0]=(1u<<4);
            L[1]=(1u<<3); R[1]=(1u<<7);
            L[2]=(1u<<3); R[2]=(1u<<4);
            L[3]=(1u<<2); R[3]=(1u<<7);
            L[4]=(1u<<5)|(1u<<10); R[4]=(1u<<9)|(1u<<11);
            L[5]=(1u<<6)|(1u<<12); R[5]=(1u<<8)|(1u<<13);
            L[6]=rand_sparse(16, 3); R[6]=rand_sparse(16, 3);
        } else {
            for (int t = 0; t < k; t++) {
                int maxw = 1 + n + t;
                int lim = (t < k - 2 && (rep % 3 != 2)) ? (1 + n) : maxw;
                L[t] = rand_sparse(lim, 2);
                R[t] = rand_sparse(lim, 2);
            }
        }

        auto eval_all = [&](int start, uint32_t& bestO, int& raw_err, TT& bestDiff) {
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
            bestDiff = cur;
            uint32_t cm = 0;
            int lim = 1 << k;
            for (int g = 1; g < lim; g++) {
                int bit = __builtin_ctz(g);
                cur.ixor(ganf[bit], nw);
                cm ^= (1u << bit);
                int e = anf_e(cur);
                if (e < be) { be = e; bestO = cm; raw_err = cur.pop(nw); bestDiff = cur; }
            }
            return be;
        };

        uint32_t bestO = 0; int raw_err = 0; TT bestDiff;
        int cur_e = eval_all(0, bestO, raw_err, bestDiff);
        int local_be = cur_e, local_br = raw_err;
        TT local_bdiff = bestDiff;

        int cycles = 5;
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
            if (cur_e < local_be) { local_be = cur_e; local_br = raw_err; local_bdiff = bestDiff; }

            double frac = (double)(step % csteps) / csteps;
            double temp = 16.0 * pow(0.15 / 16.0, frac);

            int t = rng() % k;
            int maxw = 1 + n + t;
            TT sw[10], sa[10];
            for (int i = t; i < k; i++) { sw[i - t] = wtt[1 + n + i]; sa[i - t] = ganf[i]; }
            uint32_t oldL = L[t], oldR = R[t];

            int mv = rng() % 10;
            if (mv < 5) {
                int w = rng() % maxw;
                if (rng() & 1) L[t] ^= (1u << w); else R[t] ^= (1u << w);
            } else if (mv < 7) {
                uint32_t& mask = (rng() & 1) ? L[t] : R[t];
                if (mask) {
                    int set_bits[32], sc = 0;
                    for (int b = 0; b < maxw; b++) if ((mask >> b) & 1) set_bits[sc++] = b;
                    int drop = set_bits[rng() % sc];
                    int add = rng() % maxw;
                    mask ^= (1u << drop) ^ (1u << add);
                } else mask = (1u << (1 + rng() % (maxw - 1)));
            } else if (mv < 9) {
                if (rng() & 1) L[t] = rand_sparse(maxw, 3);
                else R[t] = rand_sparse(maxw, 3);
            } else {
                L[t] = rand_sparse(maxw, 2);
                R[t] = rand_sparse(maxw, 2);
            }

            uint32_t newO = 0; int new_raw = 0; TT newDiff;
            int new_e = eval_all(t, newO, new_raw, newDiff);
            int de = new_e - cur_e;
            if (de <= 0 || exp(-de / temp) > (double)(rng() % 1000000) / 1000000.0) {
                cur_e = new_e; bestO = newO; raw_err = new_raw; bestDiff = newDiff;
            } else {
                L[t] = oldL; R[t] = oldR;
                for (int i = t; i < k; i++) { wtt[1 + n + i] = sw[i - t]; ganf[i] = sa[i - t]; }
            }
        }
        #pragma omp critical
        {
            if (local_be < best_e) {
                best_e = local_be; best_raw = local_br;
                best_info = fmt_anf(local_bdiff, n, T.vnames);
            }
        }
    }
    if (found.load()) { cout << sol_str << flush; return true; }
    cout << "  [" << T.name << " k=" << k << "] not solved in " << restarts
         << " restarts (best_E=" << best_e << ", raw=" << best_raw << ", diff=" << best_info << ")\n" << flush;
    return false;
}

int main() {
    auto det3 = build_det3();
    auto s20 = build_slice(2, 0), s21 = build_slice(2, 1);
    auto s30 = build_slice(3, 0), s31 = build_slice(3, 1);

    cout << "=== Hunting tr=0, tr=1 at k=7 and k=6; rk2 at k=6 ===\n" << flush;
    hunt_deep(s31, 7, 512, 100000, 11111, false);
    hunt_deep(s30, 7, 512, 100000, 22222, false);
    hunt_deep(s21, 6, 512, 100000, 33333, false);
    hunt_deep(s20, 6, 512, 100000, 44444, false);

    cout << "\n=== Hunting FULL det_3 at k=7 (Schur-seeded + fresh, 1024 restarts) ===\n" << flush;
    hunt_deep(det3, 7, 1024, 120000, 77777, true);
    return 0;
}
