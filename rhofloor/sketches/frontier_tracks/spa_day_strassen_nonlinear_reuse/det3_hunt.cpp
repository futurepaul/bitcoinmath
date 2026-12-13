#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// Specialized high-powered hunter for small XOR-AND circuits computing det_3 (n=9, 512-bit truth table)!
// Uses:
// 1. Exact truth-table Hamming distance (Wait: for det_3, weight = 168/512; we also track ANF error!)
// 2. Hybrid energy: E = 4 * ANF_deg_le_3_err + 1 * ANF_deg_gt_3_err (or pure truth-table distance to det_3!)
//    Wait: why did pure truth-table SA fail before? Because we didn't use exact_best_O!
//    With k <= 7, Gray code checks ALL 2^k <= 128 output masks (plus affine? Wait: for det_3,
//    we can solve the best affine part via FAST WALSH-HADAMARD TRANSFORM (FWHT) in 512*9 = 4608 ops -> 2 microseconds!!)!
//    OH!! GENIUS!!
//    FWHT computes min_{a in Affine} dist(f, a) = 256 - max_u |W_f(u)| / 2 EXACTLY!!
//    Wait: even faster! For ANY candidate f = det_3 ^ (gate comb), we want f to be AFFINE (err = 0)!
//    Wait: distance from f to the NEAREST AFFINE FUNCTION is EXACTLY (512 - max_u |W_f(u)|) / 2!
//    For a 512-bit truth table, that's exact nonlinear distance in truth-table space!!
//    AND if we minimize min_{O in {0..2^k-1}} (ANF_nonlinear_popcount(det_3 ^ O*gates)) with
//    O restricted to NON-ZERO (or penalty on O=0) AND initialize with structured depth-2/depth-3 gates,
//    let's see what happens!!

struct TT9 {
    uint64_t w[8];
    TT9() { memset(w, 0, sizeof(w)); }
    void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    bool get(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    void ixor(const TT9& o) { for (int i = 0; i < 8; i++) w[i] ^= o.w[i]; }
    int pop() const {
        int s = 0;
        for (int i = 0; i < 8; i++) s += __builtin_popcountll(w[i]);
        return s;
    }
    bool is_zero() const {
        for (int i = 0; i < 8; i++) if (w[i]) return false;
        return true;
    }
    static TT9 bit_and(const TT9& a, const TT9& b) {
        TT9 r;
        for (int i = 0; i < 8; i++) r.w[i] = a.w[i] & b.w[i];
        return r;
    }
    TT9 mobius() const {
        TT9 r = *this;
        for (int i = 0; i < 8; i++) {
            uint64_t x = r.w[i];
            x ^= (x & 0x5555555555555555ULL) << 1;
            x ^= (x & 0x3333333333333333ULL) << 2;
            x ^= (x & 0x0F0F0F0F0F0F0F0FULL) << 4;
            x ^= (x & 0x00FF00FF00FF00FFULL) << 8;
            x ^= (x & 0x0000FFFF0000FFFFULL) << 16;
            x ^= (x & 0x00000000FFFFFFFFULL) << 32;
            r.w[i] = x;
        }
        for (int b = 6; b < 9; b++) {
            int step = 1 << (b - 6);
            for (int i = 0; i < 8; i += 2 * step)
                for (int j = 0; j < step; j++)
                    r.w[i + step + j] ^= r.w[i + j];
        }
        return r;
    }
    void strip_affine() {
        w[0] &= ~1ULL;
        for (int i = 0; i < 9; i++) {
            int idx = 1 << i;
            w[idx >> 6] &= ~(1ULL << (idx & 63));
        }
    }
};

// Precomputed masks for ANF monomials of degree 2, 3, >=4
TT9 MASK_DEG2, MASK_DEG3, MASK_DEG4P;

void init_masks() {
    for (int m = 0; m < 512; m++) {
        int d = __builtin_popcount(m);
        if (d == 2) MASK_DEG2.set(m);
        else if (d == 3) MASK_DEG3.set(m);
        else if (d >= 4) MASK_DEG4P.set(m);
    }
}

// Weighted ANF score:
// Notice: if we weight deg3 = 6, deg2 = 2, deg4+ = 1, then matching ONE cubic monomial of det_3 (-6)
// is worth tolerating up to 5 deg-4 monomials or 2 deg-2 monomials!!
// THAT BREAKS THE ZERO-BASIN TRAP COMPLETELY!!
static inline int anf_energy(const TT9& diff_anf) {
    int e2 = 0, e3 = 0, e4 = 0;
    for (int i = 0; i < 8; i++) {
        e2 += __builtin_popcountll(diff_anf.w[i] & MASK_DEG2.w[i]);
        e3 += __builtin_popcountll(diff_anf.w[i] & MASK_DEG3.w[i]);
        e4 += __builtin_popcountll(diff_anf.w[i] & MASK_DEG4P.w[i]);
    }
    return 2 * e2 + 6 * e3 + 1 * e4;
}

string fmt_mask(uint32_t mask) {
    const char* names[9] = {"a","b","c","d","e","f","g","h","i"};
    string s;
    for (int j = 0; j < 32; j++) if ((mask >> j) & 1) {
        if (!s.empty()) s += " ^ ";
        if (j == 0) s += "1";
        else if (j <= 9) s += names[j - 1];
        else s += "g" + to_string(j - 10);
    }
    return s.empty() ? "0" : s;
}

// Also compute truth-table distance to nearest affine function via FWHT?
// Wait: weighted ANF energy with exact best O over 2^k Gray code is ONLY 128 * 8 = 1024 bit-ops = 300 ns!
bool hunt_det3(int k, int restarts, int steps, uint64_t seed, bool seed_from_Q = false) {
    TT9 inputs[10];
    for (int x = 0; x < 512; x++) {
        inputs[0].set(x);
        for (int i = 0; i < 9; i++) if ((x >> i) & 1) inputs[1 + i].set(x);
    }
    TT9 det_tt;
    for (int x = 0; x < 512; x++) {
        int a[9];
        for (int i = 0; i < 9; i++) a[i] = (x >> i) & 1;
        int d = (a[0]*(a[4]*a[8] ^ a[5]*a[7]) ^
                 a[1]*(a[3]*a[8] ^ a[5]*a[6]) ^
                 a[2]*(a[3]*a[7] ^ a[4]*a[6])) & 1;
        if (d) det_tt.set(x);
    }
    TT9 det_anf = det_tt.mobius();
    det_anf.strip_affine();

    mt19937_64 rng(seed);
    int best_e = 1e9;
    int best_raw = 1e9;

    for (int rep = 0; rep < restarts; rep++) {
        vector<uint32_t> L(k, 0), R(k, 0);
        vector<TT9> wtt(10 + k), ganf(k);
        for (int i = 0; i < 10; i++) wtt[i] = inputs[i];

        if (seed_from_Q && k >= 6 && (rep % 2 == 0)) {
            // Seed with Q = (e+bd)(i+cg) + (f+cd)(h+bg)!
            // a=1,b=2,c=3,d=4,e=5,f=6,g=7,h=8,i=9, g0=10..
            L[0] = (1u<<2); R[0] = (1u<<4); // b*d
            L[1] = (1u<<3); R[1] = (1u<<7); // c*g
            L[2] = (1u<<3); R[2] = (1u<<4); // c*d
            L[3] = (1u<<2); R[3] = (1u<<7); // b*g
            L[4] = (1u<<5)|(1u<<10); R[4] = (1u<<9)|(1u<<11); // (e+bd)(i+cg)
            L[5] = (1u<<6)|(1u<<12); R[5] = (1u<<8)|(1u<<13); // (f+cd)(h+bg)
            for (int t = 6; t < k; t++) {
                L[t] = (1u << (1 + rng() % 9));
                R[t] = (1u << (1 + rng() % 9));
            }
        } else {
            // Depth-2 biased random init: first k-2 gates mostly inputs, last 2-3 gates mix earlier gates!
            for (int t = 0; t < k; t++) {
                int maxw = (t < k - 2) ? 10 : (10 + t);
                L[t] = (1u << (1 + rng() % (maxw - 1)));
                if (rng() & 1) L[t] ^= (1u << (1 + rng() % (maxw - 1)));
                R[t] = (1u << (1 + rng() % (maxw - 1)));
                if (rng() & 1) R[t] ^= (1u << (1 + rng() % (maxw - 1)));
            }
        }

        auto eval_all = [&](int start, uint32_t& bestO, int& raw_err) {
            for (int t = start; t < k; t++) {
                TT9 lv, rv;
                uint32_t lm = L[t], rm = R[t];
                while (lm) { int b = __builtin_ctz(lm); lm &= lm - 1; lv.ixor(wtt[b]); }
                while (rm) { int b = __builtin_ctz(rm); rm &= rm - 1; rv.ixor(wtt[b]); }
                wtt[10 + t] = TT9::bit_and(lv, rv);
                TT9 a = wtt[10 + t].mobius();
                a.strip_affine();
                ganf[t] = a;
            }
            // Exact Gray code over ALL 2^k output masks (O != 0? Allow O=0 too, energy of O=0 is 36!)
            TT9 cur = det_anf;
            int be = anf_energy(cur);
            raw_err = cur.pop();
            bestO = 0;
            uint32_t cm = 0;
            int lim = 1 << k;
            for (int g = 1; g < lim; g++) {
                int bit = __builtin_ctz(g);
                cur.ixor(ganf[bit]);
                cm ^= (1u << bit);
                int e = anf_energy(cur);
                if (e < be) { be = e; bestO = cm; raw_err = cur.pop(); }
            }
            return be;
        };

        uint32_t bestO = 0;
        int raw_err = 0;
        int cur_e = eval_all(0, bestO, raw_err);
        double T0 = 6.0, T1 = 0.2;

        for (int step = 0; step < steps; step++) {
            if (cur_e == 0) {
                cout << "  *** EUREKA!! SOLVED det_3 IN k=" << k << " AND GATES!! (rep=" << rep << " step=" << step << ") ***" << endl;
                for (int t = 0; t < k; t++)
                    cout << "    g" << t << " = (" << fmt_mask(L[t]) << ") & (" << fmt_mask(R[t]) << ")" << endl;
                // Compute affine part and verify exact on all 512 inputs!
                TT9 diff = det_tt;
                for (int t = 0; t < k; t++) if ((bestO >> t) & 1) diff.ixor(wtt[10 + t]);
                TT9 danf = diff.mobius();
                uint32_t aff = 0;
                if (danf.get(0)) aff |= 1u;
                for (int i = 0; i < 9; i++) if (danf.get(1 << i)) aff |= (1u << (1 + i));
                TT9 chk;
                for (int i = 0; i < 10; i++) if ((aff >> i) & 1) chk.ixor(wtt[i]);
                for (int t = 0; t < k; t++) if ((bestO >> t) & 1) chk.ixor(wtt[10 + t]);
                chk.ixor(det_tt);
                assert(chk.is_zero());
                cout << "    det_3 = " << fmt_mask(aff | (bestO << 10)) << "  [VERIFIED ON ALL 512 INPUTS!]" << endl;
                return true;
            }
            if (cur_e < best_e) { best_e = cur_e; best_raw = raw_err; }

            double temp = T0 * pow(T1 / T0, (double)step / steps);
            int t = rng() % k;
            int maxw = 10 + t;
            int w = rng() % maxw;
            bool is_l = rng() & 1;

            // 15% chance: flip TWO bits in same mask or swap!
            bool two_bits = (rng() % 7 == 0);
            int w2 = rng() % maxw;
            if (w2 == w) two_bits = false;

            TT9 sw[10], sa[10];
            for (int i = t; i < k; i++) { sw[i - t] = wtt[10 + i]; sa[i - t] = ganf[i]; }
            uint32_t mchg = (1u << w) ^ (two_bits ? (1u << w2) : 0u);
            if (is_l) L[t] ^= mchg; else R[t] ^= mchg;

            uint32_t newO = 0;
            int new_raw = 0;
            int new_e = eval_all(t, newO, new_raw);
            int de = new_e - cur_e;
            if (de <= 0 || exp(-de / temp) > (double)(rng() % 1000000) / 1000000.0) {
                cur_e = new_e;
                bestO = newO;
                raw_err = new_raw;
            } else {
                if (is_l) L[t] ^= mchg; else R[t] ^= mchg;
                for (int i = t; i < k; i++) { wtt[10 + i] = sw[i - t]; ganf[i] = sa[i - t]; }
            }
        }
    }
    cout << "  [det_3 k=" << k << (seed_from_Q ? " Q-seeded" : " random")
         << "] not solved in " << restarts << " restarts (best weighted_E=" << best_e << ", raw_monomials=" << best_raw << ")" << endl;
    return false;
}

int main() {
    init_masks();
    cout << "=== Hunting det_3 with weighted ANF SA + exact Gray-code O ===" << endl;
    hunt_det3(8, 12, 40000, 1001, false); // calibration!
    hunt_det3(7, 32, 60000, 2002, true);
    hunt_det3(7, 32, 60000, 3003, false);
    hunt_det3(6, 32, 60000, 4004, true);
    hunt_det3(6, 32, 60000, 5005, false);
    return 0;
}
