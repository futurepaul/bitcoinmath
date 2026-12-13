#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// Fast truth table + ANF (Mobius transform) for n <= 9 (up to 512 bits = 8 uint64_t words)
struct TT {
    uint64_t w[8];
    int nw;
    TT(int nw_ = 8) : nw(nw_) { memset(w, 0, sizeof(w)); }
    void clear() { memset(w, 0, nw * sizeof(uint64_t)); }
    void set_bit(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    bool get_bit(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    int popcount() const {
        int s = 0;
        for (int i = 0; i < nw; i++) s += __builtin_popcountll(w[i]);
        return s;
    }
    bool is_zero() const {
        for (int i = 0; i < nw; i++) if (w[i]) return false;
        return true;
    }
    int first_bit() const {
        for (int i = 0; i < nw; i++) if (w[i]) return (i << 6) + __builtin_ctzll(w[i]);
        return -1;
    }
    void ixor(const TT& o) { for (int i = 0; i < nw; i++) w[i] ^= o.w[i]; }
    static TT bit_and(const TT& a, const TT& b) {
        TT r(a.nw);
        for (int i = 0; i < a.nw; i++) r.w[i] = a.w[i] & b.w[i];
        return r;
    }
    // Fast bitwise Mobius transform (TT -> ANF) in ~20 CPU ops!!
    TT mobius(int n) const {
        TT r = *this;
        // Within each 64-bit word (bits 0..5)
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
        // Across words (bits 6..n-1)
        for (int b = 6; b < n; b++) {
            int step = 1 << (b - 6);
            for (int i = 0; i < nw; i += 2 * step)
                for (int j = 0; j < step; j++)
                    r.w[i + step + j] ^= r.w[i + j];
        }
        return r;
    }
    // Mask out constant + linear monomials (indices 0 and 1<<i)!
    void strip_affine(int n) {
        w[0] &= ~1ULL; // constant
        for (int i = 0; i < n; i++) {
            int idx = 1 << i;
            w[idx >> 6] &= ~(1ULL << (idx & 63));
        }
    }
};

struct Problem {
    string name;
    int n, nw;
    vector<TT> inputs;       // 0=const1, 1..n=x_0..x_{n-1}
    vector<TT> targets_tt;
    vector<TT> targets_anf;  // stripped of affine!
};

Problem make_problem(const string& name, int n, const vector<vector<uint8_t>>& tts) {
    Problem p;
    p.name = name;
    p.n = n;
    int N = 1 << n;
    p.nw = max(1, N / 64);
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

string fmt_mask(uint32_t mask, int n) {
    string s;
    for (int i = 0; i < 32; i++) if ((mask >> i) & 1) {
        if (!s.empty()) s += " ^ ";
        if (i == 0) s += "1";
        else if (i <= n) s += "x" + to_string(i - 1);
        else s += "g" + to_string(i - n - 1);
    }
    return s.empty() ? "0" : s;
}

// Circuit optimizing directly in ANF space mod affine!
// Notice: the output combination O[j] only needs to pick a subset of the k GATES g_0..g_{k-1}
// (since affine part is ALWAYS FREE once the nonlinear ANF matches!!)!
// THAT'S MASSIVE!! O[j] is only a k-bit mask (not (1+n+k)-bit)!!
// Even better: for k <= 12, we can optimize O[j] OR solve O[j] via fast greedy/exact-RREF!
struct ANFCircuit {
    int n, k, m, nw;
    vector<uint32_t> L, R; // masks over 0..n+t
    vector<uint32_t> O;    // masks over 0..k-1 (ONLY gate bits!)
    vector<TT> wire_tt;    // 0..n+k
    vector<TT> gate_anf;   // 0..k-1 (stripped of affine!)

    ANFCircuit(const Problem& p, int k_) : n(p.n), k(k_), m(p.targets_anf.size()), nw(p.nw),
        L(k_, 0), R(k_, 0), O(p.targets_anf.size(), 0),
        wire_tt(1 + p.n + k_, TT(p.nw)), gate_anf(k_, TT(p.nw)) {
        for (int i = 0; i <= n; i++) wire_tt[i] = p.inputs[i];
    }

    void eval_from(int start_g) {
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

    // Score: sum_j popcount(targets_anf[j] ^ sum_{t in O[j]} gate_anf[t])!
    // PLUS optional exact greedy O-update?
    int eval_anf_err(const Problem& p) const {
        int tot = 0;
        for (int j = 0; j < m; j++) {
            TT cur = p.targets_anf[j];
            uint32_t om = O[j];
            while (om) { int b = __builtin_ctz(om); om &= om - 1; cur.ixor(gate_anf[b]); }
            tot += cur.popcount();
        }
        return tot;
    }

    // Exact greedy / RREF check for exact span in ANF mod affine!
    int exact_span_check(const Problem& p, vector<uint32_t>* outO = nullptr) const {
        vector<TT> basis;
        vector<int> piv;
        vector<uint32_t> comb;
        for (int t = 0; t < k; t++) {
            TT v = gate_anf[t];
            uint32_t c = (1u << t);
            for (int r = 0; r < (int)basis.size(); r++) {
                if (v.get_bit(piv[r])) { v.ixor(basis[r]); c ^= comb[r]; }
            }
            int fb = v.first_bit();
            if (fb != -1) { basis.push_back(v); piv.push_back(fb); comb.push_back(c); }
        }
        int miss = 0;
        if (outO) outO->assign(m, 0);
        for (int j = 0; j < m; j++) {
            TT v = p.targets_anf[j];
            uint32_t c = 0;
            for (int r = 0; r < (int)basis.size(); r++) {
                if (v.get_bit(piv[r])) { v.ixor(basis[r]); c ^= comb[r]; }
            }
            if (!v.is_zero()) miss++;
            if (outO) (*outO)[j] = c;
        }
        return miss;
    }

    // Exact minimum ANF error over ALL 2^k choices of O[j] when k <= 9?
    // Wait: for k <= 8, 2^k <= 256 -> Gray code enumerates ALL 256 combinations in 256 XORs (~300 ns)!!
    // Even for k = 9 (512), Gray code takes ~600 ns!
    // For k <= 8, evaluating EXACT min_O popcount(target ^ O*gates) eliminates O from the search space COMPLETELY!!
    int exact_best_O(const Problem& p) {
        if (k > 9) return eval_anf_err(p);
        int tot = 0;
        int lim = 1 << k;
        for (int j = 0; j < m; j++) {
            TT cur = p.targets_anf[j];
            int best_pc = cur.popcount();
            uint32_t best_m = 0, cur_m = 0;
            for (int g = 1; g < lim; g++) {
                int bit = __builtin_ctz(g);
                cur.ixor(gate_anf[bit]);
                cur_m ^= (1u << bit);
                int pc = cur.popcount();
                if (pc < best_pc) { best_pc = pc; best_m = cur_m; }
            }
            O[j] = best_m;
            tot += best_pc;
        }
        return tot;
    }
};

void print_solution(const Problem& p, const ANFCircuit& C) {
    for (int t = 0; t < C.k; t++)
        cout << "    g" << t << " = (" << fmt_mask(C.L[t], p.n) << ") & (" << fmt_mask(C.R[t], p.n) << ")" << endl;
    // Verify on full truth table including exact affine correction!
    for (int j = 0; j < C.m; j++) {
        TT diff = p.targets_tt[j];
        for (int t = 0; t < C.k; t++) if ((C.O[j] >> t) & 1) diff.ixor(C.wire_tt[1 + p.n + t]);
        TT danf = diff.mobius(p.n);
        uint32_t aff = 0;
        if (danf.get_bit(0)) aff |= 1u;
        for (int i = 0; i < p.n; i++) if (danf.get_bit(1 << i)) aff |= (1u << (1 + i));
        // Double check!
        TT chk(p.nw);
        for (int i = 0; i <= p.n; i++) if ((aff >> i) & 1) chk.ixor(C.wire_tt[i]);
        for (int t = 0; t < C.k; t++) if ((C.O[j] >> t) & 1) chk.ixor(C.wire_tt[1 + p.n + t]);
        chk.ixor(p.targets_tt[j]);
        assert(chk.is_zero());
        uint32_t fullO = aff | (C.O[j] << (1 + p.n));
        cout << "    out" << j << " = " << fmt_mask(fullO, p.n) << "  [VERIFIED EXACT!]" << endl;
    }
}

bool search_anf_sa(const Problem& p, int k, int restarts, int steps, bool depth1_only, uint64_t seed) {
    mt19937_64 rng(seed);
    bool use_exact_O = (k <= 8 && p.targets_anf.size() <= 4);
    int global_best = 1e9;

    for (int rep = 0; rep < restarts; rep++) {
        ANFCircuit C(p, k);
        for (int t = 0; t < k; t++) {
            int maxw = depth1_only ? (1 + p.n) : (1 + p.n + t);
            uint32_t lm = 0, rm = 0;
            // Don't include const bit initially; pick 1-2 vars
            int c1 = 1 + (rng() % 2), c2 = 1 + (rng() % 2);
            for (int z = 0; z < c1; z++) lm ^= (1u << (1 + (rng() % (maxw - 1))));
            for (int z = 0; z < c2; z++) rm ^= (1u << (1 + (rng() % (maxw - 1))));
            C.L[t] = lm;
            C.R[t] = rm;
        }
        C.eval_from(0);
        int cur_e;
        if (use_exact_O) cur_e = C.exact_best_O(p);
        else {
            // Greedy init O
            for (int j = 0; j < C.m; j++) {
                TT cur = p.targets_anf[j];
                int bp = cur.popcount();
                for (int t = 0; t < k; t++) {
                    TT nxt = cur; nxt.ixor(C.gate_anf[t]);
                    int pc = nxt.popcount();
                    if (pc < bp) { cur = nxt; bp = pc; C.O[j] ^= (1u << t); }
                }
            }
            cur_e = C.eval_anf_err(p);
        }

        double T0 = 2.5, T1 = 0.08;
        for (int step = 0; step < steps; step++) {
            if (cur_e == 0) {
                cout << "  *** SOLVED " << p.name << " with k=" << k
                     << (depth1_only ? " (depth-1)" : " (UNRESTRICTED)")
                     << " at rep=" << rep << " step=" << step << "!! ***" << endl;
                print_solution(p, C);
                return true;
            }
            if (cur_e < global_best) global_best = cur_e;

            if (!use_exact_O && (step & 1023) == 1023) {
                vector<uint32_t> exO;
                if (C.exact_span_check(p, &exO) == 0) {
                    C.O = exO;
                    cout << "  *** SOLVED (span!) " << p.name << " with k=" << k
                         << (depth1_only ? " (depth-1)" : " (UNRESTRICTED)")
                         << " at rep=" << rep << " step=" << step << "!! ***" << endl;
                    print_solution(p, C);
                    return true;
                }
            }

            double temp = T0 * pow(T1 / T0, (double)step / steps);

            if (!use_exact_O && (rng() % 10) < 4) {
                int j = rng() % C.m;
                int t = rng() % k;
                TT cur = p.targets_anf[j];
                uint32_t om = C.O[j];
                while (om) { int b = __builtin_ctz(om); om &= om - 1; cur.ixor(C.gate_anf[b]); }
                int old_pc = cur.popcount();
                cur.ixor(C.gate_anf[t]);
                int de = cur.popcount() - old_pc;
                if (de <= 0 || exp(-de / temp) > (double)(rng() % 1000000) / 1000000.0) {
                    C.O[j] ^= (1u << t);
                    cur_e += de;
                }
            } else {
                int t = rng() % k;
                int maxw = depth1_only ? (1 + p.n) : (1 + p.n + t);
                int w = depth1_only ? (1 + (rng() % p.n)) : (rng() % maxw); // const bit irrelevant for depth-1 mod affine!
                bool is_left = (rng() & 1);
                TT saved_tt[16], saved_anf[16];
                vector<uint32_t> saved_O;
                if (use_exact_O) saved_O = C.O;
                for (int i = t; i < k; i++) {
                    saved_tt[i - t] = C.wire_tt[1 + p.n + i];
                    saved_anf[i - t] = C.gate_anf[i];
                }
                if (is_left) C.L[t] ^= (1u << w);
                else C.R[t] ^= (1u << w);
                C.eval_from(t);
                int new_e = use_exact_O ? C.exact_best_O(p) : C.eval_anf_err(p);
                int de = new_e - cur_e;
                if (de <= 0 || exp(-de / temp) > (double)(rng() % 1000000) / 1000000.0) {
                    cur_e = new_e;
                } else {
                    if (is_left) C.L[t] ^= (1u << w);
                    else C.R[t] ^= (1u << w);
                    for (int i = t; i < k; i++) {
                        C.wire_tt[1 + p.n + i] = saved_tt[i - t];
                        C.gate_anf[i] = saved_anf[i - t];
                    }
                    if (use_exact_O) C.O = saved_O;
                }
            }
        }
    }
    cout << "  [" << p.name << " k=" << k << (depth1_only ? " depth-1" : " unrestricted")
         << "] not solved in " << restarts << " restarts (best ANF monomial err=" << global_best << ")" << endl;
    return false;
}

int main() {
    // 1. det_3 (n=9, m=1, deg=3!)
    {
        vector<uint8_t> det3(512);
        for (int x = 0; x < 512; x++) {
            int a[9];
            for (int i = 0; i < 9; i++) a[i] = (x >> i) & 1;
            det3[x] = (a[0]*(a[4]*a[8] ^ a[5]*a[7]) ^
                       a[1]*(a[3]*a[8] ^ a[5]*a[6]) ^
                       a[2]*(a[3]*a[7] ^ a[4]*a[6])) & 1;
        }
        auto P = make_problem("det_3", 9, {det3});
        cout << "=== ANF-SA on det_3 (6 cubic monomials!) ===" << endl;
        search_anf_sa(P, 8, 12, 60000, false, 11);
        search_anf_sa(P, 7, 24, 80000, false, 22);
        search_anf_sa(P, 6, 32, 80000, false, 33);
        search_anf_sa(P, 5, 32, 80000, false, 44);
    }

    // 2. TruncMul_3 (n=6, m=3)
    {
        vector<vector<uint8_t>> tts(3, vector<uint8_t>(64));
        for (int x = 0; x < 64; x++) {
            int a0=(x>>0)&1, a1=(x>>1)&1, a2=(x>>2)&1;
            int b0=(x>>3)&1, b1=(x>>4)&1, b2=(x>>5)&1;
            tts[0][x] = a0 & b0;
            tts[1][x] = (a0 & b1) ^ (a1 & b0);
            tts[2][x] = (a0 & b2) ^ (a1 & b1) ^ (a2 & b0);
        }
        auto P = make_problem("TruncMul_3", 6, tts);
        cout << "=== ANF-SA on TruncMul_3 ===" << endl;
        search_anf_sa(P, 5, 8, 30000, true, 55);
        search_anf_sa(P, 4, 32, 80000, false, 66);
    }

    // 3. TruncMul_4 = CycMul_4 (n=8, m=4)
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
        auto P = make_problem("TruncMul_4", 8, tts);
        cout << "=== ANF-SA on TruncMul_4 (proved qMC>=8!) ===" << endl;
        search_anf_sa(P, 8, 24, 60000, true, 77);
        search_anf_sa(P, 8, 24, 60000, false, 88);
        search_anf_sa(P, 7, 32, 60000, false, 99);
    }

    // 4. Sq_3 (3x3 matrix squaring A^2: n=9, m=8 independent outputs)
    {
        vector<vector<uint8_t>> tts(8, vector<uint8_t>(512));
        for (int x = 0; x < 512; x++) {
            int a[3][3];
            for (int i = 0; i < 3; i++)
                for (int j = 0; j < 3; j++) a[i][j] = (x >> (3*i + j)) & 1;
            int idx = 0;
            for (int i = 0; i < 3; i++)
                for (int j = 0; j < 3; j++) {
                    if (i == 2 && j == 2) continue;
                    int s = 0;
                    for (int k = 0; k < 3; k++) s ^= (a[i][k] & a[k][j]);
                    tts[idx++][x] = s;
                }
        }
        auto P = make_problem("Sq_3", 9, tts);
        cout << "=== ANF-SA on Sq_3 (naive=15, dim=8) ===" << endl;
        for (int k : {13, 12, 11, 10}) {
            search_anf_sa(P, k, 12, 120000, true, 100 + k);
            search_anf_sa(P, k, 12, 120000, false, 200 + k);
        }
    }

    return 0;
}
