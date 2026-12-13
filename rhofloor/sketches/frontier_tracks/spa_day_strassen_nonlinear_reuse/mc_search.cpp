#include <bits/stdc++.h>
using namespace std;

// Truth table for n <= 9 (up to 512 bits = 8 uint64_t words!)
struct TT {
    uint64_t w[8];
    int nw;
    TT(int nw_ = 8) : nw(nw_) { memset(w, 0, sizeof(w)); }
    void clear() { memset(w, 0, nw * sizeof(uint64_t)); }
    void set_bit(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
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
    bool get_bit(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    void ixor(const TT& o) { for (int i = 0; i < nw; i++) w[i] ^= o.w[i]; }
    static TT bit_and(const TT& a, const TT& b) {
        TT r(a.nw);
        for (int i = 0; i < a.nw; i++) r.w[i] = a.w[i] & b.w[i];
        return r;
    }
};

struct Problem {
    string name;
    int n, nw;
    vector<TT> inputs; // inputs[0] = const 1, inputs[1..n] = x_0..x_{n-1}
    vector<TT> targets;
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
        p.targets.push_back(t);
    }
    return p;
}

// Circuit with k AND gates:
// Wire 0 = const 1, wires 1..n = inputs, wires n+1..n+k = gates 0..k-1
// Each gate t has Lmask[t], Rmask[t] (uint32_t bitmasks over wires 0 .. n+t)
// Output j has Omask[j] (uint32_t bitmask over wires 0 .. n+k)
struct Circuit {
    int n, k, m, nw;
    vector<uint32_t> L, R, O;
    vector<TT> wires;

    Circuit(const Problem& p, int k_) : n(p.n), k(k_), m(p.targets.size()), nw(p.nw), L(k_), R(k_), O(p.targets.size()) {
        wires.resize(1 + n + k, TT(nw));
        for (int i = 0; i <= n; i++) wires[i] = p.inputs[i];
    }

    void eval_from(int start_g) {
        for (int t = start_g; t < k; t++) {
            TT lv(nw), rv(nw);
            uint32_t lm = L[t], rm = R[t];
            while (lm) { int b = __builtin_ctz(lm); lm &= lm - 1; lv.ixor(wires[b]); }
            while (rm) { int b = __builtin_ctz(rm); rm &= rm - 1; rv.ixor(wires[b]); }
            wires[1 + n + t] = TT::bit_and(lv, rv);
        }
    }

    // Exact span check via RREF + also return best Hamming distance using current O (with 1-pass greedy polish of O)!
    // Actually: maintaining O explicitly and letting SA mutate L, R, O works super well,
    // OR solving O optimally? Wait: solving O optimally for Hamming distance is NP-hard (nearest codeword),
    // BUT RREF solves exact span (distance 0!) in O(nw*(n+k)^2) AND greedy coordinate descent on O gives a great local min!
    // Even faster: maintain O explicitly and include O-flips in SA, PLUS every time a wire changes, do 1 quick greedy pass on O!
    int eval_hamming(const Problem& p) const {
        int tot = 0;
        for (int j = 0; j < m; j++) {
            TT cur = p.targets[j];
            uint32_t om = O[j];
            while (om) { int b = __builtin_ctz(om); om &= om - 1; cur.ixor(wires[b]); }
            tot += cur.popcount();
        }
        return tot;
    }

    // Check exact membership of all targets in span(wires) via Gaussian elimination!
    // Returns number of targets NOT in span (0 means SOLVED!), and fills exact O if solved!
    int exact_span_check(const Problem& p, vector<uint32_t>* outO = nullptr) const {
        int W = 1 + n + k;
        vector<TT> basis;
        vector<int> piv;
        vector<uint32_t> comb;
        basis.reserve(W);
        piv.reserve(W);
        comb.reserve(W);
        for (int i = 0; i < W; i++) {
            TT v = wires[i];
            uint32_t c = (1u << i);
            for (int r = 0; r < (int)basis.size(); r++) {
                if (v.get_bit(piv[r])) {
                    v.ixor(basis[r]);
                    c ^= comb[r];
                }
            }
            int fb = v.first_bit();
            if (fb != -1) {
                basis.push_back(v);
                piv.push_back(fb);
                comb.push_back(c);
            }
        }
        int miss = 0;
        if (outO) outO->assign(m, 0);
        for (int j = 0; j < m; j++) {
            TT v = p.targets[j];
            uint32_t c = 0;
            for (int r = 0; r < (int)basis.size(); r++) {
                if (v.get_bit(piv[r])) {
                    v.ixor(basis[r]);
                    c ^= comb[r];
                }
            }
            if (!v.is_zero()) miss++;
            if (outO) (*outO)[j] = c;
        }
        return miss;
    }

    // Compute sum of popcounts of RREF residuals — wait: RREF residual popcount depends on pivot order,
    // which biases toward low indices, whereas Hamming distance with explicit O is symmetric across all 2^n inputs!
    // Best hybrid: SA optimizes explicit (L, R, O) using Hamming distance, AND periodically checks exact_span_check!
};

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

bool search_sa(const Problem& p, int k, int restarts, int steps_per_restart, bool depth1_only = false, uint64_t seed = 42) {
    mt19937_64 rng(seed);
    int N = 1 << p.n;
    int global_best = 1e9;
    int W = 1 + p.n + k;

    for (int rep = 0; rep < restarts; rep++) {
        Circuit C(p, k);
        // Random init
        for (int t = 0; t < k; t++) {
            int maxw = depth1_only ? (1 + p.n) : (1 + p.n + t);
            // Sparse random masks (2-4 bits)
            uint32_t lm = 0, rm = 0;
            int c1 = 1 + (rng() % 3), c2 = 1 + (rng() % 3);
            for (int z = 0; z < c1; z++) lm ^= (1u << (rng() % maxw));
            for (int z = 0; z < c2; z++) rm ^= (1u << (rng() % maxw));
            C.L[t] = lm;
            C.R[t] = rm;
        }
        C.eval_from(0);
        // Init O randomly (or greedily)
        for (int j = 0; j < C.m; j++) {
            C.O[j] = 0;
            // 1-pass greedy on wires
            TT cur = p.targets[j];
            int best_pc = cur.popcount();
            for (int pass = 0; pass < 2; pass++) {
                for (int w = 0; w < W; w++) {
                    TT nxt = cur; nxt.ixor(C.wires[w]);
                    int pc = nxt.popcount();
                    if (pc < best_pc) { cur = nxt; best_pc = pc; C.O[j] ^= (1u << w); }
                }
            }
        }
        int cur_e = C.eval_hamming(p);
        double T0 = max(2.0, (double)N * C.m * 0.04);
        double T1 = 0.25;

        for (int step = 0; step < steps_per_restart; step++) {
            if (cur_e == 0) {
                cout << "  *** SOLVED " << p.name << " with k=" << k << (depth1_only ? " (depth-1)" : " (UNRESTRICTED)")
                     << " at rep=" << rep << " step=" << step << "!! ***" << endl;
                for (int t = 0; t < k; t++)
                    cout << "    g" << t << " = (" << fmt_mask(C.L[t], p.n) << ") & (" << fmt_mask(C.R[t], p.n) << ")" << endl;
                for (int j = 0; j < C.m; j++)
                    cout << "    out" << j << " = " << fmt_mask(C.O[j], p.n) << endl;
                return true;
            }
            if (cur_e < global_best) global_best = cur_e;

            // Every 2000 steps check exact span!
            if ((step & 2047) == 2047) {
                vector<uint32_t> exactO;
                if (C.exact_span_check(p, &exactO) == 0) {
                    C.O = exactO;
                    cout << "  *** SOLVED (via exact span!) " << p.name << " with k=" << k
                         << (depth1_only ? " (depth-1)" : " (UNRESTRICTED)") << " at rep=" << rep << " step=" << step << "!! ***" << endl;
                    for (int t = 0; t < k; t++)
                        cout << "    g" << t << " = (" << fmt_mask(C.L[t], p.n) << ") & (" << fmt_mask(C.R[t], p.n) << ")" << endl;
                    for (int j = 0; j < C.m; j++)
                        cout << "    out" << j << " = " << fmt_mask(C.O[j], p.n) << endl;
                    return true;
                }
            }

            double progress = (double)step / steps_per_restart;
            double temp = T0 * pow(T1 / T0, progress);

            // Pick move: 40% flip a bit in O[j], 60% flip a bit in L[t] or R[t]
            int rmove = rng() % 10;
            if (rmove < 4) {
                int j = rng() % C.m;
                int w = rng() % W;
                // Compute delta for output j
                TT cur = p.targets[j];
                uint32_t om = C.O[j];
                while (om) { int b = __builtin_ctz(om); om &= om - 1; cur.ixor(C.wires[b]); }
                int old_pc = cur.popcount();
                cur.ixor(C.wires[w]);
                int new_pc = cur.popcount();
                int de = new_pc - old_pc;
                if (de <= 0 || exp(-de / temp) > (double)(rng() % 1000000) / 1000000.0) {
                    C.O[j] ^= (1u << w);
                    cur_e += de;
                }
            } else {
                int t = rng() % k;
                int maxw = depth1_only ? (1 + p.n) : (1 + p.n + t);
                int w = rng() % maxw;
                bool is_left = (rng() & 1);
                // Save wires from t..k-1
                TT saved[16];
                for (int i = t; i < k; i++) saved[i - t] = C.wires[1 + p.n + i];
                if (is_left) C.L[t] ^= (1u << w);
                else C.R[t] ^= (1u << w);
                C.eval_from(t);
                int new_e = C.eval_hamming(p);
                int de = new_e - cur_e;
                if (de <= 0 || exp(-de / temp) > (double)(rng() % 1000000) / 1000000.0) {
                    cur_e = new_e;
                } else {
                    if (is_left) C.L[t] ^= (1u << w);
                    else C.R[t] ^= (1u << w);
                    for (int i = t; i < k; i++) C.wires[1 + p.n + i] = saved[i - t];
                }
            }
        }
    }
    cout << "  [" << p.name << " k=" << k << (depth1_only ? " depth-1" : " unrestricted")
         << "] not solved in " << restarts << " restarts (best Hamming err=" << global_best << ")" << endl;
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
        cout << "=== Searching det_3 (known naive=9, cross-prod=8) ===" << endl;
        search_sa(P, 7, 16, 120000, false, 101);
        search_sa(P, 6, 16, 120000, false, 202);
        search_sa(P, 5, 16, 120000, false, 303);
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
        cout << "=== Searching TruncMul_3 (known qMC=5) ===" << endl;
        search_sa(P, 4, 24, 100000, false, 404);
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
        cout << "=== Searching TruncMul_4 (proved qMC>=8) ===" << endl;
        search_sa(P, 8, 12, 120000, true, 505);
        search_sa(P, 7, 16, 120000, false, 606);
    }

    // 4. Sq_3 (3x3 matrix squaring A^2: n=9, m=8 independent outputs!)
    {
        // Note: tr(A^2) = tr(A), so drop (2,2) entry! Keep 8 independent outputs!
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
        cout << "=== Searching Sq_3 (naive=15, dim=8) ===" << endl;
        search_sa(P, 12, 8, 120000, true, 707);
        search_sa(P, 11, 8, 120000, true, 708);
        search_sa(P, 11, 8, 120000, false, 709);
        search_sa(P, 10, 8, 120000, false, 710);
    }

    return 0;
}
