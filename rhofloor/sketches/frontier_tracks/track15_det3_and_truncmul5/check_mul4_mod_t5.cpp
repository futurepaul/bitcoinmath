#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
using namespace std;

// TEST THE KILLER QUESTION FOR TruncMul_5 (MC = 10 vs 11)!!
// After eliminating z = (a4, b4) from TruncMul_5 (kills 2 gates!), we get an 8-AND circuit on F_2^8 computing:
//   (c0, c1, c2, c3, c4~)
// where c0..c3 = TruncMul_4, and
//   c4~ = (a1*b3 + a2*b2 + a3*b1) + f1(x)*b0 + f2(x)*a0!
//
// TEST 1: Does ANY depth-1 8-AND circuit (qMC = 8) exist for (c0, c1, c2, c3, c4~) for ANY linear f1, f2?
// TEST 2: On the 6-var subspace {a0 = 0, b0 = 0} (Wait: a0, b0 are in span{a0, b0}):
//         What is qMC of (c0, c1, c2, c3, c4') on F_2^8 (where c4' = a1*b3 + a2*b2 + a3*b1)?
// TEST 3: Check ALL 12 non-trivial hyperplane orbits of TruncMul_4 WITH the 5th output c4~!
//         Remember Track 13 proved MC(TruncMul_4|_H) >= 7 on all 252 non-trivial hyperplanes!
//         Wait: on an 8-AND circuit for (c0..c3, c4~), if Gate 1 is OUTSIDE span{a0, b0}, restricting to Gate 1
//         gives a 7-AND circuit for (TruncMul_4|_H, c4~|_H)!
//         Check if MC(TruncMul_4|_H, c4~|_H) >= 8 on ALL 12 orbits (even for arbitrary f1, f2)!!
//         WAIT A SECOND!!
//         Check FIRST on the a1-orbits! On an a1-orbit, Track 13 killed (a3, b3, b2) (r=3) -> 7-3 = 4 gates on F_2^4 for 5 outputs?!!
//         WAIT A SECOND!! ON F_2^4 WITH 4 GATES AND 5 OUTPUTS (OR ON a2-orbit, killing (a3,b3) -> 5 gates on F_2^5 for 5 outputs!)!!
//         LET'S CHECK THIS IN C++ RIGHT NOW!!

static inline int gf2_rank8(const uint8_t M[8]) {
    uint8_t r[8]; memcpy(r, M, 8);
    int rk = 0;
    for (int col = 0; col < 8; col++) {
        int piv = -1;
        for (int i = rk; i < 8; i++) if ((r[i] >> col) & 1) { piv = i; break; }
        if (piv == -1) continue;
        swap(r[rk], r[piv]);
        for (int i = 0; i < 8; i++) if (i != rk && ((r[i] >> col) & 1)) r[i] ^= r[rk];
        rk++;
    }
    return rk;
}

static inline uint32_t pack_alt8(const uint8_t M[8]) {
    uint32_t v = 0; int idx = 0;
    for (int i = 0; i < 8; i++)
        for (int j = i + 1; j < 8; j++, idx++)
            if ((M[i] >> j) & 1) v |= (1u << idx);
    return v;
}

static inline uint32_t wedge8(int u, int v) {
    uint32_t w = 0; int idx = 0;
    for (int i = 0; i < 8; i++) {
        int ui = (u >> i) & 1, vi = (v >> i) & 1;
        for (int j = i + 1; j < 8; j++, idx++)
            if ((ui & ((v >> j) & 1)) ^ (vi & ((u >> j) & 1))) w |= (1u << idx);
    }
    return w;
}

struct Basis28 {
    uint32_t b[28]; int sz;
    void clear() { sz = 0; }
    bool insert(uint32_t x) {
        for (int i = 0; i < sz; i++) if ((x ^ b[i]) < x) x ^= b[i];
        if (!x) return false;
        b[sz++] = x;
        for (int i = sz - 1; i > 0 && b[i] > b[i - 1]; i--) swap(b[i], b[i - 1]);
        return true;
    }
    uint32_t reduce(uint32_t x) const {
        for (int i = 0; i < sz; i++) if ((x ^ b[i]) < x) x ^= b[i];
        return x;
    }
};

// Check bilinear & depth-1 qMC for (c0, c1, c2, c3, c4~) on F_2^8!
// Wait: ANY perturbation f1*b0 + f2*a0 (for linear f1, f2) ONLY modifies rows/cols 0 (a0) and 4 (b0) of M4!
// So we can test BOTH fixed c4' = a1*b3 + a2*b2 + a3*b1 AND arbitrary linear f1, f2!
void test_mul4_mod_t5_sa(bool allow_f12, bool bilinear_only, int k) {
    // Vars: a0=0, a1=1, a2=2, a3=3, b0=4, b1=5, b2=6, b3=7
    uint8_t M[5][8] = {};
    auto add_pair = [&](int c, int i, int j) { M[c][i] ^= (1u<<j); M[c][j] ^= (1u<<i); };
    add_pair(0, 0, 4);
    add_pair(1, 0, 5); add_pair(1, 1, 4);
    add_pair(2, 0, 6); add_pair(2, 1, 5); add_pair(2, 2, 4);
    add_pair(3, 0, 7); add_pair(3, 1, 6); add_pair(3, 2, 5); add_pair(3, 3, 4);
    add_pair(4, 1, 7); add_pair(4, 2, 6); add_pair(4, 3, 5);

    uint32_t T[5];
    for (int c = 0; c < 5; c++) T[c] = pack_alt8(M[c]);

    // If allow_f12: linear perturbations of M4 are ALL pairs (0, j) for j!=0 and (4, j) for j!=4!
    // Wait: we can allow f1 (linear in 8 vars -> 7 nonzero wedges with b0) and f2 (linear -> 7 wedges with a0)!
    // That's a 13-dimensional subspace P of Alt8 (all entries in row/col 0 or row/col 4)!
    // So c4~ mod P is FIXED, and we just check if (span(W) + P) contains c4', while span(W) contains c0..c3!
    // Even simpler: compute the mask of bits NOT touching a0 (0) or b0 (4):
    uint32_t mask_no_a0b0 = 0;
    {
        int idx = 0;
        for (int i = 0; i < 8; i++)
            for (int j = i + 1; j < 8; j++, idx++)
                if (i != 0 && j != 0 && i != 4 && j != 4) mask_no_a0b0 |= (1u << idx);
    }

    atomic<bool> found{false};
    int best_miss = 99;
    string sol_str;

    int restarts = 256, steps = 120000;
    #pragma omp parallel for schedule(dynamic, 1)
    for (int rep = 0; rep < restarts; rep++) {
        if (found.load(memory_order_relaxed)) continue;
        mt19937_64 rng(99001 + rep * 1000003ULL + k * 77 + (allow_f12 ? 1000 : 0) + (bilinear_only ? 5000 : 0));
        int U[16], V[16];
        uint32_t W[16];
        for (int i = 0; i < k; i++) {
            if (bilinear_only) {
                U[i] = 1 + (rng() % 15);
                V[i] = (1 + (rng() % 15)) << 4;
            } else {
                U[i] = 1 + (rng() % 255);
                V[i] = 1 + (rng() % 255);
            }
            W[i] = wedge8(U[i], V[i]);
        }

        auto eval = [&](int& miss) -> int {
            Basis28 B; B.clear();
            for (int i = 0; i < k; i++) B.insert(W[i]);
            Basis28 B2 = B;
            int pop_sum = 0;
            for (int c = 0; c < 4; c++) {
                uint32_t rem = B.reduce(T[c]);
                pop_sum += __builtin_popcount(rem);
                B2.insert(T[c]);
            }
            int miss4 = B2.sz - B.sz;
            int miss5 = 0;
            if (!allow_f12) {
                uint32_t rem = B.reduce(T[4]);
                pop_sum += __builtin_popcount(rem);
                if (B2.insert(T[4])) miss5 = 1;
            } else {
                // Check if T[4] & mask_no_a0b0 is in span(W[i] & mask_no_a0b0) AFTER projecting out a0,b0?
                // Wait: we need SOME vector w in span(W) whose restriction to {a0=b0=0} equals T[4]|_{a0=b0=0}!
                // That's literally: T[4] & mask_no_a0b0 lies in span(W[i] & mask_no_a0b0)!
                Basis28 Bp; Bp.clear();
                for (int i = 0; i < k; i++) Bp.insert(W[i] & mask_no_a0b0);
                uint32_t rem = Bp.reduce(T[4] & mask_no_a0b0);
                pop_sum += __builtin_popcount(rem);
                if (rem != 0) miss5 = 1;
            }
            miss = miss4 + miss5;
            if (miss == 0) return 0;
            return miss * 20 + pop_sum;
        };

        int cur_miss = 5, cur_e = eval(cur_miss);
        int local_bm = cur_miss;
        for (int step = 0; step < steps; step++) {
            if ((step & 2047) == 0 && found.load(memory_order_relaxed)) break;
            if (cur_miss == 0) {
                bool exp = false;
                if (found.compare_exchange_strong(exp, true)) {
                    ostringstream oss;
                    oss << "  *** EUREKA!! Found k=" << k << (bilinear_only ? " BILINEAR" : " DEPTH-1")
                        << (allow_f12 ? " (with f1*b0+f2*a0)" : " (EXACT c4')") << " witness!! ***\n";
                    const char* nm[8] = {"a0","a1","a2","a3","b0","b1","b2","b3"};
                    auto fmt = [&](int x) {
                        string s;
                        for (int i = 0; i < 8; i++) if ((x>>i)&1) { if(!s.empty()) s+="+"; s+=nm[i]; }
                        return s;
                    };
                    for (int i = 0; i < k; i++)
                        oss << "    m" << i << " = (" << fmt(U[i]) << ") * (" << fmt(V[i]) << ")\n";
                    sol_str = oss.str();
                }
                break;
            }
            if (cur_miss < local_bm) local_bm = cur_miss;
            double temp = 10.0 * pow(0.15 / 10.0, (double)step / steps);
            int idx = rng() % k;
            int oU = U[idx], oV = V[idx]; uint32_t oW = W[idx];
            if (bilinear_only) {
                if (rng() & 1) U[idx] ^= (1 << (rng() % 4));
                else V[idx] ^= (1 << (4 + rng() % 4));
            } else {
                if (rng() & 1) U[idx] ^= (1 << (rng() % 8));
                else V[idx] ^= (1 << (rng() % 8));
            }
            W[idx] = wedge8(U[idx], V[idx]);
            int nm = 5, ne = eval(nm);
            int de = ne - cur_e;
            if (de <= 0 || exp(-de / temp) > (double)(rng() % 1000000) / 1000000.0) {
                cur_e = ne; cur_miss = nm;
            } else {
                U[idx] = oU; V[idx] = oV; W[idx] = oW;
            }
        }
        #pragma omp critical
        { if (local_bm < best_miss) best_miss = local_bm; }
    }
    if (found.load()) cout << sol_str << flush;
    else cout << "  [Mul4_mod_t5 k=" << k << (bilinear_only?" bil":" qmc") << (allow_f12?" +f12":" exact")
              << "] NOT FOUND in " << restarts << " restarts (best_miss=" << best_miss << ")\n" << flush;
}

int main() {
    cout << "=== Testing Mul_4 mod t^5 (c0, c1, c2, c3, c4~) at k=9 and k=8 ===\n" << flush;
    test_mul4_mod_t5_sa(false, true, 9);
    test_mul4_mod_t5_sa(false, true, 8);
    test_mul4_mod_t5_sa(true,  true, 8);
    test_mul4_mod_t5_sa(false, false, 8);
    test_mul4_mod_t5_sa(true,  false, 8);
    return 0;
}
