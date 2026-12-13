#include <bits/stdc++.h>
using namespace std;

// EXHAUSTIVE TEST OF THE z = (a3, b3) 2-GATE SUBSTITUTION ON ALL 4 a2-ORBITS!!
// For each a2-orbit H (a2=0, a2+b0=0, a2+b1=0, a2+b2=0):
// After eliminating 2 gates using z = (a3, b3), we get a 4-AND circuit (h1, h2, h3, h4) on 5 vars x = (a0, a1, b0, b1, b2)
// computing (c0, c1, c2, tilde_c3), where tilde_c3 = c3|_{a3=b3=0} + a0*f1(x) + b0*f2(x) for ARBITRARY f1, f2 : F2^5 -> F2!
//
// Check:
// 1. Are (c0, c1, c2, tilde_c3) ALWAYS 4 linearly indep fns mod D5 (for ALL f1, f2)?
// 2. Check Hole #1 (tilde_c3 quadratic, so qMC(c0, c1, c2, tilde_c3) = 4): exhaustively test ALL 2^10 affine pairs (f1, f2)
//    AND ALL quadratic f = c3|_{0} + a0*f1 + b0*f2 (i.e. all quadratic functions agreeing with c3|_{0} on a0=b0=0)!
// 3. Check Hole #2 (tilde_c3 non-quadratic, dim(H) = 1): exhaustively test ALL 4-AND circuits (h1, h2, h3, h4) on F2^5
//    whose quadratic span equals span(c0, c1, c2) AND whose non-quadratic gate h2 agrees with c3|_{0} + span(c0,c1,c2) on {a0=0, b0=0}!

using u32 = uint32_t; // 32-bit truth table on 5 variables!!

inline u32 mobius5(u32 x) {
    x ^= (x & 0x55555555u) << 1;
    x ^= (x & 0x33333333u) << 2;
    x ^= (x & 0x0F0F0F0Fu) << 4;
    x ^= (x & 0x00FF00FFu) << 8;
    x ^= (x & 0x0000FFFFu) << 16;
    return x;
}

// Mask of degree <= 1 monomials in 5-var ANF: indices 0, 1, 2, 4, 8, 16
constexpr u32 AFF_MASK5 = (1u<<0)|(1u<<1)|(1u<<2)|(1u<<4)|(1u<<8)|(1u<<16);
// Mask of degree <= 2 monomials in 5-var ANF
u32 QUAD_MASK5 = 0;

inline bool is_quad5(u32 tt) {
    u32 a = mobius5(tt);
    return (a & ~QUAD_MASK5) == 0;
}

inline u32 strip_aff5(u32 tt) {
    return mobius5(tt) & ~AFF_MASK5;
}

int polar_rank5(u32 tt) {
    uint8_t row[5] = {0};
    for (int i = 0; i < 5; i++)
        for (int j = i + 1; j < 5; j++) {
            int val = ((tt >> ((1<<i)|(1<<j))) ^ (tt >> (1<<i)) ^ (tt >> (1<<j)) ^ tt) & 1;
            if (val) { row[i] |= (1u<<j); row[j] |= (1u<<i); }
        }
    int r = 0;
    for (int c = 0; c < 5; c++) {
        int piv = -1;
        for (int i = r; i < 5; i++) if ((row[i] >> c) & 1) { piv = i; break; }
        if (piv == -1) continue;
        swap(row[r], row[piv]);
        for (int i = 0; i < 5; i++) if (i != r && ((row[i] >> c) & 1)) row[i] ^= row[r];
        r++;
    }
    return r;
}

// Generate truth tables of c0, c1, c2, c3|_{a3=b3=0} on x = (a0, a1, b0, b1, b2) for a2 = L(a0,a1,b0,b1,b2)
void check_a2_orbit(const string& name, function<int(int,int,int,int,int)> a2_fn) {
    u32 c[4] = {0, 0, 0, 0};
    u32 xvar[5] = {0};
    for (int m = 0; m < 32; m++) {
        int a0=(m>>0)&1, a1=(m>>1)&1, b0=(m>>2)&1, b1=(m>>3)&1, b2=(m>>4)&1;
        for (int i = 0; i < 5; i++) if ((m >> i) & 1) xvar[i] |= (1u << m);
        int a2 = a2_fn(a0, a1, b0, b1, b2);
        if (a0 & b0) c[0] |= (1u << m);
        if ((a0 & b1) ^ (a1 & b0)) c[1] |= (1u << m);
        if ((a0 & b2) ^ (a1 & b1) ^ (a2 & b0)) c[2] |= (1u << m);
        if ((a1 & b2) ^ (a2 & b1)) c[3] |= (1u << m);
    }
    // Mask of inputs with a0=0 and b0=0 (8 inputs!)
    u32 mask_a0b0_zero = 0;
    for (int m = 0; m < 32; m++) if (((m>>0)&1) == 0 && ((m>>2)&1) == 0) mask_a0b0_zero |= (1u << m);

    // 0. Check rank spectrum of span(c0, c1, c2) on 5 vars!
    u32 c_anf[4];
    for (int k = 0; k < 4; k++) c_anf[k] = strip_aff5(c[k]);
    cout << "=== Orbit " << name << " (on x = a0,a1,b0,b1,b2) ===" << endl;
    vector<int> rk2_in_c012;
    for (int mask = 1; mask < 8; mask++) {
        u32 f = 0;
        for (int k = 0; k < 3; k++) if ((mask >> k) & 1) f ^= c[k];
        int r = polar_rank5(f);
        if (r == 2) rk2_in_c012.push_back(mask);
    }
    cout << "  rk2 masks in span(c0,c1,c2):";
    for (int m : rk2_in_c012) cout << " " << m;
    cout << endl;

    // 1. Check linear independence mod D5 on a0=b0=0 for ALL f1, f2!
    // Check if c2|_{a0=b0=0} and c3|_{a0=b0=0} are linearly independent mod affine on the 3-var space (a1, b1, b2)!
    auto is_aff_on_3 = [&](u32 tt) -> bool {
        // Extract 8-bit truth table on (a1, b1, b2)
        uint8_t t8 = 0;
        for (int y = 0; y < 8; y++) {
            int a1 = (y>>0)&1, b1 = (y>>1)&1, b2 = (y>>2)&1;
            int m = (a1<<1) | (b1<<3) | (b2<<4);
            if ((tt >> m) & 1) t8 |= (1u << y);
        }
        // Mobius on 3 bits
        t8 ^= (t8 & 0x55) << 1;
        t8 ^= (t8 & 0x33) << 2;
        t8 ^= (t8 & 0x0F) << 4;
        return (t8 & ~0x17) == 0; // aff bits on 3 vars: 0, 1, 2, 4 -> mask 0x17
    };
    bool always_indep = !is_aff_on_3(c[2]) && !is_aff_on_3(c[3]) && !is_aff_on_3(c[2] ^ c[3]);
    cout << "  (c0,c1,c2,tilde_c3) ALWAYS 4-dim mod D5: " << (always_indep ? "YES!" : "NO!") << endl;

    // 2. Check Hole #1: ALL quadratic tilde_c3 = c3 + a0*L1 + b0*L2 (all 1024 pairs of linear forms L1, L2 on F2^5!)
    // Actually ANY quadratic function differing from c3 only on {a0=1 or b0=1} has the form c3 + a0*L1 + b0*L2 + aff!
    // Wait: check ALL quadratic functions q on F2^5 (2^10 = 1024 mod aff) that agree with c3 mod aff on {a0=b0=0}!
    // Count how many have span(c0, c1, c2, q) spanned by 4 rank-2 elements (i.e. >= 4 linearly indep rank-2 elements)!
    int hole1_hits = 0;
    // Quadratic monomials on 5 vars: 10 of them! Enumerate all 1024 quadratic ANFs!
    int qbits[10], qi = 0;
    for (int i = 0; i < 5; i++)
        for (int j = i + 1; j < 5; j++) qbits[qi++] = (1<<i)|(1<<j);
    // Precompute truth tables of the 10 quadratic monomials
    u32 qmon[10];
    for (int t = 0; t < 10; t++) {
        qmon[t] = 0;
        for (int m = 0; m < 32; m++)
            if ((m & qbits[t]) == qbits[t]) qmon[t] |= (1u << m);
    }
    for (int qm = 0; qm < 1024; qm++) {
        u32 q = 0;
        for (int t = 0; t < 10; t++) if ((qm >> t) & 1) q ^= qmon[t];
        // Check if q ^ c[3] is affine on {a0=b0=0}!
        if (!is_aff_on_3(q ^ c[3])) continue;
        // Now check if span(c0, c1, c2, q) has 4 linearly independent rank-2 elements!
        vector<u32> rk2_anfs;
        for (int mask = 1; mask < 16; mask++) {
            u32 f = 0;
            for (int k = 0; k < 3; k++) if ((mask >> k) & 1) f ^= c[k];
            if ((mask >> 3) & 1) f ^= q;
            if (polar_rank5(f) == 2) rk2_anfs.push_back(strip_aff5(f));
        }
        // Compute GF(2) dimension of rk2_anfs!
        vector<u32> bas;
        for (u32 v : rk2_anfs) {
            for (u32 b : bas) if (v & (1u << __builtin_ctz(b))) v ^= b;
            if (v) bas.push_back(v);
        }
        if (bas.size() == 4) {
            hole1_hits++;
            if (hole1_hits <= 3) {
                cout << "  [HOLE 1 HIT!] qm=" << qm << " (dim rk2 = 4!) diff from c3 ANF=" << hex << strip_aff5(q ^ c[3]) << dec << endl;
            }
        }
    }
    cout << "  Hole #1 (quadratic tilde_c3 with qMC=4) hits: " << hole1_hits << endl;

    // 3. Check Hole #2: EXHAUSTIVE over ALL 4-AND circuits (h1, h2, h3, h4) on F2^5 with:
    //    - span(h1, h2, h3, h4) ∩ Q2 = span(c0, c1, c2) (dim 3 mod D5)
    //    - h1 = c0 (FORCED as unique rk2 in span(c0,c1,c2)!)
    //    - h2 not in Q2 (so h2 = (h1 + P2) * Q2 with P2, Q2 affine on F2^5)
    //    - h3, h4 in Q2 ∪ (h2 + Q2), spanning span(c0, c1, c2, h2)
    //    - AND some vector in h2 + span(c0, c1, c2) agrees with c3 mod aff on {a0=b0=0}!
    // Wait: let's check ALL h2 = (c0 + P2) * Q2 (64*64 = 4096 pairs, deduplicated mod D5 + span(c0,c1,c2))!
    // Precompute affine space D5 (64 functions)
    u32 aff[64];
    for (int m = 0; m < 64; m++) {
        u32 f = (m & 1) ? 0xFFFFFFFFu : 0u;
        for (int i = 0; i < 5; i++) if ((m >> (1 + i)) & 1) f ^= xvar[i];
        aff[m] = f;
    }
    // Membership test in span(D5, c0, c1, c2):
    // Build set of all 8 ANFs in span(c0, c1, c2) mod D5!
    unordered_set<u32> span_c012;
    for (int m = 0; m < 8; m++) {
        u32 a = 0;
        for (int k = 0; k < 3; k++) if ((m >> k) & 1) a ^= c_anf[k];
        span_c012.insert(a);
    }

    int hole2_hits = 0;
    unordered_set<u32> seen_h2;
    for (int p2 = 0; p2 < 64; p2++) {
        for (int q2 = 0; q2 < 64; q2++) {
            u32 h2 = (c[0] ^ aff[p2]) & aff[q2];
            if (is_quad5(h2)) continue;
            // Check if h2 (shifted by some element of span(c0,c1,c2)) agrees with c3 mod aff on {a0=b0=0}!
            bool match_c3 = false;
            for (int m = 0; m < 8; m++) {
                u32 f = h2 ^ c[3];
                for (int k = 0; k < 3; k++) if ((m >> k) & 1) f ^= c[k];
                if (is_aff_on_3(f)) { match_c3 = true; break; }
            }
            if (!match_c3) continue;
            u32 h2_anf = strip_aff5(h2);
            if (!seen_h2.insert(h2_anf).second) continue;

            // Now find ALL h3 = P3 * Q3 (with P3, Q3 in span(D5, c0, h2)) such that
            // h3 in span(c0,c1,c2) OR h3^h2 in span(c0,c1,c2), AND h3 not in span(D5, c0, h2)!
            // Collect distinct quadratic elements q3 = (h3 or h3^h2) in span(c0, c1, c2) \ span(c0)!
            vector<u32> valid_q3;
            unordered_set<u32> seen_q3;
            // Inputs of h3: 64 * 4 = 256 wires in span(D5, c0, h2)!
            u32 w3[256];
            for (int a = 0; a < 64; a++) {
                w3[a] = aff[a];
                w3[a + 64] = aff[a] ^ c[0];
                w3[a + 128] = aff[a] ^ h2;
                w3[a + 192] = aff[a] ^ c[0] ^ h2;
            }
            for (int i = 0; i < 256; i++)
                for (int j = i + 1; j < 256; j++) {
                    u32 g = w3[i] & w3[j];
                    u32 ga = strip_aff5(g);
                    u32 q = 0;
                    if (span_c012.count(ga)) q = ga;
                    else if (span_c012.count(ga ^ h2_anf)) q = ga ^ h2_anf;
                    else continue;
                    if (q == 0 || q == c_anf[0]) continue;
                    if (seen_q3.insert(q).second) valid_q3.push_back(g);
                }
            if (valid_q3.empty()) continue;

            // Now for EACH valid h3 (there are at most 6 distinct q3 cosets!),
            // find ALL h4 = P4 * Q4 (with P4, Q4 in span(D5, c0, h2, h3) -> 512 wires!)
            // such that h4 or h4^h2 lies in span(c0, c1, c2) \ span(c0, q3)!!
            for (u32 h3 : valid_q3) {
                u32 q3_anf = span_c012.count(strip_aff5(h3)) ? strip_aff5(h3) : (strip_aff5(h3) ^ h2_anf);
                // Note: span(D5, c0, h2, h3) = span(D5, c0, h2, q3_tt)!
                // Wait: get the exact truth table of q3 (from span(c0,c1,c2))!
                u32 q3_tt = 0;
                for (int m = 0; m < 8; m++) {
                    u32 f = 0;
                    for (int k = 0; k < 3; k++) if ((m >> k) & 1) f ^= c[k];
                    if (strip_aff5(f) == q3_anf) { q3_tt = f; break; }
                }
                u32 w4[512];
                for (int a = 0; a < 256; a++) {
                    w4[a] = w3[a];
                    w4[a + 256] = w3[a] ^ q3_tt;
                }
                for (int i = 0; i < 512; i++)
                    for (int j = i + 1; j < 512; j++) {
                        u32 g = w4[i] & w4[j];
                        u32 ga = strip_aff5(g);
                        u32 q = 0;
                        if (span_c012.count(ga)) q = ga;
                        else if (span_c012.count(ga ^ h2_anf)) q = ga ^ h2_anf;
                        else continue;
                        if (q == 0 || q == c_anf[0] || q == q3_anf || q == (c_anf[0] ^ q3_anf)) continue;
                        hole2_hits++;
                        if (hole2_hits <= 3) {
                            cout << "  [HOLE 2 HIT!] p2=" << p2 << " q2=" << q2
                                 << " q3=" << hex << q3_anf << " q4=" << q << dec << endl;
                        }
                        goto done_h3;
                    }
                done_h3:;
            }
        }
    }
    cout << "  Hole #2 (non-quadratic tilde_c3, 4-AND circuit) hits: " << hole2_hits << endl;
}

int main() {
    for (int m = 0; m < 32; m++) if (__builtin_popcount(m) <= 2) QUAD_MASK5 |= (1u << m);
    check_a2_orbit("a2 = 0",        [](int a0,int a1,int b0,int b1,int b2){ return 0; });
    check_a2_orbit("a2 + b0 = 0",   [](int a0,int a1,int b0,int b1,int b2){ return b0; });
    check_a2_orbit("a2 + b1 = 0",   [](int a0,int a1,int b0,int b1,int b2){ return b1; });
    check_a2_orbit("a2 + b2 = 0",   [](int a0,int a1,int b0,int b1,int b2){ return b2; });
    return 0;
}
