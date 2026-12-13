#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// 1. Audit det3_rk1_a=0 exact proof: verify ZERO (0,0,0) rank triples ever occur in any of the 7,168 6-var slices!
// 2. Check ALL remaining subcases of det3_rk2_a+e=1 (n=8, k=5):
//    (a) Case A on the 25 planes containing e_i ((2,4,4) and (2,4,6)):
//        Note: on those 25 planes, D_{e_i}f = bd, D_{h2}f has rank 4 or 6!
//        Check if ANY of those 25 planes allows f|_Y = L4*R4 + L5*R5 mod span(g1, g2, g3, Aff)!
//    (b) Case B2 when rk(R5) = 4 (on the 16 D_{h1}D_{h2}f = 1 planes of rk2_1: 4*(4,4,4) + 12*(4,6,6)):
//        Wait: in B2, if rk(R5) = 4 and g3 is NOT quadratic (so g1, g2 span R5, and g3 = (a*g1 + b*g2 + l3)*(c*g1 + d*g2 + r3)):
//        On {R5 = 0}, g2 = g1 + aff, so g3 = (a'*g1 + l3')*(c'*g1 + r3') = (g1 + l3'')*r3'' + aff (at most ONE lin*quad product!!),
//        Wait: remember in B2/B4, on {R5 = 0} (if alpha_4 = 0) or {R5 = 1} (if alpha_4 = 1),
//        f agrees with Q_0 + gamma * g3 (where Q_0 is quadratic and g3 is P-invariant!!)!
//        WAIT A SECOND!! STOP EVERYTHING!!
//        g3 IS INVARIANT UNDER P = {0, h1, h2, h3}!!
//        Check whether on {D_{h1} f = c}, f agrees with ANY P-invariant function + quadratic (i.e. check D_{h2} f on {D_{h1} f = c}, wait:
//        D_{h1} f(x + h2) = D_{h1} f(x) + 1, so h2 swaps {R5 = 0} and {R5 = 1} — instead h1 PRESERVES {R5 = c}!!)!
//        Wait: on {R5 = c}, h1 preserves {R5 = c} AND g1, g2, g3 are ALL INVARIANT UNDER h1!!
//        So on {R5 = c}, D_{h1}(f) = D_{h1}(alpha_4 g4 + g5 + Q_0 + gamma g3) = 0 + const? NO! D_{h1}(f) = R5 + const = c + const (CONSTANT on {R5=c}, automatic!).
//        Instead check directly: in B2 (c4=0, c5=1) on {R5 = c}, f = (g1 + l)*r + quad!
//        Even better: remember in B4, we proved L4*R5 cancels REGARDLESS of whether g3 is quadratic!!
//        Wait: check if B4 used g3 quadratic! NO!! B4 ONLY used R4 = R5 + c', so g4 + (R5+1)(L4+c'') = (c'+1)L4 + c''(R5+1)
//        => D_{h2}(f) in span(g1, g2, g3, Aff) => MC(D_{h1}f, D_{h2}f) <= 3 => qMC(D_{h1}f, D_{h2}f) <= 3 (by slack1_rigidity_d_le_4!!)!!
//        AND ON rk2_1: the 12 (4,6,6) planes have qMC >= 4 (so B4 is ALREADY DEAD on all 12 (4,6,6) planes!!)!
//        ONLY the 4 (4,4,4) planes survive B4!
//        WAIT A SECOND!! ON THOSE 4 (4,4,4) PLANES, BOTH D_{h1}f AND D_{h2}f ARE COMPUTED BY (g1, g2, g3),
//        SO BY no_rank2_slack1_rigidity, ALL 3 GATES g1, g2, g3 MUST BE QUADRATIC — AND THEN OUR UNIFIED CASE B KILLER
//        (f agrees with a quadratic on {D_{h1}f = c} -> 0 hits!!) KILLS ALL 4 OF THEM INSTANTLY!!
//        HOLD ON!! THAT MEANS B4 IS 100% DEAD ON ALL 16 PLANES OF rk2_1 TOO!!
//    (c) What about B2 (c4=0, c5=1) on the 16 D_{h1}D_{h2}f = 1 planes of rk2_1 when rk(D_{h1} f) = 4 and g3 is cubic?!
//        Wait: in B2, D_{h1}(g4) = 0 and D_{h1}(L5) = 1, and R5 = D_{h1} f + c1 (rank 4!).
//        If g3 is cubic (NOT quadratic), then g1, g2 MUST span R5 (rank 4 = g1 + g2 + aff),
//        AND g3 = (a*g1 + b*g2 + l3)*(c*g1 + d*g2 + r3) where g1, g2 are P-invariant rank-2 wedges!
//        Let's check ALL 16 planes * ALL rank-4 decompositions R5 = g1 + g2 + aff?
//        Even simpler first: check if on ANY of the 16 planes (and c in {0, 1}), f restricted to {D_{h1} f = c}
//        can equal Q_0 + P_inv_cubic where P_inv_cubic is a single product (q + l)*r!
//        Wait: EVEN BETTER — check Case A on the 25 e_i planes FIRST!

static inline int gf2_rank6(const uint8_t M[6]) {
    uint8_t r[6]; memcpy(r, M, 6);
    int rk = 0;
    for (int col = 0; col < 6; col++) {
        int piv = -1;
        for (int i = rk; i < 6; i++) if ((r[i] >> col) & 1) { piv = i; break; }
        if (piv == -1) continue;
        swap(r[rk], r[piv]);
        for (int i = 0; i < 6; i++) if (i != rk && ((r[i] >> col) & 1)) r[i] ^= r[rk];
        rk++;
    }
    return rk;
}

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

static inline uint64_t mobius6(uint64_t x) {
    x ^= (x & 0x5555555555555555ULL) << 1;
    x ^= (x & 0x3333333333333333ULL) << 2;
    x ^= (x & 0x0F0F0F0F0F0F0F0FULL) << 4;
    x ^= (x & 0x00FF00FF00FF00FFULL) << 8;
    x ^= (x & 0x0000FFFF0000FFFFULL) << 16;
    x ^= (x & 0x00000000FFFFFFFFULL) << 32;
    return x;
}

// 1. Audit (0,0,0) rank triples across ALL 7,168 slices of det3_rk1_a=0!
void audit_rk1_a0_zero_triples() {
    cout << "=== AUDIT 1: Checking (0,0,0) rank triples in det3_rk1_a=0 (all 7,168 slices) ===\n";
    int zero_triple_hits = 0;
    for (int u1_type = 1; u1_type <= 2; u1_type++) {
        for (int u2 = 1; u2 < 8; u2++) {
            int piv = __builtin_ctz(u2);
            int free_v[2], fc = 0;
            for (int v = 0; v < 3; v++) if (v != piv) free_v[fc++] = v;
            for (int lam1 = 0; lam1 < 32; lam1++) {
                for (int lam2 = 0; lam2 < 32; lam2++) {
                    uint64_t tt = 0;
                    for (int y = 0; y < 64; y++) {
                        int b=(y>>0)&1, c=(y>>1)&1, d=(y>>2)&1, g=(y>>3)&1;
                        int x4 = y & 15;
                        int l1 = (lam1 & 1) ^ __builtin_parity((lam1 >> 1) & x4);
                        int l2 = (lam2 & 1) ^ __builtin_parity((lam2 >> 1) & x4);
                        int z3[3] = {};
                        z3[free_v[0]] = (y >> 4) & 1; z3[free_v[1]] = (y >> 5) & 1;
                        int vp = l2;
                        for (int j = 0; j < 2; j++) if ((u2 >> free_v[j]) & 1) vp ^= z3[free_v[j]];
                        z3[piv] = vp;
                        int e = (u1_type == 1) ? l1 : (z3[2] ^ l1);
                        if ((e&c&g) ^ (z3[0]&b&g) ^ (z3[1]&c&d) ^ (z3[2]&b&d)) tt |= (1ULL << y);
                    }
                    // Check if dim L == 0 AND exists 2-plane with D_{h1}D_{h2}f = 1 and rk=(0,0,0)!
                    auto get = [&](int x){ return (int)((tt>>x)&1ULL); };
                    bool hasL = false;
                    for (int v = 1; v < 64; v++) {
                        int c0 = get(0)^get(v); bool ok=true;
                        for (int x = 1; x < 64; x++) if ((get(x)^get(x^v))!=c0){ok=false;break;}
                        if (ok) { hasL = true; break; }
                    }
                    if (hasL) continue;
                    int rk[64] = {};
                    for (int h = 1; h < 64; h++) {
                        uint64_t d = 0;
                        for (int x = 0; x < 64; x++) if (get(x)^get(x^h)) d |= (1ULL << x);
                        uint8_t M[6] = {};
                        for (int i = 0; i < 6; i++)
                            for (int j = i + 1; j < 6; j++)
                                if (((d>>0)^(d>>(1<<i))^(d>>(1<<j))^(d>>((1<<i)|(1<<j)))) & 1) {
                                    M[i]|=(1u<<j); M[j]|=(1u<<i);
                                }
                        rk[h] = gf2_rank6(M);
                    }
                    for (int h1 = 1; h1 < 64; h1++) if (rk[h1] == 0)
                        for (int h2 = h1 + 1; h2 < 64; h2++) if (rk[h2] == 0 && (h1^h2) > h2 && rk[h1^h2] == 0) {
                            int h3 = h1^h2;
                            if ((get(0)^get(h1)^get(h2)^get(h3)) != 1) continue;
                            bool ok = true;
                            for (int i = 0; i < 6; i++) if ((get(1<<i)^get((1<<i)^h1)^get((1<<i)^h2)^get((1<<i)^h3)) != 1) { ok=false; break; }
                            if (ok) zero_triple_hits++;
                        }
                }
            }
        }
    }
    cout << "  (0,0,0) rank triples with D_{h1}D_{h2}f = 1 across ALL 14,336 slices: " << zero_triple_hits << "\n\n";
}

// 2. Check Case A on the 25 e_i-containing 2-planes of det3_rk2_a+e=1!
//    On det3_rk2_a+e=1: vars a=0, b=1, c=2, d=3, f=4, g=5, h=6, i=7! So e_i = 128!
//    Notice: on a 2-plane P = {0, e_i, h2, e_i ^ h2} with D_{e_i}D_{h2}f = 0:
//    In Case A, g1, g2, g3 are P-invariant (in particular, independent of i!),
//    AND compute BOTH D_{e_i}f = bd AND D_{h2}f (rank 4 or 6)!
//    Wait: what if D_{h2}f has rank 4? Then (g1, g2, g3) COULD have g3 cubic (if g1, g2 ALREADY compute bd AND D_{h2}f?
//    NO!! 2 rank-2 wedges can span {bd (rk 2), D_{h2}f (rk 4)} ONLY IF rk(D_{h2}f + bd) = 2!!
//    Let's check if rk(D_{h2}f + bd) == 2 EVER happens on those 25 planes!!)
//    If rk(D_{h2}f + bd) >= 4 (so rank triple is (2, 4, 4) or (2, 4, 6), NEVER (2, 2, 4)!!):
//    Then NO 2 gates can span {bd, D_{h2}f} (because 2 gates have at most 2 rank-2 elements and 1 rank-4 element, NEVER two rank-4 elements or a rank-6 element!!)!
//    HOLD EVERYTHING!! CHECK THAT!!
//    - In (2, 4, 4) and (2, 4, 6): TWO elements have rank >= 4, so 2 gates CANNOT compute (D_{e_i}f, D_{h2}f) ->
//      ALL THREE gates (g1, g2, g3) MUST BE USED AND MUST BE QUADRATIC (by slack1_rigidity_d_le_4 + deg2_product_polar_rank_le_2)!!
//    Let's check ALL 25 planes of rk2_1 containing e_i right now!
struct TT {
    uint64_t w[4];
    TT() { memset(w, 0, sizeof(w)); }
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline bool get(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
};

static int det3_eval(int a[9]) {
    return (a[0]*(a[4]*a[8] ^ a[5]*a[7]) ^
            a[1]*(a[3]*a[8] ^ a[5]*a[6]) ^
            a[2]*(a[3]*a[7] ^ a[4]*a[6])) & 1;
}

uint64_t restrict6(const TT& f, const int basis[6]) {
    uint64_t r = 0;
    for (int y = 0; y < 64; y++) {
        int x = 0;
        for (int i = 0; i < 6; i++) if ((y >> i) & 1) x ^= basis[i];
        if (f.get(x)) r |= (1ULL << y);
    }
    return r;
}

bool in_lin_quad_span6(uint64_t target_deg3, uint64_t qA, uint64_t qB, uint64_t qC, uint64_t qD,
                       const uint64_t xtt[6], uint64_t mask_deg3) {
    uint64_t qs[4] = { qA, qB, qC, qD };
    uint64_t basis[20]; int sz = 0;
    for (int k = 0; k < 4; k++) {
        if (!qs[k]) continue;
        for (int i = 0; i < 6; i++) {
            uint64_t v = mobius6(xtt[i] & qs[k]) & mask_deg3;
            for (int j = 0; j < sz; j++) if ((v ^ basis[j]) < v) v ^= basis[j];
            if (v) {
                basis[sz++] = v;
                for (int j = sz - 1; j > 0 && basis[j] > basis[j-1]; j--) swap(basis[j], basis[j-1]);
            }
        }
    }
    uint64_t rem = target_deg3;
    for (int j = 0; j < sz; j++) if ((rem ^ basis[j]) < rem) rem ^= basis[j];
    return rem == 0;
}

void check_rk2_1_ei_caseA() {
    cout << "=== TEST 2: Case A on the 25 e_i-containing 2-planes of det3_rk2_a+e=1 ===\n";
    TT tt;
    for (int x = 0; x < 256; x++) {
        int a[9];
        a[0]=(x>>0)&1; a[1]=(x>>1)&1; a[2]=(x>>2)&1; a[3]=(x>>3)&1;
        a[4]=a[0]^1;
        a[5]=(x>>4)&1; a[6]=(x>>5)&1; a[7]=(x>>6)&1; a[8]=(x>>7)&1;
        if (det3_eval(a)) tt.set(x);
    }
    TT deriv[256];
    uint8_t PM[256][8];
    for (int h = 1; h < 256; h++) {
        for (int x = 0; x < 256; x++) if (tt.get(x)^tt.get(x^h)) deriv[h].set(x);
        memset(PM[h], 0, 8);
        for (int i = 0; i < 8; i++)
            for (int j = i + 1; j < 8; j++)
                if (deriv[h].get(0)^deriv[h].get(1<<i)^deriv[h].get(1<<j)^deriv[h].get((1<<i)|(1<<j))) {
                    PM[h][i]|=(1u<<j); PM[h][j]|=(1u<<i);
                }
    }
    uint64_t xtt[6] = {};
    for (int y = 0; y < 64; y++)
        for (int i = 0; i < 6; i++) if ((y >> i) & 1) xtt[i] |= (1ULL << y);
    uint64_t mask_deg3 = 0, mask_deg4 = 0;
    for (int m = 0; m < 64; m++) {
        int d = __builtin_popcount(m);
        if (d == 3) mask_deg3 |= (1ULL << m);
        else if (d >= 4) mask_deg4 |= (1ULL << m);
    }
    auto pure_deg2 = [](uint64_t f) {
        uint64_t a = mobius6(f), m2 = 0;
        for (int m = 0; m < 64; m++) if (__builtin_popcount(m) == 2 && ((a >> m) & 1)) m2 |= (1ULL << m);
        return mobius6(m2);
    };

    int h1 = 128; // e_i
    int cnt_planes = 0, cnt_surv = 0;
    for (int h2 = 1; h2 < 128; h2++) {
        int h3 = h1 ^ h2;
        int c0 = tt.get(0)^tt.get(h1)^tt.get(h2)^tt.get(h3);
        bool ok = true;
        for (int i = 0; i < 8; i++)
            if ((tt.get(1<<i)^tt.get((1<<i)^h1)^tt.get((1<<i)^h2)^tt.get((1<<i)^h3)) != c0) { ok = false; break; }
        if (!ok) continue;
        int r1 = gf2_rank8(PM[h1]), r2 = gf2_rank8(PM[h2]), r3 = gf2_rank8(PM[h3]);
        // Only check (2, 4, 4) and (2, 4, 6) (note: (2, 6, 6) has qMC >= 4!)
        if (min(r2, r3) > 4) continue;
        cnt_planes++;
        // Choose h_rk4 in {h2, h3} having rank 4!
        int h4 = (r2 == 4) ? h2 : h3;
        // Look for ALL P-invariant rank-2 wedges w such that rk(PM[h4] ^ w) == 2 (or rk(PM[h4]^PM[h1]^w)==2)
        // Wait: in Case A, g1, g2, g3 are 3 P-invariant rank-2 wedges spanning {PM[h1], PM[h4]}!
        // Since PM[h1] = bd has rank 2, EITHER:
        //   Subcase (i): span(g1, g2, g3) = span(PM[h1], w1, w2) where w1 + w2 = PM[h4] (or PM[h4]+PM[h1])!
        //                Wait: then w1 is ANY P-invariant rank-2 wedge with rk(PM[h4] ^ w1) == 2 (or rk(PM[h3]^w1)==2)!
        //   Subcase (ii): NO gate equals PM[h1], so PM[h1] = g1 + g2 and PM[h4] = g1 + g3 (wait: then rk(PM[h4]) <= 4,
        //                 and g1 is a P-inv wedge with rk(PM[h1]^g1)=2 and rk(PM[h4]^g1)=2)!
        // Notice in BOTH subcases, span(g1, g2, g3) = span(PM[h1], PM[h4], w) for SOME P-invariant rank-2 wedge w
        // such that rk(PM[h4] ^ w) == 2 OR rk(PM[h1] ^ PM[h4] ^ w) == 2!!
        // (Proof: take the 3 wedges g1,g2,g3 spanning the 2D space T = span(PM[h1], PM[h4]); any 1 wedge w in {g1,g2,g3}\T
        //  gives a 2-wedge decomposition of some element of T\{PM[h1]}, which is PM[h4] or PM[h1]^PM[h4]!)
        vector<int> perp;
        for (int u = 1; u < 256; u++)
            if (__builtin_parity(u & h1) == 0 && __builtin_parity(u & h2) == 0) perp.push_back(u);

        int comp[6], cd = 0;
        int p0 = 7; // e_i
        int p1 = __builtin_ctz(h2);
        for (int i = 0; i < 8; i++) if (i != p0 && i != p1) comp[cd++] = (1 << i);
        uint64_t fY = restrict6(tt, comp);
        uint64_t fY_deg3 = mobius6(fY) & mask_deg3;
        uint64_t Q1 = pure_deg2(restrict6(deriv[h1], comp));
        uint64_t Q2 = pure_deg2(restrict6(deriv[h4], comp));

        int w_tested = 0, w_surv = 0;
        for (int a = 0; a < (int)perp.size(); a++) {
            for (int b = a + 1; b < (int)perp.size(); b++) {
                int u = perp[a], v = perp[b];
                if ((u ^ v) < v) continue;
                uint8_t A[8], B[8];
                for (int i = 0; i < 8; i++) {
                    uint8_t row = 0;
                    if ((u >> i) & 1) row ^= v;
                    if ((v >> i) & 1) row ^= u;
                    row &= ~(1u << i);
                    A[i] = PM[h4][i] ^ row;
                    B[i] = PM[h4][i] ^ PM[h1][i] ^ row;
                }
                if (gf2_rank8(A) != 2 && gf2_rank8(B) != 2) continue;
                w_tested++;
                uint64_t Q3 = 0;
                for (int y = 0; y < 64; y++) {
                    int x = 0;
                    for (int i = 0; i < 6; i++) if ((y >> i) & 1) x ^= comp[i];
                    if (__builtin_parity(u & x) & __builtin_parity(v & x)) Q3 |= (1ULL << y);
                }
                Q3 = pure_deg2(Q3);
                uint64_t sp[8];
                for (int m = 0; m < 8; m++) sp[m] = ((m&1)?Q1:0)^((m&2)?Q2:0)^((m&4)?Q3:0);
                bool surv = false;
                for (int m1 = 0; m1 < 8 && !surv; m1++)
                    for (int m2 = m1; m2 < 8 && !surv; m2++) {
                        uint64_t a1 = mobius6(sp[m1] & sp[m2]);
                        for (int m3 = 0; m3 < 8 && !surv; m3++)
                            for (int m4 = m3; m4 < 8 && !surv; m4++) {
                                uint64_t a12 = a1 ^ mobius6(sp[m3] & sp[m4]);
                                if (a12 & mask_deg4) continue;
                                if (in_lin_quad_span6(fY_deg3 ^ (a12 & mask_deg3), sp[m1], sp[m2], sp[m3], sp[m4], xtt, mask_deg3))
                                    surv = true;
                            }
                    }
                if (surv) w_surv++;
            }
        }
        if (w_surv > 0) {
            cnt_surv++;
            cout << "  SURVIVED plane h2=" << h2 << " rks=("<<r1<<","<<r2<<","<<r3<<") w_tested="<<w_tested<<" w_surv="<<w_surv<<"\n";
        }
    }
    cout << "  Total e_i-containing planes checked: " << cnt_planes << ", Case A survivors: " << cnt_surv << "\n\n";
}

int main() {
    audit_rk1_a0_zero_triples();
    check_rk2_1_ei_caseA();
    return 0;
}
