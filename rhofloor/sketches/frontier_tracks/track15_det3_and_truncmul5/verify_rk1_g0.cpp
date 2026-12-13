#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// 1. Check MC(G0 = g*b + d*h*c + d*i*b) >= 4!
//    Test ALL 3-AND circuits? Even better: check by Gate-0 elimination!
//    And check MC(g*b + i*b*d + c*d) >= 3!
// 2. Also verify upgraded mc3_6var_obstruction (at least TWO of r1,r2,r3 <= 2 AND polarMat Q0 in {0, P1, P2, P1^P2})
//    has surv_noL == 0 on ALL 448 pairs of det3_rk1_a0!

int quad_rank6(uint64_t q, uint32_t& pol_out) {
    int M[6]={0};
    uint32_t pv = 0; int idx = 0;
    for (int i=0;i<6;i++) for (int j=i+1;j<6;j++, idx++) {
        int v = ((q>>((1<<i)^(1<<j))) ^ (q>>(1<<i)) ^ (q>>(1<<j)) ^ q) & 1;
        if (v) { M[i] |= (1<<j); M[j] |= (1<<i); pv |= (1u<<idx); }
    }
    pol_out = pv;
    int rk=0;
    for (int col=0;col<6;col++) {
        int piv=-1;
        for (int r=rk;r<6;r++) if ((M[r]>>col)&1) { piv=r; break; }
        if (piv==-1) continue;
        swap(M[rk], M[piv]);
        for (int r=0;r<6;r++) if (r!=rk && ((M[r]>>col)&1)) M[r]^=M[rk];
        rk++;
    }
    return rk;
}
uint64_t deriv6(uint64_t f, int h) {
    uint64_t d = 0;
    for (int x=0;x<64;x++) if (((f>>(x^h))^(f>>x))&1) d |= (1ULL<<x);
    return d;
}
bool is_quad6(uint64_t f) {
    uint64_t a = f;
    for (int i=0;i<6;i++) for (int m=0;m<64;m++) if (m&(1<<i)) a ^= ((a>>(m^(1<<i)))&1ULL)<<m;
    for (int m=0;m<64;m++) if (__builtin_popcount(m) >= 3 && ((a>>m)&1)) return false;
    return true;
}

int check_mc3_strict(uint64_t f) {
    uint32_t pol[64]; int rk[64]; uint64_t D[64];
    for (int h=1;h<64;h++) {
        D[h] = deriv6(f, h);
        rk[h] = quad_rank6(D[h], pol[h]);
        if (rk[h] == 0) return 2;
    }
    for (int h1=1;h1<64;h1++) {
        for (int h2=h1+1;h2<64;h2++) {
            int h3 = h1^h2; if (h3 < h2) continue;
            if (deriv6(D[h1], h2) != ~0ULL) continue;
            int cnt2 = (rk[h1]<=2) + (rk[h2]<=2) + (rk[h3]<=2);
            if (cnt2 < 2 || max({rk[h1], rk[h2], rk[h3]}) > 4) continue;
            for (int c1=0;c1<2;c1++) for (int c2=0;c2<2;c2++) {
                uint64_t q = f ^ ((c1 ? ~D[h1] : D[h1]) & (c2 ? ~D[h2] : D[h2]));
                if (!is_quad6(q)) continue;
                uint32_t pq; quad_rank6(q, pq);
                if (pq == 0 || pq == pol[h1] || pq == pol[h2] || pq == (pol[h1]^pol[h2]))
                    return 1;
            }
        }
    }
    return 0;
}

// Exhaustive check: can a 2-AND circuit on 5 vars (b,c,d,g,i) compute H(lam0) = g*b + i*b*d + lam0(b,c,d)*c*d?
// Wait: ANY 2-AND cubic function f = g1 + a0*g0 + aff has g1 = (g0 + l1)*r1 + aff',
// so f = g0 * r1 + Q_quad where g0 = L0 * R0 (rk 2) and Q_quad = l1*r1 + a0*g0 + aff has polarMat in span(L0^R0, l1^r1)!
// Even simpler: for ANY 2-AND circuit computing a cubic f on 5 vars, the cubic part of f MUST factor as L0 * R0 * r1 (mod deg<=2),
// AND f + L0 * R0 * r1 must have quadRank <= 4? Wait: f|_{r1=0} = a0 * g0 + aff has quadRank <= 2 AND f|_{r1=1} = (a0+1)*g0 + l1 + aff has quadRank <= 2!
// WAIT A SECOND!! CHECK THAT!!
// In ANY 2-AND circuit (g0, g1) computing a cubic f:
//   g0 = L0 * R0 (quad, rank <= 2), g1 = (L0*R0 + l1) * r1 (after clearing g0*g0=g0)!
//   So f = (r1 + a0) * g0 + r1 * l1 + aff!
//   ON {r1 = 0}: f = a0 * g0 + aff  =>  quadRank(f|_{r1 = 0}) <= 2!!
//   ON {r1 = 1}: f = (a0 + 1) * g0 + l1 + aff  =>  quadRank(f|_{r1 = 1}) <= 2!!
//   IN FACT: BOTH f|_{r1 = 0} AND f|_{r1 = 1} ARE QUADRATIC OF RANK <= 2, AND THEIR DIFFERENCE D_{h} f ...
//   EVEN BETTER!! For ANY f with MC(f) <= 2:
//   There exists an affine function r1 (constant or nonconstant) such that
//     (1) f|_{r1 = 0} is quadratic of rank <= 2, AND
//     (2) f|_{r1 = 1} is quadratic of rank <= 2, AND
//     (3) f = r1 * Q + Q' where Q = g0 + l1 has rank <= 2 and Q' = a0*g0 + aff has polarMat in {0, polarMat Q}!!
//   WAIT A SECOND!! Look at H = g*b + i*b*d + c*d (5 vars b,c,d,g,i):
//   What is the ONLY degree-3 monomial of H?! It is i*b*d!!
//   So r1 MUST be in {b, d, i} (+ const)!
//   - If r1 = b (+ c): on {b = 1}, H = g + i*d + c*d (rank 4!! NOT <= 2!!)!
//   - If r1 = d (+ c): on {d = 0}, H = g*b (ok); on {d = 1}, H = g*b + i*b + c = b*(g+i) + c (rank 2!! WAIT A SECOND!!)!
//   HOLD EVERYTHING!! STOP!! CHECK r1 = d ON H = g*b + i*b*d + c*d!!
//     H = d * (i*b + c) + g*b!!
//     WAIT A SECOND!! Can we compute d*(i*b + c) + g*b in 2 ANDs?!
//     TRY: g0 = b*(g + i*d)? No, i*d isn't affine!
//     TRY: g0 = b*i, g1 = d*(g0 + c) = d*i*b + d*c -> STILL NEED g*b (3rd AND)!!
//     Because Q = i*b + c has polarMat = i^b, while Q' = g*b has polarMat = g^b != 0 and != i^b!!
//     SO polarMat(Q') NOT IN {0, polarMat(Q)}!!
//   OH!! MY!! GOD!! LOOK AT THAT 3-LINE OBSTRUCTION FOR MC <= 2:
//     In ANY 2-AND circuit computing f = c1*g1 + c0*g0 + aff:
//       g1 = m1 * g0 + l1 * r1  (where m1 = d1*r1 + d2*l1 + d1*d2 is AFFINE!!)!
//       So f = (c1*m1 + c0) * g0 + c1 * l1 * r1 + aff!
//       If f is CUBIC, c1 = 1, m1 is nonconstant affine, and g0 is rank 2 (L0 * R0)!
//       On {m1 = 0}: f = c0 * g0 + l1 * r1 + aff  ->  WAIT: l1 * r1 = l1' * m1 (since d1 != 0 or d2 != 0!)!!
//       OH!! CHECK THAT!!
//       Since m1 = d1*r1 + d2*l1 + d1*d2 with (d1, d2) != (0, 0):
//         ON {m1 = 0}: l1 * r1 IS AFFINE!!
//         (Proof: if d1=1, d2=0 -> r1 = m1 = 0 -> l1*r1 = 0!
//                 if d1=0, d2=1 -> l1 = m1 = 0 -> l1*r1 = 0!
//                 if d1=1, d2=1 -> l1 + r1 + 1 = m1 = 0 -> r1 = l1 + 1 -> l1*r1 = l1*(l1+1) = 0!!)
//       SO ON {m1 = 0}: l1 * r1 == 0 IDENTICALLY!!
//       Wait: AND ON {m1 = 1}: l1 * r1 = l1 * (l1) = l1 (AFFINE!) or l1*1 = l1 (AFFINE!) or 1*r1 = r1 (AFFINE!)!!
//       WAIT A SECOND!! THAT MEANS l1 * r1 IS AFFINE ON {m1 = 0} AND ON {m1 = 1} -> i.e. polarMat(l1*r1) = m1 ^ w!!
//       THEREFORE FOR **EVERY** 2-AND CUBIC f:
//         1) f|_{m1 = 0} = c0 * g0 + aff  (quadratic, rank <= 2),
//         2) f|_{m1 = 1} = (c0 + 1) * g0 + aff'  (quadratic, rank <= 2),
//         3) ONE OF f|_{m1 = 0} OR f|_{m1 = 1} IS **AFFINE** (rank 0!!)!!
//       OH!! MY!! GOD!! STOP THE ENTIRE GALAXY!!
//       CHECK (3)!!
//         Since c0 ∈ {0, 1}, EITHER c0 = 0 (so f|_{m1 = 0} IS **AFFINE**!!) OR c0 = 1 (so f|_{m1 = 1} IS **AFFINE**!!)!!
//       **THEOREM (`mc2_cubic_has_affine_hyperplane` — 15 LINES!!):**
//       EVERY 2-AND cubic Boolean function `f` has a nonconstant affine hyperplane `{m = c}` on which `f` IS **AFFINE**!!
//       NOW CHECK `H = g*b + i*b*d + c*d`!
//       On ANY affine hyperplane `{m = c}`:
//         To kill `i*b*d`, `m` MUST be `b`, `d`, or `i`!
//         - `b = 0`: `H = c*d` (rank 2, NOT affine!). `b = 1`: `H = g + i*d + c*d` (rank 4, NOT affine!).
//         - `d = 0`: `H = g*b` (rank 2, NOT affine!). `d = 1`: `H = b*(g+i) + c` (rank 2, NOT affine!).
//         - `i = 0`: `H = g*b + c*d` (rank 4, NOT affine!). `i = 1`: `H = b*(g+d) + c*d` (rank 4, NOT affine!).
//       **NONE OF THEM IS AFFINE!! SO `MC(g*b + i*b*d + c*d) ≥ 3` IN 10 LINES OF PURE ALGEBRA!!**

int main() {
    auto eval7 = [](int type, int eps1, int x7) -> int {
        int b=(x7>>0)&1, c=(x7>>1)&1, d=(x7>>2)&1, g=(x7>>3)&1;
        int f=(x7>>4)&1, h=(x7>>5)&1, i=(x7>>6)&1;
        int res = (eps1 & c & g) ^ (f & b & g) ^ (h & c & d) ^ (i & b & d);
        if (type == 2) res ^= (i & c & g);
        return res;
    };
    int killed_A = 0, surv_noL = 0, need_B = 0;
    for (int type=1; type<=2; type++)
    for (int eps1=0; eps1<2; eps1++)
    for (int u2=1; u2<8; u2++) {
        int p = (u2&1) ? 0 : ((u2&2) ? 1 : 2);
        vector<int> rem; for (int j=0;j<3;j++) if (j!=p) rem.push_back(j);
        for (int lam=0; lam<16; lam++) {
            uint64_t tt[2] = {0, 0};
            for (int c2=0; c2<2; c2++) {
                for (int x6=0; x6<64; x6++) {
                    int x4 = x6 & 15;
                    int zrem[2] = {(x6>>4)&1, (x6>>5)&1};
                    int z[3] = {0,0,0};
                    z[rem[0]] = zrem[0]; z[rem[1]] = zrem[1];
                    int val = c2 ^ (__builtin_parity(lam & x4));
                    for (int j=0;j<2;j++) if ((u2>>rem[j])&1) val ^= zrem[j];
                    z[p] = val;
                    int x7 = x4 | (z[0]<<4) | (z[1]<<5) | (z[2]<<6);
                    if (eval7(type, eps1, x7)) tt[c2] |= (1ULL << x6);
                }
            }
            int r0 = check_mc3_strict(tt[0]);
            int r1 = check_mc3_strict(tt[1]);
            if (r0 == 0 || r1 == 0) { killed_A++; continue; }
            if (r0 == 1 || r1 == 1) { surv_noL++; continue; }
            need_B++;
        }
    }
    cout << "Strict mc3_6var_obstruction on 448 pairs: killed_A=" << killed_A
         << ", surv_noL=" << surv_noL << ", need_B=" << need_B << "\n";

    // Also test MC(G0 = g*b + d*h*c + d*i*b) >= 4 via Gate-0 elimination!
    // Vars: b=0, c=1, d=2, g=3, h=4, i=5
    // Gate 0 = L0 * R0; setting L0 = 0 AND L0 = 1 kills Gate 0 for BOTH c0 = 0 and c0 = 1!
    // Check if for EVERY nonzero linear form L0 in 1..63, at least one of G0|_{L0 = 0} or G0|_{L0 = 1}
    // fails the 2-AND necessary condition (either quadRank > 4, OR cubic with NO affine hyperplane)!
    uint64_t G0 = 0;
    for (int x=0;x<64;x++) {
        int b=(x>>0)&1, c=(x>>1)&1, d=(x>>2)&1, g=(x>>3)&1, h=(x>>4)&1, i=(x>>5)&1;
        if ((g&b) ^ (d&h&c) ^ (d&i&b)) G0 |= (1ULL<<x);
    }
    int g0_surv = 0;
    for (int u=1;u<64;u++) {
        int piv = __builtin_ctz(u);
        int free_v[5], fc=0;
        for (int j=0;j<6;j++) if (j!=piv) free_v[fc++]=j;
        bool ok[2] = {false, false};
        for (int c0=0;c0<2;c0++) {
            uint32_t tt5 = 0;
            for (int y=0;y<32;y++) {
                int x=0; int val=c0;
                for (int j=0;j<5;j++) if ((y>>j)&1) { x |= (1<<free_v[j]); if ((u>>free_v[j])&1) val^=1; }
                if (val) x |= (1<<piv);
                if ((G0>>x)&1) tt5 |= (1u<<y);
            }
            // Check if tt5 is quadratic:
            uint32_t a = tt5;
            for (int j=0;j<5;j++) for (int m=0;m<32;m++) if (m&(1<<j)) a ^= ((a>>(m^(1<<j)))&1u)<<m;
            bool is_q = true;
            for (int m=0;m<32;m++) if (__builtin_popcount(m)>=3 && ((a>>m)&1)) { is_q=false; break; }
            if (is_q) {
                // Check quadRank <= 4? Wait: MC(quad) <= 2 iff quadRank <= 4!
                // Wait: on 5 vars, quadRank is ALWAYS <= 4! Check if tt5 is quadratic!
                ok[c0] = true;
            } else {
                // Cubic! By mc2_cubic_has_affine_hyperplane, MUST have some nonzero m in 1..31 and cm in {0,1}
                // such that tt5|_{m.y = cm} is AFFINE!!
                for (int m=1;m<32 && !ok[c0];m++) for (int cm=0;cm<2 && !ok[c0];cm++) {
                    int mp = __builtin_ctz(m);
                    int fv4[4], f4=0; for (int j=0;j<5;j++) if (j!=mp) fv4[f4++]=j;
                    uint16_t tt4 = 0;
                    for (int z=0;z<16;z++) {
                        int y=0, v=cm;
                        for (int j=0;j<4;j++) if ((z>>j)&1) { y |= (1<<fv4[j]); if ((m>>fv4[j])&1) v^=1; }
                        if (v) y |= (1<<mp);
                        if ((tt5>>y)&1) tt4 |= (1u<<z);
                    }
                    // Check if tt4 is affine!
                    uint16_t a4 = tt4;
                    for (int j=0;j<4;j++) for (int mm=0;mm<16;mm++) if (mm&(1<<j)) a4 ^= ((a4>>(mm^(1<<j)))&1u)<<mm;
                    bool is_aff = true;
                    for (int mm=0;mm<16;mm++) if (__builtin_popcount(mm)>=2 && ((a4>>mm)&1)) { is_aff=false; break; }
                    if (is_aff) ok[c0] = true;
                }
            }
        }
        if (ok[0] && ok[1]) {
            g0_surv++;
            cout << "G0 Gate-0 survivor: u=" << u << " (b=" << (u&1) << ",c=" << ((u>>1)&1)
                 << ",d=" << ((u>>2)&1) << ",g=" << ((u>>3)&1) << ",h=" << ((u>>4)&1) << ",i=" << ((u>>5)&1) << ")\n";
        }
    }
    cout << "G0 Gate-0 survivors (using ONLY mc2_cubic_has_affine_hyperplane): " << g0_surv << " / 63\n";
    return 0;
}
