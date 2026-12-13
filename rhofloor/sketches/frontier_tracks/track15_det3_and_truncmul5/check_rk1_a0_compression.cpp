#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// On 6 vars (0..5), evaluate cubic F as 64-bit truth table
// Check MC <= 3 obstruction on 6 vars with dim L = 0!
int quad_rank6(uint64_t q) {
    int M[6]={0};
    for (int i=0;i<6;i++) for (int j=0;j<6;j++) {
        int v = ((q>>((1<<i)^(1<<j)))^ (q>>(1<<i)) ^ (q>>(1<<j)) ^ q) & 1;
        if (v) M[i] |= (1<<j);
    }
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

// Check if 6-var cubic f is affine-equivalent to a function with MC <= 3
// Specifically: check necessary conditions of last_gate_kernel_2plane + mc3_6var_obstruction!
// Condition for MC <= 3 on 6 vars with linStruct f = {0}:
//   There exists a 2-plane P = {0, h1, h2, h1^h2} with D_{h1} D_{h2} f = 1 such that:
//   EITHER (all 3 gates quadratic):
//     qMC(D_{h1} f, D_{h2} f) <= 2 AND f + (D_{h1}+c1)(D_{h2}+c2) is in span of those 2 wedges (+ affine)!
//     Wait: even simpler necessary condition!
//     In ANY 3-AND circuit for f on 6 vars with linStruct f = {0}:
//     Let K = ker(L1, R1, L2, R2) (dim >= 2), pick 2-plane P = {0, h1, h2, h1^h2} in K.
//     Then g1, g2 are P-invariant, so D_{h1} g3 = (u3.h1) R3 + (v3.h1) L3 + (u3.h1)(v3.h1) (wait: L3, R3 depend on g1, g2!).
//     Wait: D_{h1} D_{h2} f = 1 forces (u3.h1, v3.h1) and (u3.h2, v3.h2) to span F2^2, so changing basis of P gives:
//     D_{h1} f = R3 + c1, D_{h2} f = L3 + c2, and f = (D_{h1} f + c1)(D_{h2} f + c2) + Q_prefix,
//     where R3, L3, Q_prefix are ALL in span(1, x, g1, g2)!!
//     SO:
//     (A) D_{h1} D_{h2} f === 1!
//     (B) Both D_{h1} f and D_{h2} f are in span(1, x, g1, g2) (where g1, g2 are 2 gates, P-inv):
//         - If g1, g2 are BOTH quadratic: D_{h1} f, D_{h2} f, D_{h1+h2} f all have polarMat in span(W1, W2),
//           so rk(D_{h1}), rk(D_{h2}), rk(D_{h1+h2}) <= 4, AND at least one of the 3 has rk <= 2!
//           (Because 3 nonzero elements in a 2-dim space spanned by W1, W2 must hit W1 or W2 or W1+W2!)
//           Wait: if ALL THREE have rk >= 4, then span(D_{h1}, D_{h2}) CANNOT lie in span(W1, W2) (since W1, W2 have rk <= 2,
//           any 2-dim subspace of span(W1, W2) IS span(W1, W2) itself, which contains W1 of rk <= 2!!).
//         - What if g2 is CUBIC (uses g1)? Then g1 is quadratic (rk <= 2), g2 = (g1 + l2)(a2) (cubic? Wait: D_{h1} f, D_{h2} f are QUADRATIC!).
//           Wait: if g2 is genuinely cubic (deg 3), then any linear combination of {1, x, g1, g2} that is QUADRATIC
//           CANNOT use g2! So BOTH D_{h1} f and D_{h2} f lie in span(1, x, g1), so BOTH have rk <= 2 AND polarMat(D_{h1}) = polarMat(D_{h2}) or 0!
//     WAIT A SECOND!! STOP EVERYTHING!!
//     IS THAT TRUE FOR EVERY 6-VAR CUBIC WITH linStruct = {0}?!
//     LET'S CHECK THAT!
//     Suppose f is a 6-var cubic with linStruct(f) = {0} and MC(f) <= 3!
//     Then by prefix kernel (n=6, s=2), dim K >= 6 - 4 = 2, so K contains a 2-plane P = {0, h1, h2, h1^h2}
//     on which g1 and g2 are P-invariant!
//     Since linStruct(f) = {0}, g3 MUST depend on both h1 and h2 independently (else some h in P\{0} has D_h f affine -> h in linStruct!),
//     so D_{h1} D_{h2} f === 1 (const 1)!
//     And after basis change of P:
//       D_{h1} f = R3 + c1  in  span(1, x, g1, g2),
//       D_{h2} f = L3 + c2  in  span(1, x, g1, g2),
//       f + (D_{h1} f + c1)(D_{h2} f + c2)  in  span(1, x, g1, g2)!!
//     Now split into TWO cases for g2:
//       Case 1: g2 is quadratic (`IsQuad g2`). Then g1, g2 have polar ranks <= 2.
//         Wait: BOTH polarMat(D_{h1} f) and polarMat(D_{h2} f) lie in span(polarMat g1, polarMat g2)!
//         Therefore, AT LEAST ONE of {D_{h1} f, D_{h2} f, D_{h1^h2} f} has polar rank <= 2!
//         (Wait: even stronger: rk(D_{h1}), rk(D_{h2}), rk(D_{h1^h2}) <= 4, AND min of the 3 is <= 2,
//          AND if g1, g2 are both quadratic, then Q_prefix = f + (D_{h1}+c1)(D_{h2}+c2) is QUADRATIC!!)
//       Case 2: g2 is NOT quadratic (deg 3). Since D_{h1} f and D_{h2} f are QUADRATIC (f is cubic!),
//         NEITHER D_{h1} f nor D_{h2} f can have a nonzero g2-coefficient!
//         So BOTH D_{h1} f and D_{h2} f lie in span(1, x, g1)!
//         Therefore, polarMat(D_{h1} f), polarMat(D_{h2} f) are BOTH in {0, polarMat g1},
//         so AT LEAST ONE of {D_{h1} f, D_{h2} f, D_{h1^h2} f} has polarMat = 0 (i.e. IS AFFINE, contradicting linStruct = {0}!!)!
//     WAIT A SECOND!! DID WE JUST PROVE CASE 2 IS COMPLETELY IMPOSSIBLE?!
//     CHECK: If D_{h1} f = a1*g1 + aff1 and D_{h2} f = a2*g1 + aff2:
//       - If a1 = 0: D_{h1} f is affine -> h1 in linStruct(f), CONTRADICTION!
//       - If a2 = 0: D_{h2} f is affine -> h2 in linStruct(f), CONTRADICTION!
//       - If a1 = a2 = 1: D_{h1+h2} f = D_{h1} f + D_{h2} f + 1 = aff1 + aff2 + 1 IS AFFINE -> h1+h2 in linStruct(f), CONTRADICTION!!
//     OH!! MY!! GOD!!
//     FOR ANY 6-VAR CUBIC f WITH linStruct(f) = {0}:
//       MC(f) <= 3  IMPLIES  THERE EXISTS A 2-PLANE P = {0, h1, h2, h1^h2} WITH:
//         (1) D_{h1} D_{h2} f === 1,
//         (2) min(rk(D_{h1} f), rk(D_{h2} f), rk(D_{h1^h2} f)) <= 2  (in fact, polarMat(D_{h1}), polarMat(D_{h2}) are in span of TWO rank-2 wedges!),
//         (3) ∃ c1, c2 ∈ F2 such that f + (D_{h1} f + c1)(D_{h2} f + c2) IS QUADRATIC!!

bool has_deg3_le(uint64_t f) {
    // Möbius transform to ANF
    uint64_t a = f;
    for (int i=0;i<6;i++) for (int m=0;m<64;m++) if (m&(1<<i)) a ^= ((a>>(m^(1<<i)))&1ULL)<<m;
    for (int m=0;m<64;m++) if (__builtin_popcount(m) >= 3 && ((a>>m)&1)) return false;
    return true;
}

bool passes_mc3_necessary(uint64_t f) {
    // Check if linStruct(f) != {0}
    for (int h=1;h<64;h++) {
        uint64_t d = deriv6(f, h);
        if (quad_rank6(d) == 0) return true; // has linear structure!
    }
    // Check all 2-planes with D_{h1} D_{h2} f === 1
    for (int h1=1;h1<64;h1++) {
        uint64_t d1 = deriv6(f, h1);
        int r1 = quad_rank6(d1);
        for (int h2=h1+1;h2<64;h2++) {
            int h3 = h1^h2;
            if (h3 < h2) continue;
            uint64_t d12 = deriv6(d1, h2);
            if (d12 != ~0ULL) continue;
            uint64_t d2 = deriv6(f, h2);
            uint64_t d3 = deriv6(f, h3);
            int r2 = quad_rank6(d2), r3 = quad_rank6(d3);
            if (min({r1, r2, r3}) > 2) continue;
            if (max({r1, r2, r3}) > 4) continue;
            // Check if for some c1, c2 in {0,1}, f + (d1+c1)(d2+c2) is quadratic!
            for (int c1=0;c1<2;c1++) for (int c2=0;c2<2;c2++) {
                uint64_t p1 = c1 ? ~d1 : d1;
                uint64_t p2 = c2 ? ~d2 : d2;
                uint64_t q = f ^ (p1 & p2);
                if (has_deg3_le(q)) return true;
            }
        }
    }
    return false;
}

int main() {
    // Build the 448 pairs (F''_0, F''_1) for det3_rk1_a0 after Type 1 / Type 2 + shear!
    // Vars of F' (7 vars): b=0, c=1, d=2, g=3, f=4, h=5, i=6
    // Type 1: F'(eps1) = eps1*c*g + f*b*g + h*c*d + i*b*d
    // Type 2: F'(eps1) = eps1*c*g + f*b*g + h*c*d + i*(b*d + c*g)
    auto eval7 = [](int type, int eps1, int x7) -> int {
        int b=(x7>>0)&1, c=(x7>>1)&1, d=(x7>>2)&1, g=(x7>>3)&1;
        int f=(x7>>4)&1, h=(x7>>5)&1, i=(x7>>6)&1;
        int res = (eps1 & c & g) ^ (f & b & g) ^ (h & c & d) ^ (i & b & d);
        if (type == 2) res ^= (i & c & g);
        return res;
    };
    int total = 0, both_pass = 0;
    int both_pass_no_quad_check = 0;
    for (int type=1; type<=2; type++) {
        for (int eps1=0; eps1<2; eps1++) {
            for (int u2=1; u2<8; u2++) {
                // Pick pivot bit p in {0,1,2} of u2 (which of f,h,i to eliminate)
                int p = (u2&1) ? 0 : ((u2&2) ? 1 : 2);
                vector<int> rem;
                for (int j=0;j<3;j++) if (j!=p) rem.push_back(j);
                for (int lam=0; lam<16; lam++) {
                    total++;
                    uint64_t tt[2] = {0, 0};
                    for (int c2=0; c2<2; c2++) {
                        for (int x6=0; x6<64; x6++) {
                            int x4 = x6 & 15;
                            int zrem[2] = {(x6>>4)&1, (x6>>5)&1};
                            int z[3] = {0,0,0};
                            z[rem[0]] = zrem[0];
                            z[rem[1]] = zrem[1];
                            int val = c2 ^ (__builtin_parity(lam & x4));
                            for (int j=0;j<2;j++) if ((u2>>rem[j])&1) val ^= zrem[j];
                            z[p] = val;
                            int x7 = x4 | (z[0]<<4) | (z[1]<<5) | (z[2]<<6);
                            if (eval7(type, eps1, x7)) tt[c2] |= (1ULL << x6);
                        }
                    }
                    bool ok0 = passes_mc3_necessary(tt[0]);
                    bool ok1 = passes_mc3_necessary(tt[1]);
                    if (ok0 && ok1) both_pass++;
                }
            }
        }
    }
    cout << "Total 448 pairs checked with PURE ALL-QUAD mc3 obstruction: " << both_pass << " / " << total << " survive!\n";
    return 0;
}
