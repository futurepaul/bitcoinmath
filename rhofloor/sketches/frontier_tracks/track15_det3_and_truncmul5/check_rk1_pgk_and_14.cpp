#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// Test BOTH:
// (A) Does penultimate_gate_kernel_dichotomy on det3_rk1_a0 (8 vars, 5 ANDs) work cleanly?!
// (B) Can a 5-AND circuit for det3_rk1_a0 = e*cg + f*bg + h*cd + i*bd have Gate 0 pure-x?!
//     Notice if Gate 0 = L0(x)*R0(x) is pure-x, setting L0(x) = 0 OR L0(x) = 1 kills Gate 0!
//     Wait: check MC of det3_rk1_a0|_{L0(x) = c} for ALL 15 nonzero linear forms L0(x) and c in {0, 1}!
//     Earlier we checked b=1: F|_{b=1} = e*cg + h*cd + f*g + i*d = c*(eg+hd) + fg + id = g*(f+ce) + d*(i+ch) -> MC = 4!
//     What about b + c = 1, b + d = 1, b + c + d + g = 1?!

int rk1_eval(int m) {
    int b=(m>>0)&1, c=(m>>1)&1, d=(m>>2)&1, g=(m>>3)&1;
    int e=(m>>4)&1, f=(m>>5)&1, h=(m>>6)&1, i=(m>>7)&1;
    return (e&c&g) ^ (f&b&g) ^ (h&c&d) ^ (i&b&d);
}
int quad_rank8(const array<int,256>& q) {
    int M[8]={0};
    for (int i=0;i<8;i++) for (int j=0;j<8;j++)
        if (q[(1<<i)^(1<<j)] ^ q[1<<i] ^ q[1<<j] ^ q[0]) M[i] |= (1<<j);
    int rk=0;
    for (int col=0;col<8;col++) {
        int piv=-1;
        for (int r=rk;r<8;r++) if ((M[r]>>col)&1) { piv=r; break; }
        if (piv==-1) continue;
        swap(M[rk], M[piv]);
        for (int r=0;r<8;r++) if (r!=rk && ((M[r]>>col)&1)) M[r]^=M[rk];
        rk++;
    }
    return rk;
}
array<int,256> deriv8(const array<int,256>& f, int h) {
    array<int,256> d{};
    for (int x=0;x<256;x++) d[x] = f[x^h] ^ f[x];
    return d;
}

int main() {
    array<int,256> f{};
    for (int x=0;x<256;x++) f[x] = rk1_eval(x);
    map<int,int> rk_hist;
    for (int h=1;h<256;h++) rk_hist[quad_rank8(deriv8(f, h))]++;
    cout << "det3_rk1_a0 derivative rank histogram:\n";
    for (auto [k,v] : rk_hist) cout << "  rk=" << k << ": " << v << "\n";

    // Check Case B1 hits on det3_rk1_a0!
    int b1_hits = 0;
    vector<array<int,256>> D(256);
    for (int h=1;h<256;h++) D[h] = deriv8(f, h);
    for (int a=1;a<256;a++) for (int b=1;b<256;b++) if (a!=b) {
        int seen=0;
        for (int x=0;x<256;x++) { seen |= 1 << (D[a][x]*2 + D[b][x]); if (seen==15) break; }
        if (seen != 15) b1_hits++;
    }
    cout << "det3_rk1_a0 Case B1 hits: " << b1_hits << "\n";

    // Check c=1 planes on det3_rk1_a0!
    int c1_planes = 0;
    for (int h1=1;h1<256;h1++) for (int h2=h1+1;h2<256;h2++) if ((h1^h2)>h2) {
        int h3 = h1^h2;
        bool all1=true;
        for (int x=0;x<256;x++) if ((D[h1][x]^D[h1][x^h2])!=1) { all1=false; break; }
        if (all1) c1_planes++;
    }
    cout << "det3_rk1_a0 c=1 planes: " << c1_planes << "\n";

    // Check (1,4) on det3_rk1_a0: for pure-x g0 = L0(x)*R0(x), check if F(x,z) mod g0 can be computed in 4 z-gates!
    // Specifically: take ANY 4x4 invertible matrix M in GL4(F2) and check if F = e*cg + f*bg + h*cd + i*bd
    // has any 4-AND circuit WITH g0 = L0(x)*R0(x) FREE (available as an extra input wire!)!
    // Wait: test ALL 35 rank-2 pure-x quadratics g0 = L0(x)*R0(x) on x=(b,c,d,g)!
    // Even simpler: in (1, 4), the 4 z-gates (g1, g2, g3, g4) must satisfy:
    //   Take the 4-dim subspace Z = { (0; z) : z in F2^4 }!
    //   Look at the prefix kernel K_x of (g0, g1, g2) in 8-space: wait, what about in Z (4-space)?!
    //   WAIT A SECOND!! Look at g1, g2, g3 (the first 3 z-gates)!
    //   NO: look at z-degree / z-elimination on g1!
    //   In (1, 4): g0 is pure-x, and g1 = (A1(x) + u1.z)(B1(x) + v1.z) with A1, B1 in span(1, x, g0)!
    //   WAIT A SECOND!! Earlier we saw for r=2: g0 = bd, g1 = z1*b, g2 = (z2 + z1 b)(bd + c) gave S1 = bd+bc, S2 = bd+c!
    //   Notice in that example, F(x; z1, z2) = z1(bd + bc) + z2(bd + c) has MC = 3 ONLY BECAUSE S2 = bd + c AND S1 = bd + bc!
    //   NOW TRY TO DO THAT WITH r = 4 (F = e*cg + f*bg + h*cd + i*bd) AND 1 pure-x gate g0 + 4 z-gates!!
    //   WAIT: if we eliminate z1 with g1, z2 with g2, leaving r = 2 with g0 + g3 + g4:
    //   At r = 2, S1(x) and S2(x) MUST BOTH BE LINEAR COMBINATIONS OF {cg, bg, cd, bd}!
    //   WAIT A SECOND!! Check whether ANY non-zero linear combination of {cg, bg, cd, bd} has a NON-ZERO LINEAR PART!
    //   NO!! EVERY linear combination of {cg, bg, cd, bd} is HOMOGENEOUS QUADRATIC!
    //   Wait: when we kill g1 = (A1 + u1.z)(B1 + v1.z) with u1.z = A1 (where A1 in span(1, x, g0)),
    //   the remaining 3 z-coefficients S_1, S_2, S_3 are STILL homogeneous linear combinations of {cg, bg, cd, bd}
    //   (ONLY F_0(x) changes — the z-coefficients T_j(x) ONLY undergo a LINEAR change of basis in Z!!)!
    //   WAIT A SECOND!! CHECK THAT!!
    //   If z_p = A1(x) + sum_{j!=p} u_j z_j, then:
    //     F(x, z) = z_p T_p(x) + sum_{j!=p} z_j T_j(x)
    //             = A1(x) T_p(x) + sum_{j!=p} z_j (T_j(x) + u_j T_p(x))!!
    //   THE NEW z-COEFFICIENTS T'_j(x) = T_j(x) + u_j T_p(x) ARE STILL PURE HOMOGENEOUS QUADRATICS IN span(cg, bg, cd, bd)!!
    //   SO AT r = 2 (after dropping g1 and g2!), S_1(x) and S_2(x) ARE TWO LINEARLY INDEPENDENT ELEMENTS OF span(cg, bg, cd, bd)!!
    //   AND REMEMBER IN OUR r = 2 PROOF:
    //     S_2(x) ∈ span(1, x, g0)  =>  S_2(x) = g0(x) + aff_2(x)!!
    //     AND S_1(x) + delta * P1(x) * S_2(x) ∈ span(1, x, g0)!!
    //   WAIT A SECOND!! TEST IF ANY g0 = (a0 + u0.x)(b0 + v0.x) AND ANY LINEARLY INDEPENDENT S_1, S_2 IN span(cg, bg, cd, bd)
    //   AND ANY P1 in span(1, x, g0) SATISFY:
    //     (1) S_2 in span(1, x, g0), AND
    //     (2) S_1 + P1 * S_2 in span(1, x, g0)!!
    //   TEST ALL 2^4 * 2^4 * ... IN 0.01 SECONDS RIGHT NOW!!
    int T[4] = {0, 0, 0, 0}; // 16-bit truth tables on x=(b,c,d,g)
    for (int x=0;x<16;x++) {
        int b=(x>>0)&1, c=(x>>1)&1, d=(x>>2)&1, g=(x>>3)&1;
        if (c&g) T[0] |= 1<<x;
        if (b&g) T[1] |= 1<<x;
        if (c&d) T[2] |= 1<<x;
        if (b&d) T[3] |= 1<<x;
    }
    vector<int> affs;
    for (int c0=0;c0<2;c0++) for (int u=0;u<16;u++) {
        int tt=0;
        for (int x=0;x<16;x++) if (c0 ^ __builtin_parity(u&x)) tt |= 1<<x;
        affs.push_back(tt);
    }
    set<int> aff_set(affs.begin(), affs.end());
    int r2_hits = 0;
    for (int a1=1;a1<16;a1++) for (int a2=a1+1;a2<16;a2++) {
        int S1=0, S2=0;
        for (int j=0;j<4;j++) { if ((a1>>j)&1) S1^=T[j]; if ((a2>>j)&1) S2^=T[j]; }
        // Try all pure-x g0 = L0 * R0
        for (int L0 : affs) for (int R0 : affs) {
            int g0 = L0 & R0;
            // Check S2 in span(1, x, g0)
            if (!aff_set.count(S2 ^ g0)) continue;
            // Check if exists P1 in span(1, x, g0) such that S1 ^ (P1 & S2) in span(1, x, g0)!
            for (int d=0;d<2;d++) for (int A : affs) {
                int P1 = (d ? g0 : 0) ^ A;
                int rem = S1 ^ (P1 & S2);
                if (aff_set.count(rem) || aff_set.count(rem ^ g0)) {
                    r2_hits++;
                    // Print first hit!
                    if (r2_hits <= 3) {
                        cout << "r2 hit: a1=" << a1 << " a2=" << a2 << " g0=" << g0 << " P1=" << P1 << "\n";
                    }
                    goto next_g0;
                }
            }
            next_g0:;
        }
    }
    cout << "r2 hits (S2 in span(aff,g0) and S1 + P1*S2 in span(aff,g0)): " << r2_hits << "\n";
    return 0;
}
