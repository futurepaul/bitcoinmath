#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// AUDIT the colliding (¬IsQuad g1, ¬IsQuad g2, IsQuad(g1+g2)) corner on det3_rk2_a1!
// Specifically:
//   g0 = u0 * v0 (P-invariant rank-2 wedge)
//   g1 = m1 * g0 + l1 * m1 (P-invariant, m1 not in span(1, u0, v0))
//   g2 = m2 * g0 + l2 * m2 (P-invariant, m2 = m1 + w where w in span(1, u0, v0))
//   Then g1 + g2 = c' * g0 + l1 * m1 + l2 * (m1 + w)
//                = c' * u0 * v0 + (l1 + l2) * m1 + l2 * w!
//
// Audit 1: Micro-corner #2 on the TWO c=1 plane orbits of rk2_1:
//   Orbit A: (47, 219, 244), ha = 244 (rk = 4), P = {0, 47, 219, 244}
//   Orbit B: (48, 68, 116), ha = 48 (rk = 4), P = {0, 48, 68, 116} (note 48, 68, 116 are symmetric? Check ALL 3!)
//   Check EVERY P-inv u0, v0, m1 (actually g0 = u0*v0, m1 in P^perp) such that
//   f + m1 * (u0 * v0) agrees with a quadratic on {D_ha f = c} (WITHOUT EVEN restricting g0 to split D_ha f!!)!
//
// Audit 2: Case A on the TWO (2,4,4) e_i planes (4, 128) and (48, 128) of rk2_1:
//   Here g0 = bd (unique rk-2 in span(D_h2, bd)), so u0 = b, v0 = d!
//   g1 = m1 * bd + l1 * m1, g2 = m2 * bd + l2 * m2 where m1, l1, l2 in P^perp and m2 = m1 + w (w in span(1, b, d))
//   such that polarMat(g1 + g2) = polarMat(D_h2) (or + bd)!
//   Check if f = Q0 + L3 R3 + L4 R4 with Q0, L3, R3, L4, R4 in span(aff, bd, g1, g2) is EVER possible!

using Mat3 = array<array<int,3>,3>;
int det3_mat(const Mat3& A) {
    return (A[0][0]&(A[1][1]&A[2][2] ^ A[1][2]&A[2][1]))
         ^ (A[0][1]&(A[1][0]&A[2][2] ^ A[1][2]&A[2][0]))
         ^ (A[0][2]&(A[1][0]&A[2][1] ^ A[1][1]&A[2][0]));
}
int rk2_1_eval(int m) {
    Mat3 A{};
    A[0][0]=(m>>0)&1; A[0][1]=(m>>1)&1; A[0][2]=(m>>2)&1;
    A[1][0]=(m>>3)&1; A[1][1]=A[0][0]^1; A[1][2]=(m>>4)&1;
    A[2][0]=(m>>5)&1; A[2][1]=(m>>6)&1; A[2][2]=(m>>7)&1;
    return det3_mat(A);
}

int gf2_rank8(const uint8_t M[8]) {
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

int main() {
    int f[256];
    for (int x=0;x<256;x++) f[x] = rk2_1_eval(x);
    int deriv[256][256];
    uint8_t PM[256][8];
    for (int h=1;h<256;h++) {
        for (int x=0;x<256;x++) deriv[h][x] = f[x^h]^f[x];
        memset(PM[h], 0, 8);
        for (int i=0;i<8;i++) for (int j=i+1;j<8;j++)
            if (deriv[h][0]^deriv[h][1<<i]^deriv[h][1<<j]^deriv[h][(1<<i)|(1<<j)]) {
                PM[h][i]|=(1u<<j); PM[h][j]|=(1u<<i);
            }
    }

    vector<int> mons;
    for (int m=0;m<256;m++) if (__builtin_popcount(m) <= 2) mons.push_back(m);
    uint64_t xrow[256];
    for (int x=0;x<256;x++) {
        uint64_t r=0;
        for (int j=0;j<37;j++) if ((x & mons[j]) == mons[j]) r |= (1ULL << j);
        xrow[x] = r;
    }

    auto quad_consistent = [&](const vector<int>& pts, const int val[256]) -> bool {
        vector<uint64_t> basis;
        for (int x : pts) {
            uint64_t row = xrow[x] | ((uint64_t)val[x] << 37);
            for (uint64_t b : basis) {
                int pb = 63 - __builtin_clzll(b & ((1ULL << 37) - 1));
                if ((row >> pb) & 1) row ^= b;
            }
            if ((row & ((1ULL << 37) - 1)) == 0) {
                if ((row >> 37) & 1) return false;
            } else basis.push_back(row);
        }
        return true;
    };

    // === AUDIT 1: Colliding Micro-corner #2 on (47,219,244) and (48,68,116) ===
    // Check ALL P-inv m1, u0, v0 (WITHOUT assuming rk(D_ha + u0*v0) == 2!!):
    // First filter m1: on {m1 = 0} AND {m1 = 1} inside {D_ha = c}, f must be quadratic!
    // Wait: if f + m1 * (u0 * v0) is quadratic on {D_ha = c}, then on {D_ha = c, m1 = 0} f is quadratic,
    // AND on {D_ha = c, m1 = 1}, f + u0 * v0 is quadratic -> f IS QUADRATIC ON BOTH {D_ha = c, m1 = 0} AND {D_ha = c, m1 = 1}!!
    // WAIT A SECOND! Even without u0, v0, let's check ALL m1 in P^perp for BOTH {m1=0} and {m1=1} quadratic,
    // AND for every surviving m1, check ALL 651 P-inv wedges u0*v0!!
    cout << "=== AUDIT 1: Unrestricted P-inv f + m1*(u0*v0) = quad on {D_ha = c} ===\n";
    vector<tuple<int,int,int>> planes = {
        {47, 219, 244},
        {48, 68, 116},
        {68, 116, 48},
        {116, 48, 68}
    };
    for (auto [h1, h2, ha] : planes) {
        vector<int> perp;
        for (int u=1;u<256;u++)
            if (__builtin_parity(u&h1)==0 && __builtin_parity(u&h2)==0) perp.push_back(u);
        for (int c=0;c<2;c++) {
            vector<int> pts;
            for (int x=0;x<256;x++) if (deriv[ha][x]==c) pts.push_back(x);
            int m1_surv = 0, full_hits = 0;
            for (int m1 : perp) {
                vector<int> p0, p1;
                for (int x : pts) {
                    if (__builtin_parity(m1 & x) == 0) p0.push_back(x);
                    else p1.push_back(x);
                }
                if (!quad_consistent(p0, f) || !quad_consistent(p1, f)) continue;
                m1_surv++;
                // Check ALL 651 P-inv wedges u0 * v0!!
                for (size_t a=0;a<perp.size();a++) for (size_t b=a+1;b<perp.size();b++) {
                    int u0 = perp[a], v0 = perp[b];
                    if ((u0^v0) < v0) continue;
                    int val[256];
                    for (int x : pts) {
                        int g = __builtin_parity(m1&x) & __builtin_parity(u0&x) & __builtin_parity(v0&x);
                        val[x] = f[x] ^ g;
                    }
                    if (quad_consistent(pts, val)) {
                        full_hits++;
                        cout << "  HIT! plane("<<h1<<","<<h2<<") ha="<<ha<<" c="<<c
                             <<" m1="<<m1<<" u0="<<u0<<" v0="<<v0<<"\n";
                    }
                }
            }
            cout << "  plane("<<h1<<","<<h2<<") ha="<<ha<<" c="<<c
                 << ": m1_surv=" << m1_surv << " full_hits(ALL 651 wedges!)=" << full_hits << "\n";
        }
    }

    // === AUDIT 2: Colliding Case A on (4, 128) and (48, 128) ===
    // Here g0 = bd (b=bit 1, d=bit 3).
    // g1 = m1*bd + l1*m1, g2 = (m1+w)*bd + l2*(m1+w), w in {0, 2, 8, 10} (span(b,d), plus const c_w in {0,1}!).
    // Wait: g1 + g2 = c'*bd + (l1+l2)*m1 + l2*w!
    // Check which (m1, l1, l2, w) in P^perp have polarMat(g1 + g2) in {PM[h2], PM[h2] ^ PM[128]}!
    cout << "\n=== AUDIT 2: Colliding Case A on (4, 128) and (48, 128) ===\n";
    for (int h2 : {4, 48}) {
        int h1 = 128;
        vector<int> perp;
        for (int u=1;u<256;u++)
            if (__builtin_parity(u&h1)==0 && __builtin_parity(u&h2)==0) perp.push_back(u);
        int match_cnt = 0, caseA_surv = 0;
        // Wait: polarMat(g1 + g2) = c'*(b^d) + (l1+l2)^m1 + l2^w!
        // Notice: polarMat(g1+g2) + (l1+l2)^m1 + l2^w = c'*(b^d)!!
        // Even simpler: check on {b=0, d=0} (6 vars a,c,f,g,h,i -> restrict to b=d=0):
        // WAIT A SECOND!! On {b=0, d=0}:
        //   g0 = bd = 0!
        //   w = alpha*b + beta*d = 0!
        //   g1 = l1 * m1 (QUADRATIC!), g2 = l2 * m1 (QUADRATIC! Wait: if w has const 1, g2 = l2*(m1+1) = l2*m1 + l2!)
        //   SO ON {b=0, d=0}, g0 = 0, g1 = l1*m1, g2 = l2*m1 (+ aff), ALL THREE GATES ARE QUADRATIC
        //   AND DIVISIBLE BY THE *SAME* LINEAR FORM m1!!
        //   WAIT A SECOND!! STOP EVERYTHING!!
        //   ON {b=0, d=0, m1=0} (codim 3!):
        //     g0 = 0, g1 = 0, g2 = 0 (mod aff)!!
        //     SO ALL 3 PREFIX GATES ARE AFFINE ON {b=0, d=0, m1=0}!!
        //     SO IN CASE A, f IS QUADRATIC ON {b=0, d=0, m1=0}!!
        //   LET'S CHECK IF f IS QUADRATIC ON {b=0, d=0, m1=0} FOR ANY m1 IN P^perp!!
        //   Wait: what is f|_{b=0, d=0}?!
        //     det3_rk2_a1|_{b=0, d=0} = a*(f*h) + c*((a+1)*g) = a*(fh + cg) + cg!!
        //     Let's check ALL m1 in P^perp: for WHICH m1 is a*(fh + cg) quadratic on {m1 = 0}?!
        //     ONLY m1 = a (bit 0)!! (Because a*(fh + cg) has deg 3, and on {m1 = 0} it drops to deg <= 2 ONLY IF
        //     m1 divides a*(fh + cg), i.e. m1 = a!!)!
        //   AND FOR m1 = a: check ALL (l1, l2, w) whether polarMat(g1+g2) can equal PM[h2] or PM[h2]^bd!!
        for (int m1 : perp) {
            // Check if a*(fh+cg) is quadratic on {b=0, d=0, m1=0} (also check {m1=1} for m1+1!)
            vector<int> pts0, pts1;
            for (int x=0;x<256;x++) {
                if (((x>>1)&1)==0 && ((x>>3)&1)==0) {
                    if (__builtin_parity(m1&x)==0) pts0.push_back(x);
                    else pts1.push_back(x);
                }
            }
            if (!quad_consistent(pts0, f) && !quad_consistent(pts1, f)) continue;
            cout << "  h2=" << h2 << " surviving m1 on {b=0,d=0}: m1=" << m1
                 << " (m1=0 quad:" << quad_consistent(pts0,f) << " m1=1 quad:" << quad_consistent(pts1,f) << ")\n";
            // For this m1, check if ANY l1, l2 in perp, w in {0, 2, 8, 10} matches PM[h2] or PM[h2]^PM[128]!
            for (int w : {0, 2, 8, 10}) {
                for (int l1 : perp) for (int l2 : perp) {
                    uint8_t M[8]={};
                    auto add_w = [&](int p, int q) {
                        for (int i=0;i<8;i++) {
                            if ((p>>i)&1) M[i] ^= q;
                            if ((q>>i)&1) M[i] ^= p;
                            M[i] &= ~(1u<<i);
                        }
                    };
                    add_w(l1^l2, m1);
                    add_w(l2, w);
                    bool eq1=true, eq2=true;
                    for (int i=0;i<8;i++) {
                        if (M[i] != PM[h2][i]) eq1=false;
                        if (M[i] != (PM[h2][i] ^ PM[128][i])) eq2=false;
                    }
                    if (eq1 || eq2) {
                        match_cnt++;
                        cout << "    MATCH PM! m1="<<m1<<" w="<<w<<" l1="<<l1<<" l2="<<l2<<"\n";
                    }
                }
            }
        }
        cout << "  h2=" << h2 << " total colliding PM matches: " << match_cnt << "\n";
    }
    return 0;
}
