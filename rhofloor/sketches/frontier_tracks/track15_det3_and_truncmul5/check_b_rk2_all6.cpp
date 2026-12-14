#include <bits/stdc++.h>
using namespace std;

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

// Test if a 6-var cubic f (uint64_t tt) has MC >= 4 via our upgraded mc3_6var_obstruction!
// AND test if f = L4'*R4' + Q0 with h2-inv P3 (D_{h2} R4' = 1) is possible!
// Wait: in Case p1=0, we have a 6-var cubic f = det3_rk2_a1|_{ell=0} (NO i!)
// AND f = L4' * R4' + Q0 where L4', R4', Q0 in wireSpan P3 3, P3 is h2-inv, D_{h2} R4' = 1!
// Let's check for EACH h2 (with (h2)_b, (h2)_d matching ell!):
//   Notice: on {ell = 0}, f is a 6-var cubic (b=0: vars a,c,d,f,g,h; b+d=1: vars a,b,c,f,g,h)!
//   1. Does mc3StrictKills kill f|_{ell=0} directly? (Wait: MC >= 4 is NOT enough for 4 gates, we need MC >= 5 OR use P3 + L4'*R4'!)
//   2. WAIT A SECOND! Look at f = L4' * R4' + Q0 on 6 vars with h2-inv P3, D_{h2} R4' = 1!
//      Remember WLOG D_{h2} L4' = 0 (replace L4' by L4' + R4' + 1 if needed!),
//      so D_{h2} f = L4' + r2  =>  D_{h2} f ∈ wireSpan P3 3!!
//      AND since P3 is h2-inv, P3 lives on 5 variables (6 vars mod h2)!!
//      WAIT A SECOND!! STOP EVERYTHING!!
//      P3 IS A 3-AND CIRCUIT ON **5 VARIABLES** (THE QUOTIENT F_2^6 / <h2>)!!
//      AND f = (D_{h2} f + r2) * R4' + Q0, where:
//        - D_{h2} f ∈ wireSpan P3 3 (a QUADRATIC on 5 vars!)
//        - R4' = x_piv + S where S ∈ wireSpan P3 3 (on 5 vars!)
//        - Q0 ∈ wireSpan P3 3 (on 5 vars!)
//      SO ON 5 VARS (setting x_piv = 0, i.e. d = 0 for b=0, or b = 0 for b+d=1!!):
//        f|_{x_piv = 0} = (D_{h2} f + r2) * S + Q0!!
//      WAIT A SECOND! That's a 5-var circuit P3 (3 AND gates!) computing D_{h2} f, S, Q0!
//      Wait: IF rk(D_{h2} f) == 4 (on 5 vars):
//        - If P3 is ALL QUADRATIC (g1, g2, g3 rank-2 wedges): then S and Q0 are QUADRATIC,
//          Wait: on {R4' = 0}, f = Q0 IS QUADRATIC!!
//          Wait: {R4' = 0} is {x_piv = S(y)} where S is QUADRATIC — NOT linear!
//        - EVEN BETTER: on 6 vars, if P3 is ALL QUADRATIC:
//          D_{h2} f has rank 4, and S is quadratic (deg <= 2), Q0 is quadratic (deg <= 2),
//          SO f + (D_{h2} f + r2) * x_piv = (D_{h2} f + r2) * S + Q0!
//          LOOK AT THE DEGREE OF THE RIGHT-HAND SIDE:
//          D_{h2} f has rank 4 (deg 2, irreducible!), S has deg <= 2!
//          Wait: LHS has DEGREE 3 (f is cubic, D_{h2} f * x_piv is cubic)!
//          Wait: on 5 vars (x_piv = 0), LHS = f|_{x_piv = 0} has DEGREE 3 (a*(fh + cg)!!)!
//          SO (D_{h2} f + r2) * S + Q0 MUST HAVE DEGREE 3 (AND ZERO DEGREE 4!!)!
//          CAN A RANK-4 QUADRATIC (D_{h2} f) MULTIPLIED BY A QUADRATIC S EVER HAVE ZERO DEGREE-4 PART?!
//          ONLY IF S IS AFFINE (OR S = D_{h2} f + aff, in which case D_{h2} f * (D_{h2} f + aff) = D_{h2} f * (1 + aff) -> STILL AFFINE!!)!!
//      **OH!! MY!! GOD!! STOP EVERYTHING!! READ THAT AGAIN!!**
//      Let Q = D_{h2} f (a quadratic of polar rank 4 on 5 vars!).
//      Over F_2, if Q has polar rank 4 and S is ANY quadratic on 5 vars,
//      WHEN DOES deg(Q * S) <= 3 (i.e. NO degree-4 part)?!
//      Check! Let Q = u1*v1 + u2*v2 + aff (in symplectic basis u1,v1,u2,v2,w of F_2^5!).
//      In this basis, Q * S has deg-4 part = u1*v1*(S_deg2) + u2*v2*(S_deg2)!
//      Wait: if S_deg2 = c*u1*v1 + d*u2*v2 + other, then:
//        (u1*v1 + u2*v2)*(c*u1*v1 + d*u2*v2) = (c+d) u1*v1*u2*v2 (deg 4!) + lower!
//        So deg4 = 0 forces c = d, AND EVERY other term of S_deg2 MUST vanish!
//      THEREFORE: deg(Q * S) <= 3  <==>  S_deg2 ∈ {0, Q_deg2}  <==>  S = eps*Q + aff!!
//      AND IN BOTH CASES (eps = 0 OR eps = 1), Q * (eps*Q + aff) = Q * (eps + aff) = Q * AFFINE!!
//      **WAIT A SECOND!! CHECK IF THAT MEANS f|_{x_piv = 0} MUST BE DIVISIBLE BY Q = D_{h2} f (MOD QUAD)!!**
//      YES!! f|_{x_piv = 0} = Q * (affine) + Q0 (QUAD)!!
//      LET'S CHECK THAT ON ALL 6-VAR FUNCTIONS RIGHT NOW!!

int main() {
    auto eval_rk2_1 = [](int a, int b, int c, int d, int f, int g, int h, int i) {
        return (b&d&i) ^ (a&f&h) ^ (b&f&g) ^ (c&d&h) ^ ((a^1)&c&g);
    };

    // Check 1: Does f|_{ell = 0} = Q * aff + quad (where Q = D_{h2} f|_{x_piv=0}, rk(Q) == 4) EVER happen?!
    // Test BOTH ell = b (b=0, d=x_piv, h2 has h2_b=0, h2_d=1) AND ell = b+d+1 (b+d=1 -> d=b^1, b=x_piv, h2 has h2_b=1, h2_d=1)!
    auto test_p1_0 = [&](string name, int mode) {
        cout << "=== p1 = 0 (" << name << ") ===\n";
        // 6 vars: (a=0, c=1, f=2, g=3, h=4, piv=5)
        uint64_t F6 = 0;
        for (int x = 0; x < 64; x++) {
            int a=(x>>0)&1, c=(x>>1)&1, f=(x>>2)&1, g=(x>>3)&1, h=(x>>4)&1, piv=(x>>5)&1;
            int b = (mode == 0) ? 0 : piv;
            int d = (mode == 0) ? piv : (piv ^ 1);
            if (eval_rk2_1(a, b, c, d, f, g, h, 0)) F6 |= (1ULL << x);
        }
        uint32_t F0 = (uint32_t)(F6 & 0xFFFFFFFFULL); // piv = 0 slice (5 vars)!
        // Check all 32 h2 = h5 | 32 (so piv bit = 1!)
        int rk2_cnt = 0, rk4_div_hits = 0;
        for (int h5 = 0; h5 < 32; h5++) {
            int h2 = h5 | 32;
            uint32_t Q = 0;
            for (int y = 0; y < 32; y++)
                if (((F6 >> y) ^ (F6 >> (y ^ h2))) & 1) Q |= (1u << y);
            // Polar rank of Q on 5 vars
            uint8_t M[5] = {};
            for (int i=0;i<5;i++) for (int j=i+1;j<5;j++)
                if (((Q>>0)^(Q>>(1<<i))^(Q>>(1<<j))^(Q>>((1<<i)|(1<<j)))) & 1) { M[i]|=(1u<<j); M[j]|=(1u<<i); }
            int rk = 0;
            for (int col=0;col<5;col++) {
                int piv=-1; for(int i=rk;i<5;i++) if((M[i]>>col)&1){piv=i;break;}
                if(piv==-1)continue; swap(M[rk],M[piv]);
                for(int i=0;i<5;i++) if(i!=rk && ((M[i]>>col)&1)) M[i]^=M[rk];
                rk++;
            }
            if (rk == 2) {
                rk2_cnt++;
                cout << "  h5=" << h5 << " has rk(Q)=2! ";
            }
            // Check if F0 = (Q ^ r2) * aff + quad on 5 vars!
            // Equivalently: exists aff (64 choices) such that deg(F0 ^ (Q & aff)) <= 2!
            bool div_hit = false;
            for (int r2 = 0; r2 < 2; r2++) {
                uint32_t Qr = r2 ? (~Q) : Q;
                for (int m = 0; m < 64; m++) {
                    uint32_t A = 0;
                    for (int y=0;y<32;y++) if (((m&1) ^ __builtin_parity((m>>1)&y)) & 1) A |= (1u<<y);
                    uint32_t R = F0 ^ (Qr & A);
                    // Mobius5
                    uint32_t an = R;
                    an ^= (an & 0x55555555U) << 1;
                    an ^= (an & 0x33333333U) << 2;
                    an ^= (an & 0x0F0F0F0FU) << 4;
                    an ^= (an & 0x00FF00FFU) << 8;
                    an ^= (an & 0x0000FFFFU) << 16;
                    bool quad = true;
                    for (int k=0;k<32;k++) if (__builtin_popcount(k) >= 3 && ((an>>k)&1)) { quad=false; break; }
                    if (quad) { div_hit = true; break; }
                }
            }
            if (rk == 2) cout << "div_hit=" << div_hit << "\n";
            if (rk == 4 && div_hit) {
                rk4_div_hits++;
                cout << "  RK4 DIV HIT! h5=" << h5 << "\n";
            }
        }
        cout << "  rk2 count=" << rk2_cnt << ", rk4 div hits=" << rk4_div_hits << "\n";
    };
    test_p1_0("b=0", 0);
    test_p1_0("b+d=1", 1);

    // Check 2: For p1 = 1 (b = 1, AND b = d), check rk(Q1) for ALL 32 h5 and test if ANY 3-AND circuit computes (F0, Q1)!
    auto test_p1_1 = [&](string name, int mode) {
        cout << "\n=== p1 = 1 (" << name << ") ===\n";
        // mode 0: b=1, piv=d; mode 1: b=d=piv!
        // Note: remove i*piv (linear in i -> absorbed by L4' = i + L4^0!)
        // Wait: for b=1, f|_{b=1} = i*d + a*f*h + f*g + c*d*h + (a+1)*c*g
        // For b=d, f|_{b=d} = i*d + a*f*h + d*f*g + c*d*h + (a+1)*c*g
        uint64_t F6 = 0;
        for (int x = 0; x < 64; x++) {
            int a=(x>>0)&1, c=(x>>1)&1, f=(x>>2)&1, g=(x>>3)&1, h=(x>>4)&1, piv=(x>>5)&1;
            int b = (mode == 0) ? 1 : piv;
            int d = piv;
            if (eval_rk2_1(a, b, c, d, f, g, h, 0)) F6 |= (1ULL << x);
        }
        for (int dv = 0; dv < 2; dv++) {
            uint32_t F0 = (uint32_t)((F6 >> (dv * 32)) & 0xFFFFFFFFULL);
            // Check deg3(F0)! Notice F0 ALWAYS has deg3 = a*(fh + cg)!!
            // Check rk(Q1) and whether Q1 divides F0 mod quad!
            int rk2_cnt = 0, rk4_cnt = 0, div_hits = 0;
            for (int h5 = 0; h5 < 32; h5++) {
                int h2 = h5 | 32;
                uint32_t Q1 = 0;
                for (int y = 0; y < 32; y++) {
                    int x = y | (dv << 5);
                    if (((F6 >> x) ^ (F6 >> (x ^ h2))) & 1) Q1 |= (1u << y);
                }
                uint8_t M[5] = {};
                for (int i=0;i<5;i++) for (int j=i+1;j<5;j++)
                    if (((Q1>>0)^(Q1>>(1<<i))^(Q1>>(1<<j))^(Q1>>((1<<i)|(1<<j)))) & 1) { M[i]|=(1u<<j); M[j]|=(1u<<i); }
                int rk = 0;
                for (int col=0;col<5;col++) {
                    int piv=-1; for(int i=rk;i<5;i++) if((M[i]>>col)&1){piv=i;break;}
                    if(piv==-1)continue; swap(M[rk],M[piv]);
                    for(int i=0;i<5;i++) if(i!=rk && ((M[i]>>col)&1)) M[i]^=M[rk];
                    rk++;
                }
                if (rk == 2) rk2_cnt++;
                else if (rk == 4) rk4_cnt++;
                // Check if F0 = (Q1 ^ r2) * aff + quad!
                for (int m = 0; m < 64; m++) {
                    uint32_t A = 0;
                    for (int y=0;y<32;y++) if (((m&1) ^ __builtin_parity((m>>1)&y)) & 1) A |= (1u<<y);
                    uint32_t an = F0 ^ (Q1 & A);
                    an ^= (an & 0x55555555U) << 1;
                    an ^= (an & 0x33333333U) << 2;
                    an ^= (an & 0x0F0F0F0FU) << 4;
                    an ^= (an & 0x00FF00FFU) << 8;
                    an ^= (an & 0x0000FFFFU) << 16;
                    bool quad = true;
                    for (int k=0;k<32;k++) if (__builtin_popcount(k) >= 3 && ((an>>k)&1)) { quad=false; break; }
                    if (quad) { div_hits++; cout << "  dv=" << dv << " DIV HIT h5=" << h5 << " rk=" << rk << "\n"; break; }
                }
            }
            cout << "  dv=" << dv << ": rk2=" << rk2_cnt << " rk4=" << rk4_cnt << " div_hits=" << div_hits << "\n";
        }
    };
    test_p1_1("b=1", 0);
    test_p1_1("b=d", 1);
    return 0;
}
