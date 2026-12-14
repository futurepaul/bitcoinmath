#include <bits/stdc++.h>
using namespace std;

static inline uint64_t mobius6(uint64_t x) {
    x ^= (x & 0x5555555555555555ULL) << 1;
    x ^= (x & 0x3333333333333333ULL) << 2;
    x ^= (x & 0x0F0F0F0F0F0F0F0FULL) << 4;
    x ^= (x & 0x00FF00FF00FF00FFULL) << 8;
    x ^= (x & 0x0000FFFF0000FFFFULL) << 16;
    x ^= (x & 0x00000000FFFFFFFFULL) << 32;
    return x;
}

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

int main() {
    // f_b0 on 6 vars (a=0, c=1, d=2, f=3, g=4, h=5): a*f*h + c*d*h + (a+1)*c*g
    uint64_t fb0 = 0;
    for (int x = 0; x < 64; x++) {
        int a=(x>>0)&1, c=(x>>1)&1, d=(x>>2)&1, f=(x>>3)&1, g=(x>>4)&1, h=(x>>5)&1;
        if ((a&f&h) ^ (c&d&h) ^ ((a^1)&c&g)) fb0 |= (1ULL << x);
    }
    cout << "=== f|_{b=0} = a*f*h + c*d*h + (a+1)*c*g (6 vars) ===\n";
    // Check deriv ranks of fb0 for h2 with (h2)_d = 1 (bit 2 set)!
    for (int h2 = 0; h2 < 64; h2++) {
        if (!((h2 >> 2) & 1)) continue;
        uint64_t D = 0;
        for (int x = 0; x < 64; x++) if (((fb0 >> x) ^ (fb0 >> (x ^ h2))) & 1) D |= (1ULL << x);
        uint8_t M[6] = {};
        for (int i = 0; i < 6; i++) for (int j = i + 1; j < 6; j++)
            if (((D>>0)^(D>>(1<<i))^(D>>(1<<j))^(D>>((1<<i)|(1<<j)))) & 1) {
                M[i]|=(1u<<j); M[j]|=(1u<<i);
            }
        int rk = gf2_rank6(M);
        // Check if fb0 has a 4-AND circuit with h2-inv P3 computing D_{h2}(fb0) and R4' (D_{h2}R4'=1) and fb0 = L4'*R4'+Q0:
        // Wait: if rk(D_{h2} fb0) == 6 -> 3 gates MUST be all quad (impossible to have D_{h2}R4'=1 unless R4' is affine, Wait: R4' in wireSpan P3 3 and P3 is h2-inv -> R4' = aff_h2 + quad_h2inv -> D_{h2}R4'=1 is automatic if aff_h2 has bit h2 = 1!!)!
        // Wait: if rk == 6, ALL 3 gates of P3 are quad -> R4' is quad -> L4' is quad -> f = L4'*R4' + Q0 has deg <= 4, wait: on {R4' = 0}, f = Q0 (QUAD!!)!
        // Check if there exists ANY h2-inv R4' (or wait: check rk distribution first!)
        if (rk <= 2) cout << "  h2=" << h2 << " rk=" << rk << "\n";
    }
    map<int,int> hist;
    for (int h2 = 0; h2 < 64; h2++) if ((h2 >> 2) & 1) {
        uint64_t D = 0;
        for (int x = 0; x < 64; x++) if (((fb0 >> x) ^ (fb0 >> (x ^ h2))) & 1) D |= (1ULL << x);
        uint8_t M[6] = {};
        for (int i = 0; i < 6; i++) for (int j = i + 1; j < 6; j++)
            if (((D>>0)^(D>>(1<<i))^(D>>(1<<j))^(D>>((1<<i)|(1<<j)))) & 1) { M[i]|=(1u<<j); M[j]|=(1u<<i); }
        hist[gf2_rank6(M)]++;
    }
    cout << "  rk(D_{h2} fb0) for (h2)_d=1:";
    for (auto [k,v] : hist) cout << " rk" << k << ":" << v;
    cout << "\n";

    // WAIT A SECOND! Check if MC(fb0) >= 4! Wait: fb0 = h*(a*f + c*d) + (a+1)*c*g!
    // What is MC(fb0)? Notice fb0 has 3 gates on {a=0}: c*(dh + g) [2 ANDs], on {a=1}: h*(f + cd) [2 ANDs].
    // Check if fb0 = L4' * R4' + Q0 is POSSIBLE for ANY (h2 with d=1), where P3 is h2-inv, D_{h2}(fb0) in span(P3, Aff), D_{h2}(R4')=1!
    // Notice: R4' = x_d + R4_0 where R4_0 is h2-inv in span(P3, Aff)!
    // Wait: if we substitute d = R4_0 + eps, then R4' = eps (const), so fb0|_{d = R4_0} MUST BE IN span(P3, Aff)!
    // Wait: if R4_0 is AFFINE, then {R4' = 0} is a hyperplane {d = aff(a,c,f,g,h)}!
    // Check ALL 64 affine hyperplanes d = aff(a,c,f,g,h): what is fb0|_{d = aff}?
    // Wait: even simpler! Look at f|_{b=1} = d*i + a*f*h + f*g + c*d*h + (a+1)*c*g!
    // On {b=1}, R = d (EXACTLY d, NOT even arbitrary R4_0!!)!
    // Wait: on {b=1}, we got:
    //   F0 = (a*f*h + f*g + c*d*h + (a+1)*c*g)|_{d = dv} = a*f*h + f*g + dv*c*h + (a+1)*c*g
    //   Q1 = D_{h2}(a*f*h + f*g + c*d*h + (a+1)*c*g)|_{d = dv}  (mod affine!)
    //   BOTH F0 AND Q1 MUST BE COMPUTED BY THE SAME 3-AND CIRCUIT P3 ON 5 VARS (a,c,f,g,h)!!
    // Check rk(Q1) for dv=0 AND dv=1 on b=1! (Note test_microcorner1_exact ONLY checked d=0!)
    cout << "\n=== Check b=1, dv in {0, 1}: rk(Q1) for all 32 h2 with (h2)_d=1 ===\n";
    // f1(a,c,f,g,h,d) = a*f*h + f*g + c*d*h + (a+1)*c*g
    uint64_t f1 = 0;
    for (int x = 0; x < 64; x++) {
        int a=(x>>0)&1, c=(x>>1)&1, f=(x>>2)&1, g=(x>>3)&1, h=(x>>4)&1, d=(x>>5)&1;
        if ((a&f&h) ^ (f&g) ^ (c&d&h) ^ ((a^1)&c&g)) f1 |= (1ULL << x);
    }
    for (int dv = 0; dv < 2; dv++) {
        map<int,int> hq;
        for (int h5 = 0; h5 < 32; h5++) {
            int h2 = h5 | 32;
            uint32_t Q1 = 0;
            for (int y = 0; y < 32; y++) {
                int x = y | (dv << 5);
                if (((f1 >> x) ^ (f1 >> (x ^ h2))) & 1) Q1 |= (1u << y);
            }
            uint8_t M[5] = {};
            for (int i = 0; i < 5; i++) for (int j = i + 1; j < 5; j++)
                if (((Q1>>0)^(Q1>>(1<<i))^(Q1>>(1<<j))^(Q1>>((1<<i)|(1<<j)))) & 1) { M[i]|=(1u<<j); M[j]|=(1u<<i); }
            int rk = 0;
            for (int col=0; col<5; col++) {
                int piv=-1; for(int i=rk;i<5;i++) if((M[i]>>col)&1){piv=i;break;}
                if(piv==-1)continue; swap(M[rk],M[piv]);
                for(int i=0;i<5;i++) if(i!=rk && ((M[i]>>col)&1)) M[i]^=M[rk];
                rk++;
            }
            hq[rk]++;
        }
        cout << "  b=1, dv=" << dv << ": rk(Q1) hist:";
        for (auto [k,v] : hq) cout << " rk" << k << ":" << v;
        cout << "\n";
    }
    // WAIT A SECOND! On b=0, what about (h2)_d = 1? Check if fb0|_{d=0} and D_{h2}(fb0)|_{d=0} are ALSO related!
    // Wait: on b=0, R4' is NOT necessarily d! R4' is ANY function in wireSpan P3 3 with D_{h2}(R4') = 1!
    // HOLD ON! What about the FULL 8-var f = R*(L3*R3) + L4'*(R+a3) + Q0 on BOTH b=0 AND b=1?!
    // Remember: on b=1, R = d! So R(x) = d + (b+1)*S(a,c,d,f,g,h) where S is e_i-invariant!
    // Wait: f2Deriv h2 R = 1 EVERYWHERE (both b=1 AND b=0)!
    // On b=1, R = d, and (h2)_b = 0, (h2)_d = 1, so f2Deriv h2 R = 1 on b=1 automatically!
    // On b=0, R = d + S(a,c,d,f,g,h)! Since f2Deriv h2 R = 1 AND f2Deriv h2 d = 1,
    // WE MUST HAVE f2Deriv h2 S = 0!!
    // WAIT A SECOND!! S IS h2-INVARIANT!!
    // SO R|_{b=0} = d + S where S is h2-INVARIANT (depends ONLY on the 5 variables a,c,f,g,h mod h2)!!
    // AND R = R4' + a3 ∈ wireSpan P3 3!
    // Since P3 is h2-INVARIANT, EVERY function in wireSpan P3 3 is (c_d * d + h2-invariant)!!
    // SO R|_{b=0} = d + S where S ∈ (wireSpan P3 3)|_{b=0, d=0} (a 5-var function in P3!!)!!
    // AND wait: since R|_{b=1} = d AND R ∈ wireSpan P3 3:
    // Let R = d + g(a,b,c,d,f,g,h) where g ∈ wireSpan P3 3 is h2-invariant AND g|_{b=1} = 0!!
    // WAIT A SECOND!! STOP EVERYTHING!!
    // READ THAT AGAIN!!
    // g = R + d ∈ wireSpan P3 3 is h2-invariant, e_i-invariant, AND g|_{b=1} = 0!!
    // THEREFORE g = (b + 1) * S(a,c,f,g,h)!!
    // AND WHAT IS THE DEGREE OF (b + 1) * S?!
    // On b=0, R|_{b=0} = d + S!
    // On b=0, f|_{b=0} = L4' * R4' + Q0 = L4' * (d + S + a3) + Q0!
    // Take f2Deriv h2 of f|_{b=0}:
    //   D_{h2}(f|_{b=0}) = L4' + p2*(d + S + 1 + a3) + r2!!
    // WAIT A SECOND!! THAT'S STILL IN wireSpan P3 3!!
    // AND on b=0, set d = S + a3 (wait: S is a function of a,c,f,g,h — NOT necessarily affine — wait: could S be non-zero?!):
    // Even if S is arbitrary, look at f|_{b=0} = L4'*(d + S + a3) + Q0:
    //   D_{h2}(f|_{b=0}) = L4' + p2*(d + S + 1 + a3) + r2  (QUADRATIC in 6 vars? YES! f is cubic so D_{h2}(f|_{b=0}) is QUADRATIC!)
    //   WAIT A SECOND!!
    //   f|_{b=0} = a*f*h + c*d*h + (a+1)*c*g!
    //   Look at D_{h2}(f|_{b=0}): IT IS QUADRATIC!
    //   Look at L4' + p2*(d + S + 1 + a3) + r2 = D_{h2}(f|_{b=0}):
    //   - If p2 = 0: L4' = D_{h2}(f|_{b=0}) + r2 IS QUADRATIC (AND h2-invariant)!!
    //   - Wait: if p2 = 1: L4' + S = D_{h2}(f|_{b=0}) + d + const, so replace L4' by L4' + (d + S + a3) + 1 (since (L4' + R + 1)*R = L4'*R + R + R = L4'*R!!)!
    //   OH!! MY!! GOD!!
    //   OVER F_2, (L4' + R4' + 1) * R4' = L4' * R4'!!
    //   SO IF p2 = 1, REPLACING L4' BY L4'' = L4' + R4' + 1 MAKES f2Deriv h2 L4'' = 0 (p2 = 0) WITHOUT CHANGING L4'*R4'!!
    //   **BOOM!! WLOG p2 = 0 ON b=0!!**
    //   THEN ON b=0:
    //     L4' = D_{h2}(f|_{b=0}) + r2  IS **EXACTLY** D_{h2}(f|_{b=0}) + const!!
    //   NOW PLUG L4' = D_{h2}(f|_{b=0}) + r2 INTO f|_{b=0} = L4' * (d + S + a3) + Q0!!
    //   LOOK AT:
    //     f|_{b=0} + (D_{h2}(f|_{b=0}) + r2) * d = (D_{h2}(f|_{b=0}) + r2) * (S + a3) + Q0!!
    //   Wait: compute BOTH sides!
    //     LHS = f|_{b=0} + (D_{h2}(f|_{b=0}) + r2) * d  IS h2-INVARIANT (modulo affine)!!
    //     AND ON THE RHS: S + a3 and Q0 are h2-INVARIANT functions in wireSpan P3 3!
    //   EVEN BETTER!! WHAT IS D_{h2}(f|_{b=0}) * d?!
    //     Since f|_{b=0} = a*f*h + c*d*h + (a+1)*c*g:
    //     D_{h2}(f|_{b=0}) = (h2_a*f*h + h2_f*a*h + h2_h*a*f) + (c*h + h2_c*d*h + h2_h*c*d) + (h2_a*c*g + h2_c*(a+1)*g + h2_g*(a+1)*c) + aff!
    //     WAIT: D_{h2}(f|_{b=0}) DEPENDS ON d ONLY THROUGH (h2_c*h + h2_h*c) * d!!
    //     BUT L4' MUST BE h2-INVARIANT (`p2 = 0`), SO D_{h2}(D_{h2}(f|_{b=0})) = 0 (automatic over F_2!).
    //   Let's ALSO check: on b=0, f|_{b=0} + L4' * R4' = Q0 ∈ wireSpan P3 3!
    //   Wait: in Sub-branch 2b, on b=0 (when p1=0), R4' = d + S + a3 where S = g|_{b=0} ∈ wireSpan P3 3!
    //   AND WHAT IS R ON ALL OF F_2^8?!
    //     R = d + (b + 1) * S!
    //   Wait: remember g = (b + 1) * S ∈ wireSpan P3 3, AND P3 ALSO computes L4' = D_{h2}(f|_{b=0}) + const (on b=0),
    //   AND on b=1, P3 ALSO computes F0 = f|_{b=1, d=0} (a 5-var CUBIC with MC = 3!)!!
    //   WAIT A SECOND!! STOP EVERYTHING!!
    //   READ THAT AGAIN!!
    //   ON {b = 1, d = α₃}: R = α₃ (wait: on b=1, R = d, so R = 0 when d = 0, NOT d = α₃! Check: f = R*(L3*R3) + L4'*(R+α₃) + Q0 -> on {b=1, d=0}, R = 0, so f|_{b=1, d=0} = α₃*L4' + Q0 ∈ wireSpan P3 3!!)!
    //   SO THE SAME 3-AND CIRCUIT P3 (ON 7 VARS a,b,c,d,f,g,h) MUST SIMULTANEOUSLY COMPUTE:
    //     (1) On {b = 1, d = 0}: F_10(a,c,f,g,h) = a*f*h + f*g + (a+1)*c*g   (5-var CUBIC, MC = 3!)
    //     (2) On {b = 0}:        D_{h2}(f|_{b=0})  (Wait: on b=0, L4' = D_{h2}(f|_{b=0}) + r2 ∈ wireSpan (P3|_{b=0}) 3!)
    //     (3) On {b = 1}:        R = d (already affine), AND wait: if bv = 0, then on b=0, f|_{b=0} = L4' * R4' + Q0!
    //                            If bv = 1, then on b=1, f|_{b=1} = L4' * (d + α₃) + Q0 => BOTH F_10 AND D_{h2}(f|_{b=1})|_{d=0} are in wireSpan (P3|_{b=1,d=0}) 3!
    return 0;
}
