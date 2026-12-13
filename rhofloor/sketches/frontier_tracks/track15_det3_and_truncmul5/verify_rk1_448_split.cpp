#include <bits/stdc++.h>
#include <cassert>
using namespace std;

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

// Exact Lean mc3_6var_obstruction (with polarMat Q0 in {0, P1, P2, P1^P2}!)
// Returns: 0 = killed (HasNoLinStruct + fails mc3_6var_obstruction), 1 = HasNoLinStruct & passes, 2 = has affine deriv!
int check_mc3_upgraded(uint64_t f) {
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
            if (min({rk[h1], rk[h2], rk[h3]}) > 2 || max({rk[h1], rk[h2], rk[h3]}) > 4) continue;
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

int main() {
    auto eval7 = [](int type, int eps1, int x7) -> int {
        int b=(x7>>0)&1, c=(x7>>1)&1, d=(x7>>2)&1, g=(x7>>3)&1;
        int f=(x7>>4)&1, h=(x7>>5)&1, i=(x7>>6)&1;
        int res = (eps1 & c & g) ^ (f & b & g) ^ (h & c & d) ^ (i & b & d);
        if (type == 2) res ^= (i & c & g);
        return res;
    };
    int killed_A = 0, surv_noL = 0, need_B = 0, killed_B = 0;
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
            int r0 = check_mc3_upgraded(tt[0]);
            int r1 = check_mc3_upgraded(tt[1]);
            if (r0 == 0 || r1 == 0) { killed_A++; continue; }
            if (r0 == 1 || r1 == 1) {
                surv_noL++;
                cout << "SURV NO-L: type=" << type << " eps1=" << eps1 << " u2=" << u2 << " lam=" << lam << " r0=" << r0 << " r1=" << r1 << "\n";
                continue;
            }
            // Both r0 == 2 and r1 == 2!
            need_B++;
            // Check if for ONE of c2 in {0, 1}, there is a coordinate var v in {0..5} such that:
            //   (1) F'' is linear in v with NONCONSTANT coefficient T_v(rest), AND
            //   (2) For EVERY function phi(rest), wait: for circuit_elim_subspace (r=1), we get a 2-AND circuit
            //       for F''|_{v = phi(rest)} = F''|_{v=0} + phi(rest) * T_v(rest)!
            //   HOLD ON! If T_v is AFFINE (e.g. T_g = b, or T_g = b + c), then setting v = phi(rest) ONLY gives a
            //   2-AND circuit for G(rest) = F''|_{v=0} + phi * T_v!
            //   If we ALSO restrict T_v = 0?! NO! Look at F'' = g*(b + eps*c) + d*(hc + ib)!
            //   When v = g and T_g = b (NONCONSTANT!):
            //     Wait: if we set g = phi(b,c,d,h,i), then G = phi * b + d*(hc + ib)!
            //     WAIT A SECOND! If phi = h*d, then G = b*h*d + d*(hc + ib) — STILL depends on phi!
            //     Instead, in circuit_elim_subspace, `v = g` kills a gate `L * R` where `g` appears in `L`!
            //     In a 3-AND circuit for `g * T_g + d*(hc + ib)`, if `g` appears in Gate 0 (`g + a0`), setting `g = a0`
            //     makes `g` AFFINE (NOT arbitrary `phi`!!)! Wait: what if `g` does NOT appear in Gate 0 (so Gate 0 is pure-rest)?
            //     Wait: check `T_g = b` with `g` eliminated via `g = phi`:
            //     Take `D_d G`? No, `phi` can depend on `d`!
            //     HOLD ON! CHECK WHAT `F''_0` AND `F''_1` ACTUALLY ARE FOR ALL `need_B` CASES!!
            cout << "NEED_B: type=" << type << " eps1=" << eps1 << " u2=" << u2
                 << " lam=" << lam << " (b=" << (lam&1) << ",c=" << ((lam>>1)&1)
                 << ",d=" << ((lam>>2)&1) << ",g=" << ((lam>>3)&1) << ")\n";
        }
    }
    cout << "Summary: killed_A=" << killed_A << ", surv_noL=" << surv_noL << ", need_B=" << need_B << "\n";
    return 0;
}
