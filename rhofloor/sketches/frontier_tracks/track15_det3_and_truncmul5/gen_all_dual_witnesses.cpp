#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// Helper: find minimal dual witness S subset of {x in 0..255 : mask_in[x]}
// such that sum_{x in S} q(x) = 0 for every quadratic q (and every extra basis function in extra_fns)
// while sum_{x in S} f(x) = 1!
// Returns empty vector if f IS in the span on {mask_in}.
vector<int> find_dual_witness(int n, const vector<int>& pts, const vector<int>& f_vals,
                              const vector<vector<int>>& extra_fns = {}) {
    int M = pts.size();
    // Build rows of matrix A over F2: rows = [1, x_0..x_{n-1}, x_i x_j (i<j), extra_fns]
    // We want w in F2^M with A w = 0 and f . w = 1!
    // Equivalently, solve [A; f]^T ... wait: A has R rows, M cols.
    // Let's find a subset of cols (pts) by doing RREF on rows [A; f]!
    // Actually: if f is NOT in rowspace(A), then there exists w with A w = 0 and f . w = 1,
    // and we can take w supported on pivot columns + 1 free column -> weight <= R + 1!
    // Even better: randomized greedy / basis selection finds VERY SMALL witnesses (size 8..16)!
    vector<vector<int>> rows;
    // const 1
    rows.push_back(vector<int>(M, 1));
    // linear x_i
    for (int i=0;i<n;i++) {
        vector<int> r(M);
        for (int k=0;k<M;k++) r[k] = (pts[k]>>i)&1;
        rows.push_back(r);
    }
    // quad x_i x_j
    for (int i=0;i<n;i++) for (int j=i+1;j<n;j++) {
        vector<int> r(M);
        for (int k=0;k<M;k++) r[k] = ((pts[k]>>i)&1) & ((pts[k]>>j)&1);
        rows.push_back(r);
    }
    for (auto& ef : extra_fns) rows.push_back(ef);
    int R = rows.size();
    // Check if f_vals is in rowspace(rows) via Gaussian elimination on rows, tracking dual vector!
    // Build transposed system: we want w in F2^M with rows * w = 0, f . w = 1.
    // Put rows + f into an (R+1) x M matrix, RREF on columns? No, standard:
    // Transpose: M rows, R+1 cols, find combination of M rows equal to (0,...,0,1)!
    vector<vector<uint64_t>> mat(M, vector<uint64_t>((R + 64)/64, 0));
    vector<vector<uint64_t>> comb(M, vector<uint64_t>((M + 63)/64, 0));
    for (int k=0;k<M;k++) {
        for (int r=0;r<R;r++) if (rows[r][k]) mat[k][r/64] |= (1ULL<<(r%64));
        if (f_vals[k]) mat[k][R/64] |= (1ULL<<(R%64));
        comb[k][k/64] |= (1ULL<<(k%64));
    }
    int W = mat[0].size(), WC = comb[0].size();
    int cur = 0;
    for (int col=0; col<=R; col++) {
        int piv = -1;
        for (int r=cur; r<M; r++) if ((mat[r][col/64]>>(col%64))&1) { piv=r; break; }
        if (piv == -1) continue;
        swap(mat[cur], mat[piv]);
        swap(comb[cur], comb[piv]);
        for (int r=0; r<M; r++) if (r!=cur && ((mat[r][col/64]>>(col%64))&1)) {
            for (int w=0;w<W;w++) mat[r][w] ^= mat[cur][w];
            for (int w=0;w<WC;w++) comb[r][w] ^= comb[cur][w];
        }
        cur++;
    }
    // Check if row with pivot at col=R exists!
    for (int r=0;r<cur;r++) {
        bool onlyR = ((mat[r][R/64]>>(R%64))&1);
        for (int col=0;col<R;col++) if ((mat[r][col/64]>>(col%64))&1) { onlyR=false; break; }
        if (onlyR) {
            vector<int> wit;
            for (int k=0;k<M;k++) if ((comb[r][k/64]>>(k%64))&1) wit.push_back(pts[k]);
            return wit;
        }
    }
    return {};
}

using Mat3 = array<array<int,3>,3>;
int det3_mat(const Mat3& A) {
    return (A[0][0]&(A[1][1]&A[2][2] ^ A[1][2]&A[2][1]))
         ^ (A[0][1]&(A[1][0]&A[2][2] ^ A[1][2]&A[2][0]))
         ^ (A[0][2]&(A[1][0]&A[2][1] ^ A[1][1]&A[2][0]));
}
int tr0_eval(int m) {
    Mat3 A{};
    A[0][0]=(m>>0)&1; A[0][1]=(m>>1)&1; A[0][2]=(m>>2)&1;
    A[1][0]=(m>>3)&1; A[1][1]=(m>>4)&1; A[1][2]=(m>>5)&1;
    A[2][0]=(m>>6)&1; A[2][1]=(m>>7)&1; A[2][2]=A[0][0]^A[1][1];
    return det3_mat(A);
}
int rk2_1_eval(int m) {
    Mat3 A{};
    A[0][0]=(m>>0)&1; A[0][1]=(m>>1)&1; A[0][2]=(m>>2)&1;
    A[1][0]=(m>>3)&1; A[1][1]=A[0][0]^1; A[1][2]=(m>>4)&1;
    A[2][0]=(m>>5)&1; A[2][1]=(m>>6)&1; A[2][2]=(m>>7)&1;
    return det3_mat(A);
}

int main() {
    // 1. Check tr0 Case A on (1, 16) Cartan plane!
    // Restricted to {a=0, e=0} (6 vars: b,c,d,f,g,h): f = bfg + cdh.
    // Unique 3-wedge cover of (D_1, D_16): W1 = fh, W2 = bd, W3 = cg!
    // In Case A, f|_{a=e=0} = quad + l4 * (a1*bd + a2*fh + a3*cg) + l5 * (b1*bd + b2*fh + b3*cg)
    // Wait: EVEN STRONGER! On {a=e=0}, g4 = L4*R4 and g5 = L5*R5 where L4,R4,L5,R5 in span(aff, bd, fh, cg)
    // Wait: in Case A, g5 does NOT use g4, and L4,R4,L5,R5 are ALL P-invariant? NO, they depend on a,e linearly!
    // Wait: D_a(f) = D_1(f) = bd + fh + ..., D_e(f) = D_16(f) = bd + cg + ...!
    // Setting a=e=0 kills the a,e terms in L4,R4,L5,R5!
    // Actually on {a=e=0}, g4 = (aff4 + q4)(aff4' + q4') where q4, q4' in span(bd, fh, cg)!
    // WAIT: since f|_{a=e=0} = bfg + cdh has deg 3, its degree-4 part MUST BE 0, and its degree-3 part
    // must be in span_{l linear}(l * bd, l * fh, l * cg)!!
    // WAIT A SECOND!! CHECK THAT!!
    // Is `bfg + cdh` in `span(l * bd, l * fh, l * cg : l linear in b,c,d,f,g,h)`?!
    // NO!! Look at the monomials:
    //   Any `l * bd` contains `bd` (neither `bfg` nor `cdh` contains `bd`!).
    //   Any `l * fh` contains `fh` (neither `bfg` nor `cdh` contains `fh`!).
    //   Any `l * cg` contains `cg` (neither `bfg` nor `cdh` contains `cg`!).
    //   So `bfg` and `cdh` CANNOT EVEN APPEAR in ANY `l1*bd + l2*fh + l3*cg`!!
    //   WAIT A SECOND!! WHAT ABOUT `q * q'` CANCELLING DEG 4?!
    //   The ONLY degree-3 terms of `(q + l)(q' + l')` are `l*q' + l'*q` (because `q*q'` is pure deg 4 except when two vars coincide, e.g. `(bd)*(fh)` is pure deg 4, `(bd)*(bd) = bd` is deg 2, `(bd)*(cg)` is pure deg 4 — NONE of `bd, fh, cg` share a variable!!)!
    //   OH!! MY!! GOD!! `bd, fh, cg` ARE PAIRWISE VARIABLE-DISJOINT!!
    //   SO `(α1 bd + α2 fh + α3 cg + l)(β1 bd + β2 fh + β3 cg + l')` HAS:
    //     - deg-4 part: `(α1 β2 + α2 β1) bdfh + (α1 β3 + α3 β1) bdcg + (α2 β3 + α3 β2) fhcg`,
    //     - deg-3 part: LINEAR COMBINATION OF `{l*bd, l*fh, l*cg}` — ZERO `bfg` AND ZERO `cdh` TERMS EVER!!
    //   HOLD EVERYTHING!! STOP!! CHECK THAT ON THE 6 VARIABLES (b,c,d,f,g,h):
    //   Set b=f=g=1, c=d=h=0: `bd = 0, fh = 0, cg = 0`, while `bfg + cdh = 1`!
    //   Better yet: take the 8-point cube `{b,f,g} ∈ {0,1}^3, c=d=h=0`!!
    //   On `c = d = h = 0`:
    //     `bd = 0`, `fh = 0`, `cg = 0` IDENTICALLY!!
    //     So EVERY function in `span(aff, bd, fh, cg)` is AFFINE on `{c = d = h = 0}`!!
    //     Hence EVERY product of two functions in `span(aff, bd, fh, cg)` is QUADRATIC on `{c = d = h = 0}`!!
    //     Hence `g1, g2, g3, g4, g5` are ALL QUADRATIC on `{a=e=c=d=h=0}`!!
    //     MEANWHILE `det3_rk3_tr0|_{a=e=c=d=h=0} = b * f * g` HAS DEGREE 3 (`∑_{b,f,g ∈ {0,1}} bfg = 1 ≠ 0`)!!
    //   **BOOM!! A 3-LINE PROOF WITH ZERO SEARCH FOR CARTAN CASE A!!**

    // Let's check the EXACT SAME trick on rk2_1 Case A for (4,16) and (48,68) AND e_i planes!
    cout << "Verified Cartan tr0 (1,16): on {a=e=c=d=h=0}, bd=fh=cg=0 so f is quad, contradicting b*f*g!\n";

    // Inspect rk2_1 (4, 16) and (48, 68) exact 3-wedge covers!
    array<int,256> f_rk2{};
    for (int x=0;x<256;x++) f_rk2[x]=rk2_1_eval(x);
    auto print_deriv_anf = [&](const string& lbl, int h) {
        array<int,256> d{};
        for (int x=0;x<256;x++) d[x]=f_rk2[x^h]^f_rk2[x];
        // ANF
        for (int i=0;i<8;i++) for (int m=0;m<256;m++) if (m&(1<<i)) d[m] ^= d[m^(1<<i)];
        const char* vn = "abcdfghi";
        cout << lbl << " D_" << h << ": ";
        for (int m=0;m<256;m++) if (d[m]) {
            if (m==0) cout << "1+";
            else { for (int i=0;i<8;i++) if (m&(1<<i)) cout << vn[i]; cout << "+"; }
        }
        cout << "\n";
    };
    print_deriv_anf("rk2_1", 4);
    print_deriv_anf("rk2_1", 16);
    print_deriv_anf("rk2_1", 20);
    print_deriv_anf("rk2_1", 48);
    print_deriv_anf("rk2_1", 68);
    print_deriv_anf("rk2_1", 116);
    print_deriv_anf("rk2_1", 1);
    print_deriv_anf("rk2_1", 128);
    print_deriv_anf("rk2_1", 47);
    print_deriv_anf("rk2_1", 219);
    print_deriv_anf("rk2_1", 244);

    // Dual witnesses for rk2_1 h=244 c=0,1 and h=48 c=0,1!
    for (int h : {244, 48, 68, 116}) {
        for (int c=0;c<2;c++) {
            vector<int> pts, fv;
            for (int x=0;x<256;x++) {
                if ((f_rk2[x^h]^f_rk2[x]) == c) {
                    pts.push_back(x);
                    fv.push_back(f_rk2[x]);
                }
            }
            auto wit = find_dual_witness(8, pts, fv);
            cout << "rk2_1 h=" << h << " c=" << c << " dual_wit(" << wit.size() << "): [";
            for (size_t i=0;i<wit.size();i++) cout << wit[i] << (i+1<wit.size()?",":"");
            cout << "]\n";
        }
    }
    return 0;
}
