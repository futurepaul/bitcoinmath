#include <bits/stdc++.h>
#include <cassert>
using namespace std;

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

// Check on an e_i plane (h1, 128):
// For Case A1 (both g4 and g5 have D_{h1}D_{h2} = 0): f is quadratic on {D_{h1} f = c1, D_{h2} f = c2}!
// Let's check if f IS quadratic on {D_{h1} f = c1, D_{h2} f = c2} for (h1, 128) in {(1,128), (4,128), (48,128)}!
vector<int> find_dual_witness(int n, const vector<int>& pts, const vector<int>& f_vals,
                              const vector<vector<int>>& extra_fns = {}) {
    int M = pts.size();
    vector<vector<int>> rows;
    rows.push_back(vector<int>(M, 1));
    for (int i=0;i<n;i++) {
        vector<int> r(M); for (int k=0;k<M;k++) r[k] = (pts[k]>>i)&1;
        rows.push_back(r);
    }
    for (int i=0;i<n;i++) for (int j=i+1;j<n;j++) {
        vector<int> r(M); for (int k=0;k<M;k++) r[k] = ((pts[k]>>i)&1) & ((pts[k]>>j)&1);
        rows.push_back(r);
    }
    for (auto& ef : extra_fns) rows.push_back(ef);
    int R = rows.size();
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
        swap(mat[cur], mat[piv]); swap(comb[cur], comb[piv]);
        for (int r=0; r<M; r++) if (r!=cur && ((mat[r][col/64]>>(col%64))&1)) {
            for (int w=0;w<W;w++) mat[r][w] ^= mat[cur][w];
            for (int w=0;w<WC;w++) comb[r][w] ^= comb[cur][w];
        }
        cur++;
    }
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

int main() {
    array<int,256> f{};
    for (int x=0;x<256;x++) f[x] = rk2_1_eval(x);
    // Test Case A1: on {D_{h1} = c1, D_{h2} = c2}, can f be quadratic?
    // Notice for plane P = {h1, 128, h1^128}, Case A1 chooses ANY basis (u, v) of P!
    // There are 3 choices of {u, v} (same span), so {D_u = c1, D_v = c2} is ALWAYS {D_{h1} = c1', D_{128} = c2'}!!
    cout << "=== rk2_1 Case A1 dual witnesses on {D_{h1}=c1, D_{128}=c2} ===\n";
    for (int h1 : {1, 4, 48}) {
        for (int c1=0;c1<2;c1++) for (int c2=0;c2<2;c2++) {
            vector<int> pts, fv;
            for (int x=0;x<256;x++) {
                if ((f[x^h1]^f[x])==c1 && (f[x^128]^f[x])==c2) {
                    pts.push_back(x); fv.push_back(f[x]);
                }
            }
            auto w = find_dual_witness(8, pts, fv);
            cout << "  (" << h1 << ",128) c=(" << c1 << "," << c2 << "): pts=" << pts.size()
                 << " wit_sz=" << w.size() << "\n";
        }
    }
    // Wait: WHAT ABOUT Case A2 on (h1, 128) where D_{h1}D_{h2} g4 = 1 AND D_{h1}D_{h2} g5 = 1?!
    // WAIT A SECOND!! Look at Case A2 on (h1, 128):
    // In Case A2: g4 = (p1 + A4)(p2 + B4), g5 = (p1' + A5)(p2' + B5), where A4,B4,A5,B5 in span(aff, g1, g2, g3)!
    // Wait: D_{128} f = bd (rank 2)!
    // And D_{128} f = D_{128}(g4) + D_{128}(g5) + const!
    // Since p2 is the i-coordinate (128 = e_i!), setting i = 0 (restricting to i=0):
    // Wait: in Case A2, BOTH g4 and g5 have D_{h1} D_{128} = 1!
    // Look at the 3 choices of {g4, g5} linear parts on (p1, p2) where p1(h1)=1, p1(128)=0, p2(h1)=0, p2(128)=1:
    // Actually, for ANY h in {h1, 128, h1^128}, D_h f is a linear combination of (A4,B4,A5,B5) — wait:
    // Since g1, g2, g3 are ALL quadratic and P-invariant (by three_gate_all_quad_of_no_rk2),
    // Wait: on {i = 0} (p2 = 0), g4 + g5 = (p1 + A4) B4 + (p1' + A5) B5!
    // Wait: can g1, g2, g3 even span (D_{h1}, D_{128})? YES!
    // Let's check for EACH of (1, 128), (4, 128), (48, 128), on {D_{h1}=c1, D_{128}=c2} why some c1, c2 had wit_sz=0 (if any)!
    return 0;
}
