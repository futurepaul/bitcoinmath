#include <bits/stdc++.h>
#include <cassert>
using namespace std;

using Mat3 = array<array<int,3>,3>;
Mat3 mul3(const Mat3& A, const Mat3& B) {
    Mat3 C{};
    for (int i=0;i<3;i++) for (int j=0;j<3;j++) {
        int s=0; for (int k=0;k<3;k++) s ^= (A[i][k]&B[k][j]);
        C[i][j]=s;
    }
    return C;
}
Mat3 trans3(const Mat3& A) {
    Mat3 C{}; for (int i=0;i<3;i++) for (int j=0;j<3;j++) C[i][j]=A[j][i]; return C;
}
int det3_mat(const Mat3& A) {
    return (A[0][0]&(A[1][1]&A[2][2] ^ A[1][2]&A[2][1]))
         ^ (A[0][1]&(A[1][0]&A[2][2] ^ A[1][2]&A[2][0]))
         ^ (A[0][2]&(A[1][0]&A[2][1] ^ A[1][1]&A[2][0]));
}
Mat3 vec8ToTr0(int m) {
    Mat3 A{};
    A[0][0]=(m>>0)&1; A[0][1]=(m>>1)&1; A[0][2]=(m>>2)&1;
    A[1][0]=(m>>3)&1; A[1][1]=(m>>4)&1; A[1][2]=(m>>5)&1;
    A[2][0]=(m>>6)&1; A[2][1]=(m>>7)&1; A[2][2]=A[0][0]^A[1][1];
    return A;
}
int tr0ToVec8(const Mat3& A) {
    return (A[0][0]<<0)|(A[0][1]<<1)|(A[0][2]<<2)|(A[1][0]<<3)|(A[1][1]<<4)|(A[1][2]<<5)|(A[2][0]<<6)|(A[2][1]<<7);
}
int tr0_eval(int m) { return det3_mat(vec8ToTr0(m)); }

int polarMat(const array<int,256>& q, int i, int j) {
    return q[(1<<i)^(1<<j)] ^ q[1<<i] ^ q[1<<j] ^ q[0];
}
array<int,256> deriv8(const array<int,256>& f, int h) {
    array<int,256> d{};
    for (int x=0;x<256;x++) d[x] = f[x^h] ^ f[x];
    return d;
}

int main() {
    Mat3 S01 = {{{0,1,0},{1,0,0},{0,0,1}}};
    Mat3 S12 = {{{1,0,0},{0,0,1},{0,1,0}}};
    Mat3 E01 = {{{1,1,0},{0,1,0},{0,0,1}}};
    auto apply_gen = [&](int g, int m) -> int {
        Mat3 A = vec8ToTr0(m);
        if (g==0) return tr0ToVec8(mul3(mul3(S01, A), S01));
        if (g==1) return tr0ToVec8(mul3(mul3(S12, A), S12));
        if (g==2) return tr0ToVec8(mul3(mul3(E01, A), E01));
        return tr0ToVec8(trans3(A));
    };
    array<int,256> f{};
    for (int x=0;x<256;x++) f[x] = tr0_eval(x);

    // 1. Print explicit coordinate formulas for g0..g3
    cout << "=== tr0 generators formulas (output coordinate i as xor of input coords) ===\n";
    for (int g=0;g<4;g++) {
        cout << "g" << g << ":\n";
        for (int i=0;i<8;i++) {
            cout << "  out " << i << " = ";
            bool first=true;
            for (int j=0;j<8;j++) {
                if ((apply_gen(g, 1<<j) >> i) & 1) {
                    if (!first) cout << " + ";
                    cout << "x " << j;
                    first = false;
                }
            }
            cout << "\n";
        }
    }

    // 2. BFS orbit words (applying word left-to-right maps h -> rep[h]!)
    vector<int> rep(256, -1);
    vector<vector<int>> word(256);
    vector<int> reps;
    for (int h=1;h<256;h++) {
        if (rep[h]!=-1) continue;
        reps.push_back(h);
        queue<int> q;
        rep[h]=h; word[h]={};
        q.push(h);
        while (!q.empty()) {
            int u=q.front(); q.pop();
            for (int g=0;g<4;g++) {
                int v = apply_gen(g, u);
                if (rep[v]==-1) {
                    rep[v]=h;
                    // g(u) = v, so g(v) = u! Prepend g to word[u] so applying left-to-right sends v -> u -> ... -> h!
                    word[v].clear();
                    word[v].push_back(g);
                    for (int x : word[u]) word[v].push_back(x);
                    q.push(v);
                }
            }
        }
    }
    // Verify!
    for (int h=1;h<256;h++) {
        int cur = h;
        for (int g : word[h]) cur = apply_gen(g, cur);
        assert(cur == rep[h]);
    }

    // 3. Find pf4 witnesses for each rep
    cout << "\n=== pf4 witnesses for the 6 tr0 reps ===\n";
    for (int r : reps) {
        auto d = deriv8(f, r);
        bool found = false;
        for (int i=0;i<8 && !found;i++)
        for (int j=i+1;j<8 && !found;j++)
        for (int k=j+1;k<8 && !found;k++)
        for (int l=k+1;l<8 && !found;l++) {
            int p = (polarMat(d,i,j)&polarMat(d,k,l)) ^ (polarMat(d,i,k)&polarMat(d,j,l)) ^ (polarMat(d,i,l)&polarMat(d,j,k));
            if (p) {
                cout << "rep " << r << ": pf4 (" << i << "," << j << "," << k << "," << l << ") = 1\n";
                found = true;
            }
        }
        assert(found);
    }

    // 4. Find 6x6 left-inverse for D_79 (polarMat of D_79 has rank 6 -> find 6x6 nondegenerate submatrix + inverse!)
    {
        auto d = deriv8(f, 79);
        int M[8][8];
        for (int i=0;i<8;i++) for (int j=0;j<8;j++) M[i][j] = polarMat(d, i, j);
        cout << "\n=== D_79 polarMat (8x8) ===\n";
        for (int i=0;i<8;i++) {
            for (int j=0;j<8;j++) cout << M[i][j] << " ";
            cout << "\n";
        }
        // Find 6 rows/cols with invertible 6x6 submatrix
        for (int skip1=0;skip1<8;skip1++) for (int skip2=skip1+1;skip2<8;skip2++) {
            vector<int> idx;
            for (int i=0;i<8;i++) if (i!=skip1 && i!=skip2) idx.push_back(i);
            // Invert 6x6
            int A[6][12]={0};
            for (int r=0;r<6;r++) {
                for (int c=0;c<6;c++) A[r][c] = M[idx[r]][idx[c]];
                A[r][6+r] = 1;
            }
            bool ok = true;
            for (int c=0;c<6;c++) {
                int piv=-1;
                for (int r=c;r<6;r++) if (A[r][c]) { piv=r; break; }
                if (piv==-1) { ok=false; break; }
                for (int k=0;k<12;k++) swap(A[c][k], A[piv][k]);
                for (int r=0;r<6;r++) if (r!=c && A[r][c])
                    for (int k=0;k<12;k++) A[r][k] ^= A[c][k];
            }
            if (ok) {
                cout << "D_79 6x6 invertible block idx: ";
                for (int x : idx) cout << x << " ";
                cout << "\nInverse 6x8 (Minv * M_full has I_6 in cols idx):\n";
                // Actually matrix_rank_ge_of_left_inv wants Minv : Matrix (Fin 6) (Fin 8) and cols : Fin 6 -> Fin 8
                // Check signature of matrix_rank_ge_of_left_inv in Track15.lean!
                // Print 6x6 inverse matrix on idx:
                for (int r=0;r<6;r++) {
                    cout << "  ";
                    for (int c=0;c<6;c++) cout << A[r][6+c] << " ";
                    cout << "\n";
                }
                goto done79;
            }
        }
        done79:;
    }

    // 5. Find stabilizer words for (1, h2) -> (1, 16) and (2, h2) -> (2, 4)!
    auto find_pair_word = [&](int a0, int b0, int a1, int b1) {
        map<pair<int,int>, vector<int>> dist;
        queue<pair<int,int>> q;
        dist[{a0,b0}] = {};
        q.push({a0,b0});
        while (!q.empty()) {
            auto cur = q.front(); q.pop();
            if (cur == make_pair(a1,b1)) return dist[cur];
            for (int g=0;g<4;g++) {
                pair<int,int> nxt = {apply_gen(g, cur.first), apply_gen(g, cur.second)};
                if (!dist.count(nxt)) {
                    auto w = dist[cur]; w.push_back(g);
                    dist[nxt] = w;
                    q.push(nxt);
                }
            }
        }
        assert(false);
        return vector<int>{};
    };
    cout << "\n=== Stabilizer words for tr0 (4,4,4) pairs ===\n";
    for (int h2 : {16, 17, 20, 21, 80, 81}) {
        auto w = find_pair_word(1, h2, 1, 16);
        cout << "(1," << h2 << ") -> (1,16): [";
        for (size_t i=0;i<w.size();i++) cout << (i?",":"") << w[i];
        cout << "]\n";
    }
    for (int h2 : {4, 6, 128, 130}) {
        auto w = find_pair_word(2, h2, 2, 4);
        cout << "(2," << h2 << ") -> (2,4): [";
        for (size_t i=0;i<w.size();i++) cout << (i?",":"") << w[i];
        cout << "]\n";
    }

    // 6. Inspect im(D_2) cap im(D_4) and unique middle wedge for (2,4)!
    {
        auto d2 = deriv8(f, 2), d4 = deriv8(f, 4);
        cout << "\n=== D_2 and D_4 polarMats ===\n";
        cout << "D_2 rows:\n";
        for (int i=0;i<8;i++) {
            int row=0; for (int j=0;j<8;j++) row |= (polarMat(d2,i,j)<<j);
            if (row) cout << "  r" << i << ": " << bitset<8>(row) << " (" << row << ")\n";
        }
        cout << "D_4 rows:\n";
        for (int i=0;i<8;i++) {
            int row=0; for (int j=0;j<8;j++) row |= (polarMat(d4,i,j)<<j);
            if (row) cout << "  r" << i << ": " << bitset<8>(row) << " (" << row << ")\n";
        }
        // Find basis of im(D_2) cap im(D_4)
        vector<int> im2, im4;
        for (int mask=0;mask<256;mask++) {
            int v2=0, v4=0;
            for (int i=0;i<8;i++) {
                int s2=0, s4=0;
                for (int j=0;j<8;j++) if ((mask>>j)&1) { s2^=polarMat(d2,i,j); s4^=polarMat(d4,i,j); }
                v2 |= s2<<i; v4 |= s4<<i;
            }
            im2.push_back(v2); im4.push_back(v4);
        }
        set<int> s2(im2.begin(), im2.end()), s4(im4.begin(), im4.end());
        cout << "im(D_2) cap im(D_4): ";
        vector<int> inter;
        for (int v : s2) if (s4.count(v)) { cout << v << " "; if (v) inter.push_back(v); }
        cout << "\n";
        // Unique nonzero wedge on 2-dim space {0, u, v, u^v} is u ^ v!
        int u = inter[0], v = inter[1];
        cout << "Unique wedge u=" << u << ", v=" << v << ":\n";
        // Find pf4 of D_2 + wedge(u, v)
        for (int i=0;i<8;i++) for (int j=i+1;j<8;j++) for (int k=j+1;k<8;k++) for (int l=k+1;l<8;l++) {
            auto M = [&](int a, int b) {
                return polarMat(d2,a,b) ^ (((u>>a)&1)&((v>>b)&1)) ^ (((v>>a)&1)&((u>>b)&1));
            };
            int p = (M(i,j)&M(k,l)) ^ (M(i,k)&M(j,l)) ^ (M(i,l)&M(j,k));
            if (p) {
                cout << "pf4(D_2 + W)(" << i << "," << j << "," << k << "," << l << ") = 1\n";
                goto done24;
            }
        }
        done24:;
    }

    // 7. Print D_79 dual witnesses!
    // Check c=0 and c=1 for tr0 h=79
    {
        auto d79 = deriv8(f, 79);
        for (int c=0;c<2;c++) {
            vector<int> pts;
            for (int x=0;x<256;x++) if (d79[x]==c) pts.push_back(x);
            // Build monomials deg <= 2 (37 rows) + target f (row 37)
            // Solve via Gaussian elimination on columns = pts!
            // Actually find minimal-weight dual witness by searching small subsets or RREF on transposed matrix!
            // Basis of deg<=2: 1 (1), x_i (8), x_i x_j (28) -> 37 rows; row 37 = f!
            vector<vector<uint8_t>> A(38, vector<uint8_t>(pts.size(), 0));
            for (size_t idx=0;idx<pts.size();idx++) {
                int x = pts[idx];
                int row = 0;
                A[row++][idx] = 1;
                for (int i=0;i<8;i++) A[row++][idx] = (x>>i)&1;
                for (int i=0;i<8;i++) for (int j=i+1;j<8;j++) A[row++][idx] = ((x>>i)&1)&((x>>j)&1);
                A[row++][idx] = f[x];
            }
            // Solve A * w = e_37!
            int R = 38, C = pts.size();
            vector<int> pivcol;
            int r = 0;
            for (int col=0; col<C && r<R; col++) {
                int p=-1;
                for (int i=r;i<R;i++) if (A[i][col]) { p=i; break; }
                if (p==-1) continue;
                swap(A[r], A[p]);
                for (int i=0;i<R;i++) if (i!=r && A[i][col])
                    for (int j=col;j<C;j++) A[i][j] ^= A[r][j];
                pivcol.push_back(col);
                r++;
            }
            // Wait: we want a solution to A[0..36]*w = 0, A[37]*w = 1 -> put rhs = e_37!
            // Rebuild with augmented rhs column C!
            vector<vector<uint8_t>> B(38, vector<uint8_t>(C+1, 0));
            for (size_t idx=0;idx<pts.size();idx++) {
                int x = pts[idx];
                int row = 0;
                B[row++][idx] = 1;
                for (int i=0;i<8;i++) B[row++][idx] = (x>>i)&1;
                for (int i=0;i<8;i++) for (int j=i+1;j<8;j++) B[row++][idx] = ((x>>i)&1)&((x>>j)&1);
                B[row++][idx] = f[x];
            }
            B[37][C] = 1;
            vector<int> pcol(38, -1);
            r = 0;
            for (int col=0; col<C && r<38; col++) {
                int p=-1;
                for (int i=r;i<38;i++) if (B[i][col]) { p=i; break; }
                if (p==-1) continue;
                swap(B[r], B[p]);
                for (int i=0;i<38;i++) if (i!=r && B[i][col])
                    for (int j=col;j<=C;j++) B[i][j] ^= B[r][j];
                pcol[r] = col;
                r++;
            }
            vector<int> w(C, 0);
            for (int i=0;i<r;i++) w[pcol[i]] = B[i][C];
            vector<int> wit;
            for (int j=0;j<C;j++) if (w[j]) wit.push_back(pts[j]);
            // Verify!
            int s0=0, sf=0;
            for (int x : wit) { s0^=1; sf^=f[x]; assert(d79[x]==c); }
            assert(s0==0 && sf==1);
            for (int i=0;i<8;i++) { int s=0; for (int x : wit) s^=(x>>i)&1; assert(s==0); }
            for (int i=0;i<8;i++) for (int j=0;j<8;j++) { int s=0; for (int x : wit) s^=((x>>i)&1)&((x>>j)&1); assert(s==0); }
            cout << "tr0 h=79 c=" << c << " dual_wit(" << wit.size() << "): [";
            for (size_t i=0;i<wit.size();i++) cout << (i?",":"") << wit[i];
            cout << "]\n";
        }
    }

    // 8. Print compact Lean table for tr0NormWord (256 entries)
    cout << "\n=== tr0NormWord Lean match ===\n";
    for (int h=0;h<256;h++) {
        cout << "  | " << h << " => [";
        for (size_t i=0;i<word[h].size();i++) cout << (i?", ":"") << word[h][i];
        cout << "]";
        if (h%4==3) cout << "\n";
    }
    return 0;
}
