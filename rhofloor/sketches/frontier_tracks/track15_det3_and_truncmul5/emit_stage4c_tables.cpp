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
Mat3 vec8ToRk2(int m) {
    Mat3 A{};
    A[0][0]=(m>>0)&1; A[0][1]=(m>>1)&1; A[0][2]=(m>>2)&1;
    A[1][0]=(m>>3)&1; A[1][1]=A[0][0]^1; A[1][2]=(m>>4)&1;
    A[2][0]=(m>>5)&1; A[2][1]=(m>>6)&1; A[2][2]=(m>>7)&1;
    return A;
}
int rk2ToVec8(const Mat3& A) {
    return (A[0][0]<<0)|(A[0][1]<<1)|(A[0][2]<<2)|(A[1][0]<<3)|(A[1][2]<<4)|(A[2][0]<<5)|(A[2][1]<<6)|(A[2][2]<<7);
}
int rk2_eval(int m) { return det3_mat(vec8ToRk2(m)); }

vector<int> find_dual_witness(const vector<int>& pts, const array<int,256>& f) {
    int M = pts.size();
    vector<uint64_t> mat(M, 0);
    vector<vector<uint64_t>> comb(M, vector<uint64_t>((M+63)/64, 0));
    for (int k=0;k<M;k++) {
        int x = pts[k];
        int r = 0;
        mat[k] |= (1ULL << r++);
        for (int i=0;i<8;i++) { if ((x>>i)&1) mat[k] |= (1ULL << r); r++; }
        for (int i=0;i<8;i++) for (int j=i+1;j<8;j++) {
            if (((x>>i)&1)&((x>>j)&1)) mat[k] |= (1ULL << r); r++;
        }
        if (f[x]) mat[k] |= (1ULL << 37);
        comb[k][k/64] |= (1ULL << (k%64));
    }
    int WC = comb[0].size();
    int cur = 0;
    for (int col=0; col<=37; col++) {
        int piv=-1;
        for (int r=cur; r<M; r++) if ((mat[r]>>col)&1) { piv=r; break; }
        if (piv==-1) continue;
        swap(mat[cur], mat[piv]); swap(comb[cur], comb[piv]);
        for (int r=0; r<M; r++) if (r!=cur && ((mat[r]>>col)&1)) {
            mat[r] ^= mat[cur];
            for (int w=0;w<WC;w++) comb[r][w] ^= comb[cur][w];
        }
        cur++;
    }
    for (int r=0;r<cur;r++) {
        if (mat[r] == (1ULL << 37)) {
            vector<int> wit;
            for (int k=0;k<M;k++) if ((comb[r][k/64]>>(k%64))&1) wit.push_back(pts[k]);
            return wit;
        }
    }
    return {};
}

int main() {
    Mat3 S01 = {{{0,1,0},{1,0,0},{0,0,1}}};
    Mat3 E01 = {{{1,1,0},{0,1,0},{0,0,1}}};
    Mat3 R20 = {{{1,0,0},{0,1,0},{1,0,1}}};
    Mat3 C02 = {{{1,0,1},{0,1,0},{0,0,1}}};
    auto apply_gen = [&](int g, int m) -> int {
        Mat3 A = vec8ToRk2(m);
        if (g==0) return rk2ToVec8(mul3(mul3(S01, A), S01));
        if (g==1) return rk2ToVec8(mul3(mul3(E01, A), E01));
        if (g==2) return rk2ToVec8(mul3(R20, A));
        if (g==3) return rk2ToVec8(mul3(A, C02));
        return rk2ToVec8(trans3(A));
    };
    auto apply_dir = [&](int g, int h) -> int { return apply_gen(g, h) ^ apply_gen(g, 0); };

    array<int,256> f{}, d48{};
    for (int x=0;x<256;x++) f[x] = rk2_eval(x);
    for (int x=0;x<256;x++) d48[x] = f[x^48]^f[x];

    // 1. Emit rk2NormWord
    vector<int> rep(256, -1);
    vector<vector<int>> word(256);
    for (int h=1;h<256;h++) {
        if (rep[h]!=-1) continue;
        queue<int> q; rep[h]=h; word[h]={}; q.push(h);
        while (!q.empty()) {
            int u=q.front(); q.pop();
            for (int g=0;g<5;g++) {
                int v = apply_dir(g, u);
                if (rep[v]==-1) {
                    rep[v]=h;
                    word[v].clear(); word[v].push_back(g);
                    for (int x : word[u]) word[v].push_back(x);
                    q.push(v);
                }
            }
        }
    }
    ofstream out("/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track15_det3_and_truncmul5/stage4c_tables.lean.inc");
    out << "def rk2NormWord : Fin 256 → List (Fin 5)\n";
    for (int h=0;h<256;h++) {
        out << "  | " << h << " => [";
        for (size_t i=0;i<word[h].size();i++) out << (i?", ":"") << word[h][i];
        out << "]";
        if (h%4==3) out << "\n";
    }
    out << "\n";

    // 2. Emit MC2 half-witness tables for (48, 76) and (48, 68), c=false and c=true!
    // Check: how big are the witnesses? Let's print max size too!
    int max_sz = 0, total_wits = 0;
    for (int p2 : {76, 68}) {
        for (int c = 0; c < 2; c++) {
            out << "def rk2Mc2Wit_" << p2 << "_" << c << " : Fin 256 → Bool × List (Fin 256)\n";
            for (int u = 1; u < 256; u++) {
                if (__builtin_parity(u & 48) || __builtin_parity(u & p2)) continue;
                if (p2 == 68 && (u == 8 || u == 10)) continue;
                vector<int> p0, p1;
                for (int x=0;x<256;x++) if (d48[x]==c) {
                    if (__builtin_parity(u&x)==0) p0.push_back(x); else p1.push_back(x);
                }
                auto w0 = find_dual_witness(p0, f);
                auto w1 = find_dual_witness(p1, f);
                bool use1 = w0.empty() || (!w1.empty() && w1.size() < w0.size());
                auto& w = use1 ? w1 : w0;
                assert(!w.empty());
                max_sz = max(max_sz, (int)w.size());
                total_wits++;
                out << "  | " << u << " => (" << (use1 ? "true" : "false") << ", [";
                for (size_t i=0;i<w.size();i++) out << (i?", ":"") << w[i];
                out << "])\n";
            }
            out << "  | _ => (false, [])\n\n";
        }
    }
    out.close();
    cout << "Emitted stage4c_tables.lean.inc: total MC2 witnesses=" << total_wits << ", max witness len=" << max_sz << "\n";

    // 3. Also check (2,4), (2,68), (4,130), (4,16), (48,68) exact zero/equality rows of polarMat!
    auto pm = [&](int h, int i, int j) {
        return (f[h^(1<<i)^(1<<j)]^f[(1<<i)^(1<<j)]^f[h^(1<<i)]^f[1<<i]^f[h^(1<<j)]^f[1<<j]^f[h]^f[0]);
    };
    cout << "\n=== Row profiles of polarMat for canonical (4,4,4) pairs ===\n";
    for (int h : {2, 4, 16, 48, 68, 130}) {
        cout << "D_" << h << " rows:\n";
        for (int i=0;i<8;i++) {
            int row=0; for (int j=0;j<8;j++) row |= pm(h,i,j)<<j;
            cout << "  r" << i << ": " << bitset<8>(row) << " (" << row << ")\n";
        }
    }
    return 0;
}
