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
    array<int,256> f{}, d48{};
    for (int x=0;x<256;x++) f[x] = rk2_eval(x);
    for (int x=0;x<256;x++) d48[x] = f[x^48]^f[x];

    // 1. Check 4-point squares for u in {8, 10} (c in {0, 1}, cb in {0, 1}, d=0 or d=b):
    cout << "=== 4-point squares for MC2 u=8,10 (c*h non-affine on {D_48=c, d=0 or d=b, b=cb}) ===\n";
    for (int is_bd = 0; is_bd < 2; is_bd++) {
        for (int c = 0; c < 2; c++) {
            for (int cb = 1; cb < 2; cb++) {
                int dv = is_bd ? cb : 0;
                vector<int> pts;
                for (int x=0;x<256;x++) {
                    if (d48[x]==c && ((x>>1)&1)==cb && ((x>>3)&1)==dv && ((x>>7)&1)==0) pts.push_back(x);
                }
                bool found = false;
                for (size_t i=0;i<pts.size()&&!found;i++)
                for (size_t j=i+1;j<pts.size()&&!found;j++)
                for (size_t k=j+1;k<pts.size()&&!found;k++) {
                    int x0=pts[i], x1=pts[j], x2=pts[k], x3=x0^x1^x2;
                    if (d48[x3]!=c || ((x3>>1)&1)!=cb || ((x3>>3)&1)!=dv || ((x3>>7)&1)!=0) continue;
                    auto ch = [](int x){ return ((x>>2)&1)&((x>>6)&1); };
                    if ((ch(x0)^ch(x1)^ch(x2)^ch(x3)) == 1) {
                        cout << "  mode=" << (is_bd?"b=d":"d=0") << " c=" << c << " cb=" << cb
                             << ": [" << x0 << ", " << x1 << ", " << x2 << ", " << x3 << "]\n";
                        found = true;
                    }
                }
                assert(found);
            }
        }
    }

    // 2. Emit ALL 253 MC2 half-witnesses for c=0 and c=1 on ha=48!
    // Check if we can even shrink witnesses by trying both eps=0 and eps=1 and picking smaller!
    ofstream out("/home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track15_det3_and_truncmul5/stage4c_mc2_wits.lean.inc");
    for (int c = 0; c < 2; c++) {
        int maxs = 0;
        out << "def rk2Mc2Wit" << c << " : Fin 256 → Bool × List (Fin 256)\n";
        for (int u = 1; u < 256; u++) {
            if (u == 8 || u == 10) continue;
            vector<int> p0, p1;
            for (int x=0;x<256;x++) if (d48[x]==c) {
                if (__builtin_parity(u&x)==0) p0.push_back(x); else p1.push_back(x);
            }
            auto w0 = find_dual_witness(p0, f);
            auto w1 = find_dual_witness(p1, f);
            bool use1 = w0.empty() || (!w1.empty() && w1.size() < w0.size());
            auto& w = use1 ? w1 : w0;
            assert(!w.empty());
            maxs = max(maxs, (int)w.size());
            out << "  | " << u << " => (" << (use1 ? "true" : "false") << ", [";
            for (size_t i=0;i<w.size();i++) out << (i?",":"") << w[i];
            out << "])\n";
        }
        out << "  | _ => (false, [])\n\n";
        cout << "Emitted rk2Mc2Wit" << c << ": 253 witnesses, max len=" << maxs << "\n";
    }
    out.close();

    // 3. For (1, 128): emit ALL 10 splits of c*g + f*h on 4 vars (c=bit2, f=bit4, g=bit5, h=bit6)
    //    with explicit 3-vector basis (e1, e2, e3) in {0..255} on which b*d, W1, W2 ALL vanish and D_{e1}D_{e2}D_{e3} f = 1!
    cout << "\n=== (1, 128) exact 3-vector vanishing triples for all 10 splits of c*g + f*h ===\n";
    auto wedge4 = [](int u, int v) {
        int m=0, idx=0;
        for (int i=0;i<4;i++) for (int j=i+1;j<4;j++,idx++)
            if ((((u>>i)&1)&((v>>j)&1)) ^ (((v>>i)&1)&((u>>j)&1))) m|=(1<<idx);
        return m;
    };
    int target = wedge4(1<<0, 1<<2) ^ wedge4(1<<1, 1<<3);
    // Actually map ANY rank-2 symmetric 4x4 matrix W1 (6 bits) with W1 + W2 = c*g+f*h (also rank-2):
    // There are 20 ordered pairs (W1, W2) = 10 unordered splits!
    auto lift4 = [](int m4) {
        return ((m4&1)<<2) | (((m4>>1)&1)<<4) | (((m4>>2)&1)<<5) | (((m4>>3)&1)<<6);
    };
    vector<tuple<int,int,int>> w4;
    for (int u=1;u<16;u++) for (int v=u+1;v<16;v++) if ((u^v)>v) w4.push_back({u,v,wedge4(u,v)});
    for (size_t i=0;i<w4.size();i++) for (size_t j=i+1;j<w4.size();j++) {
        if ((get<2>(w4[i]) ^ get<2>(w4[j])) != target) continue;
        int m1 = get<2>(w4[i]), m2 = get<2>(w4[j]);
        int u1 = lift4(get<0>(w4[i])), v1 = lift4(get<1>(w4[i]));
        int u2 = lift4(get<0>(w4[j])), v2 = lift4(get<1>(w4[j]));
        // Find 3 vectors e1, e2, e3 (bitmasks in 0..255) where b*d, W1, W2 vanish on all 3 pairs AND f has 3rd deriv 1!
        auto evalW = [](int u, int v, int x, int y) {
            return (__builtin_parity(u&x)&__builtin_parity(v&y)) ^ (__builtin_parity(v&x)&__builtin_parity(u&y));
        };
        auto evalBD = [](int x, int y) {
            return (((x>>1)&1)&((y>>3)&1)) ^ (((x>>3)&1)&((y>>1)&1));
        };
        bool found = false;
        for (int e1=1;e1<256&&!found;e1++)
        for (int e2=e1+1;e2<256&&!found;e2++) {
            if (evalBD(e1,e2) || evalW(u1,v1,e1,e2) || evalW(u2,v2,e1,e2)) continue;
            for (int e3=e2+1;e3<256&&!found;e3++) {
                if (evalBD(e1,e3) || evalBD(e2,e3)) continue;
                if (evalW(u1,v1,e1,e3) || evalW(u1,v1,e2,e3)) continue;
                if (evalW(u2,v2,e1,e3) || evalW(u2,v2,e2,e3)) continue;
                int s = f[0]^f[e1]^f[e2]^f[e3]^f[e1^e2]^f[e1^e3]^f[e2^e3]^f[e1^e2^e3];
                if (s) {
                    cout << "  W1_bits=" << m1 << " W2_bits=" << m2
                         << " -> (e1=" << e1 << ", e2=" << e2 << ", e3=" << e3 << ")\n";
                    found = true;
                }
            }
        }
        assert(found);
    }
    return 0;
}
