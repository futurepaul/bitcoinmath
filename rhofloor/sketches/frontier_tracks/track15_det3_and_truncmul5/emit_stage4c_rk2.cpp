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
    assert((A[0][0]^A[1][1])==1);
    return (A[0][0]<<0)|(A[0][1]<<1)|(A[0][2]<<2)|(A[1][0]<<3)|(A[1][2]<<4)|(A[2][0]<<5)|(A[2][1]<<6)|(A[2][2]<<7);
}
int rk2_eval(int m) { return det3_mat(vec8ToRk2(m)); }

int polarMat(const array<int,256>& q, int i, int j) {
    return q[(1<<i)^(1<<j)] ^ q[1<<i] ^ q[1<<j] ^ q[0];
}
array<int,256> deriv8(const array<int,256>& f, int h) {
    array<int,256> d{};
    for (int x=0;x<256;x++) d[x] = f[x^h] ^ f[x];
    return d;
}
int quad_rank8(const array<int,256>& q) {
    int M[8]={0};
    for (int i=0;i<8;i++) for (int j=0;j<8;j++) if (polarMat(q,i,j)) M[i]|=(1<<j);
    int rk=0;
    for (int col=0;col<8;col++) {
        int piv=-1; for (int r=rk;r<8;r++) if ((M[r]>>col)&1){piv=r;break;}
        if (piv==-1) continue;
        swap(M[rk], M[piv]);
        for (int r=0;r<8;r++) if (r!=rk && ((M[r]>>col)&1)) M[r]^=M[rk];
        rk++;
    }
    return rk;
}

vector<int> find_dual_witness(const vector<int>& pts, const array<int,256>& f) {
    int M = pts.size();
    int R = 37;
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

    array<int,256> f{};
    for (int x=0;x<256;x++) f[x] = rk2_eval(x);
    vector<int> rk(256, 0);
    for (int h=1;h<256;h++) rk[h] = quad_rank8(deriv8(f, h));

    // 1. Print explicit coordinate formulas for g0..g4 (c0 + L x)
    cout << "=== rk2_1 5 affine involution generators ===\n";
    for (int g=0;g<5;g++) {
        int c0 = apply_gen(g, 0);
        cout << "g" << g << " (c0=" << c0 << "):\n";
        for (int i=0;i<8;i++) {
            cout << "  out " << i << " = ";
            bool first=true;
            if ((c0>>i)&1) { cout << "1"; first=false; }
            for (int j=0;j<8;j++) if ((apply_dir(g, 1<<j)>>i)&1) {
                if (!first) cout << " + ";
                cout << "x " << j; first=false;
            }
            cout << "\n";
        }
    }

    // 2. BFS orbit words (left-to-right maps h -> rep[h]!)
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
            for (int g=0;g<5;g++) {
                int v = apply_dir(g, u);
                if (rep[v]==-1) {
                    rep[v]=h;
                    word[v].clear();
                    word[v].push_back(g);
                    for (int x : word[u]) word[v].push_back(x);
                    q.push(v);
                }
            }
        }
    }
    for (int h=1;h<256;h++) {
        int cur = h;
        for (int g : word[h]) cur = apply_dir(g, cur);
        assert(cur == rep[h]);
    }
    cout << "\n=== 12 orbit reps ===\n";
    for (int r : reps) cout << "  rep " << r << " (rk=" << rk[r] << ")\n";

    // 3. pf4 witnesses for rk=4 reps, and 6x6 left-inverses for rk=6 reps!
    cout << "\n=== pf4 witnesses for rk=4 reps ===\n";
    for (int r : reps) if (rk[r] == 4) {
        auto d = deriv8(f, r);
        bool found = false;
        for (int i=0;i<8&&!found;i++) for (int j=i+1;j<8&&!found;j++)
        for (int k=j+1;k<8&&!found;k++) for (int l=k+1;l<8&&!found;l++) {
            int p = (polarMat(d,i,j)&polarMat(d,k,l)) ^ (polarMat(d,i,k)&polarMat(d,j,l)) ^ (polarMat(d,i,l)&polarMat(d,j,k));
            if (p) { cout << "  rep " << r << ": pf4 (" << i << "," << j << "," << k << "," << l << ") = 1\n"; found=true; }
        }
        assert(found);
    }
    cout << "\n=== 6x6 left-inverses for rk=6 reps ===\n";
    for (int r : reps) if (rk[r] == 6) {
        auto d = deriv8(f, r);
        int M[8][8];
        for (int i=0;i<8;i++) for (int j=0;j<8;j++) M[i][j] = polarMat(d, i, j);
        bool done = false;
        for (int s1=0;s1<8&&!done;s1++) for (int s2=s1+1;s2<8&&!done;s2++) {
            vector<int> idx;
            for (int i=0;i<8;i++) if (i!=s1 && i!=s2) idx.push_back(i);
            int A[6][12]={0};
            for (int rr=0;rr<6;rr++) {
                for (int cc=0;cc<6;cc++) A[rr][cc] = M[idx[rr]][idx[cc]];
                A[rr][6+rr] = 1;
            }
            bool ok = true;
            for (int cc=0;cc<6;cc++) {
                int piv=-1; for (int rr=cc;rr<6;rr++) if (A[rr][cc]){piv=rr;break;}
                if (piv==-1){ok=false;break;}
                for (int k=0;k<12;k++) swap(A[cc][k], A[piv][k]);
                for (int rr=0;rr<6;rr++) if (rr!=cc && A[rr][cc])
                    for (int k=0;k<12;k++) A[rr][k] ^= A[cc][k];
            }
            if (ok) {
                cout << "  rep " << r << " idx: ![" << idx[0] << "," << idx[1] << "," << idx[2] << "," << idx[3] << "," << idx[4] << "," << idx[5] << "]\n";
                cout << "    inv: ![";
                for (int rr=0;rr<6;rr++) {
                    cout << (rr?", ![":"![");
                    for (int cc=0;cc<6;cc++) cout << (cc?",":"") << A[rr][6+cc];
                    cout << "]";
                }
                cout << "]\n";
                done = true;
            }
        }
        assert(done);
    }

    // 4. Verify B1 for all 12 reps!
    int b1_fail = 0;
    for (int r : reps) {
        auto dr = deriv8(f, r);
        for (int b=1;b<256;b++) if (b != r) {
            auto db = deriv8(f, b);
            int seen = 0;
            for (int x=0;x<256;x++) seen |= (1 << (dr[x]*2 + db[x]));
            if (seen != 15) b1_fail++;
        }
    }
    cout << "\n=== B1 check across all 12 reps: fails = " << b1_fail << " ===\n";

    // Helper: BFS pair stabilizer word!
    auto find_pair_word = [&](int a0, int b0, int a1, int b1) -> vector<int> {
        map<pair<int,int>, vector<int>> dist;
        queue<pair<int,int>> q;
        dist[{a0,b0}] = {};
        q.push({a0,b0});
        while (!q.empty()) {
            auto cur = q.front(); q.pop();
            if (cur == make_pair(a1,b1)) return dist[cur];
            for (int g=0;g<5;g++) {
                pair<int,int> nxt = {apply_dir(g, cur.first), apply_dir(g, cur.second)};
                if (!dist.count(nxt)) {
                    auto w = dist[cur]; w.push_back(g);
                    dist[nxt] = w; q.push(nxt);
                }
            }
        }
        return {-1};
    };

    // 5. Check c=1 planes for all 12 reps!
    cout << "\n=== c=1 partners for all 12 reps ===\n";
    for (int r : reps) {
        auto dr = deriv8(f, r);
        vector<int> ps;
        for (int h2=1;h2<256;h2++) if (h2 != r) {
            auto d12 = deriv8(dr, h2);
            bool all1 = true;
            for (int x=0;x<256;x++) if (d12[x]!=1){all1=false;break;}
            if (all1) ps.push_back(h2);
        }
        if (!ps.empty()) {
            cout << "  rep " << r << " (rk=" << rk[r] << "): " << ps.size() << " partners: ";
            for (int h2 : ps) cout << h2 << "(rk=" << rk[h2] << ",r3=" << rk[r^h2] << ") ";
            cout << "\n";
        }
    }

    // Stabilizer words for c=1 with h1=48!
    cout << "\n=== c=1 stabilizer words for h1=48 ===\n";
    {
        auto d48 = deriv8(f, 48);
        int canonA = -1;
        for (int h2=1;h2<256;h2++) if (h2 != 48) {
            auto d12 = deriv8(d48, h2);
            bool all1 = true; for (int x=0;x<256;x++) if (d12[x]!=1){all1=false;break;}
            if (!all1) continue;
            if (rk[h2] == 4) {
                auto w = find_pair_word(48, h2, 48, 68);
                cout << "  (48," << h2 << ") [rk4] -> (48,68): [";
                for (size_t i=0;i<w.size();i++) cout << (i?",":"") << w[i];
                cout << "]\n";
            } else {
                if (canonA == -1) canonA = h2;
                auto w = find_pair_word(48, h2, 48, canonA);
                cout << "  (48," << h2 << ") [rk6] -> (48," << canonA << "): [";
                for (size_t i=0;i<w.size();i++) cout << (i?",":"") << w[i];
                cout << "]\n";
            }
        }
        // Dual witnesses for r=47 and r=48!
        for (int r : {47, 48}) {
            auto dr = deriv8(f, r);
            for (int c=0;c<2;c++) {
                vector<int> pts;
                for (int x=0;x<256;x++) if (dr[x]==c) pts.push_back(x);
                auto wit = find_dual_witness(pts, f);
                cout << "  dual_wit r=" << r << " c=" << c << " (sz=" << wit.size() << "): [";
                for (size_t i=0;i<wit.size();i++) cout << (i?",":"") << wit[i];
                cout << "]\n";
            }
        }
        // Check how many P-inv u on (48, canonA) and (48, 68) have witnesses on u=0 or u=1!
        for (int p2 : {canonA, 68}) {
            int ok01 = 0, surv = 0;
            for (int c=0;c<2;c++) {
                for (int u=1;u<256;u++) {
                    if (__builtin_parity(u&48) || __builtin_parity(u&p2)) continue;
                    vector<int> p0, p1;
                    for (int x=0;x<256;x++) if (d48[x]==c) {
                        if (__builtin_parity(u&x)==0) p0.push_back(x); else p1.push_back(x);
                    }
                    auto w0 = find_dual_witness(p0, f);
                    auto w1 = find_dual_witness(p1, f);
                    if (!w0.empty() || !w1.empty()) ok01++;
                    else { surv++; cout << "  MC2 survivor on (48," << p2 << ") c=" << c << " u=" << u << "\n"; }
                }
            }
            cout << "  MC2 plane (48," << p2 << "): killed_by_half=" << ok01 << ", surv=" << surv << "\n";
        }
    }

    // 6. Case A (4,4,4) planes with r1 in {1, 2, 4, 48, 56} and c=0!
    cout << "\n=== Case A (4,4,4) planes (c=0) for rk-4 reps ===\n";
    vector<pair<int,int>> canons444 = {{2,4}, {2,68}, {4,130}, {4,16}, {48,68}};
    for (int r1 : {1, 2, 4, 48, 56}) {
        auto d1 = deriv8(f, r1);
        vector<int> h2s;
        for (int h2=1;h2<256;h2++) {
            if (h2==r1 || rk[h2]!=4 || rk[r1^h2]!=4) continue;
            auto d12 = deriv8(d1, h2);
            bool all0=true; for (int x=0;x<256;x++) if (d12[x]!=0){all0=false;break;}
            if (all0) h2s.push_back(h2);
        }
        cout << "  r1=" << r1 << " (" << h2s.size() << " partners):\n";
        for (int h2 : h2s) {
            bool matched = false;
            for (auto [ca, cb] : canons444) {
                // Allow mapping (r1, h2) to (ca, cb) OR (cb, ca) OR any basis of {ca, cb, ca^cb}!
                int bs[6][2] = {{ca,cb},{cb,ca},{ca,ca^cb},{ca^cb,ca},{cb,ca^cb},{ca^cb,cb}};
                for (int k=0;k<6 && !matched;k++) {
                    auto w = find_pair_word(r1, h2, bs[k][0], bs[k][1]);
                    if (w.empty() || w[0] != -1) {
                        cout << "    (" << r1 << "," << h2 << ") -> (" << bs[k][0] << "," << bs[k][1]
                             << ") [canon (" << ca << "," << cb << ")]: [";
                        for (size_t i=0;i<w.size();i++) cout << (i?",":"") << w[i];
                        cout << "]\n";
                        matched = true;
                    }
                }
                if (matched) break;
            }
            assert(matched);
        }
    }

    // 7. Inspect (2,4), (2,68), (4,130) im cap im & pf4!
    cout << "\n=== (2,4), (2,68), (4,130) im cap im & pf4 ===\n";
    for (auto [p, q] : vector<pair<int,int>>{{2,4}, {2,68}, {4,130}}) {
        auto dp = deriv8(f, p), dq = deriv8(f, q);
        set<int> sp, sq;
        for (int m=0;m<256;m++) {
            int vp=0, vq=0;
            for (int i=0;i<8;i++) {
                int a=0, b=0;
                for (int j=0;j<8;j++) if ((m>>j)&1) { a^=polarMat(dp,i,j); b^=polarMat(dq,i,j); }
                vp|=a<<i; vq|=b<<i;
            }
            sp.insert(vp); sq.insert(vq);
        }
        vector<int> inter;
        for (int v : sp) if (sq.count(v) && v) inter.push_back(v);
        int u = inter[0], v = inter[1];
        cout << "  (" << p << "," << q << ") inter={";
        for (int z : inter) cout << z << " ";
        cout << "} u=" << u << " v=" << v << " ";
        // Find pf4 of dp + wedge(u,v)
        for (int i=0;i<8;i++) for (int j=i+1;j<8;j++) for (int k=j+1;k<8;k++) for (int l=k+1;l<8;l++) {
            auto M = [&](int a, int b) {
                return polarMat(dp,a,b) ^ (((u>>a)&1)&((v>>b)&1)) ^ (((v>>a)&1)&((u>>b)&1));
            };
            if ((M(i,j)&M(k,l)) ^ (M(i,k)&M(j,l)) ^ (M(i,l)&M(j,k))) {
                cout << "pf4(" << i << "," << j << "," << k << "," << l << ")=1\n";
                goto next_pq;
            }
        }
        next_pq:;
    }

    // 8. Check Case A e_i-planes (r1 = 128, r2 in rk4 reps)!
    cout << "\n=== Case A e_i-planes: which rk4 reps satisfy D_{128} D_{r2} = 0? ===\n";
    auto d128 = deriv8(f, 128);
    for (int r2 : {1, 2, 4, 48, 56}) {
        auto d12 = deriv8(d128, r2);
        bool all0 = true; for (int x=0;x<256;x++) if (d12[x]!=0){all0=false;break;}
        cout << "  (128, " << r2 << "): D12=0? " << all0 << " rk(128^r2)=" << rk[128^r2] << "\n";
    }
    return 0;
}
