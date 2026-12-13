#include <bits/stdc++.h>
#include <cassert>
using namespace std;

// Helper for 3x3 matrices over F2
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

// Track15 Vec 8 for tr0: (a,b,c,d,e,f,g,h), i = a+e
Mat3 vec8ToTr0(int m) {
    Mat3 A{};
    A[0][0]=(m>>0)&1; A[0][1]=(m>>1)&1; A[0][2]=(m>>2)&1;
    A[1][0]=(m>>3)&1; A[1][1]=(m>>4)&1; A[1][2]=(m>>5)&1;
    A[2][0]=(m>>6)&1; A[2][1]=(m>>7)&1; A[2][2]=A[0][0]^A[1][1];
    return A;
}
int tr0ToVec8(const Mat3& A) {
    int m=0;
    m |= A[0][0]<<0; m |= A[0][1]<<1; m |= A[0][2]<<2;
    m |= A[1][0]<<3; m |= A[1][1]<<4; m |= A[1][2]<<5;
    m |= A[2][0]<<6; m |= A[2][1]<<7;
    return m;
}
int tr0_eval(int m) { return det3_mat(vec8ToTr0(m)); }

// Track15 Vec 8 for rk2_1: (a,b,c,d,f,g,h,i), e = a+1
Mat3 vec8ToRk2_1(int m) {
    Mat3 A{};
    A[0][0]=(m>>0)&1; A[0][1]=(m>>1)&1; A[0][2]=(m>>2)&1;
    A[1][0]=(m>>3)&1; A[1][1]=A[0][0]^1; A[1][2]=(m>>4)&1;
    A[2][0]=(m>>5)&1; A[2][1]=(m>>6)&1; A[2][2]=(m>>7)&1;
    return A;
}
int rk2_1_eval(int m) { return det3_mat(vec8ToRk2_1(m)); }

// Polar rank of a quadratic boolean function on 8 vars
int quad_rank8(const array<int,256>& q) {
    int M[8]={0};
    for (int i=0;i<8;i++) for (int j=0;j<8;j++) {
        int v = q[(1<<i)^(1<<j)] ^ q[1<<i] ^ q[1<<j] ^ q[0];
        if (v) M[i] |= (1<<j);
    }
    int rk=0;
    for (int col=0;col<8;col++) {
        int piv=-1;
        for (int r=rk;r<8;r++) if ((M[r]>>col)&1) { piv=r; break; }
        if (piv==-1) continue;
        swap(M[rk], M[piv]);
        for (int r=0;r<8;r++) if (r!=rk && ((M[r]>>col)&1)) M[r]^=M[rk];
        rk++;
    }
    return rk;
}

array<int,256> deriv8(const array<int,256>& f, int h) {
    array<int,256> d{};
    for (int x=0;x<256;x++) d[x] = f[x^h] ^ f[x];
    return d;
}

int main() {
    // 1. Test 4 generators of Aut(tr0)
    Mat3 S01 = {{{0,1,0},{1,0,0},{0,0,1}}};
    Mat3 S12 = {{{1,0,0},{0,0,1},{0,1,0}}};
    Mat3 E01 = {{{1,1,0},{0,1,0},{0,0,1}}}; // inverse is itself!
    auto apply_tr0_gen = [&](int g, int m) -> int {
        Mat3 A = vec8ToTr0(m);
        if (g==0) return tr0ToVec8(mul3(mul3(S01, A), S01));
        if (g==1) return tr0ToVec8(mul3(mul3(S12, A), S12));
        if (g==2) return tr0ToVec8(mul3(mul3(E01, A), E01));
        return tr0ToVec8(trans3(A));
    };
    // Verify all 4 generators preserve tr0_eval and are linear involutions!
    for (int g=0;g<4;g++) {
        for (int x=0;x<256;x++) {
            assert(tr0_eval(apply_tr0_gen(g,x)) == tr0_eval(x));
            assert(apply_tr0_gen(g, apply_tr0_gen(g,x)) == x);
        }
        // Check linearity
        for (int i=0;i<8;i++) for (int j=0;j<8;j++) {
            assert(apply_tr0_gen(g, (1<<i)^(1<<j)) == (apply_tr0_gen(g,1<<i) ^ apply_tr0_gen(g,1<<j)));
        }
    }
    // Print explicit formulas for the 4 tr0 generators!
    cout << "=== tr0 4 generators (columns on basis e_0..e_7) ===\n";
    for (int g=0;g<4;g++) {
        cout << "  g" << g << ": ";
        for (int i=0;i<8;i++) cout << apply_tr0_gen(g, 1<<i) << " ";
        cout << "\n";
    }
    // BFS to check group order and h-orbits on tr0
    array<int,256> f_tr0{};
    for (int x=0;x<256;x++) f_tr0[x] = tr0_eval(x);
    vector<int> rk_tr0(256, 0);
    for (int h=1;h<256;h++) rk_tr0[h] = quad_rank8(deriv8(f_tr0, h));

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
                int v = apply_tr0_gen(g, u);
                if (rep[v]==-1) {
                    rep[v]=h;
                    word[v]=word[u];
                    word[v].push_back(g); // applying word[v] in reverse maps v -> h!
                    q.push(v);
                }
            }
        }
    }
    cout << "tr0 h-orbit reps (" << reps.size() << "): ";
    int maxw=0;
    for (int r : reps) {
        int cnt=0;
        for (int h=1;h<256;h++) if (rep[h]==r) { cnt++; maxw=max(maxw,(int)word[h].size()); }
        cout << r << "(rk=" << rk_tr0[r] << ",sz=" << cnt << ") ";
    }
    cout << " max_word_len=" << maxw << "\n";

    // Check which h-orbits appear in c=1 planes on tr0!
    set<int> c1_reps;
    int c1_pairs=0;
    for (int h1=1;h1<256;h1++) for (int h2=1;h2<256;h2++) {
        if (h1==h2) continue;
        auto d1 = deriv8(f_tr0, h1);
        auto d12 = deriv8(d1, h2);
        bool all1=true;
        for (int x=0;x<256;x++) if (d12[x]!=1) { all1=false; break; }
        if (all1) { c1_pairs++; c1_reps.insert(rep[h1]); }
    }
    cout << "tr0 c=1 ordered pairs=" << c1_pairs << ", h-orbit reps appearing: ";
    for (int r : c1_reps) cout << r << "(rk=" << rk_tr0[r] << ") ";
    cout << "\n";

    // Check (4,4,4) planes with h1 in {1, 2} (the two rk-4 orbit reps!)
    for (int h1 : reps) if (rk_tr0[h1]==4) {
        auto d1 = deriv8(f_tr0, h1);
        vector<int> h2s;
        for (int h2=1;h2<256;h2++) {
            if (h2==h1 || rk_tr0[h2]!=4 || rk_tr0[h1^h2]!=4) continue;
            auto d12 = deriv8(d1, h2);
            bool all0=true;
            for (int x=0;x<256;x++) if (d12[x]!=0) { all0=false; break; }
            if (all0) h2s.push_back(h2);
        }
        cout << "tr0 (4,4,4) with h1=" << h1 << ": count of h2 = " << h2s.size() << " : ";
        for (int h2 : h2s) cout << h2 << " ";
        cout << "\n";
    }

    // 2. Now check rk2_1!
    // What is the linear automorphism group of det3_rk2_a1?
    // Remember: rk2_1 is det3 restricted to a + e = 1 (linear part a + e = 0 on tangent space, shift e = a + 1).
    // Wait: P * A * Q preserves {A : A00 + A11 = 1} iff P^T (E00+E11) Q^T = E00+E11!
    // That means P and Q are block upper/lower:
    //   P = [[P0, 0], [r, 1]], Q = [[P0^{-1}, c], [0, 1]]!
    // Wait: let's check BOTH P0 in GL2 (order 6), r in F2^2 (order 4), c in F2^2 (order 4), plus transpose (order 2)!
    // 6 * 4 * 4 * 2 = 192!!
    // Check generators of order 192:
    //   g0: P0 = [[0,1],[1,0]], r=0, c=0 (swap 0<->1 on rows & cols! Preserves A00+A11!)
    //   g1: P0 = [[1,1],[0,1]], r=0, c=0 (P = [[1,1,0],[0,1,0],[0,0,1]], Q = P^{-1} = P! Preserves A00+A11!)
    //   g2: P = [[1,0,0],[0,1,0],[1,0,1]], Q = I (row2 += row0: A2j += A0j, doesn't touch A00,A11!)
    //   g3: P = I, Q = [[1,0,1],[0,1,0],[0,0,1]] (col2 += col0: Ai2 += Ai0, doesn't touch A00,A11!)
    //   g4: transpose A -> A^T!
    // WAIT A SECOND! ALL FIVE ARE LINEAR INVOLUTIONS ON Vec 8?!
    // Wait: on rk2_1, A11 = A00 + 1!
    // Let's check if row2 += row0 is LINEAR on Vec 8 (yes, A0j are linear!).
    // What about row2 += row1? Since A11 = A00 + 1, A21 += A11 = A00 + 1 is AFFINE (adds 1 to h)!
    // And g0(A) swaps A00 <-> A11 = A00 + 1 -> AFFINE (flips a -> a+1)!
    // And g1(A) = E01 A E01: (E01 A E01)_00 = A00+A10+A01+A11 = 1+d+b (a -> 1+b+d, AFFINE!), (E01 A E01)_11 = A11+A10+... wait:
    // tr(upper-left 2x2) is preserved by P0 A P0^{-1}, so A00'+A11' = A00+A11 = 1 ALWAYS!
    // Let's test all 5 affine automorphisms on Vec 8 right now!
    auto vec8ToRk2_1_fn = [&](int m) { return vec8ToRk2_1(m); };
    auto rk2_1ToVec8 = [&](const Mat3& A) -> int {
        assert((A[0][0]^A[1][1])==1);
        int m=0;
        m |= A[0][0]<<0; m |= A[0][1]<<1; m |= A[0][2]<<2;
        m |= A[1][0]<<3; m |= A[1][2]<<4;
        m |= A[2][0]<<5; m |= A[2][1]<<6; m |= A[2][2]<<7;
        return m;
    };
    Mat3 R20 = {{{1,0,0},{0,1,0},{1,0,1}}};
    Mat3 C02 = {{{1,0,1},{0,1,0},{0,0,1}}};
    auto apply_rk2_gen = [&](int g, int m) -> int {
        Mat3 A = vec8ToRk2_1(m);
        if (g==0) return rk2_1ToVec8(mul3(mul3(S01, A), S01));
        if (g==1) return rk2_1ToVec8(mul3(mul3(E01, A), E01));
        if (g==2) return rk2_1ToVec8(mul3(R20, A));
        if (g==3) return rk2_1ToVec8(mul3(A, C02));
        return rk2_1ToVec8(trans3(A));
    };
    // Check all 5 preserve rk2_1_eval and are AFFINE involutions!
    // Its linear part acts on directions h by L(h) = T(h) ^ T(0)!
    for (int g=0;g<5;g++) {
        int c0 = apply_rk2_gen(g, 0);
        for (int x=0;x<256;x++) {
            assert(rk2_1_eval(apply_rk2_gen(g,x)) == rk2_1_eval(x));
            assert(apply_rk2_gen(g, apply_rk2_gen(g,x)) == x);
        }
        // Check affine: T(x^y) = T(x) ^ T(y) ^ T(0)
        for (int x=0;x<256;x++) for (int i=0;i<8;i++) {
            assert(apply_rk2_gen(g, x^(1<<i)) == (apply_rk2_gen(g,x) ^ apply_rk2_gen(g,1<<i) ^ c0));
        }
    }
    cout << "\n=== rk2_1 5 affine generators (T(0) and L(e_0..e_7)) ===\n";
    auto apply_rk2_dir = [&](int g, int h) -> int {
        return apply_rk2_gen(g, h) ^ apply_rk2_gen(g, 0);
    };
    for (int g=0;g<5;g++) {
        cout << "  g" << g << " c0=" << apply_rk2_gen(g,0) << " L: ";
        for (int i=0;i<8;i++) cout << apply_rk2_dir(g, 1<<i) << " ";
        cout << "\n";
    }
    array<int,256> f_rk2{};
    for (int x=0;x<256;x++) f_rk2[x] = rk2_1_eval(x);
    vector<int> rk_rk2(256, 0);
    for (int h=1;h<256;h++) rk_rk2[h] = quad_rank8(deriv8(f_rk2, h));

    vector<int> rrep(256, -1);
    vector<vector<int>> rword(256);
    vector<int> rreps;
    for (int h=1;h<256;h++) {
        if (rrep[h]!=-1) continue;
        rreps.push_back(h);
        queue<int> q;
        rrep[h]=h; rword[h]={};
        q.push(h);
        while (!q.empty()) {
            int u=q.front(); q.pop();
            for (int g=0;g<5;g++) {
                int v = apply_rk2_dir(g, u);
                if (rrep[v]==-1) {
                    rrep[v]=h;
                    rword[v]=rword[u];
                    rword[v].push_back(g);
                    q.push(v);
                }
            }
        }
    }
    cout << "rk2_1 h-orbit reps (" << rreps.size() << "): ";
    int rmaxw=0;
    for (int r : rreps) {
        int cnt=0;
        for (int h=1;h<256;h++) if (rrep[h]==r) { cnt++; rmaxw=max(rmaxw,(int)rword[h].size()); }
        cout << r << "(rk=" << rk_rk2[r] << ",sz=" << cnt << ") ";
    }
    cout << " max_word_len=" << rmaxw << "\n";

    // Also verify group order of <g0..g4> on rk2_1!
    set<array<int,9>> G;
    queue<array<int,9>> qG;
    array<int,9> id{}; id[0]=0; for(int i=0;i<8;i++) id[i+1]=1<<i;
    G.insert(id); qG.push(id);
    while (!qG.empty()) {
        auto cur = qG.front(); qG.pop();
        for (int g=0;g<5;g++) {
            array<int,9> nxt{};
            nxt[0] = apply_rk2_gen(g, cur[0]);
            for (int i=0;i<8;i++) nxt[i+1] = apply_rk2_dir(g, cur[i+1]);
            if (!G.count(nxt)) { G.insert(nxt); qG.push(nxt); }
        }
    }
    cout << "rk2_1 generated group order = " << G.size() << "\n";
    return 0;
}
