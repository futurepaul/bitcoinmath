#include <bits/stdc++.h>
#include <cassert>
using namespace std;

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

array<int,8> polar_mat8(const array<int,256>& q) {
    array<int,8> M{};
    for (int i=0;i<8;i++) for (int j=0;j<8;j++) {
        int v = q[(1<<i)^(1<<j)] ^ q[1<<i] ^ q[1<<j] ^ q[0];
        if (v) M[i] |= (1<<j);
    }
    return M;
}
int mat_rank8(array<int,8> M) {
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
vector<int> rowspace_basis(array<int,8> M) {
    vector<int> b;
    for (int r=0;r<8;r++) {
        int v = M[r];
        for (int u : b) {
            int msb = 31 - __builtin_clz(u);
            if ((v>>msb)&1) v ^= u;
        }
        if (v) b.push_back(v);
    }
    return b;
}
int span_has(const vector<int>& b, int v) {
    for (int u : b) {
        int msb = 31 - __builtin_clz(u);
        if ((v>>msb)&1) v ^= u;
    }
    return v == 0;
}
vector<int> intersect_basis(const vector<int>& A, const vector<int>& B) {
    vector<int> inter;
    int k = A.size();
    for (int mask=1; mask<(1<<k); mask++) {
        int v=0;
        for (int i=0;i<k;i++) if ((mask>>i)&1) v^=A[i];
        if (span_has(B, v)) {
            int w=v;
            for (int u : inter) {
                int msb = 31 - __builtin_clz(u);
                if ((w>>msb)&1) w ^= u;
            }
            if (w) inter.push_back(w);
        }
    }
    return inter;
}
array<int,8> wedge8(int u, int v) {
    array<int,8> W{};
    for (int i=0;i<8;i++) for (int j=0;j<8;j++) {
        int val = (((u>>i)&1)&((v>>j)&1)) ^ (((v>>i)&1)&((u>>j)&1));
        if (val) W[i] |= (1<<j);
    }
    return W;
}
array<int,8> add_mat8(const array<int,8>& A, const array<int,8>& B) {
    array<int,8> C{}; for (int i=0;i<8;i++) C[i]=A[i]^B[i]; return C;
}

void inspect_444(const string& name, const array<int,256>& f, int h1, int h2) {
    array<int,256> d1{}, d2{};
    for (int x=0;x<256;x++) { d1[x]=f[x^h1]^f[x]; d2[x]=f[x^h2]^f[x]; }
    auto M1 = polar_mat8(d1), M2 = polar_mat8(d2);
    auto b1 = rowspace_basis(M1), b2 = rowspace_basis(M2);
    auto bi = intersect_basis(b1, b2);
    cout << name << " (" << h1 << "," << h2 << "): dim(im1)=" << b1.size()
         << " dim(im2)=" << b2.size() << " dim(inter)=" << bi.size();
    if (bi.size() == 2) {
        auto W = wedge8(bi[0], bi[1]);
        cout << " uniqueW_rk(M1+W)=" << mat_rank8(add_mat8(M1, W))
             << " rk(M2+W)=" << mat_rank8(add_mat8(M2, W));
    }
    cout << "\n";
}

int main() {
    array<int,256> f_tr0{}, f_rk2{};
    for (int x=0;x<256;x++) { f_tr0[x]=tr0_eval(x); f_rk2[x]=rk2_1_eval(x); }
    cout << "=== tr0 (4,4,4) im(A) cap im(B) ===\n";
    inspect_444("tr0", f_tr0, 1, 16);
    inspect_444("tr0", f_tr0, 2, 4);
    cout << "=== rk2_1 (4,4,4) im(A) cap im(B) ===\n";
    inspect_444("rk2_1", f_rk2, 2, 4);
    inspect_444("rk2_1", f_rk2, 2, 68);
    inspect_444("rk2_1", f_rk2, 4, 16);
    inspect_444("rk2_1", f_rk2, 4, 130);
    inspect_444("rk2_1", f_rk2, 48, 68);
    return 0;
}
