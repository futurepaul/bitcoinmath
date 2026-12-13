#include <bits/stdc++.h>
#include <cassert>
using namespace std;

int tr0_eval(int m) {
    int a=(m>>0)&1, b=(m>>1)&1, c=(m>>2)&1, d=(m>>3)&1, e=(m>>4)&1, f=(m>>5)&1, g=(m>>6)&1, h=(m>>7)&1;
    int i = a ^ e;
    return (a&(e&i ^ f&h)) ^ (b&(d&i ^ f&g)) ^ (c&(d&h ^ e&g));
}
int polarMat(const array<int,256>& q, int i, int j) {
    return q[(1<<i)^(1<<j)] ^ q[1<<i] ^ q[1<<j] ^ q[0];
}
array<int,256> deriv8(const array<int,256>& f, int h) {
    array<int,256> d{};
    for (int x=0;x<256;x++) d[x] = f[x^h] ^ f[x];
    return d;
}

int main() {
    array<int,256> f{};
    for (int x=0;x<256;x++) f[x] = tr0_eval(x);

    // 1. Check 6x6 left inverses for reps 5, 11, 12, 79
    for (int r : {5, 11, 12, 79}) {
        auto d = deriv8(f, r);
        int M[8][8];
        for (int i=0;i<8;i++) for (int j=0;j<8;j++) M[i][j] = polarMat(d, i, j);
        for (int s1=0;s1<8;s1++) for (int s2=s1+1;s2<8;s2++) {
            vector<int> idx;
            for (int i=0;i<8;i++) if (i!=s1 && i!=s2) idx.push_back(i);
            int A[6][12]={0};
            for (int row=0;row<6;row++) {
                for (int col=0;col<6;col++) A[row][col] = M[idx[row]][idx[col]];
                A[row][6+row] = 1;
            }
            bool ok = true;
            for (int col=0;col<6;col++) {
                int piv=-1;
                for (int row=col;row<6;row++) if (A[row][col]) { piv=row; break; }
                if (piv==-1) { ok=false; break; }
                for (int k=0;k<12;k++) swap(A[col][k], A[piv][k]);
                for (int row=0;row<6;row++) if (row!=col && A[row][col])
                    for (int k=0;k<12;k++) A[row][k] ^= A[col][k];
            }
            if (ok) {
                cout << "rep " << r << " cols: [";
                for (int k=0;k<6;k++) cout << (k?",":"") << idx[k];
                cout << "] inv6x6:\n";
                for (int row=0;row<6;row++) {
                    cout << "  ";
                    for (int col=0;col<6;col++) cout << A[row][6+col];
                    cout << "\n";
                }
                goto next_rep;
            }
        }
        assert(false);
        next_rep:;
    }

    // 2. Check max x needed for Case B1 over all r in {1,2,5,11,12,79} and b != 0, r!
    int max_x = 0;
    for (int r : {1, 2, 5, 11, 12, 79}) {
        auto dr = deriv8(f, r);
        for (int b=1;b<256;b++) {
            if (b==r) continue;
            auto db = deriv8(f, b);
            int seen = 0;
            for (int x=0;x<256;x++) {
                seen |= 1 << (dr[x]*2 + db[x]);
                if (seen == 15) { max_x = max(max_x, x); break; }
            }
            assert(seen == 15);
        }
    }
    cout << "tr0 Case B1 max_x needed = " << max_x << "\n";
    return 0;
}
