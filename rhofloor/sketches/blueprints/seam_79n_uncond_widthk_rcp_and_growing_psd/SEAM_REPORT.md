# Seam 79N v2 · Width budgets, adaptive orders and exact PSD rank

The width calculation assumes the earlier reduction. Logs are base two unless marked. Write $J$ for all ones, $\mathrm{rk}$ for ordinary rank (real by default), $r_+$ for nonnegative rank and $r_{\rm psd}$ for the least size of real PSD factors with trace pairings equal to the entries.

## 1. Width and adaptive Stage 0

Use parameters from 66N, 72N and 76N–78N. Let $q=2^e$, $e\ge256$ integral, $k_0=q+1$, $G=q^{k_0}$, $a\in\{8,9\}$, $m=q^a$, $H=1+e$, $A=ak_0H$, $p=8192(A+B)$ and $r=2^{30}qH(A+B)$. Take $|X|\le G^a$. At each of $V$ vertices use $b=k-1\ge1$ signs
$$h_{v,j}(x)\le\sum_{i=1}^L\alpha_i z_{i,v,j}(y)+\alpha_{L+1}\xi_{v,j}(y)$$
and one unrestricted sign $h_{v,k}(x)\le g_{v,k}(y)$. Here $L$ counts actual tiers, $z_i=b_{i,v,j}\cdot W/(P_0L_{\rm word})$, $\|b_{i,v,j}\|_1\le P_0$, $1\le P_0\le q^{d_0}$, $d_0\ge1$, $k_0\ge4(d_0+2)$, $|z_i|,|\xi|\le1$, and each tail has at most $\lfloor G^\nu\rfloor$ values. Set $L_{\rm word}=q^{\lceil4k_0/b\rceil}$, $\alpha_1=1$, $T_i=\lfloor G^{\lambda_i}\rfloor$, $\alpha_{i+1}=\alpha_i/(2T_i)$. Assume capture $|\Delta^{\rm all}(v)|<L_0$, $L_0\ge2$.

### Theorem 1.1(1) · Conditional parameter calculation for $R_k({\rm CP})$

For transverse banks take $L_{\rm hist}=1$, $L\le2^A$ and $\lambda_i=4/b$. For nested arithmetic banks take $L_{\rm hist}=L$ and $\lambda_i=4(L+1-i)/(bL)$. Put $M=bL_{\rm hist}$ and assume
$$M\le\min\left\{\frac{k_0}{d_0+2},\frac{k_0}{40\log_q(16L_0)}\right\}. \tag{1}$$
Set $\tilde\nu=\min(1/2,2/M)$, $\delta_s=\log_q(b(6P_0+2))/k_0$, $\nu=\tilde\nu-\delta_s$, $\delta_{\rm root}=(5+b\log 3)/(k_0e)$ and $\delta'_w=\log_q(16L_0)/k_0$. Raw greedy weights are $g_i=\lambda_i-\lambda_{i+1}$ on arithmetic tiers ($\lambda_{L+1}=0$) and $g_i=4/b$ on transverse tiers. Thus $g_i=4/M$, net gains $w_i=g_i-\tilde\nu\ge2/M$, and $t=\lceil(a+1/8)/w_{\min}\rceil$.

- **(1a)** For $a=8$ take $B=A^2$, $k^2L_{\rm hist}\le k_0H/2$ and $L_0\le32k_0H/(25M)$. Then $\log_q r<13/4$.
- **(1b)** For $a=9$ take $B=\max(A^2,64k^2L_{\rm hist}A)$ and $L_0\le\min(11k,B/(10tk_0H))$. Then $\log_q r<17/4$. For fixed $d_0$ this permits linear $M$ even with $L_0$ proportional to $k$.

**Reduction assumptions.** The conclusion $V>\lfloor G^\nu\rfloor$ is conditional on the following premises of the imported reduction. Their applicability to proofs is unverified here.

1. The stage update and strips satisfy the hypotheses below, with at most $(Vb)^\ell$ sign prefixes per row. All stopping failures are covered by at most $t$ events each carrying the full gain $a+1/8$ in the union estimate, or earlier stops have a separate estimate keeping total failure below $1/4$.
2. Beyond $B$ initial bits, history costs at most $(2k+6)A$ per stage. The start and up to $L_0-1$ captured lists cost at most $5L_0k_0H$ message bits and sweep factor $16L_0$ per stage.
3. With the fragment, capacity, failure and budget bounds below, the reduction gives a contradiction for $V\le G^\nu$ if
$$a-\log_q r-4-\nu-\delta_{\rm root}-(t-1)\delta'_w>0.$$

**Finite estimates.** Since $b\le q$ and $6P_0+2\le8q^{d_0}$, writing $D=\max(4,M)$ gives
$$k_0\delta_s\le d_0+1+3/e,\quad d_0+2\le k_0/D=k_0\tilde\nu/2,\quad
k_0\nu\ge k_0/D+1-3/e.$$
Hence $G^\nu\ge(q/8)q^{k_0/D}\ge q^{d_0+2}$ and $\lfloor G^\nu\rfloor\ge q^{k_0/D}$. For each $M=1,2,3$ the denominator is 4 and $\tilde\nu=1/2$. Substitution gives $t=(3,6,10)$ respectively at 8 and $(3,7,11)$ at 9. For $M\ge4$, $t\le\lceil73M/16\rceil\le5M-1$.

The fragment ratio $(4p+H)256/(r/(64H))=(1/2+H/(2^{16}(A+B)))/q<1/q$. Since $\lceil4k_0/b\rceil\le5k_0/b$, word capacity $\lfloor k_0q^a/\lceil4k_0/b\rceil\rfloor$ is $\Omega(bq^a)$. Also $L_{\rm word}\ge T_1\ge T_i\ge G^{\lambda_i}/2$ since $G^{4/M}\ge q^{4(d_0+2)}$. The finite geometric sum after tier $i$, including the final error coefficient, is strictly below $\alpha_i/T_i$, bounding the absolute tail.

**Counting under the stated update.** Start with zero spaces, or work modulo a common initial space with fixed dots, imposing the word-count hypotheses in relative coordinates. For each sign charge its first vector outside its tier space, adjoining it to that space and every higher-index space. If none exists there is no such charge. The tier is a function of the sign prefix, eliminating a factor $L$. Each set $S_i$ of tier-$i$ charges is independent. For arithmetic banks let $D_i$ be the rank through tier $i$, $D_0=0$. Extending a basis in increasing tier order takes $D_i-D_{i-1}$ vectors per tier. Thus
$$\Lambda^*=\sum_i\lambda_i(D_i-D_{i-1}),\qquad
\Lambda^*-\sum_i g_i|S_i|=\sum_i g_i(D_i-|S_i|)\ge0.$$
The probe's surplus $8/3$ uses raw weights. Net weights add $\ell\tilde\nu$ to the surplus. Earlier components of a selected sign lie in the span of lower-tier charges and initial data, regardless of chronological order. For transverse banks assume the tier spans form a direct sum modulo the initial data, so all charges enter the combined minor and $\Lambda^*=\sum_i g_i|S_i|$.

Assume integer charge vectors on independent uniform integer words of alphabet size $L_{\rm word}$, and for each basis dot a normalized interval of length at most $3/T_i$ determined by $x$ and previous tiers. In particular the imported strip endpoints must account for rounding and both tail errors. Fix nonpivot words. A nonsingular column minor makes each tuple of basis dots determine at most one pivot tuple. Integer spacing bounds choices per dot divided by the alphabet size by
$$3P_0/T_i+1/L_{\rm word}\le(6P_0+2)G^{-\lambda_i}.$$
For $\ell$ charges and final rank $D_L\le\ell$, the union estimate under $V\le G^\nu$ is
$$G^a(Vb)^\ell(6P_0+2)^{D_L}G^{-\Lambda^*}\le G^{a-\ell w_{\min}}.$$
This gives $G^{-1/8}$ for $\ell=t$ and $tG^{-1/8}\le5q\,q^{-k_0/8}<1/4$. Shorter prefixes alone give no such guarantee.

**Budgets.** Since $16k^2-5(k-1)(2k+6)=6k^2-20k+30>0$, total history is at most $B+16k^2L_{\rm hist}A\le2B<p/2$. Both caps give $5tL_0k_0H\le B/2$, with $288k^2\ge275k(k-1)$ allowing $11k$ in (1b). Using $k\le2b$, $k^2L_{\rm hist}\le4M^2$ and $M\le k_0/3$, the bounds on $A+B$ are $2^7q^2H^2$ and $2^{12}q^3H$. Each of $2^{37}H^3,2^{42}H^2,64H$ is below $q^{1/4}$ at $e=256$ and its ratio to $q^{1/4}$ decreases thereafter. This proves both log tests. In (1b), $16L_0<q^{5/4}$ allows $M\le k_0/50$ for the capture part of (1). For $L_0=q^{o(1)}$ that part is eventually redundant. By (1), $\delta_{\rm root}\le3/256$ and $(t-1)\delta'_w<1/8$. The assumed root expression exceeds $1/2-1/4-3/256-1/8=29/256$.

### Theorem 1.1(2) · Stage-0 grid overhead and ambient cost

Assume $1\le P_1\le q^{d_1}$, $d_1\ge0$ and
$$1\le s\le\min\{k_0/(16(d_1+2)),k_0/(d_0+d_1+3),k_0/50\}.\quad{\rm(i)}$$
For $\|Z\|_\infty\le1$, $g=c\cdot Z+e'$, $\|c\|_\infty\le P_1$, $|e'|\le1/T_1$, here take $T_1=\lfloor G^{4/s}\rfloor$, $T'_1=\lceil sP_1T_1\rceil$. Mesh $1/T'_1$ gives $(2T'_1+1)^s\le(6sP_1)^sG^4$ points. Rounding to $\hat Z$ incurs total uncertainty $\le2/T_1$ including the residual. For $h\le g$, accept below $c\cdot\hat Z-2/T_1$, reject above $c\cdot\hat Z+2/T_1$, and leave the strip unresolved. Since $s\le q$ and $5/s+\log 6<e$,
$$\delta_{\rm root}^{(s)}=\frac{5+s\log(6sP_1)}{k_0e}\le\frac{s(d_1+2)}{k_0}\le1/16.$$
Adding the previous scalar charges gives at most $115/256$ if those charges apply. A joint ambient description of $B_{\rm amb}$ bits with $2tB_{\rm amb}\le B$ pays only for those descriptions. Rank-$s$ strip anti-concentration under conditioning and per-step counts of directions, histories and messages, especially for arbitrary $k$, remain open here.

For $x\in[b]$ set $h_j(x)=\mathbf1[x=j]/(2T_1)$, $g_j=e'_j\in\{0,1/T_1\}$ independently, with last sign always true. The intersection is exactly $\{j:e'_j=1/T_1\}$, giving $2^b$ ambients. Fixed-length lossless encoding needs $b$ bits, additively across stages only with fresh conditional choices. At $a=9$ the sufficient log test is precisely
$$B<q^{13/4}/(2^{30}H)-A.$$
If $B\ge2t(k-1)$ is required, $k-1$ must be below this ceiling divided by $2t$. Even $k=q^3H$ with $B=2t(k-1)$ and $t=3,5$ passes since $r<2^{34}q^4H^2<q^{17/4}$. The gadget neither excludes every $\omega(q^3)$ width nor rules out other proofs when the test fails.

### Theorem 1.2 · Adaptive Stage-0 orders

**(1) Product count.** Let $\mathcal D_{k,T}$ be a largest constant-sum layer in $[T]^k$, $k\ge2$. Its size $D\ge T^k/(k(T-1)+1)>T^{k-1}/k$. For $c$ in this layer take the distinguished cell $P(c)=\{c\}$ and down-box $R(c)=\{x:x\le c\}$ coordinatewise. The proof also allows nonempty cells disjoint from every other admissible box. An adaptive transcript of $B_{\rm msg}$ bits determines at most $M_{\rm lists}\ge1$ orders per vertex. A hit requires a prefix inside the box meeting the cell. On a uniform tuple in $\mathcal D_{k,T}^V$, if at least $(1-\beta)V$ vertices are hit with probability at least $1-\alpha$, $0\le\alpha,\beta<1$, then with $\tilde H(\beta)=H_2(\min(\beta,1/2))$ for binary entropy $H_2$,
$$(1-\beta)\log(D/M_{\rm lists})\le(B_{\rm msg}+\log(1/(1-\alpha)))/V+\tilde H(\beta). \tag{2}$$

Two prefixes of one order are nested, so they cannot hit distinct cells. For a fixed transcript enlarge each coordinate's hit set to $M_{\rm lists}$ cells (if greater than $D$, (2) is trivial). With $p=M_{\rm lists}/D$ the fraction in the original product space covered by these orders is at most
$$\sum_{j\le\beta V}\binom Vj(1-p)^jp^{V-j}\le 2^{V\tilde H(\beta)}p^{(1-\beta)V}.$$
Union over transcripts proves (2) without conditioning on their selection. For $k=2,T=4,V=3,B_{\rm msg}=2$, the first sum times four gives $5/8$ at one list and $\beta=1/3$.

**(2) Small $V$.** For arbitrary real signs $h_{v,j}(x)\le g_{v,j}(y)$, $j\in[u]$, $u\ge2$, send for each $j<u$ the number of distinct sorted row values at most the threshold. Since $|X|\le G^a$, $\lceil\log(|X|+1)\rceil\le A$. Thus $V(u-1)A\le B/2$ suffices. Put surviving rows first sorted by $h_{v,u}$, then all others. A prefix cut within the surviving block gives exactly the intersection at each vertex.

For $B=\lfloor q^{a-1}/(2^{32}H)\rfloor$ we have $r\le q^a/4+2^{30}qHA<m/2$ and in this range $V\le q^{a-1}$, so $(m/r)^{k_0}>2^{q+1}>16(V+1)$. **Conditional application.** Assume the imported 56N (2) volume lemma applies with these messages and orders and forbids serving all nonterminal arrivals under that strict volume inequality. If every such arrival uses the indicated intersection, coverage serves all of them. Only under these assumptions does contradiction give $V>B/(2(u-1)A)=\Theta(q^{a-2}/(uaH^2))$.

**(3) Large $V$.** For $B_{\rm msg}\le B\le V$, (2) gives
$$\log M_{\rm lists}>(k-1)\log T-\log k-
\frac{1+\tilde H(\beta)+V^{-1}\log(1/(1-\alpha))}{1-\beta}.$$
The final loss is bounded for $1-\alpha\ge2^{-CV}$ with fixed $C$ and $\beta$ bounded away from one. One fixed target per vertex already allows success $D^{-V}$ with no message. Although $r<m$ implies $B<q^{a-1}$, this product count gives no general width barrier without an embedding into allowed inputs, a success guarantee and a root cost per list. The intervening $V$ range remains open here.

## 2. Matrix and tensor rank

### Theorem 2.1 · Trace bounds

**(1)** Write $D_r=\binom{r+1}2$. For $r\ge2$, $B\succeq bJ$, $b>0$, $\mathrm{rk}(B)\le D_r$,
$$\max_i B_{ii}/b\le r/(r-1)\quad\Longrightarrow\quad r_{\rm psd}(B)\le r. \tag{3}$$
Indeed $\mathbf1\in{\rm im}(B)$ by the kernel condition. On this support conjugate by $B^{-1/2}$. Then $B-bJ$ becomes $I-bvv^\top$ with $v=B^{-1/2}\mathbf1$. Increasing $b$ to $b_*=(\mathbf1^\top B^\dagger\mathbf1)^{-1}\ge b$ subtracts an orthogonal projector. The PSD residual has rank $\mathrm{rk}(B)-1\le D_r-1$, fitting its Gram vectors $Z_i$ in the traceless symmetric space $\mathbb S_0^r$ with $\|Z_i\|_F^2=B_{ii}-b_*\le b_* /(r-1)$. For traceless $Z$ its least eigenvalue $\mu$ satisfies $\mu^2\le(r-1)(\|Z\|_F^2-\mu^2)$ by Cauchy–Schwarz on the others. Hence $\sqrt{b_*/r}\,I+Z_i$ are PSD with Gram matrix $B$. Equality for $I-re_1e_1^\top$ proves sharpness of the norm estimate only.

**(2)** For nonnegative $A$, positive weights $p_j$, a set $S$ of rows with positive sums and an injection $\pi$ into the columns,
$$\sum_{i\in S}\frac{p_{\pi(i)}A_{i,\pi(i)}}{\sum_jp_jA_{ij}}\le\min(\mathrm{rk}(A),r_{\rm psd}(A)). \tag{4}$$
Indeed the selected square matrix with entries $p_{\pi(l)}A_{i,\pi(l)}/\sum_jp_jA_{ij}$ is substochastic. Eigenvalues have modulus at most one and at most $\mathrm{rk}(A)$ are nonzero with multiplicity. Its trace gives the first bound. For PSD factors $U_i,V_j$ compress to the support of $M=\sum p_jV_j$, which contains every column factor's image. Conjugate rows by $M^{1/2}$ and columns by $M^{-1/2}$ there, preserving pairings. Weighted columns now sum to identity. Each denominator is the new row trace, so each ratio is at most the corresponding weighted column trace. Injectivity bounds the sum by the support dimension.

In particular for square nonnegative $B$ with positive row sums,
$r_{\rm psd}(B)\ge\sum_i B_{ii}/(\sum_j B_{ij})$. Replacing all denominators by $Nb$ gives a lower bound if row sums are at most $Nb$. For rows $(1,1),(1,9)$, $B\succeq J$ but the ratio sum is $7/5$ and the proposed simplification at $b=1$ gives 5.

For $N\ge2,c\ge0$,
$$r_{\rm psd}(cI_N+J_N)=N\quad\Longleftrightarrow\quad c>N(N-2). \tag{5}$$
The test $N(c+1)/(c+N)$ exceeds $N-1$ precisely above the threshold, and diagonal factors give size $N$. Below or at it, for $n=N-1\ge2$ use unit simplex vectors in $\mathbb R^n$ with mutual inner product $-1/n$. Set $t^2=nc/((n-1)(N+c))$, $0\le t\le1$. The PSD matrices $(1-t)I/n+tu_iu_i^\top$ have off-diagonal Gram entry $o=(1-t^2)/n+t^2/n^2$ and diagonal $(1-t^2)/n+t^2=(1+c)o$. Divide factors by $\sqrt o$. For $N=2,c=0$ use scalar ones.

**(3)** Let $A_G$ be a nonnegative integer matrix with all row and column sums $D>0$ and **singular** gap $\sigma_2\le\lambda<D$, excluding eigenvalue $-D$. Put $M_G=A_G+J/N$. The constant singular value changes from $D$ to $D+1$, preserving rank. For $\lambda=0$, $A_G=(D/N)J$ has rank one. Otherwise $DN\le\|A_G\|_F^2\le D^2+(\mathrm{rk}(M_G)-1)\lambda^2$ gives the rank floor.

For a rectangle $A\times B$ of density $\alpha>(\lambda/D)^2$ write $e(A,B)=\sum_{A\times B} A_{G,ij}$. Then
$$r_{\rm psd}(M_G|_{A\times B})\ge\frac{(1+1/N)e(A,B)}{D(D+1)}
>\frac{N}{D+1}\left(\alpha-\frac\lambda D\sqrt\alpha\right). \tag{6}$$
Decompose $A_G$ into $D$ permutation matchings by König's theorem. Apply (4) on each matching restricted to the rectangle with unit weights and row sums at most $D+1$. Averaging gives numerator $\sum_{A\times B}(A_{G,ij}^2+A_{G,ij}/N)$ over $D(D+1)$, proving the first bound. Splitting indicators into constant and orthogonal components gives $e(A,B)\ge DN\alpha-\lambda N\sqrt\alpha>0$.

For MGG8 powers with $D=8^k$, $\lambda\le(5\sqrt2)^k$, taking $k=\lceil\ln(4/\alpha)/\ln(32/25)\rceil$ ensures $\lambda/D\le\sqrt\alpha/2$, giving $\Omega_\alpha(N)$ at fixed density. For families with $\lambda\le2\sqrt{D-1}$, $D=\Theta(N^\beta)$, $0<\beta<1/4$, $\alpha\ge16/D$ gives the same gap ratio, rank $\Theta(N)$ and PSD lower bound $\Omega(N^{1-2\beta})$. These deductions assume the stated family gaps.

For Coxeter ($N=28,D=3$) the probe constructs the graph, checks full rank and certifies $\lambda^2\le59/10$. Full density gives $29/4$ before mixing. In each fiber $i\in\mathbb Z_7$ the center 0 connects to leaves 1,2,3, and leaf $j$ connects across fibers by $\pm j$ to its own type. Select rows $(i,0),(i,2)$ and columns $(i,1),(i,0)$ in that order. Only matched edges remain, yielding $I_{14}+J_{14}/28$. Restricting factors and using (4) gives $r_{\rm psd}(M_{\rm Cox})\ge\lceil14\cdot29/42\rceil=10$.

### Theorem 2.2 · Three-party number-on-forehead (NOF) rank

Within this theorem $R_{\mathbb F}$ counts summands $f(x,y)g(y,z)h(x,z)$ over the field, $r_+$ requires nonnegative real factors, and $r_{\rm psd}$ minimizes size in $\langle U(x,y)\circ V(y,z),W(x,z)\rangle$ with real PSD matrices and entrywise product. Write $E_G=\mathbf1[x+y+z=0]$ on a finite abelian group.

**(1)** For Boolean $T$ on $[N]^3$, $R=R_{\mathbb R}(T)$ and $\rho>0$,
$$r_{\rm psd}(T)\le R\le D_{r_{\rm psd}(T)},\qquad r_{\rm psd}(T+\rho)-1\le R\le D_{r_{\rm psd}(T+\rho)}+1. \tag{7}$$
Group symmetric off-diagonals for the real expansion. Conversely the outer products of the three vectors of summand coefficients evaluate to $T^2=T$. A scalar block adds the shift and one real term subtracts it. Use rank zero for zero.

For large $N$ take $R_0=\lfloor N/80\rfloor$. Rank at most $R_0$ gives $N^3$ cubic entry polynomials in $P=3R_0N^2$ variables. Subtract $1/2$ from each. Warren bounds strict sign patterns by $(4\exp(1)N/R_0)^P<2^{10P}<2^{N^3}$ since $11N/R_0<2^{10}$ eventually and $30R_0/N<1$. Thus some Boolean tensors have real NOF rank $\Omega(N)$ and shifted PSD NOF rank $\Omega(\sqrt N)$.

**(2)** For odd $N\ge3$ and $0\le\varepsilon<1/(N(N-2))$, the shared-$y$ model ($W=J$) on $E_{\mathbb Z_N}+\varepsilon$ has size exactly $N$. It takes the maximum PSD rank of the $y$-slices by independent padding. These are permuted $I+\varepsilon J$, so use (5), or (4) at zero. For general NOF,
$$r_{\rm psd}(E_{\mathbb Z_N}+\varepsilon)\le\chi_{\rm 3AP}(\mathbb Z_N)+\mathbf1[\varepsilon>0]=2^{O(\sqrt{\log N})}. \tag{8}$$
Color by classes without nonconstant three-term progressions. The three pair forms $2x+y,x-z,-y-2z$ have successive differences $-(x+y+z)$. Diagonal indicators of their colors agree in one coordinate exactly at sum zero. Behrend's theorem in an interval shorter than $N/2$ gives a class of density $\delta=2^{-O(\sqrt{\log N})}$ without modular wraparound. A translate covers at least fraction $\delta$ of any remainder, so assigning each point to its first covering translate takes $O(\delta^{-1}\log N)$ colors. At $N=9$ use $\{0,1,3,4\},\{2,5,6\},\{7,8\}$, giving size at most four at $\varepsilon=1/64$ versus nine. For $\mathbf1[x=y=z]$ pairwise equality gives NOF size one, while individual-input PSD factors need size $N$ by fixing $x=y$ and pairing their Schur product against $z$ to get an identity. Coordinate projectors suffice.

**(3)** Let $r_\angle(G^2)$ be the largest size avoiding $(x,y),(x+d,y),(x,y+d)$ for $d\ne0$. For $G=\mathbb Z_N$, $N\ge4$, $r_\angle(G^2)<N^2/24$, and every field $\mathbb F$,
$$\underline r_+(E_G)=\underline r_{\rm psd}(E_G)=\underline R_{\mathbb F}(E_G)=2<3\le\min(R_{\mathbb F}(E_G),r_{\rm psd}(E_G)). \tag{9}$$
Use entrywise limits for nonnegative and PSD ranks and formal Laurent degenerations for field rank, including finite fields (the same bounds hold for Zariski closure over the algebraic closure). For representatives $1\le x\le N$, $0\le y,z<N$, $s=x+y+z$, take
$$t^{(s-N)^2}+t^{(s-2N)^2}.$$
Expanding splits each exponent into integer pair functions, allowing negative individual powers. Factors are positive for real $t>0$, hence usable diagonally. The output has constant term $E_G$. Every single pair product has equal products over the sum-zero and sum-one fibers since each pair occurs once in each. This polynomial identity survives limits and fails for $E_G$.

**Exact lower bounds.** These extend to $G=\mathbb F_2^h$, $h\ge3$, under the same corner condition with $N=|G|$. In either group suppose $E_G=A_1+A_2$ for pair products. Where $f_2(x,y)=0$, all three factors of $A_1$ are nonzero at the unique completion. A corner of such pairs forces $A_1\ne0$ and $A_2=0$ at $(x,y,-x-y-d)$, impossible. Thus each of the six factor zero sets is corner-free by symmetry.

Start a cube at a uniform sum-zero triple with steps $(1,1,1)$ in the cyclic case or $(e_1,e_2,e_3)$ in the vector case. Only its origin is supported. Each of the twelve pair positions is uniform, so some cube avoids all zero factors by the union bound $24r_\angle/N^2<1$. Every pair product has equal products over even and odd cube vertices. Apply this to $A_1/A_2$, equal to $-1$ at seven vertices, hence also at the origin, impossible even in characteristic two.

For PSD size two, write the value as $D_1+D_2+2u_{12}v_{12}w_{12}$ with $D_i=u_{ii}v_{ii}w_{ii}$. A zero diagonal kills its off-diagonal, so the same corner argument and union bound give a cube with all diagonals positive. At its seven zeros equality is forced in
$$0\ge D_1+D_2-2\sqrt{D_1D_2}\ge0.$$
Thus $D_1=D_2$, all three determinant bounds are tight and the cross product is negative. Every pair occurs at a zero. The cube identity applied to $D_1/D_2$ and to the product of off-diagonal signs forces cancellation at the origin as well.

**Vector-group counterexample to bounded nonnegative border.** For fixed $r$ suppose $r$ nonnegative terms approximate $E_h=E_{\mathbb F_2^h}$ within $\eta<1/(r+1)$. Color $(x,y)$ by a term reaching $(1-\eta)/r$ or more at $(x,y,x+y)$. On words of length $h$ over $\{00,01,10,11\}$, Hales–Jewett gives for large $h$ a monochromatic combinatorial line, the four pairs $(x+ad,y+bd)$ for $a,b\in\{0,1\}$ and common nonzero mask $d$. Their completions are the even vertices of the cube with step $d$ on each axis. The chosen term's even product is at least $((1-\eta)/r)^4>\eta^4$, while nonnegativity bounds the odd product by $\eta^4$. This contradicts the cube identity. No signed or PSD border conclusion on these groups follows.

**Nonnegative rank.** Each term's support is a cylinder intersection inside the one-set. For $E_G$ its supported pairs are corner-free by the completion argument, giving $r_+\ge N^2/r_\angle$. Indeed $r_\angle=o(N^2)$ by triangle removal. Form a tripartite graph from the three edges of every completed pair of a corner-free set. These triangles are edge-disjoint and any further triangle gives a corner with step minus its sum. There are at most $N^2$ triangles, so deleting $o(N^2)$ edges suffices, forcing the claim by disjointness.

For a sign $\chi$ and cylinder intersection $C$, Cauchy–Schwarz first eliminating the $(y,z)$ factor then the $(x,z)$ factors gives
$$|\mathbb E\chi\mathbf1_C|^4\le\mathbb E_{x_0,x_1,y_0,y_1}\left|\mathbb E_z\prod_{a,b=0}^1\chi(x_a,y_b,z)\right|.$$
For $\chi=(-1)^{{\rm GIP}_M}$ with GIP the parity of bitwise triple products, orthogonality gives the probability that the two XOR differences have disjoint support, $(3/4)^M$. For $\chi=(-1)^{{\rm Tr}(xyz)}$ over $Q=2^M$ elements it gives the probability of a zero difference product, $2/Q-1/Q^2$. The one-densities, by averaging over $z$, are $(1-(3/4)^M)/2$ and $(1-1/Q)^2/2$. Dividing by the fourth roots bounds the respective nonnegative ranks below by $(1-(3/4)^M)(4/3)^{M/4}/2$ and $(1-1/Q)^2Q^{1/4}/2^{5/4}$.

## 3. Graded quotients and permanents · 78S to 79N

### Theorem 3.1 · Transfer to exact PSD bounds

**(1a)** Let $H_V(t)=\sum_k t^k\dim V_k$ for a finite graded vector space over any field. If $T$ has degree one and $T^m=0$, then for $1\le r<m$ and $t>0$,
$$H_{V/T^rV}(t)\ge\frac{1+\cdots+t^{r-1}}{1+\cdots+t^{m-1}}H_V(t). \tag{10}$$
Indeed the graded Jordan decomposition over $K[T]$ gives homogeneous chains of lengths $s\le m$. A chain starting in degree $a$ contributes $t^a\sum_{j<s}t^j$ and retains its first $\min(r,s)$ terms. The retained ratio is smallest at $s=m$. Sum over chains.

**(1b)** In $A=K[x_1,\ldots,x_d]/(x_1^2,\ldots,x_d^2)$ set $y=R^\top x$, $Q(R)=A/(y_1^2,\ldots,y_d^2)$, $r_2(R)=\dim_K{\rm span}\{y_j^2\}$. Choose indices $J_R$ giving a basis of these squares and let $s_j$ count nonzeros in column $j$. Then
$$H_{Q(R)}(t)\ge(1+t)^d\prod_{j\in J_R}\frac{1+t}{1+t+\cdots+t^{s_j}}. \tag{11}$$
The basis generates the same ideal. In each successive quotient multiplication by $y_j$ still vanishes at power $s_j+1$ by repetition of a variable. Killing the image of its square applies (10) with $r=2$. Each selected $s_j\ge2$.

**(1c) Pairing.** For invertible $R,S$ put $\mathcal B_k(R,S)_{I,J}={\rm perm}([R_I\mid S_J])$ for column subsets of sizes $k,d-k$. Let $U_k(R)\subseteq A_k$ span the products of $k$ distinct $y_j$. Since the $y_j$ generate by invertibility and repetitions vanish in $Q(R)$, this span projects onto $Q_k(R)$. Top-coefficient pairing between $A_k$ and $A_{d-k}$ is perfect by complementary monomials. Its matrix on the two product lists is $\mathcal B_k$ by expansion. Restricting the first span loses at most the dimension of the second span's annihilator, so
$$\mathrm{rk}_K\mathcal B_k\ge\dim U_k(R)+\dim U_{d-k}(S)-\binom dk
\ge\dim Q_k(R)+\dim Q_{d-k}(S)-\binom dk.$$

Take nonnegative invertible real arms with **at most two** nonzeros per column, or nonnegative integer arms with $3\nmid\det R\det S$ of arbitrary support. For every $t>0$,
$$\sum_k t^k\mathrm{rk}\,\mathcal B_k\ge(1+t)^d\left[
\left(\frac{1+t}{1+t+t^2}\right)^{r_2(R)}
+\left(\frac{t(1+t)}{1+t+t^2}\right)^{r_2(S)}-1\right]. \tag{12}$$
Sum the pairing inequality using (11) at $t$ and $t^dH_{Q(S)}(1/t)$ for the other arm. In the sparse case each selected support is two. For integer arms work over $\mathbb F_3$, where every linear form cubes to zero, using (10) with $m=3$ throughout and $r_2$ over that field. Nonzero minors lift to real rank. Substituting real $r_2$ also works since reduction cannot increase the square ranks.

At $t=1$ put $\Delta=(2/3)^{r_2(R)}+(2/3)^{r_2(S)}-1$. For **some** $k$ and every $\rho\ge0$,
$$\mathrm{rk}(\mathcal B_k+\rho J)\ge 2^d\Delta/(d+1)-1$$
by averaging and rank subadditivity. Ordinary rank is at most $D_{r_{\rm psd}}$ by vectorizing symmetric factors. Thus **uniform** $\Delta\ge c>0$ gives $\max_k r_{\rm psd}(\mathcal B_k+\rho J)=\Omega_c(2^{d/2}/\sqrt d)$. Endpoint degrees are scalar. With both exponents positive, positivity forces $(1,1),(1,2)$ or $(2,1)$, hence $\Delta\ge1/9$. Exactly two nonzeros in each real column ensures positive square ranks. Monomial arms are allowed under the at-most-two convention.

For $S=I$ the sum of ranks is at least $2^d(2/3)^{r_2(R)}\ge(4/3)^d$, giving maximum shifted PSD rank $\Omega((4/3)^{d/2}/\sqrt d)$. This includes $R=I_d+\alpha C_d$ for a cyclic shift $C_d$, $\alpha>0$ and (odd $d$ or $\alpha\ne1$) (determinant $1-(-\alpha)^d$). At $(d,\alpha)=(3,1),(4,2),(5,1)$ the sums are $6,16,24$. The two-arm probe at $d=4$, exponents $(1,2)$ gives $16\ge16/9$.

**Why positivity alone fails.** Let $d=3n$, $R=I_d/16$, $S=(I_3+C_3)^{\oplus n}/16$, $\rho=1$. Both are invertible. The square ranks are $0,d$ by the distinct edge monomials, giving $\Delta=(2/3)^d>0$. One unscaled block gives in order the scalar 2, all-ones matrix, a permuted $I_3+C_3$, and scalar 1, of ranks $1,1,3,1$. Nonzero entries require three columns per block across both arms. Sorting by first-arm counts and complementary second-arm counts gives direct sums of tensor products. Thus $\sum_k\mathrm{rk}\,\mathcal B_k=6^n$.

Each entry of $D=\mathcal B_k$ is at most $2^d16^{-d}=8^{-d}$ by sparsity. Its side is at most $2^d$, so $\|D\|_2\le\|D\|_F\le4^{-d}$. Splitting singular values equally between two factors gives row norms at most $2^{-d}$. For $r=2\lceil6^{n/2}\rceil\le4^d$ the traceless symmetric space has dimension at least $6^n$. Embed both sets of row vectors by the same isometry into that space as $Z_i,W_j$. Adding $I_r/\sqrt r$ makes each PSD because $2^{-d}\le1/\sqrt r$. Trace pairings become $1+D_{ij}$. Hence
$$\max_k r_{\rm psd}(\mathcal B_k+J)\le2\lceil6^{n/2}\rceil=o(2^{d/2}/\sqrt d)$$
since $6<8$.

### Limits of the transfer

**O1.** In characteristic zero any supported triple in $y^3$ has coefficient six times its coefficient product. For $y=2x_1+x_2+x_3$ this gives 12. At $t=1$, $2/4$ is the length-four chain ratio. Multiplication by $y^2$ has image spanned by $y^2,x_1x_2x_3$, giving quotient ratio $6/8$. For dense columns $(4/(d+1))^d$ in (11) assumes $r_2=d$. The dense invertible matrix with rows $(3,2,2),(2,2,1),(2,1,2)$ has $y_1^2=y_2^2+y_3^2$ in $A$.

**O2.** Ordinary rank alone via $r_0=\min\{r:D_r\ge\mathrm{rk}\}$ gives $2,3,7$ for
$$S_0=\begin{pmatrix}1&1&33&97\\33&1&1&33\\97&33&1&1\end{pmatrix},\quad9I_4+J_4,\quad M_{\rm Cox}.$$
PSD lower certificates are respectively $\ge3,\ge4,\ge10$. The latter two follow from Section 2. Imported Johnson ratios $390/361<3/2$ and $39140/37249<6/5$ are numerical checks only, conditional on matrix and rank data for application of (3).

Indeed $S_0$ has rank three by its first three columns. In a size-two factorization the row factors form a basis of $\mathbb S^2$. In coordinates $z_i=\langle U_i,V\rangle$ write $\det V=z^\top Qz$. On each plane $z_i=0$ this is nonpositive since a definite matrix pairs nontrivially with $U_i$. Thus $Q_{ii}=-h_i^2$, $|Q_{ij}|\le h_i h_j$ for nonnegative $h_i$ not all zero. For each data column,
$$0\le-\sum h_i^2z_i^2+2\sum_{i<j}h_ih_jz_iz_j.$$
By Heron's identity the lengths $\sqrt{h_i}\sqrt{z_i}$ satisfy triangle inequalities. These are linear in the weights $\sqrt{h_i}$, so reversal symmetry allows averaging to $(a,b,a)\ne0$. Columns two and one force $b\ge(\sqrt{33}-1)a$ and $\sqrt{33}b\le(1+\sqrt{97})a$, incompatible. Three diagonal coordinates suffice, so $r_{\rm psd}(S_0)=3$.

**O3.** The pairing bound applies to restricted spans. Invertibility supports the full quotient comparison. For $\mathcal B_k(I,I)$ a permutation matrix has a zero rectangle of density approaching $1/4$ as its side grows (take half the rows and all unmatched columns). On $0\le i,j\le5$, $((i-j)(i-j-1))^2$ has rank five by its nonzero degree-four coefficient antidiagonal, zero coefficients above total degree four and full Vandermonde columns. Outer products of $(i^2-i,i,1)$ and $(1,-2j,j^2+j)$ give PSD size three, minimal by rank. This calculation concerns only this square.

**Scope (O4).** No reduction from the graded floor to prefix orders or communication is supplied. Its existence remains open here.

### Exact replay

Run [the finite probe](probe_seam79n.py) on CPU 7 in standard and optimized modes. This checks finite witnesses only.
