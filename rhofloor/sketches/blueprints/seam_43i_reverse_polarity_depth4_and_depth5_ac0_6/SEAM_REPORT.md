# Seam 43I · Successful witnesses at depth four and a test at depth five

Stage 1, 17 December 2026. [Exact finite checks](probe_seam43i.py). Logs are binary unless marked otherwise.

## Findings

**The unrestricted superpolynomial problem remains open here at both depths.** There is progress even at two successful branches, where the marginal argument in 42I already fails.

* For binary IP modulo five and arbitrary top fan-in $t$, when $s+1,t\le2^{c\sqrt m}$ for sufficiently small $c$, the accepting set, up to mass $2^{-\Omega(\sqrt m)}$, must be covered by branches whose **two** projections are hard in opposite characteristics. Independently, $(1+\max_g\min_q k_{g,q})\log(2t)\log^2(2(s+1))=\Omega(m)$ for the two coefficient counts of each branch. For polynomial size, outside mass $O(2^{-m^{1/5}})$ every successful branch must have $\Omega(m^{2/5})$ active and as many inactive terms in each projection, even allowing lists of nearby patterns as in (6a). Equation (5a) prices the full distribution of branch sizes, including an uncharged range for sparse branches. This strengthens the separate maxima in 42I.
* With two branches, outside mass $2^{-\Omega(\sqrt m)}$ the two binary successes are complementary and so are the two ternary successes, provided $\log(s+1)\le c\sqrt m$ for a sufficiently small absolute $c$. The output reduces there to an XOR of two bits. For the same IP target, small two-branch circuits force **each** share to need rank $2^{\Omega(m^{3/4})}$ in the opposite characteristic at exponentially small error on the $\sqrt m$ scale.
* For an explicit addressed function on $5n$ bits in P, two successful branches force **address versus data rank** $\Omega(n^2/\log^2 n)$ over $\mathbb F_2$ in the first binary success signal, when $s\le n^2$. This uses many restrictions and a distance bound on linear relations. It gives $\Omega(n^2/\log^2 n)$ **gates** for two successful modular branches over arbitrary bottom modular gates, even with any fixed number of bottom tests per inner AND. For unbounded inner fan-in the resulting resource is a sum of ranks, with a concrete obstruction to converting it directly into an AND count.
* At depth five there is a tradeoff for the actual alternating order, allowing unrestricted bottom tables, arbitrarily many middle equalities, and either or both prime coefficients at each top input. It gives $H+s\ge2^{\Omega(m^{1/4})}$ for bounded foreign row width after reduction, even allowing dense displayed middle rows in **both** primes. Here $H$ counts upper ANDs. The cost is the sparsity of an equivalent system in each foreign projection actually needed. For polynomial size, (11) forces an actually true upper AND with a required foreign row having $\Omega(m/\log^5 m)$ active and as many inactive terms on a constant fraction of inputs. A single use in the other characteristic already raises the XOR obstruction.

These are deductions from the character-table theorem of Cao, Qi and Wang (CQW) specified below. There is no computational hardness assumption. I have not independently audited the preprint's geometric foundations.

## Loop 1 · Charge the witnesses and try to separate the primes

A modular gate reads an integer affine form reduced modulo six. A singleton accepting set is denoted $=$, its complement $\ne$, and an arbitrary subset “any”. Biases absorb shifts. Signs, arbitrary weights, repeated wires, sharing, constants and complemented literals are allowed. Complementation on a modular input wire can be absorbed into the affine form. At a Boolean gate we count the actual incoming tables after negations. Empty AND is true and empty OR false. There are no free inversions changing the specified polarity. All bounds concern nonuniform circuits and exact computation unless an error is indicated.

Write
\[
 E_j=\bigwedge_i [L_{ji}\bmod 6\in D_{ji}],\quad 1\le j\le s,\qquad
 Z_g=b_g+\sum_j w_{gj}E_j,\quad
 A_g=[Z_g=0\bmod2],\quad B_g=[Z_g=0\bmod3].
\]
The output is $\bigvee_{g=1}^t A_g B_g$. Charge $t+s$, with $s$ counting distinct inner ANDs. Bottom modular gates and fan-ins are free. A bottom modular signal going directly to a score costs a singleton AND, as does a raw input after an identity modular test. At depth five the upper ANDs conjoin score equalities and a final modular gate reads those ANDs. There too bypasses through counted layers are charged as identities. By De Morgan a result for a target under the OR gives the result for its complement under AND of failed equalities.

Put $W_q(x,y)=\sum_{i=1}^m x_i y_i\bmod q$ on independent fair bits. The first target is $F=[W_5=0]$ or its complement, both in P. Unless stated otherwise a rank is across the $x|y$ partition. Products of functions and matrices are pointwise. Rank bounds multiply for products by expanding rank-one terms, and add for sums.

**Attack.** A uniform linear functional $\ell$ over $\mathbb F_p$ detects a nonzero vector with probability $1-1/p$, by exposing one coefficient last. This tests a list of failed equations in 42I's AND. For the present OR the two zero coordinates must occur at the same index. Scores $4,3$ have projected zeros and no common zero. Randomly weighting the actual products $A_gB_g$ would require both in the same field.

Here and below a degree-$d$ polynomial in Boolean matrices of rank $\le R$ on a common partition has rank $\le(1+sR)^d$ for $s$ matrices. Indeed, its row factors lie in the span of products of $d$ choices among the constant and all $sR$ row factors.

**Small constructions.** Any binary affine form $u$ and ternary affine form $v$ on the list lift simultaneously by $3u+4v$. For Boolean $U,V$ in the two respective projections, two scores can test $(U,V)=(0,1),(1,0)$. Their OR gives XOR with unique witnesses. For either target label take $U$ uniformly random and $V=U\oplus F$. The separate vector laws agree perfectly across labels. This is a coupling, with no circuit asserted for the shares. Adding spare branches or padding with false branches cannot fix this logical problem.

There is a counting subtlety. A union of arbitrary affine subspaces on the **virtual** vectors need not cost one equation per subspace. On the full binary cube of $l\ge6$ inner bits, flip the first six bits from an accepted point. Two of the seven prefix sums of the signed increments coincide modulo six, so flipping the intervening nonempty interval also accepts. One equality cannot isolate a word.

Here is a genuine construction on $l$ raw bits. For $p=2,3$ let $P_p$ be the least power of $p$ strictly above $\sqrt l$. For any word $a$, let $z$ count mismatches. The test $[z=0\bmod P_p]$ has degree at most $P_p-1$ over $p$ by the digit proof in Loop 3. Supply all squarefree monomials up to the larger degree as shared inner ANDs of unary modular tests. Lift the two failure polynomials by CRT into one score. This equality isolates $a$ because $P_2P_3>l$. Thus any subset is a union of at most $2^l$ branches on $2^{O(\sqrt l\log(2l))}$ shared ANDs. Here the point construction has paid for the common features as well as the witnesses. No bound on $s$ alone stronger than this universal upper bound is possible.

### Common approximation of the $s$ inner answers

For $0<\eta\le1/2$ there are Boolean replacements $\widetilde E_j$ agreeing with the entire list except on mass $\eta$ and having, simultaneously in characteristics two and three,
\[
             \log(2+R_E)=O(\log((s+1)/\eta)).                         \tag{1}
\]
This also works with bits fixed first, on the remaining fair cube, for **any** partition of it. Here are details of the 41I–42I construction to specify exactly what is free.

Treat each bottom test as a table on at most one reading at each prime and a list of distinct individual bit positions called guards. Initially the list is empty. Delete constant true tables and terminate with zero at constant false. Process types in descending lexicographic order of the number $d$ of readings and the guard count $g$, separating the two primes when $d=1$. Guard bounds for $d=2,1,0$ are $0,40,60$ respectively.

At one type a witness of size $h$ has disjoint guard lists. For each present prime its $h$ coefficient rows have 20 invertible $h$-column minors. All these column sets are disjoint, even between primes, and avoid all guards of the witness. With no readings just use disjoint guards. Subfamilies still qualify by thinning each full-row-rank submatrix.

The chance that a fixed witness passes under the **original** fair law is at most $\exp(-c_0 h)$ for an absolute $c_0>0$. Independently for each table its guards choose a slice with some forbidden tuple with probability at least $2^{-g}$. Given the guards, retain the $l$ such tables. Write $a_p$ for the prime presence flags and $Q=2^{a_2}3^{a_3}$. For $d>0$ any specified joint tuple has probability at most
\[
 Q^{-l}\big((1+\gamma^{20})^{a_2}(1+2\gamma^{20})^{a_3}\big)^l,
 \qquad \gamma=\sqrt3/2.
\]
Indeed expand the tuple indicators by the complex finite geometric sums. A bit with any nonzero frequency coefficient contributes absolute expectation at most $\gamma$, since the two prime phases cannot cancel. On a prime's chosen columns the resulting upper bound is $\prod_{i=1}^{20}\gamma^{\mathrm{wt}(zM_i)}$ for the frequency row $z$ and thinned minors $M_i$. Summing over $z$ costs at most $(1+(p-1)\gamma^{20})^l$ by Hölder and invertibility. Disjoint columns let us multiply the bounds. At most $(Q-1)^l$ tuples pass. For each of $Q=2,3,6$ this gives a base at most $(5/6)(18/17)(19/17)<1$ since $(3/4)^{10}<1/17$. For $d=0$ an active table fails outright. Average over the independent guard events.

In the absence of a size-$h$ witness take a maximal smaller one. Query its readings, guards and minor bits, costing at most $C_0 h$ affine queries with $C_0=110$. Its tables are fixed. Each outside table of this type sharing a guard with the queried bits loses a guard. Otherwise try to extend each old minor by its row and one fresh column in succession. Subtract the combination of old rows agreeing on the old minor. A nonzero residual on a fresh column extends by elimination. Fresh positions exclude all queried bits, the new table's guards and earlier extension columns. Success throughout contradicts maximality. At first failure the reading is determined by the old readings, queried bits, own guards and at most $20d$ extra bits. Absorb it into the table, lowering $d$. This proves the guard bounds. At $d=0$ maximality already forces a guard hit.

For the constant number $J$ of stages choose
\[
 h_i=\left\lceil c_0^{-1}\left(\ln(J/\epsilon)+
                 C_0\ln 6\sum_{j<i}h_j\right)\right\rceil .
\]
Stop with zero at a large witness. There are at most $6^{C_0\sum_{j<i} h_j}$ nodes at stage $i$, and an omitted true input satisfies the node's witness even if we discard all path conditions. The unconditional union bound gives error at most $\epsilon$. Otherwise the final answer is exact. The depth is $O(\log(1/\epsilon))$. Each answer indicator has rank at most six by the partial row residue, so expanding paths gives rank at most $36^{\rm depth}$. Take $\epsilon=\eta/(s+1)$ and union bound to prove (1). For singleton bottom tables only, an alternative is hashing equality of the two lists of partial residues into $\lceil1/\epsilon\rceil$ buckets and fixing the hash by averaging.

### Baseline independent of rigidity

For either depth, even arbitrary processing of the $s$ answers needs $s=\Omega(m)$ for exact IP5. The preceding tree gives a deterministic protocol with constant expected communication per answer. At a large witness read its guards and readings as well. Return zero on a failure and otherwise flag the trial unresolved. The same union bound limits unresolved mass to $\epsilon$. Repeat with $\epsilon=2^{-i}$ for $i=1,2,\ldots$. Trial $i$ costs $O(i)$ bits by exchange of partial residues and for $i>1$ is reached on at most $2^{1-i}$ mass. Once the unresolved bound is below one atom it is empty. Truncate the combined protocol after $O(s+1)$ bits at error at most $1/20$ by Markov.

Each transcript is a rectangle since a message refines only its sender's side. For a complex primitive fifth root $\omega$, the operator norms of the four matrices with rows $(1,1),(1,\omega^j)$, $1\le j\le4$, are at most some $\rho<2$ by full rank and Frobenius norm two. Their tensor powers give normalized absolute phase sum at most $(\rho/2)^m$ on every rectangle by Cauchy–Schwarz. The geometric-sum expansion of $[W_5=0]$ therefore gives error at least $1/5-4\cdot 2^{O(s+1)}(\rho/2)^m$ on the partition. This proves the claim. Supplying the $2m$ raw bits shows why this argument alone stops at linear.

## Loop 2 · Amplify a rare event before using rigidity

**Attack.** The $O(\log(2m(s+1))/\sqrt m)$ absolute deviation in 42I cannot even see one inverse-polynomial witness in general. A witness known to be one-sided suggests amplifying its occurrence first. This works for a test computed in one characteristic.

**Input theorem.** For a prime $q$, $N=q^r$, $L=\log N\ge100$, $1\le a\le\sqrt L/10$, over $\overline{\mathbb F}_p$ with $p\ne q$, rank at most $2^{a\sqrt L}$ entails more than $2^{-9a^2}N^2$ disagreements with $H(u,v)=\theta^{u\cdot v}$ on $\mathbb F_q^r$, for $\theta$ of order $q$. This is [Cao–Qi–Wang v1, Theorem 3.1 (5), pp. 9–10](https://arxiv.org/pdf/2612.21418v1#page=10). The characters are distinct by testing unit vectors and $q$ is a unit. Extension preserves ranks by minors. We use $q=2,3,5$.

**Relative estimate.** Fix any $\xi>0$ small, for instance $1/100$. There are $c_1,c_2>0$ such that a Boolean test $C$ of rank at most $2^{c_1\sqrt m}$ over the indicated field satisfies, on fair bit pairs,
\[
  \left|\Pr[C=1,W_q=j]-\Pr[C=1]/q\right|
       \le \xi\Pr[C=1]+2^{-c_2\sqrt m}.                         \tag{2}
\]
Only fixed $\xi$ is used. In particular an event missing one residue has exponentially small mass on this scale.

To prove this for $q=3,5$, use blocks of $(q-1)^2$ bits per side on a square grid. Row symbol $a$ fills the first $a$ rows and column symbol $b$ the first $b$ columns, $0\le a,b<q$. Their intersection size is $ab$. A fair pair is in this product code with probability $\lambda=q^2/2^{2(q-1)^2}$. In $k=\lfloor m/(q-1)^2\rfloor$ blocks the event $G$ of at least $r=\lfloor\lambda k/2\rfloor$ such flags fails with probability at most $2^{\lambda k/2}(1-\lambda/2)^k=\exp(-\Omega(m))$ by Markov on two to the negative flag count. For $q=2$ take all $r=m$ positions and $G$ certain.

For any field pair $u,v$ sample the flags conditioned on $G$. Put symbols $u_i+\rho_i,v_i+\tau_i$ in the first $r$ flagged blocks with independent fair field masks. Fill other blocks according to their conditional laws and unused bits fairly. This produces the fair law conditioned on $G$ for **each** pair. Fixed coins give separate maps of row and column and
\[
        W_q=u\cdot v+\sigma,\qquad
        \sigma=\sum_i(\tau_i u_i+\rho_i v_i+\rho_i\tau_i)+c
\]
where $c$ is fixed by the other coins. The offset indicator has rank at most $q$ and $\theta^{-\sigma}$ has rank one. Consequently any approximation to $\theta^{W_q}$ at error $\epsilon$ gives one to $H$ of the same rank at error at most $2\epsilon$ by multiplying and fixing coins.

Write $\nu_j=\Pr[C=1,W_q=j\mid G]$, $\delta=\sum\nu_j$, $R=\operatorname{rank} C$. If $\delta<2^{-c_2\sqrt m}/2$, the estimate holds for large $m$. Otherwise assume some $\nu_j$ differs from $\delta/q$ by more than $\xi\delta/2$. Distinct translates of $(\nu_j)_j$ differ in sup norm by at least $\xi\delta/(2q)$ since a nonzero shift cycles through the residues. For a fixed $w=u\cdot v$, one trial's bits $C[\sigma=j]$ have means $\nu_{w+j}$ and rank at most $qR$.

Take $M=\lceil K/\delta\rceil$ independent trials. By variance at most $M\delta$ per count and the union bound, with probability at least $1-1/1024$ all counts are within $M\xi\delta/(8q)$ of their means, for fixed $K>1024\cdot64 q^3/\xi^2$. On this event the nearest translated vector of means identifies $w$ and every count is at most $D=2(K+1)$, taking $K$ integral. Interpolate the decoder with output $\theta^w$ on the entire integer box $[0,D]^q$, with arbitrary tie breaking. The functions $\binom zi$, $0\le i\le D$, form a unit triangular evaluation matrix in any characteristic by reducing integer binomials. For a count of bits they are elementary symmetric polynomials. Thus the sample decoder has rank at most $(1+q^2MR)^{qD}$ by expanding products of rank-one terms. Fix coins by averaging and apply CQW at $a=1$. Since $L=\Theta(m)$ this is impossible for sufficiently small fixed $c_1,c_2$. Removing conditioning costs $\exp(-\Omega(m))$ and proves (2). The same reasoning applies to a binary bilinear form of rank $r'=\Omega(m)$ in place of $W_2$ by invertible changes of variables and fixing the unused coordinates, then averaging.

**Robust form.** If an event $P$ has such a Boolean matrix within error $\epsilon$, then for either label $i$ of $F$,
\[
                 \Pr[P]\le C_0\big(\Pr[P,F=i]+\epsilon+2^{-c_2\sqrt m}\big).       \tag{3}
\]
Use one residue of that label and (2), with $C_0$ an absolute constant. This works for either label of any nontrivial predicate of $W_q$ when $q\in\{2,3,5\}$ and $p\ne q$. On slices one may choose different residues and then average the bounds. Here and below generic multiplicative constants can be enlarged as needed.

### A single witness must pay in both fields

Let $\delta_g=\Pr[A_gB_g=1]$. For exact circuits these witnesses are supported on $F=1$. For $q=2,3$ let $P_{g,q}$ be the corresponding success projection and $p=6/q$. A rank below $2^{c_3\sqrt m}$ in characteristic $p$ for a Boolean approximant to $P_{g,q}$ at error $\epsilon_g$ implies
\[
              \delta_g\le C_1(\epsilon_g+2^{-c_4\sqrt m})             \tag{4}
\]
provided $\log(s+1)\le c_3\sqrt m$ for small enough constants. In fact take (1) with $\eta=2^{-c_4\sqrt m}$ for the native projection. Its predicate has degree at most $p-1$ by $1-z^{p-1}$, hence rank at most $(1+sR_E)^{p-1}$. Multiply by the proposed foreign approximant and use (3) on label zero. Take $c_4$ at most $c_2$ and sufficiently small for the rank budget. If the approximant takes non-Boolean values in the prime field, a fixed degree test for value one suffices as well.

Take $t,s+1\le 2^{c_5\sqrt m}$ with $c_5$ sufficiently small. Discard all witnesses of mass below $2^{-c_4\sqrt m/2}$. Their union costs at most $t2^{-c_4\sqrt m/2}$. Every remaining witness has **both** foreign Boolean approximation ranks at least $2^{c_3\sqrt m}$ at error $c_6\delta_g$, for fixed small $c_6>0$. Since $\Pr[F=1]\ge1/6$ for large $m$ by the phase bound, a single witness has both properties at error $c_6/(6t)$. The estimate applies per witness even with arbitrary other branches. It does not follow by separately maximizing the two ranks.

**Control.** With two disjoint sets of $k$ bit pairs, supply $2k$ unary-pair products via inner ANDs. Use the CRT score reading $W_2$ on the first set and $W_3$ on the second. Over characteristic three the binary equality gives the Walsh phase by an affine change, forcing rank at least $2^k-1$. In characteristic two, among the three ternary indicators at least one has rank $\ge 2^k/3$ since their phase combination is the tensor power of the invertible matrix with rows $(1,1),(1,\theta)$. Choose the bias accordingly. At small constant error, CQW and the grid argument also force rank $2^{\Omega(\sqrt k)}$ for some ternary indicator and the binary one. For the former, combine the three proposed approximants and use a union bound with $2\cdot3\epsilon<1/512$. Fixing unused data by averaging suffices throughout. These examples need not be one-sided. Large foreign ranks alone cannot settle the problem.

## Loop 3 · Simulate the cheaper projection at each branch

**Attack.** A maximum support bound in just one prime misses circuits where the dense prime alternates from gate to gate. Also the number of incident terms can greatly exceed the number actually firing.

For each score and prime put
\[
 L_{g,q}=\sum_{j:w_{gj}\ne0\bmod q} E_j,\qquad
 k_{g,q}=\#\{j:w_{gj}\ne0\bmod q\},\qquad
 K=\max_g\min_q k_{g,q}.
\]
For exact IP5 (either label convention),
\[
              (1+K)\log(2t)\log^2(2(s+1))=\Omega(m).               \tag{5}
\]
More strongly, when $s+1,t\le 2^{c_5\sqrt m}$, for **every** witness retained in Loop 2 and **each** $q$, put $\ell_g=\log(2/\delta_g)$. If $\Pr[L_{g,q}>k]\le c_7\delta_g$, then
\[
              (1+k)\ell_g(\log(2(s+1))+\ell_g)^2=\Omega(m).        \tag{6}
\]
The additive $\ell_g$ in the rank cost can be removed for the gate-count conclusion (5) by using the common error set just once.

**Centered representatives.** Over $p=6/q$, simulate a $q$-score on any Boolean list. Replace each nonzero reduced coefficient $w$ by $w-q$ with probability $w/q$ and $w$ otherwise, independently, including the bias on a constant one. For list entries equal to one these centered values have mean zero, interval length $q$, and unchanged residue. With at most $k$ active nonconstant entries the lifted integer sum $Z$ satisfies
\[
                 \Pr[|Z|>u]\le 2\exp\big(-2u^2/(q^2(k+1))\big).
\]
Indeed the second derivative of each log moment generating function is a variance under reweighting, at most $q^2/4$ by deviation from the midpoint. Integrating twice, multiplying expectations and optimizing the exponential Markov bound gives the formula.

Use $u=\lceil q\sqrt{(k+1)\ln(2/\epsilon)/2}\rceil$ and the least $P=p^b>2u$. Recover the representative in $[-u,u]$ from $Z\bmod P$ if present and give any fixed answer otherwise. A Boolean test of these digits has degree at most $P-1=O(\sqrt{(k+1)\log(2/\epsilon)})$ over $p$. Reduce the coefficients modulo $P$ and use that many copies of each bit, counting the bias likewise. For nonnegative count $z$ the coefficient of $X^{p^i}$ in $(1+X)^z=\prod_j(1+X^{p^j})^{z_j}$ in characteristic $p$ is digit $z_i$, also elementary symmetric of degree $p^i$ in the copies. Multiply the $b$ digit indicators $1-(z_i-c_i)^{p-1}$ and sum the desired residues. This also explains why a single residue of $Z$ modulo $p$ is insufficient.

For (6) take (1) with $\eta=c_7\delta_g$ and centered simulation error $c_7\delta_g$. Average to fix coins. The total error is at most $3c_7\delta_g$ including the active-count tail. The rank is at most $(1+sR_E)^{O(\sqrt{(1+k)\ell_g})}$. Taking $3c_7<c_6$ proves (6) from (4).

**Repair for (5) and a distribution of costs.** Write $k_g=\min_q k_{g,q}$. In fact for *every* subfamily $\mathcal S$ and integers $d,h\ge1$, provided
\[
                    (1+d)(\log(2(s+1))+h)\le c\sqrt m,
\]
we have
\[
 \Pr[\exists g\in\mathcal S:A_gB_g=1]
    \le C\left(2^{-h}+
           \sum_{\substack{g\in\mathcal S\\ k_g>d}}2^{-d^2/(10k_g)}\right).        \tag{5a}
\]
There is no count charge for witnesses with $k_g\le d$.

Take (1) at error $2^{-h-1}$. Choose the cheaper $q$ separately at each gate and simulate into $p$ on this replacement list. If $k_g\le d$ use the exact multilinear truth table on those bits by summing the products of matching literals. Otherwise use the centered lift with integer cutoff $u=d$. Its degree is $O(d)$ and its error is at most $2\exp(-2d^2/(q^2(k_g+1)))\le2\cdot2^{-d^2/(10k_g)}$. The native part costs degree at most two. Thus outside mass at most a constant times the parenthesized quantity all successes are jointly correct for some fixed coins. Call this error bound $\rho$.

Group the simulated successes by destination prime. For each group apply one uniform linear hash and test for nonzero. Each sample is Boolean of degree $O(1+d)$ in the **same** approximate list, so log rank is $O((1+d)(\log(2(s+1))+h))$ independently of the number of branches. Each sample accepts negatives on mass at most $\rho$. By (3) its total acceptance is $O(\rho+2^{-h})$, taking $c$ small so $h\le c_2\sqrt m$. Average and divide by $1-1/p$ to bound the whole simulated group union. Adding the two groups and the common error gives (5a).

Use all branches and sufficiently large fixed $h$. Take $d$ the smaller of $\max(1,K)$ and $\lceil C'\sqrt{(1+K)\log(2t)}\rceil$ for a sufficiently large absolute $C'$. The right side in (5a) would be below $1/6$, which is impossible. Hence
\[
        \big(1+\min\{K,\sqrt{(1+K)\log(2t)}\}\big)\log(2(s+1))=\Omega(\sqrt m).
\]
This implies (5). In particular even with **uncharged** $t$ and polynomial $s$, the union of all witnesses with $k_g\le c' m^{1/4}$ has mass $O(2^{-m^{1/4}})$ by (5a) with $h=\lceil m^{1/4}\rceil$ and $d=\lfloor c'm^{1/4}\rfloor$ for small $c'>0$. Every statement about a subfamily uses just the absence of false positives there.

### The orientation can even depend on the input

A stronger statement prices *every witness of a typical positive input* simultaneously. Before seeing the input, for each $(g,q)$ choose a list of at most $B\ge1$ binary words on $I_{g,q}=\{j:w_{gj}\ne0\bmod q\}$. Let $\mathcal P_k$ be the event that **some** successful $g$ has **either** projected list $(E_j)_{j\in I_{g,q}}$ within Hamming distance $k$ of **any** of its words. For $h\ge1$ put
\[
        L=\log(2tB)+h,\qquad J=\log(2(s+1))+h .
\]
For a small absolute $c>0$,
\[
     (L+\sqrt{(1+k)L})J\le c\sqrt m
       \quad\Longrightarrow\quad \Pr[\mathcal P_k]=O(2^{-h}).        \tag{6a}
\]
The probability bound is uniform in the choice of the lists, with a separate exceptional set for each choice. In particular if $s,t$ are polynomial, $0<\beta<1/4$, and $B\le2^{m^\beta}$, take $h=m^\beta$ and $k=\lfloor c' m^{1-3\beta}\rfloor$ for sufficiently small $c'>0$. Off mass $O(2^{-m^\beta})$, every successful witness is farther than $k$ **in both projections**. Choosing the zero and one words gives simultaneous lower bounds on the numbers of active and inactive incident terms. With $B=2$ and sufficiently large constant $h$, in the polynomial-size regime one can take $k=\lfloor c''m/\log^3 m\rfloor$ and obtain the conclusion on a constant mass of positives.

**Proof.** A word gives mismatch bits $d_j=E_j\oplus a_j$ and weight $w=\sum d_j$. Replacing each $E_j$ by $a_j+(1-2a_j)d_j$ adjusts the score bias and signs. We work in $p=6/q$ and first build a filter, since applying the centered lift beyond its weight guarantee could create false positives.

For one trial, independently select positions with probability $1/(k+1)$ and test a uniform native linear hash of the selected mismatch bits for nonzero. Writing $\gamma=1-1/p$, the success probability is
\[
             \gamma\big(1-(1-1/(k+1))^w\big).
\]
At $w=0$ it is zero. For $1\le w\le k$ it is at most $3\gamma/4$ since $(1+1/k)^k\le e<4$. For $w\ge4(k+1)$ it is at least $15\gamma/16$ since $e^{-4}<1/16$. Keep the candidate when the average of $O(L)$ independent trials is below $7\gamma/8$. The same bounded-sum estimate as above gives error $\le 2^{-h}/(8tB)$ on either promised range with a large enough constant. An arbitrary truth table on the trial bits has a multilinear polynomial, so this costs degree $O(L)$ in the replacement list. The filter may do anything in the intervening range.

Simulate the adjusted $q$ score up through weight $4(k+1)$ at the same error by the centered lift. Multiply both success predicates by the filter. On the common replacement list from (1) with $\eta=2^{-h-1}$ this costs total degree $O(L+\sqrt{(1+k)L})$ per candidate. Union bounds and averaging give fixed coins such that outside mass $O(2^{-h})$ no candidate accepts a negative and each input in $\mathcal P_k$ has an accepting candidate. The unspecified filter range is covered by the score simulation.

For each destination prime apply **one** uniform linear hash to all its candidate outputs. Its nonzero test costs only a constant degree factor, independent of the number of candidates. The log rank is $O((L+\sqrt{(1+k)L})J)$, by expanding in the same $s$ replacement terms even when the number of words is much larger. Every hash accepts negatives on at most the common exceptional mass. Thus (3) bounds its total accepting mass by $O(2^{-h})$, since the hypothesis also implies $h\le c_2\sqrt m$ for small enough $c$. Averaging over hashes and dividing by $1-1/p$ bounds the whole corresponding union. Summing the two bounds proves (6a). This argument tests near words without assuming in advance which prime, pattern or branch will work.

**Why this does not force a superpolynomial total.** Take all terms to have coefficient one in both projections. When $s\ge m$ the right scale in (5) is already affordable. Opposite-field simulation really can be expensive, as the disjoint-pair example shows. Conversely one can choose arbitrary numbers of terms of weights two on some gates and three on the others, making both separate maxima large with $K=0$.

## Loop 4 · Force a common XOR and raise the foreign rank

Take $t=2$. In each projection the pattern $00$ is impossible on positives. Its indicator is a constant-degree polynomial over that prime on the approximate list. Use (1) with error $2^{-c\sqrt m}$ and (3) for sufficiently small $c$, assuming $\log(s+1)\le c\sqrt m$. Hence $00$ has mass $2^{-\Omega(\sqrt m)}$. On negatives a pattern $11$ forces $00$ in the other projection. Apply (3) again, this time on negatives, to bound $11$ in each projection by the same order. Thus, except on that order of error,
\[
                     F=A_1\oplus B_2.                               \tag{7}
\]
In particular, $B_2$ need only be the Boolean ternary equality predicate, with no promise that its underlying residue avoids one of the columns. A zero branch can pad a one-branch circuit. For three branches the argument fails. A singleton can meet or miss a two-element subset of three indices. For a concrete coupling take a uniform two-element binary support, and on positives a uniform member for the ternary singleton, on negatives its unique nonmember. Both full marginal laws are unchanged.

**A stronger price for two branches.** For each of $A_1,B_2$, any Boolean matrix in the other characteristic at uniform error at most $2^{-c'\sqrt m}$ needs log rank $\Omega(m^{3/4})$ for some $c'>0$. By relabeling the statement applies to all four bits. Indeed approximate the other share natively by (1), also at such error, and combine by $u+v-2uv$. The Boolean XOR output in that field is correct up to $2^{-c''\sqrt m}$ by (7) for some $c''>0$. If the foreign rank was $R$, the log rank is at most $\log(2+R)+O(\sqrt m)$.

Complement if necessary and fix the last four pairs in five ways, setting the first $j$ of these pairs to $11$ and the rest to $00$, $0\le j\le4$. This gives approximations to $[W_5+j=0]$ on $m-4$ pairs, with sum of errors at most $2^8$ times the original, by disjointness. Weight by $\theta^{-j}$ and sum to approximate $\theta^{W_5}$, adding a rank factor at most five. Apply the grid transfer, losing another factor two in error. With $h=\lfloor c''\sqrt m/2\rfloor$ the final error is $\le2^{-h}$. CQW at $a=\sqrt h/3$ forces log rank greater than $\sqrt{hL}/3=\Omega(m^{3/4})$, giving the assertion.

**Remaining issue.** Hardness of a share in the opposite field is fully compatible with small modular circuits. One must constrain many shares together. The next loop uses the same common AND layer under exponentially many restrictions, without requiring a union bound over them.

## Loop 5 · Use exponentially many address slices

Here is a different explicit target. We will turn the XOR obstruction into a lower bound on the dimension of the span of the **actual** restricted functions and test how far that dimension counts gates.

Let $n=2\cdot3^j$, $K_0=n/2$, and $D_n=\mathbb F_2[T]/(T^n+T^{n/2}+1)$. This is a field. The roots of the polynomial are the primitive $3^{j+1}$-th roots since the polynomial is the quotient of $T^{3^{j+1}}-1$ by $T^{3^j}-1$, both separable. The order of two modulo $3^{j+1}$ is $2\cdot3^j$. Indeed the exponent must be even, and $4^{3^i}-1$ has exactly $i+1$ factors of three by cubing $1+3^{i+1}u$ with $3\nmid u$. Raising to a power prime to three preserves that valuation by the binomial expansion. A primitive root thus has orbit length $n$ under repeated squaring, so any binary polynomial with that root has degree at least $n$.

Use independent $n$-bit strings $a,x,y,u,v$, identifying the first three with binary coefficient lists in this field. Write
\[
 L_a(y)=\sum_{i=0}^{K_0-1}a^i y^{2^i},\qquad
 T_a(x,y,u,v)=\langle x,L_a(y)\rangle_2\ \oplus\ [W_3(u,v)=0].    \tag{8}
\]
Here $a^0=1$ also at zero. Polynomial reduction, repeated squaring and ordinary arithmetic suffice in polynomial time. At other lengths take the largest $5n$ fitting and ignore padding, so $n$ is linear in input length. Padding may be fixed. The complement also works.

For any nonempty set $S$ of at most $K_0$ distinct addresses, $\sum_{a\in S}L_a$ is binary linear of rank at least $n-K_0+1$. The first $|S|$ power sums cannot all vanish, by the Vandermonde determinant $\prod_{a<b}(b-a)\ne0$ in any ordering, applied to the all-ones vector. The resulting nonzero polynomial has at most $2^{K_0-1}$ roots by its degree, proving the claim.

**Claim.** For any exact two-branch circuit for (8) with $s\le n^2$, the matrix $U$ with rows $A_1(a,\cdot)$ and columns indexed by all four data strings satisfies
\[
    1+\sum_{j=1}^s \operatorname{rank}_2 E_j(a\,|\,x,y,u,v)
        \ \ge\ \operatorname{rank}_2 U
        \ =\Omega(n^2/\log^2 n).                                   \tag{9}
\]
The same lower bound holds for any binary replacement of $U$ within average error $\le c_8\log^2 n/n$ for sufficiently small $c_8$. The left inequality is for the exact $U$, simply by expanding the affine binary success. No premise on the ranks of the terms is used to prove the right inequality.

First fix one address. For a binary pattern test fix $x,y$ as well and apply (3) to $W_3$ in characteristic two. For a ternary pattern test fix $u,v$ and apply (3) to the binary bilinear form in characteristic three, using the rank claim. Label complementation on a slice is harmless. Approximate by (1) on each remaining fair cube. Averaging over the fixed strings gives the two uses of (3) in Loop 4, so (7) holds at **every address** with error $\le 2^{-c_9\sqrt n}$ over the data. The constants are uniform in the address. There is no simultaneous agreement assertion across $2^n$ addresses.

Let $d=\lfloor c_{10} n/\log^2 n\rfloor$ for sufficiently small fixed $c_{10}>0$. Allow a proposed replacement $U'$ as in the claim. At least $2^{n-1}$ rows have data error at most $2c_8\log^2 n/n$. Suppose a nonempty set $S$ of at most $d$ of these rows sums to zero over $\mathbb F_2$. Then the parity of the $T_a$ for $a\in S$ agrees with the parity of the corresponding $B_2(a,\cdot)$ except with probability at most
\[
                d(2^{-c_9\sqrt n}+2c_8\log^2 n/n).
\]
Over characteristic three use (1) on all $|S|s$ restricted terms at aggregate error $\tau$, say $2^{-15}$, for partition $(x,u)|(y,v)$. Each approximated ternary success has rank $n^{O(1)}$. Apply the centered simulation of Loop 3 to parity of these $|S|$ bits with error $\tau$ and fix coins. Its log rank over characteristic three is at most $C_\tau\sqrt d\log n$ by polynomial expansion.

Take $c_8,c_{10}$ so that the total error is below $1/1024$ for large $n$. Fix $u,v$ by averaging. The target parity is now the binary bilinear form for $\sum_{a\in S}L_a$ up to a known bit. Convert to its sign by an affine change, increasing rank by at most one. Change bases and fix unused coordinates by averaging. This contradicts CQW for $q=2$, $a$-parameter one, on at least $n/2$ coordinates if $C_\tau\sqrt{c_{10}}$ is sufficiently small. Thus all sums of $\lfloor d/2\rfloor$ different good rows are distinct, since a collision gives such a nonempty symmetric difference. Taking the logarithm of $\binom{2^{n-1}}{\lfloor d/2\rfloor}$ proves (9), using $\binom Nk\ge(N/k)^k$.

**Gate consequence and control.** If term $j$ has $w_j$ bottom tests its rank in (9) is at most $6^{w_j}$ by partial residues. Thus $1+\sum_j 6^{w_j}=\Omega(n^2/\log^2 n)$, trivially also when $s>n^2$. In particular the two-branch OR above bottom modular gates alone, or with fixed width inner ANDs, has the near-quadratic gate lower bound. A single unbounded AND can check $a=x$ by $n$ coordinate congruences and have rank $2^n$ in (9). This particular equality is rare, so it does not refute the approximation version. Even at error $\epsilon$, the first $b$ bits equality with $2^b\le1/(2\epsilon)$ needs approximate rank $\ge 2^{b-1}$. Fix the unused coordinates by averaging, then at most $\epsilon 2^{2b}$ rows of the identity can contain errors. This already prevents a constant per-term rank charge at vanishing error.

There is also an upper control for (8). Each binary coordinate of $L_a(y)$ has a binary polynomial expansion of degree at most $1+\lceil\log n\rceil$ in $(a,y)$ since Frobenius powers are linear and the binary expansion of $i$ uses at most $\lceil\log n\rceil$ ones. Multiplying by $x$ bits and expanding takes $n^{O(\log n)}$ monomials, each an allowed AND of literals. The ternary score uses the $n$ products $u_i v_i$. For XOR, a ternary **nonzero** outcome involves two residues. It can be handled by representing $[W_3=0]=1-W_3^2\bmod3$ as a score over $O(n^2)$ more product terms, then using the two Boolean CRT matches of Loop 1. Consequently this target has a quasipolynomial upper bound for unrestricted ANDs. Its use in (9) is to probe simultaneous masks.

## Loop 6 · Try the full alternating order

Take $H\ge1$ upper ANDs $C_i$ of arbitrarily many middle equalities on the same $s$ inner terms. The output is a singleton or complementary mod-six test on $b+\sum_i d_i C_i$. Thus the order is
\[
       \mathrm{MOD}_6\circ\mathrm{AND}\circ\mathrm{MOD}_6^{=}
         \circ\mathrm{AND}\circ\mathrm{MOD}_6^{\rm any}.
\]
The theorem below charges no middle fan-in. Use the true projected affine equations over the $s$ formal coordinates. A system inconsistent on the formal space gives a constant false upper AND. Remove constants where convenient.

**Failed attack.** Assign each $C_i$ the characteristic in which its equations are cheapest. Try to pay only the square root of the number of upper outputs crossing to the other characteristic by a centered lift at the top. Even one crossing is problematic. The digit polynomial for a sum of $h$ Boolean inputs in characteristic $p$ still needs those inputs in characteristic $p$. Take a binary sum of products and a ternary sum of products, form one equality on each and use a final parity test on the two bits. This is a legal depth-five XOR. The foreign input can already have exponential exact rank by Loop 2. No bound for arbitrary crossings follows from their count alone.

**Repair.** For each incidence $(i,p)$ with $d_i\ne0\bmod p$, consider the $q=6/p$ system at $C_i$. Require only that it have an equivalent affine system with at most $k$ nonzero variable coefficients per row. We can always take $k=s$. Choose a basis of the augmented rows of each such replacement, of size at most $s+1$, which preserves the common zeros. One can use row operations or even replace a system by equations equivalent on the attainable list. In the latter case approximation errors on the list must be charged first. Both incidences must be priced when the coefficient is a unit. Write
\[
 D=\log(2H),\qquad J=\log(2H(s+1)),\qquad
 b_* = 1+\min(k,\sqrt{(1+k)J}).
\]
Then exact computation of IP5 or its complement requires
\[
                        b_*^2 D^2 J^2=\Omega(m).                    \tag{10}
\]
In particular $k=O(1)$ forces $H+s\ge2^{\Omega(m^{1/4})}$. If $H$ is bounded and $k=O(1)$ the exponent improves to $\sqrt m$. More generally $k\le m^{1-\epsilon}$ gives $\log(2H(s+1))=\Omega(m^{\epsilon/5})$ for fixed $0<\epsilon\le1$.

Take (1) at sufficiently small fixed error $\eta$. For projection $p$ evaluate the $p$ equations natively. For the selected foreign system, centered simulation with error $\eta/(2H(s+1))$ per equation gives Boolean polynomials of degree $O_\eta(\sqrt{(1+k)J})$ over $p$. Alternatively use the exact multilinear truth table in at most $k$ bits, summing products of matching literals. Use the better degree bound. For each incidence combine the entire vector of failures by $O_\eta(D)$ independent native linear hashes, testing all hashes for zero. This gives degree $O_\eta(b_*D)$ in the replacement list. The total additional error is at most $2\eta$ by union bounds over at most $2H$ incidences, including simulation and hashing. Fix coins by averaging. Every required $C_i$ now has log rank $O_\eta(b_*D J)$ in the field in which it is used. The top projected scores sum at most $H$ such matrices, and their nonzero tests have degree at most two in those scores. This preserves that log rank estimate.

For the appropriate target label the two nonzero tests must have OR equal to that label except on total error $\le3\eta$. Apply (3) separately on the opposite label as in Loop 3. Both ranks cannot be below the threshold, proving (10).

**A conclusion about actual inputs, without any sparsity premise.** Choose an augmented basis for each required foreign system, including dense systems. On an input let $M$ be the maximum, over **true** upper ANDs and all their required foreign basis rows, of the smaller of the numbers of active and inactive inner bits with nonzero coefficient in that row. Use zero for no rows. For absolute $c,c'>0$ and integer $k\ge0$,
\[
       (J+\sqrt{(1+k)J}) D J\le c\sqrt m
         \quad\Longrightarrow\quad \Pr[M>k]\ge c'.                 \tag{11}
\]
Thus for polynomial $s,H$ on a constant fraction of inputs **some true upper AND** has a required foreign row with $\Omega(m/\log^5 m)$ active and as many inactive terms. This applies for each fixed choice of bases, with an exceptional set that may depend on the choice.

Indeed simulate each required foreign row into $p$ using the filter and shifted score of (6a) for the zero and one words on its support. Omit the separate native score in that candidate construction. OR the two results exactly by $x+y-xy$. With error budget $\eta/(8H(s+1))$ per filter or score the following both hold outside aggregate error $\eta$. A false foreign equation never passes, and a true one with smaller count at most $k$ always passes. The degree is $O_\eta(J+\sqrt{(1+k)J})$. A false upper AND has a failed native or foreign basis test and is still false before hashing. If $M\le k$, every true upper AND is still true. Repeat the hashes and the final projection argument for (10) at the new degree. If $\Pr[M>k]<\eta$, the total error is at most $4\eta$, again impossible for small fixed $\eta$ when the indicated log ranks are small. This proves (11). It does not suffice that only the false upper ANDs have high activity.

**Adversarial rows.** On $r\ge4$ formal coordinates take rows of $J_r-I_r$ where $J_r$ is all ones and $r$ a multiple of six. Their kernel over each prime consists of constant vectors with $(r-1)c=0$, hence just zero. Arbitrary translations consistent with one solution give the same singleton as $r$ unary constraints. In one prime one may retain just a single dense row and in the other the whole system, lifting the rows by CRT. With only the first prime charged at the top this allows $k=1$ while every displayed row is dense in both projections. The full model also admits a lone equation testing a block sum modulo either prime. A hyperplane with normal of full support cannot be defined on the full formal space by sparser affine rows, since every nonconstant row vanishing there must have proportional normal. Thus (10) has a genuine uncontrolled parameter.

**Connection between depths.** Up to five successful branches can be summed under a single nonzero mod-six test with singleton upper ANDs. For larger $t$ summing without weights fails already on six successes. There is also a one-sided randomized reduction for arbitrary $t$. Use a random binary sum of the successes as a top projection, detecting a nonempty list with probability $1/2$. A singleton test for the odd outcome is available by scaling the binary sum by three and subtracting three. A zero test with zero bias instead computes the complement with the corresponding one-sided error. The acceptance event of the binary sum is supported on the positive label and has average mass $\Pr[F=1]/2$, so some fixed sum has at least that mass. It follows that ruling out even this **one-sided, constant-mass** depth-five special case would settle the reverse OR. The proof of (10) handles it only when the foreign tests can be simulated cheaply. Already two branches can implement XOR. The address rank result in Loop 5 also applies directly to the depth-five XOR of one pure binary and one pure ternary score predicate, by using their given XOR in place of (7). It does not apply to arbitrary top sums of products.

## Comparison and precise boundary

* Seam 41I (local commit `1e467a3`) treats a single successful or failed composite test on the inner ANDs and obtains the stronger linear exponent for one prime. Seam 42I (`db4c4b8`) groups AND of successful equalities and OR of failures without charging the number of equations. Its Loop 4 treats the two projection maxima separately. Equations (2)–(7) here use small relative masses, both costs on the same witness, and an actual two-branch reduction. Equation (9) uses a new addressed target. The address is a field element, with no selection of a few live data bits as in 42I's other gate order.
* [Tomar v5, Theorem 3.3, Remarks 3.4–3.5 and Corollary 3.6](https://arxiv.org/pdf/2612.00720v5#page=12) gives an exponential depth-two IP bound with a singleton or complementary top over bounded-weight linear-form gates. [The covering argument, §3.3–3.4](https://arxiv.org/pdf/2612.00720v5#page=14) uses supports over individual prime fields. A successful branch inside our OR gives one-sidedness only for an intersection. Also equality of two bit strings is one inner AND here and has exponentially many distinct rows, beyond a single bounded-weight form on the row side. The near-quadratic consequence concerns **two** successes with another Boolean gate above them.
* [Grolmusz–Tardos, TR98-036](https://eccc.weizmann.ac.il/report/1998/036/) use random clustering in modular circuits with a prime top, including symmetric-function results for a bounded middle AND fan-in. Their [related-pair tradeoff, p. 5](https://eccc.weizmann.ac.il/report/1998/036/download/#page=5) concerns a different order with ANDs below modular gates. Neither a bound on the number of pairs inside one such gate nor symmetry of the addressed function is assumed here. A restriction leaving many dense linear readings need not produce a cheap common score in the other characteristic.
* [CQW, Theorem 3.1 (5)](https://arxiv.org/pdf/2612.21418v1#page=10) is the sole external lower-bound input. The proof uses constant-error rigidity after relative amplification and a variable error parameter for the $m^{3/4}$ estimate. The finite checks below verify algebra, reductions and counterexamples only. They cannot certify asymptotic rigidity.

For unrestricted $t+s$ this investigation still gives only a linear general total-size guarantee, together with the same-witness and active-count constraints. There is no proof here excluding even a polynomial-size two-branch mask for ordinary IP5. At depth five an upper AND with dense essential foreign equations remains outside the stretched-exponential corollary. No separation for all of $\mathrm{AC}^0[6]$ is claimed.

## Reproduction

Run from this directory. Both modes produced identical output with explicit exception-based checks. They covered 46,656 increment lists, 425 linear-hash laws, 114 masked laws, 4,240 translated gaps, 5,549 lift outcomes, 3,320 mismatch counts, 43,748 nonempty short address sums, 262,208 bilinear values, 570 sparse-hash probabilities, 33,792 shifts of the comparison word and 921 projected-system inputs.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B probe_seam43i.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -O -W error -B probe_seam43i.py)
~~~
