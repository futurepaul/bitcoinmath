# Seam 47I · Fixed-party XOR, residue isolation and the limits of collision counts

Stage 1, 17 December 2026. All logs are binary unless marked otherwise. [Exact finite checks](probe_seam47i.py).

## Results and scope

There are two positive results on ordinary matrices and a sharp limitation of a proof method.

* For $F_m(x,y)=[\sum_{i=1}^m x_i y_i=0\bmod 5]$ and **exact** Boolean $F_m=A\oplus B$, put $R_2=\operatorname{rank}_2 A$ and $R_3=\operatorname{rank}_3 B$ on $x\mid y$. For **each** $(p,q)=(2,3),(3,2)$,
  \[
                 (m+R_p)\log(2+R_q)=\Omega(m^2).                 \tag{1}
  \]
  No external lower bound is needed. For polynomial ranks this gives **both** ranks $\Omega(m^2/\log m)$. The input length is $N=2m$. This saves a logarithm on plain IP5 relative to 44I. The equality restriction in 46I cannot give this application. Over five the target has rank at most $(m+1)^4$ by $1-(\sum x_i y_i)^4$.
* With a stated rigidity input, the same near-quadratic conclusion holds for **each** of the four success bits of an exact OR of two CRT successes with polynomial native ranks. It also holds for both relevant bits of every exceptional single top table with polynomial native ranks. A sparse low-rank exceptional event can be removed by deleting a few rows and columns. This allows an **exact** rank argument after the marginal estimates. The bounds transfer to fixed three-block CP rank, and to circuits as rank costs, without address locality.
* The **full family of moment comparisons (8)** derived from Peng–Wu's argument, even strengthened below, has optimal rank scale $\Theta(N^2/\log N)$ for equality. The upper witness for this relaxation consists of actual Boolean matrices of that rank order, with both diagonals one in the disjoint-support formulation. It works simultaneously for both primes, transposes, every moment, nonnegative weights and every restriction of the label lists with full row vectors. It even admits exact enforcement on every row and column touching a prescribed polynomial-size set of labels of the size specified in §5. It has off-diagonal violations elsewhere. The limitation applies to deductions from the inequalities. **The witness fails exact equality XOR.**

For **three fixed blocks** §2.1 proves (1) even for a single-cut share against a sum of products of two cylinder functions with arbitrary dependence on the first block. No common low-rank cut is required. For three-party Number-on-Forehead (NOF), §6 gives an exponential bound for transcripts and a tradeoff for sums of bounded overlap. It gives an explicit obstruction to using discrepancy alone for unrestricted modular sums. **No improvement in the worst-case rank exponent over 46I's equality scale, no superquadratic unrestricted cylinder-sum bound and no unrestricted depth-four or depth-five size separation are claimed.**

## 1. Isolating one position of a short relation

We use the address idea from 44I. We include the argument because the field of the relation, the cut, and the two distinguished residues matter.

Use rows $(a,u)$ and columns $(z,v,e)$ with the first four vectors in $\mathbb F_5^n$ and $e\in\mathbb F_5$. The target is
\[
                  [a\cdot z+u\cdot v+e=0].                         \tag{2}
\]
It is a restriction by separate row and column maps of $F_m$ for $n=\lfloor(m-16)/32\rfloor$. For each pair of field elements use a four-by-four grid of bit pairs. Fill the first $x$ rows on the left and first $y$ columns on the right, with representatives from zero to four. The common weight is $xy$. Use one extra grid with left value one and right value $e$, and zero any padding. Reindexing and repeating rows or columns do not increase rank. All matrix products of functions below are entrywise. Rank under such products is submultiplicative by multiplying rank-one expansions.

Fix $1\le d\le n/20$. Given vectors $V_a$ over $\mathbb F_p$ of span dimension at most $nd/100$, there exist distinct addresses $S$ of size between $1.8d$ and $2d$ and signs $c_a=\pm1$ such that
\[
        \sum_{a\in S} c_a V_a=0,\qquad
        a_*\cdot z=1,\qquad a\cdot z\in\{0,2,3\}\ (a\ne a_*).     \tag{3}
\]
The last conditions hold for at least a $5^{-2d}$ fraction of $z$ for the selected relation and pivot.

Here are details for all sufficiently large $n$. Greedily pack independent $d$-sets of addresses so each two together span at least $1.9d$ dimensions over five. Against a given previous set, expose $d$ independent uniform draws. The conditional chance to hit the span of that set and earlier draws is at most $5^{2d-n}$ at each step. The chance of more than $d/10$ hits is at most $2^d5^{(2d-n)d/10}$ by specifying hit positions. Dependence within the new set has probability at most $d5^{d-n}$. A union bound permits more than $5^{nd/40}$ sets. Since $3^{nd/100}<5^{nd/40}$, two sums of the $V_a$ coincide. Subtract them and delete their intersection of size $b\le d/10$. Then $l=|S|=2d-2b$, and the code $(a\cdot z)_{a\in S}$ has codimension $k\le l-(1.9d-b)\le d/10$.

Let $b_i$ be the columns of a $k$-row parity check matrix for this code, obtained by a basis of its annihilator. Start with $D_0=\{0\}$ and successively set $D_i=D_{i-1}+\{0,2b_i\}$. If $b_i$ is a difference of two points in $D_{i-1}$, moving that difference to the other side gives a kernel word with a 1 at $i$ and all other entries in $\{0,2,3\}$. Otherwise $b_i\ne0$ and every coset of its line contains at most two points of $D_{i-1}$, since no neighbors at distance $\pm b_i$ occur on this five-cycle. Under union with its translate by $2b_i$, one point grows to two and two to at least three. All steps cannot fail since $(3/2)^l>5^k$. Every realized codeword has probability at least $5^{-l}$, proving (3).

## 2. From two separated residues to full rank

Write $P$ for the share in characteristic $p$ and $Q$ for the other share in characteristic $q$. At each fixed $u$ apply (3) to the rows of $P$ indexed by $(a,u)$, across **all** columns of (2). Assume $R_p\le nd/100$. By averaging there is one $z$ working on a set $U$ of at least $5^{n-2d}$ different $u$. The addresses, pivot and signs can depend on $u$.

Put $r=n-2d-4$ and $K=5^r$. There is a linear map $L:\mathbb F_5^n\to\mathbb F_5^r$ missing at most a $5^{-4}$ fraction of outputs on $U$. Indeed the number of preimages in $U$ for a uniform linear map and an independent uniform output has mean $|U|/K$ and variance at most that mean. For two distinct inputs the joint probability is $K^{-2}$ by applying the map to their nonzero difference. The second-moment bound and averaging prove the assertion. For each present row $w$ choose one $u(w)$ with $Lu(w)=w$.

Use columns $y\in\mathbb F_5^r$. For each $j\in\mathbb F_5$, $\lambda\in\mathbb F_5^\times$ substitute
\[
                 v=\lambda L^\top y,\qquad e=-1-\lambda j.
\]
Write $W=w\cdot y$. In the selected slots the target vector is exactly the pivot unit vector when $W=j$, and is all zero when $\lambda(W-j)=2$. Indeed the added offset is respectively $-1$ or $1$. Only these two cases are needed.

For this substitution take the Boolean matrix
\[
                  D_{\lambda,j}=\left[\sum_{a\in S} c_a Q_a
                                            \ne0\bmod p\right].    \tag{4}
\]
Here a slot reads the row for its chosen address and $u(w)$, with the substituted column. On the all-zero target vector the $Q$ bits equal the $P$ bits. On the pivot vector exactly one bit flips, changing the signed sum by $\pm1$. Thus $D_{\lambda,j}$ is respectively zero and one in the two cases. This handles ternary relations without identifying them with parities.

For every $W\ne j$ exactly one nonzero $\lambda$ has $\lambda(W-j)=2$. On any rectangle of present rows and columns where all selected XORs are correct, the fourfold product therefore satisfies
\[
                      \prod_{\lambda\ne0}D_{\lambda,j}=[W=j].      \tag{5}
\]
Each selected $Q$ matrix still has rank at most $R_q$ over $q$. Put the pivot first and pad to $2d$ slots with zero bits. For each row (4) is a truth table on these bits. Expand in products of bits and complements indexed by accepting words, with a row mask for each word. Its rank is at most $[2(1+R_q)]^{2d}$. This uses exact interpolation, allowing arbitrary row-dependent signs. No foreign-field rank of $P$ occurs.

Let $\theta$ be a primitive fifth root in $\overline{\mathbb F}_q$, which exists by separability of $X^5-1$. Weight (5) by $\theta^j$ and sum over $j$. The resulting matrix $(\theta^{w\cdot y})$ has rank $K$ before deletions by pairing the rows with inverse characters and summing in a differing coordinate. Extension preserves rank by minors. Deleting rows and columns costs at most their total number. In particular even after deleting in total up to $K/2$ rows and columns, counting missing rows, we have
\[
                     K/2\le 5[2(1+R_q)]^{8d}.                    \tag{6}
\]
For exact XOR only the missing rows were deleted. Take $d=\max(1,\lceil100 R_p/n\rceil)$. If $d>n/20$ then $R_p=\Omega(n^2)$ already. Otherwise $r=\Omega(n)$ and (6) gives (1). In the polynomial regime $\log(2+R_q)=O(\log m)$, and the additive $m$ in (1) can be absorbed. In fact on (2) we can take $R_p$ to be the maximum rank on $a\mid(z,v,e)$ at fixed $u$, and $R_q$ the maximum rank on $(a,u)\mid v$ at fixed $z,e$. These are exactly the bounds used to choose the relations and price (4), respectively.

**A more precise rank count.** In (4) the same column space of right factors of dimension $\le R_q$ works for all slots at fixed $\lambda,j$. Products of up to $2d$ factors span at most $\binom{R_q+2d}{2d}$ functions, by counting monomials with a constant for padding. One can use this number to the fourth power in place of the power in (6). Section 5 explains why this refinement alone still loses a log.

### 2.1. A single cut against products of two cylinders

There is a different asymmetric version on the **three blocks** $a,\ u,\ Y=(z,v,e)$ of (2). Suppose
\[
       P=\sum_{i=1}^s f_i(a)g_i(u,Y)\quad\text{over }\mathbb F_p,\qquad
       Q=\sum_{i=1}^t b_i(a,u)c_i(a,Y)\quad\text{over }\mathbb F_q.
\]
Allow arbitrary functions and Boolean final shares. The second condition equivalently bounds the rank on $u\mid Y$ separately at each $a$, by choosing a rank factorization for each slice and padding. Then
\[
                      (n+s)\log(2+t)=\Omega(n^2).                  \tag{6a}
\]
Indeed use (3) once on $(f_i(a))_i$, so the addresses and the isolating $z$ are fixed for **all** $u$. No compression is needed. Take $w=u$, $r=n$, $L$ the identity. Each $Q$ slot on the data now has rank at most $t$, though the right factors need not be shared between slots. Apply the original truth-table bound in (4) and then (5)–(6). Either prime can play either role.

For example the model allows the two masks $[u=v]$ on the first side and $[a=u][a=v]$ on the second at unit cost. The latter has full flattening ranks after fixing $z,e$, and the former has full data rank. They illustrate the costs, without computing the target. On GIP5 put the grid pairs for $a,z$ in the first and third blocks with second-block bits fixed to one. Put the grid pairs for $u,v$ in the second and third blocks with first-block bits fixed to one. Use the extra grid for $e$ as before with the two other blocks fixed. This is a separate substitution per block, proving (6a) there as well. A third factor depending arbitrarily on $(u,Y)$ in each $Q$ term would destroy the rank bound at fixed $a$. Allowing arbitrary joint $(a,u)$ dependence in each $P$ factor in place of $f_i(a)$ would destroy the common relation.

## 3. Exact OR and table reductions

The only external lower bound used here or in the transfers of this section is the following character-table theorem. [Cao–Qi–Wang v1, Theorem 3.1 (5), p. 10](https://arxiv.org/pdf/2612.21418v1#page=10) states that for a finite abelian group of order $K$, exponent $e$, $\ell=\log K\ge100$, over a field in which $K$ is invertible containing a primitive $e$-th root, rank at most $2^{a\sqrt\ell}$ incurs more than $2^{-9a^2}K^2$ errors on its character table for $1\le a\le\sqrt\ell/10$. We use only $a=1$, the additive group of $\mathbb F_5^r$, and $\overline{\mathbb F}_2,\overline{\mathbb F}_3$. The order is a unit and §2 verifies the root and character assertions. The geometric input of the cited theorem is assumed.

### A one-sided marginal estimate

**Small-size premise.** In this section assume all native success matrices, or the binary row and the three column indicators of the table, have ranks at most $m^C$ in their own fields for a fixed $C$. After the reindexings of §2, every constant-size Boolean predicate within one prime, including a row mask, consequently has polynomial rank in $r=\Theta(m)$ by the truth-table expansion. We use marginal estimates only under this premise and never infer independence of the two primes jointly.

For any such Boolean predicate $H$ on uniform $w,y\in\mathbb F_5^r$, any $b$, and any fixed $D>0$, for sufficiently large $r$,
\[
        \delta=\Pr[H=1]\le 10\Pr[H=1,W=b]+r^{-D}.                 \tag{7}
\]
If $\delta>r^{-D}$ and $\nu_b=\Pr[H=1,W=b]<\delta/10$, the range of the five $\nu_i$ is at least $\delta/10$. Any two different cyclic translates have sup distance at least $\delta/40$, since every nonzero step traverses the five-cycle. Translate inputs by independent uniform $\rho,\tau$. For a fixed input this makes the pair uniform, with change $\sigma=w\cdot\tau+\rho\cdot y+\rho\cdot\tau$ in $W$. At fixed coins each $[\sigma=i]$ has rank at most five by splitting the left residue. The bits $H(w+\rho,y+\tau)[\sigma=i]$ have means $\nu_{W+i}$ for fixed original input.

Use $M=\lceil B/\delta\rceil$ independent trials with $B=10^9$. Each of five counts has variance at most $M\delta$. With failure at most $50000/B<1/512$ all counts are within $M\delta/100$ of their means by Chebyshev and a union bound. Dividing by $M$ and decoding the nearest translate gives $W$ then, and the counts are at most $2(B+1)$. On that fixed integer box interpolate the decoder output $\theta^W$ as products of binomial coefficients $\binom{z}{i}$ of the counts, for $0\le i\le2(B+1)$ in each coordinate. The evaluation matrix is unit triangular even after reduction in the field. On a count of bits these are elementary symmetric polynomials by counting subsets. Thus the resulting constant-degree polynomial has polynomial rank since $M$ and the input ranks are polynomial. Fix coins by averaging, contradicting the cited rigidity bound. This proves (7).

### Delete supports before using (5)

Take the compressed grid of §2. For each of the $20$ substitutions and each actual slot the target is $[W=b(w)]$. Mask events to present rows with that slot, and split into five row masks when applying (7) with a row-dependent label. Use unconditional mass on the whole grid. The following bounds hold for every fixed inverse polynomial tolerance by taking $D$ large enough.

* For $P_1Q_1\vee P_2Q_2$ with $P_i$ binary and $Q_i$ ternary success bits, either family's $00$ event misses the positive label, so is negligible by (7). On one negative label a family's $11$ event implies the opposite $00$ event. Equation (7) again makes its mass negligible. Off these four exceptional supports each pair is a singleton and the output equals both $P_1\oplus Q_2$ and $P_2\oplus Q_1$.
* In a two-by-three Boolean table write $P$ for the row bit, $Z$ for the column, and $Q$ for the indicator that row zero accepts $Z$. There are $4^3-2\cdot3^3+2^3=18$ tables containing both switching columns $01,10$. Each constant column forces the wrong answer on one label, so its event is negligible by (7). Elsewhere the answer is $P\oplus Q$. The rank of $Q$ is bounded by the sum of the selected indicator ranks. For the other 46 tables the remaining switching columns all have one orientation if any. After discarding the constant columns a binary predicate would predict the target with negligible error, impossible by applying (7) to that predicate on a negative label and to its complement on the positive one. This last argument can equally use a full uncompressed field grid.

Each individual exceptional support has **polynomial native rank** $h$ and mass $\delta$. Delete rows with more than $\sqrt\delta K$ entries in the support, at most $\sqrt\delta K$ rows. Take a basis of the surviving rows of this predicate. The union of their supports uses at most $h\sqrt\delta K$ columns and covers all remaining ones, since a coordinate zero on the basis vanishes on the span. Zero mass needs no deletions. There are $O(d)$ such supports. With $D$ sufficiently large depending on $C$, the union of all deletions costs $o(K)$ rows and columns. This step would fail for an arbitrary sparse error matrix, for example a full diagonal.

Now run (3) on the desired native bit before compression, using the low-rank premise on that bit if $d$ fits. On surviving entries the XOR with its partner is exact for every slot. The relation still holds on every retained column. Apply (4)–(6). This proves the near-quadratic conclusion separately for all four success bits and for both $P,Q$ of an exceptional table. No lower bound on an unused individual column follows. The reduction does not assert that a single CRT success equals an XOR.

**Asymmetric exception for the 18 tables.** In the setting of §2.1 let the binary row have the first form with $s$ terms and each ternary column indicator the second with at most $t$ terms. Assume $s,t$ polynomial. Then (6a) holds with $p=2$. Apply (3) to the binary factors, hence fix the slots before varying the data. On each substituted grid the only events to remove are constant columns. These have polynomial ternary rank at fixed address and miss a label by exactness, so (7) and the basis deletion apply directly. The surviving XOR partner has data rank at most $3t$ per fixed address. No binary data rank or ternary address rank assumption is needed here. The two-branch proof above uses native data bounds on both families.

## 4. What the two-field energy inequalities say

For context, [Peng–Wu v1, Theorem 1.1(i)–(iii), Lemmas 2.1–2.5](https://hexagonmath.org/pdf/2612.00564v1#page=2) assume two square matrices over fields, on $K$ common indices, with nonzero diagonals and disjoint off-diagonal supports. In part (iii), for ranks $h,r$ with the second field finite of size $p$ and $L=\log(h+1)$, they obtain $(\log K)^2\le9L\max\{L,r\log p\}$. We prove the needed energy bound here with two refinements to specify exactly what is being tested.

Write $U$ for the marking matrix of rank $h$ over one field and $Z$ for the other matrix with rows $z_i$ over the other field. Use a nonempty list of labels $I$ **without repetitions**, retaining full row vectors, and let $h$ now denote the rank of the rows of $U$ on this list. Give them arbitrary nonnegative real weights $\mu_i$. For ordered $k$-tuples $i,j$ drawn with replacement define
\[
 E_k(z)=\sum_{\sum z_{i_b}=\sum z_{j_b}}\prod_{b=1}^k\mu_{i_b}\mu_{j_b}.
\]
Let $\delta_i$ be the formal unit vectors over the field of $Z$. For dyadic $t$ set
\[
  C_t(h)=\prod_{a=1,2,4,\dots,t}
      \min\left\{h^a,\binom{2h+a-1}{a}\right\}^{t}.
\]
Then
\[
                    E_t(z)\le C_t(h) E_t(\delta).                  \tag{8}
\]
In particular the factor is at most $h^{\binom{2t}2}$. For the unweighted version, finite second field of size $p$ and $r$ the rank of the selected rows of $Z$, Cauchy–Schwarz on sum fibres gives $|I|^{2t}p^{-r}\le E_t(z)$. For $k\le t$, appending the same arbitrary tuple on both sides gives $E_k(z)|I|^{t-k}\le E_t(z)$ at unit weights. The usual bound $E_t(\delta)\le(2t)^{2t}|I|^t$ follows since no label appears once, by specifying up to $t$ labels and a position map. In fact one can use the exact unit-vector moment throughout.

**Proof of (8).** For a square matrix with nonzero diagonal and rank at most $H$, the fraction of nonzeros under any common row and column probability law is at least $1/H$. For uniform weights order the indices randomly and retain an index first among the nonzeros of its row. The retained principal matrix is triangular in this order. The expected count is the sum of reciprocal row sizes, at most $H$, giving the claim by Cauchy–Schwarz. Duplicate indices for rational weights and use continuity.

Take a balanced binary tree on $2t$ leaves, with a parent value the left child value minus the right. At each level order a merged list by interleaving its two children left first. Require all forward entries of $U$ in each current list to be nonzero. Impose the signed zero sum of the current values by expanding the root. At the leaves this counts $E_t(z)$ since the signs split evenly. At block length $a$, the $t/a$ pairs have opposite signs within each pair. The tuple of left blocks and tuple of right blocks are in the same fibre of the sum with their parents' signs. Weights on this pair factor as the products of leaf weights on the two sides, with the same law on each side after normalization in a positive-mass fibre.

Test the forward cross entries of each interleaving. The diagonal of the test passes by the loops and old forward tests. There are $ta$ cross entries with each factor of rank at most $h$ by pulling back $U$ or its transpose on the chosen labels. For another bound group by the $t$ individual left slots. Each slot uses $a$ factors drawn on the left from the combined two factor lists of dimension at most $2h$ for $U$ on $I\times I$. Thus its left functions lie in the span of degree-$a$ monomials in $2h$ variables. The rank of the whole test is at most the corresponding factor of $C_t$. The support estimate retains the reciprocal fraction of weight. Survivors inject weight-preservingly into the next level by interleaving, since deinterleaving recovers the tuple.

At the last level a nonzero signed multiplicity would give a last occurrence $j$ among labels with nonzero multiplicity in the second field. Every other such label $i$ precedes it, so $U_{ij}\ne0$ forces $Z_{ij}=0$. Coordinate $j$ contradicts the relation by the nonzero diagonal. Thus the surviving configurations are among the formal unit-vector collisions, proving (8).

For $K=2^n$ up to a constant factor, $h=n^{O(1)}$, take all rows. The inequalities give
\[
       \log K\le r\log(p)/t+(2t-1)\log h+2\log(2t).
\]
Take a dyadic $t$ between $c n/(2\log n)$ and $c n/\log n$ for small fixed $c$ depending on the polynomial ceiling. Then $r=\Omega(n^2/\log n)$. Interchange the matrices. For exact equality XOR keep at least half the diagonal with common orientation, and complement the share zero there. This costs at most one rank and gives the support hypotheses. In fact the off-diagonal supports are complementary there.

## 5. A sharp barrier for this relaxation

The converse below concerns **numerical constraints (8)** after the support hypothesis has been used to derive them. It includes the Cauchy–Schwarz bounds with the true sumsets, since these always hold for actual vectors. It even allows (8) at every integer order by replacing $C_t(h)$ for nondyadic $t$ with just $\min\{h^t,\binom{2h+t-1}t\}^t$ in the witness check. We do not need that stronger nondyadic assertion for disjoint matrices. A change to the proof that uses the joint entries again, including recomputing ranks on both axes of arbitrary principal submatrices, is outside this relaxation.

### 5.1. Independent small subsets suffice

Put $d=\lceil 8n/\log n\rceil$, $K=3\cdot 2^n$. Suppose **every** set of at most $d$ rows in each native matrix is linearly independent. For either field order, any $I$ of size $s$, all weights, and $2t\le d$, the energy equals the unit-vector moment, since every relation uses at most $2t$ labels. This equality also holds for all $t$ when $s\le d$.

Otherwise $s>d$ and $2t>d$. With $b=\lfloor d/2\rfloor$ the rank $h$ on $I$ satisfies
\[
              h\ge d,\qquad p_0^h\ge\binom{s}{b}\ge(s/b)^b
\]
for the marking field of size $p_0\le3$. All $b$-set sums are distinct by independence. We claim both $h^t$ and $\binom{2h+t-1}t$ are at least $s$. The first follows from $b\log d>\log K$ eventually. For the second use monotonicity in $t$ and the product formula at $b$, giving at least $(1+h/b)^b$. If $\log s\le b$, this suffices by $h\ge d$. If $\log s>b$, then $h/b\ge(\log s-\log b)/\log 3\ge b/4$ for large $n$. Now $b\log(1+b/4)>\log K$ eventually. Finally
\[
       E_t(z)\le\|\mu\|_1^{2t}\le s^t\|\mu\|_2^{2t}
                         \le s^t E_t(\delta)
\]
by retaining identical tuples in the last moment. Thus even the last factor alone suffices at high orders. At low orders the comparison is exact. These arguments apply to arbitrary sublists and allow repeated indices by aggregating weights.

### 5.2. Boolean witnesses, cheap circuits and exact local checks

For large $n$ there are symmetric Boolean $U,Z$, both with diagonal one, satisfying §5.1 in both primes, each of rank $O(n^2/\log n)$ even in **both** primes. On all but $O(1/H)$ of the ordered pairs their off-diagonal entries are complementary, with $H=\Theta(nd)$. Moreover for **any prescribed** set $T$ of at most $H$ labels they can be made complementary on every off-diagonal pair touching $T$. Some other pairs do violate complementarity. In XOR form $U\oplus(1-Z)$ computes equality of a short bucket label with the members of $T$ made singleton buckets. For $T$ empty this is an explicit target in P, with a cheap direct comparison circuit. Encode a sector with two bits, ignoring the unused code in the matrix calculations. Thus two labels use $N=2n+4$ bits.

Here is the construction. Take $H$ the least power of two at least $100nd$, $l=\log H$, and $b_0=\lceil\log(2d)\rceil$. For $x\in\{0,1\}^n$ let $s(x)$ be its first $l$ bits interpreted as a selector in $[H]$. Choose $H$ affine maps to $b_0$ bits over two and write $C_j(x)$ for the indicator that map $j$ is zero. We require the following properties.

1. On every nonempty set of at most $d$ distinct inputs, more than $d$ features each isolate a single input, and more than $d$ further features are zero everywhere on the set.
2. For a fixed selector, the linear parts on the remaining bits of any two distinct maps have joint rank $2b_0$.

For independent uniform affine maps, any two distinct inputs have independent uniform images under one map by exposing its linear part on their difference and then the bias. On $a$ distinct inputs the probability of a singleton is at least $a2^{-b_0}(1-(a-1)2^{-b_0})\ge a/(8d)$ by the union bound after designating the hit. The zero case has probability at least $1/2$. For the count $X$ of successes with probability $\pi$ we have $\Pr[X\le d]\le2^d(1-\pi/2)^H\le2^d\exp(-H\pi/2)$. Sum $2^{na+d}(\exp(-Ha/(16d))+\exp(-H/4))$ over $1\le a\le d$ to bound failure by $o(1)$. A nonzero linear combination of the $2b_0$ rows on the remaining bits vanishes with probability $2^{-(n-l)}$. Union over pairs and combinations costs at most $H^2 2^{2b_0-(n-l)}=o(1)$. Fix a successful bank. For each selector, among any at most $d$ features one can realize a zero pattern and each single hit by the same singleton estimate over the free bits using property 2. Consequently no nonzero linear combination of at most $d$ features is constant on any selector fibre, in either field.

Use labels $(g,x)$ for three sectors $g\in\mathbb Z/3$. Define symmetric $M$ to be zero inside sectors and
\[
                 M_{(g,x),(g+1,y)}=C_{s(y)}(x)
\]
together with the transposed values. Let $D$ be equality of $(g,s(x))$ buckets refined by making each member of $T$ a singleton. Set
\[
                        U=1-M,\qquad Z=M+D.
\]
Here $1$ is the all-ones matrix. The two summands in $Z$ have disjoint supports. In particular $U\oplus(1-Z)=D$ on every pair. Each directed block of $M$ has rank at most $H$ by the selector expansion, and $D$ has rank at most $3H+|T|$ by bucket indicators. This proves the upper ranks. The overlap of $U,Z$ is exactly $D$. Its off-diagonal mass is at most $1/(3H)$ and is positive since $K>3H+|T|$. All specified local checks hold. With $T$ empty the matrices are computable by polynomial-size sums of conjunctions of affine binary tests, since the selector expansion consists of disjoint terms and a zero map test here means that all output bits are zero. The choice of the bank is nonuniform.

To prove independence, take a vanishing combination of at most $d$ rows. Restrict its columns to sector $g+1$. Rows from $g$ give a signed combination of the vectors $C(x)$ evaluated at the selector, up to a constant. Rows from $g+2$ give a signed combination of at most $d$ functions $C_j(y)$. Rows from $g+1$ contribute a constant for $U$ and bucket indicators for $Z$. For $Z$ these indicators are constant on each selector fibre **except at points of $T$**. We can make the zero and each singleton pattern outside $T$ on every fibre. Their conditional probabilities are at least $1/2$ and $2^{-b_0}/2$ respectively by property 2, and the fibre has $2^{n-l}$ points. This outnumbers the deletions for large $n$. Varying $y$ within the fibre therefore kills each aggregated coefficient of the $C_j(y)$ terms.

For $U$ the remaining combination of $C(x)$ from sector $g$ must be constant across selectors. For $Z$, on points outside $T$ the bucket terms from $g+1$ can still occupy up to $d$ selectors. By property 1 even after excluding $d$ selectors a nonempty support of nonzero coefficients from $g$ would give a zero coordinate and a nonzero coordinate, contradicting constancy. This holds for every $g$, proving independence. Symmetry gives the same for column tests. In fact the rank lower bound of §5.1 with $s=K$ shows the witness ranks are $\Theta(nd)$.

This realizes a sharp ceiling for (8) in both orders. Checking exact complementarity on **all** entries, or using further joint structure, is stronger. For example many labels in a single unrefined bucket give two all-ones principal matrices. The ranks **after also projecting the coordinates** there are only one. The construction does not evade such a test. Nor does small error on equality say anything comparable about uniform error on IP5.

### 5.3. Why the short-relation rank conversion also has this scale

Independent rows at rank $O(nd)$ can rule out all relations of length $d$ as just proved. Separately, the rank price for testing $t$ foreign bits can really reach $2^{\Theta(t\log t)}$ with a joint dictionary of size $O(t^2)$.

For $p=2,q=3$ let the $t$ bits be binary inner products on disjoint pairs of blocks of $b=\lfloor\log t\rfloor$ bits each. Their stacked matrix has rank at most $t 2^b$ over three. The sign of their parity is the Walsh matrix of order $2^{tb}$, invertible over three by summing against its rows. Thus the parity bit has rank at least $2^{tb}-1$. For $p=3,q=2$ use $t$ inner products on $\mathbb F_3^b$ with $b=\lfloor\log_3 t\rfloor$ and two bits per block for residues 1 and 2, weighted $1,-1$. Their joint rank is at most $2t3^b$. Taking the three shifted tests of the sum recovers a full character table of order $3^{tb}$ over $\overline{\mathbb F}_2$ by the argument of §2, so one test has rank at least $3^{tb}/3$. Shifts can be supplied by a constant bit. Here $N=\Theta(t\log t)$. This is a worst-case cost of the conversion alone. The examples need not arise from relations of the other share on a hard target.


## 6. Fixed three parties

Write $G=[W=0]$ with $W=\sum_{i=1}^n x_i y_i z_i\bmod 5$ on three $n$-bit blocks. Here $N=3n$. The following distinctions determine which bounds transfer.

1. The three bipartition ranks are ordinary matrix ranks across one block versus the other two. A CP term $f(x)g(y)h(z)$ has rank at most one on every cut. A slice term $f(x)g(y,z)$ has rank at most one on the indicated cut and can have arbitrary rank on another. At order three partition rank equals slice rank since every nontrivial bipartition has a singleton side. Slices can mix directions.
2. A cylinder intersection is a bit $a(y,z)b(x,z)c(x,y)$. Let $J_p$ count such terms in a weighted sum over $\mathbb F_p$ giving a Boolean output. Field-valued factors can be split by their nonzero values at constant cost for fixed $p$. Thus slice terms cost constantly many such terms. The reverse fails badly. The diagonal $[x=y=z]$ on $K$ symbols is one intersection and has rank $K$ across every cut and slice rank $K$ over either field. Indeed if the numbers of slices are $a,b,c$, contract the first coordinate against a vector annihilating the $a$ singleton factors with at least $K-a$ nonzeros. Such a vector exists for $a<K$ by prescribing all ones on independent information coordinates of the annihilator, of dimension at least $K-a$. The remaining matrix is diagonal with that many nonzeros and rank at most $b+c$. The matching upper bound uses $K$ point slices.
3. In a deterministic NOF protocol each speaker misses one block. At a fixed transcript each bit condition is a cylinder and the transcript is their intersection. A protocol with $L$ leaves therefore gives a sum of disjoint accepting intersections of size at most $L$ over any field. General field sums need not be disjoint. Sending the three local bits for each intersection gives cost at most $3(J_2+J_3)$ bits for the joint XOR, with weights known. A sum of protocols with at most $L$ leaves per protocol expands at cost $L$ per summand.
4. A dense affine residue test on all bits is a table on three partial sums. It has a constant-bit protocol, at most $6^3$ CP terms from listing residue triples, and rank at most six across any one cut. This remains true for every bottom truth table. A conjunction of $b$ such gates can be expanded at cost $6^{3b}$, which need not be constant for unrestricted $b$. For instance $[x=y=z]$ is a single AND of bottom comparisons. A single legal bottom test therefore poses no problem for these fixed-party models, but charging an arbitrary AND as a single CP term would be invalid.

For comparison, split all $l$ bits of $[|x|=0\bmod 3]$ into individual parties over two. Choose independently at each bit a star, zero or one with equal probabilities and XOR over the resulting face. A nonzero CP term is a product of literals and constants. A constant factor requires a fixing and a literal requires a star or an agreeing fixing for a nonzero face XOR, giving probability $(2/3)^l$. For the dense gate and $d$ stars, the face XOR as a function of the fixed weight modulo three has nonzero Fourier coefficient $(1+\theta^{-1})^d$ at a primitive third root $\theta$ in $\mathbb F_4$, by expanding the binomial sum. Thus some offset gives one. With probability $1-o(1)$ at least two positions are fixed, since the probability of fewer is $(1+2l)/3^l$. Their fair values hit any needed offset with probability at least $1/4$ after fixing the others. By a union bound the binary CP rank is $\Omega((3/2)^l)$. This explains why the growing-order obstruction of 46I and the constant three-block cost can coexist.

**Applications of (1).** Setting $z=1^n$ gives IP5. This transfers the exact matrix theorems to fixed CP ranks. For XOR one can charge any chosen single flattening on either share, even if the two choices differ. Keep both singled-out blocks live if distinct, and one additional block if they agree. For several signals all charged singleton directions must lie in the same two surviving blocks. The same holds for slices using only those two singleton directions. It does not work for unrestricted slice sums or cylinder sums, since $c(x,y)$ is arbitrary on this restriction.

For the $A_5$ identity word use the permutations $r:i\mapsto i+1$ and $h:i\mapsto-i$ of $\mathbb F_5$, both even. The word $r^{x_i}h^{y_i}r^{-x_i}h^{-y_i}$ equals $r^{2x_i y_i}$ since $hrh^{-1}=r^{-1}$. Concatenate over $i$, putting the two $x$ letters of each block in one party and the two $y$ letters in another. This transfers the matrix result to the natural two-party word cut, and adding a third block of $O(n)$ letters fixed to identity gives the corresponding CP application. A fixed six-bit encoding per letter suffices, with invalid words rejected. The statements are exact. These functions are in P by direct counting and fixed-size permutation multiplication.

For exact two-branch circuits write $E_j$ for the $s$ distinct inner ANDs of bottom tests. A native score is an affine sum of these bits reduced in that field. A binary success bit or table row has rank at most $1+\sum_j\operatorname{rank}_2 E_j$ on the chosen cut. Native ternary indicators have rank at most $(1+\sum_j\operatorname{rank}_3 E_j)^2$ by a polynomial of degree at most two on the three residues, expanding with a constant for padding. **Under the polynomial rank-sum premise in both primes** §3 forces $1+\sum_j\operatorname{rank}_2 E_j=\Omega(n^2/\log n)$ on IP5, on the indicated word cut and on GIP5 by restriction. In particular this gives the same size bound at constant inner fan-in (if $s$ exceeds a fixed large polynomial it holds already). It does not count arbitrary fan-in ANDs at unit cost.

### 6.1. Protocols and overlap

For independent fair bits and any product of three complex cylinder functions of modulus at most one,
\[
        |\mathbb E \omega^{aW}h_1(y,z)h_2(x,z)h_3(x,y)|
            \le \left(\frac{3+\cos(\pi/5)}4\right)^{n/4}
            =:\epsilon_n,\qquad 5\nmid a,                       \tag{9}
\]
where $\omega=\exp(2\pi i/5)$. Average first in $x$, drop $h_1$ by Cauchy–Schwarz over $y,z$, and expand the square with independent copies $x,x'$. Average next in $y$, dropping the two $h_2$ factors by the same argument over $x,x',z$, introducing $y,y'$. The remaining $h_3$ factors omit $z$. By the triangle inequality the original fourth power is bounded by the mean absolute $z$-average of the phase with coefficients $a(x_i-x_i')(y_i-y_i')$. Per coordinate the coefficient vanishes with probability $3/4$, otherwise the two-point average has modulus at most $\cos(\pi/5)$. Independence proves (9). This is the cylinder calculation used in 40L and 42L. It needs neither a tensor-rank hypothesis nor a group uniformity assumption for the input bits.

By geometric summation $\Pr[W=0]=1/5+O(\epsilon_n)$. Any Boolean answer $V$ of error at most $1/10$ thus has $|\mathbb E V\omega^W|\ge 1/10-O(\epsilon_n)$. Two deterministic protocols for the shares with $L_2,L_3$ leaves give $L_2L_3\ge 2^{\Omega(n)}$ since intersections of transcripts are cylinder intersections. The sum of worst-case bit costs is $\Omega(n)$, also for joint public coins at that average error by fixing coins.

For $s$ cylinder indicators with at most $D$ simultaneously one on every input, **any** Boolean decoder achieving this error needs
\[
             \sum_{i=0}^{D} 2^i\binom{s}{i}\ge 2^{\Omega(n)}.     \tag{10}
\]
On the weight-$\le D$ domain use the ordinary real multilinear expansion of the decoder truncated at degree $D$. Its coefficient on $S$ is the alternating sum of values on subsets of $S$ by inclusion-exclusion, of magnitude at most $2^{|S|}$. Every product is again one intersection. Apply (9). With $1\le D\le s$ this implies $D\log(2es/D)=\Omega(n)$ by bounding the sum by $(2s/D)^D(1+D/s)^s$ via the binomial expansion. In particular $s=2^{\Omega(n/D)}$ for bounded or polylogarithmic $D$. With no overlap cap this gives only $\Omega(n)$.

**An obstruction for (9) alone.** On $n$ triples take binary GIP parity and on another $b=\lfloor\sqrt n\rfloor$ independent triples take $[\sum x_i y_i z_i=0\bmod 3]$. XOR the bits. There are $n$ binary terms and at most $1+b+b^2$ ternary terms from $1-(\sum x_i y_i z_i)^2$. Its sign has cylinder discrepancy at most $(3/4)^{n/4}$, by fixing the second block and repeating (9) with $-1$ in place of $\omega$. Thus exponentially small discrepancy is compatible with linear modular term count, even for CP terms. It is essential whether the lower bound measures transcript count or modular summands.

### 6.2. A restricted circuit transfer with unbounded bottom conjunctions

In fact (10), changing the exponential constant, holds for $s$ arbitrary ANDs of bottom affine MOD6 tables in place of the cylinder indicators. The gates may all read the whole input. Thus **without any address locality**, at uniform error at most $1/10$, two branches and all top tables require $2^{\Omega(n/D)}$ inner ANDs for $D$ bounded or polylogarithmic, if at most $D$ inner ANDs are true on each input. The decoder may even be the rest of a depth-five circuit if it receives only these bits. Bypasses must be counted. This is an activity restriction.

We prove the needed estimate
\[
            |\mathbb E E\omega^W|\le 2^{-\Omega(n)}                \tag{11}
\]
for a **single** conjunction $E$, irrespective of the number of bottom tests. Products of such conjunctions are again conjunctions, so the proof of (10) applies. Here are details of the decision argument adapted from §5.1 of 46I.

A residual test is a truth table on at most one linear reading over each of two and three, plus individual guard bits. Constants and coefficients on its own guards can be absorbed into the table. Set $b=64$. Allow at most $0,2b,3b$ guards with two, one, zero readings respectively. Process types by decreasing reading count, separating the two one-reading primes, then decreasing guard count within each reading set. Delete tautological tables and stop at contradictions. The number of types $J$ is absolute.

In a type, a witness of $h$ tests has disjoint guards and, for every prime present, $b$ invertible $h$-column minors on the $h$ reading rows. The positions of all minors are disjoint across copies and primes and avoid all witness guards. With no readings just require disjoint guards. Any subfamily qualifies since each minor can be thinned to a square full-rank one.

A fixed witness passes on independent fair bits with probability at most $\exp(-ch)$ for an absolute $c>0$. Each nontrivial test independently over its own guards has probability at least $2^{-3b}$ to forbid some reading tuple. Condition on the guards and keep the $k$ such active tests. If no readings occur, any active test rejects. Otherwise let $Q$ be the product of the primes present and $\gamma=\sqrt3/2$. The largest point mass of the $k$ reading tuples is at most
\[
                   Q^{-k}\prod_p(1+(p-1)\gamma^b)^k .
\]
Indeed expand point indicators by sums of roots of unity. A frequency nonzero in any prime component at a bit gives a nontrivial sixth root there by coprimality, with mean of modulus at most $\gamma$ on that bit. For prime $p$ and frequency vector $u$, its designated minors $M_j$ yield the bound $\prod_{j=1}^b\gamma^{\mathrm{wt}(uM_j)}$ on those coordinates. Sum over $u$ by Hölder with all exponents $b$, using that $u\mapsto uM_j$ is bijective. Multiply the estimates since the positions are disjoint. At most $(Q-1)^k$ tuples pass, giving a base at most $(5/6)(1+\gamma^{64})(1+2\gamma^{64})<1$ since $(3/4)^{32}<1/100$. Averaging over the independent guard activations proves the exponential bound.

At type $i$ stop with output zero if a witness of threshold $h_i$ exists. Otherwise take a maximal smaller witness. Query its guards, reading values and all minor bits, at most $C h_i$ queries for an absolute $C$. Its tests are settled. If another test has a queried guard, its guard count drops. Otherwise try extending the minors in order, each by the new row and one fresh column. Subtract the linear combination of old rows matching the new row on that minor. A nonzero residual coefficient outside the queried positions, own guards and already chosen fresh columns supplies the extension by elimination. Success everywhere contradicts maximality. At first failure the new reading is determined by queried readings and bits, its guards and at most $2b$ additional bits for two readings or $b$ for one. Absorb these guards and move to a later type. For zero readings maximality alone forces a guard hit. This also works starting from the empty witness.

For $0<\eta\le1/2$ choose successive thresholds
\[
     h_i=\left\lceil c^{-1}\big(\ln(J/\eta)+C\ln6\sum_{j<i}h_j\big)\right\rceil.
\]
There are at most $6^{C\sum_{j<i}h_j}$ nodes at that stage. Each erroneous early stop requires that node's fixed witness to pass under the **original** distribution, even after dropping all path conditions. The union bound gives error at most $\eta$. The decision depth is $O(\log(1/\eta))$ since $J$ is constant. Each query answer splits into at most $6^3$ disjoint three-block boxes by partial residues. Summing accepting paths and multiplying their tests thus uses at most $(1/\eta)^{O(1)}$ cylinder intersections. By (9) the desired correlation is at most $\eta+(1/\eta)^{O(1)}\epsilon_n$. Take $\eta=2^{-c'n}$ for a sufficiently small fixed $c'>0$ to prove (11).

At the level of raw signals, XOR is expressible as $P(1-Q)\vee(1-P)Q$, using opposite singleton values on two Boolean readings. In each exceptional table the two opposite switching columns also implement this XOR by choosing the column according to $Q$. For scores on common Boolean terms, CRT combines the binary and ternary coefficients by $3x+4y\bmod6$ coefficientwise, including the bias. These observations explain why controlling each marginal separately would leave a genuine issue even at two branches.

**A second condition allowing dense activity.** For a fixed number of scores (one table or two branches suffice), choose integer representatives $0,\ldots,5$ for coefficients and bias. If each actual integer score takes at most $L$ distinct values, then
\[
                         L\log(2+s)=\Omega(n).                     \tag{12}
\]
On each score use real Lagrange interpolation on its realized values. Every denominator factor has magnitude at least one. After substituting the score in the $E_j$, each numerator factor has coefficient absolute sum at most $10(s+1)$. Sum the products of the individual value indicators over accepted tuples. For $k$ fixed scores the total absolute coefficient sum is at most $L^k(10(s+1))^{k(L-1)}$. Equation (11) on every product, including the empty one, gives (12). Coefficients here are real throughout. A small residue alphabet alone says nothing about the number of **integer** values.

The decision argument also approximates all $s$ inner terms simultaneously to constant total error with polynomially many CP terms for polynomial $s$, by taking $\eta=1/(100(s+1))$ per term. Taking native sums and fixed-degree native indicators preserves polynomial CP rank. This explains the appeal of a fixed-party **constant-error** theorem. The resulting answers need not be exact, and marginal information about a few native bits cannot identify a mixed decoder without an additional argument. The XOR of a fair bit with a second bit can equal the target exactly while both individual laws are independent of it, by taking the second bit to be the first XOR the target. Arbitrary middle foreign equations at depth five present an additional simulation issue. Neither the energy relaxation nor the discrepancy bound resolves these problems.


## 7. Verification and remaining question

Run from the checkout root.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B rhofloor/sketches/blueprints/seam_47i_fixed_2party_3party_nof_cross_char_ac0_6/probe_seam47i.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -O -W error -B rhofloor/sketches/blueprints/seam_47i_fixed_2party_3party_nof_cross_char_ac0_6/probe_seam47i.py)
~~~

Both runs exited zero with identical output. The probe uses integer counts, rational probabilities and prime-field elimination. It checks all 624 nonzero one-check rows of length four over five, including 256 that exclude every unit word, and a shorter obstruction. It exercises deficient projections, all signed six-bit relations of the tested sign pattern, the twenty shifted tests on a 25-by-25 grid, and character orthogonality. Ignoring the ternary signs gives 30 wrong decisions in the two distinguished cases. The probe also checks all 64 tables and all 16 pairs of two-bit success patterns, equal marginals with different joint laws, actual row and column deletions, and the obstruction of a sparser full diagonal.

The directed eight-label examples give counts $178,104,54$ and $200,104,58$ at successive merge levels, compared with formal energies 120 and 176. The twelve-label example is a small analogue of the sector construction using a two-coordinate one-hot feature, with one exposed label. It has native ranks 6 and 9, all triples independent and some four-row relations. Weighted moments of orders 1, 2 and 4 are checked on all 4,095 nonempty sublists in both directions. Order four strictly exceeds the formal moment on 1,072 and 2,149 sublists respectively, while projecting to a violating principal pair breaks the stronger projected test. These finite examples do not invoke the asymptotic choice of parameters.

Further checks cover both foreign conversions, three flattenings of one intersection, all 4,096 descriptions of a cylinder intersection on three bits, the overlap cutoff and real interpolation. For the mixed-minor estimate the exact distribution over 256 bits has 36 outcomes, against six for a singular control that violates the point-mass and acceptance bounds. The computations test finite steps. The asymptotic conclusions use the proofs above.

**Remaining question.** For ordinary rank, a stronger argument must use information beyond the full-row moment comparisons of §4, for instance the exact joint pattern on submatrices. The two separate examples of §5.3 do not settle what happens when a relation and a foreign product are forced by the same target. For three blocks the missing step is to handle all three arbitrary pair factors simultaneously in modular sums with unrestricted overlap, or another model covering the circuit simulation at its actual error. The activity and integer-score conditions of §6.2 can both fail at polynomial size. No conclusion for unrestricted $\mathrm{AC}^0[6]$ or $\mathrm P/\mathrm{poly}$ follows.
