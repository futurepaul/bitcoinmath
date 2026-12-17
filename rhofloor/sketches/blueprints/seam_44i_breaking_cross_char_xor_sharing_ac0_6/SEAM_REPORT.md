# Seam 44I · Isolating one address in a mixed-characteristic relation

Stage 1. [Exact finite checks](probe_seam44i.py). All logarithms are binary unless marked otherwise.

## Result and limit

**The superpolynomial objective remains open here, including at two branches.** There is a new joint obstruction on the original inner product. It prices the two shares in their **own** fields, including with arbitrary local preprocessing. No bound on either foreign rank enters this obstruction.

Write $F_m(x,y)=[\sum_{j=1}^m x_j y_j=0\bmod5]$ on bits. For an exact decomposition $F_m=A\oplus B$ let $R_2=\operatorname{rank}_2 A$, $R_3=\operatorname{rank}_3 B$, on the usual $x|y$ partition. Then for **each** $(p,q)=(2,3),(3,2)$,
\[
             (1+R_p/m)\log^2(2m(1+R_q))=\Omega(m).                \tag{1}
\]
In particular both ranks are $\Omega(m^2/\log^2 m)$ if both are polynomial. The same two separate lower bounds hold for each of the four native success matrices of two successful CRT branches with polynomial native ranks. The latter is a communication statement for arbitrary matrices, with no low-cost circuit premise. The grid restriction used below accounts for a constant factor in $m$.

The second application is to actual circuits with **unbounded** inner ANDs, arbitrary bottom residue tables and uncharged bottom gates. For two successful branches of polynomial size computing $F_m$, each projected success has native rank $\Omega(m^2/\log^2 m)$ across a specified address versus all other inputs cut. The first binary success therefore gives
\[
                1+\sum_{j=1}^s\operatorname{rank}_2 E_j
                     =\Omega(m^2/\log^2 m)                         \tag{2}
\]
on that cut, where the $E_j$ are the shared inner ANDs. This also applies to **each of the 18** exceptional single top tables, using its binary row and a Boolean function of its ternary column. Thus for bounded inner fan-in the same near-quadratic lower bound holds on the **number of gates**. The number of bottom tests per term can vary in (2). With completely unrestricted inner fan-in (2) is a rank-sum statement.

Further results below cover an arbitrary OR of XORs, an error tradeoff for arbitrary ORs of successful equalities, an explicit second target in P with more tolerance to errors, and all 64 top tables in a depth-five tradeoff. A single ordinary success is an intersection. Treating every intersection as an XOR would invalidate the argument.

Seam 43I (Loops 4–5) gave a foreign-rank obstruction and a binary address-rank bound for a different, addressed function. The changes here are the original target, either native characteristic, ordinary two-party rank even with **row-dependent** relations, and simultaneous relations across multiple outputs. A ternary relation is not a parity. We test it by arranging two labels that differ in precisely one position.

## 1. Input theorem and three tools

The sole external lower-bound input is [Cao, Qi and Wang, arXiv:2612.21418v1, Theorem 3.1 (5), pp. 9–10](https://arxiv.org/pdf/2612.21418v1#page=10). For a finite abelian group of order $N$, exponent $e$, $L=\log N\ge100$, over a field in which $N$ is invertible containing a primitive $e$-th root, a matrix of rank at most $2^{a\sqrt L}$ differs from the character table in more than $2^{-9a^2}N^2$ entries if $1\le a\le\sqrt L/10$. We use only $a=1$, the additive group of $\mathbb F_5^r$ and $\overline{\mathbb F}_2,\overline{\mathbb F}_3$. The order is a unit, primitive fifth roots $\theta$ exist by separability, and the rows $\theta^{u\cdot v}$ are distinct by testing unit vectors. Scalar extension preserves rank by minors. This is a deduction from that preprint, without an independent audit of its geometric input.

All products of matrices below are entrywise except in rank factorizations. A degree $b$ polynomial on $l$ matrices of rank at most $R$ has rank at most $(1+lR)^b$. Its row factors lie in the span of products of $b$ choices from the constant and the $lR$ factors of rank-one expansions. Reindexing rows or columns, even with repetitions, cannot increase rank. Row masks cost one in products. For $t$ Boolean outputs, **joint row rank** means the rank of their horizontal concatenation. Thus a relation among its rows holds at once in all outputs and columns.

### 1.1. Two forbidden residues

Let $W=u\cdot v$ on independent uniform $\mathbb F_5^r$. For either native prime there are absolute $c,C>0$ such that, if $P$ is a Boolean matrix of rank at most $2^{c\sqrt r}$, then for every $b$,
\[
              \Pr[P=1]\le C(\Pr[P=1,W=b]+2^{-c\sqrt r}).           \tag{3}
\]
In particular a Boolean prediction that is supposed to be 0 on one residue and 1 on another must err on an absolute constant mass, counting errors only on those two residues. Apply (3) to the bit and its complement, losing at most one in rank. For row-dependent residues split into the five possible masks and sum. For a Boolean approximant at error $\eta$ the right side can include $O(\eta)$.

Here are the amplification details. Write $\delta=\Pr[P=1]$, $\nu_b=\Pr[P=1,W=b]$. If $\delta\ge2^{-c\sqrt r}$ and some $\nu_b<\delta/10$, the five translates of $\nu$ have pairwise sup distance at least $\delta/40$. Indeed its range is at least $\delta/10$, and every nonzero shift cycles through the five indices in at most four steps between any pair. Translate $u,v$ by independent uniform $\rho,\tau$. For **each** fixed input the new pair is uniform, and the change in $W$ is $\sigma=\tau\cdot u+\rho\cdot v+\rho\cdot\tau$. For fixed coins each indicator $[\sigma=j]$ has rank at most five by partial residues. The five bits $P(u+\rho,v+\tau)[\sigma=j]$ have means $\nu_{W+j}$.

Use $M=\lceil K/\delta\rceil$ independent trials with a sufficiently large absolute integer $K$. The variance per count is at most $M\delta$. By the second-moment bound and union bound the chance any count differs from its mean by at least $M\delta/100$ is at most $50000/K<1/1024$. Otherwise nearest translate recovers $W$ and all counts are at most $D=2(K+1)$. On the integer box $[0,D]^5$ output $\theta^W$ for the decoded translate, breaking ties arbitrarily. Products of $\binom zi$, $0\le i\le D$, interpolate any table on this box in either field, since the one-dimensional evaluation matrix is unit triangular with integer entries reduced afterwards. On a count of bits each such function is an elementary symmetric polynomial. The rank is at most $(1+25M\operatorname{rank}P)^{5D}$. Fix coins by averaging. Taking $c$ small contradicts the input theorem for all large $r$. This proves (3), with constants adjusted for small $r$.

### 1.2. Reading a short foreign sum

For $h$ bits and coefficients in $\mathbb F_p$ one can test whether their weighted sum equals a specified residue by a random Boolean polynomial over $\mathbb F_q$, $q\ne p$ in $\{2,3\}$, of degree
\[
           O(\min\{h,\sqrt{h\log(2/\eta)}\})                       \tag{4}
\]
with pointwise error $\le\eta$, for $0<\eta<1/2$. Choose independent integer weights $w_i$ equal to the representative $b_i\in\{0,\ldots,p-1\}$ or $b_i-p$, with probabilities $1-b_i/p,b_i/p$. They have mean zero and are congruent to the desired coefficients. Use $S=\sum w_i x_i$ with these weights.

Each summand lies in $[-2,2]$. By convexity its exponential moment is at most $\cosh(2t)\le\exp(2t^2)$, the last bound by comparing series. Markov with $t=z/(4h)$ and both signs gives $\Pr[|S|\ge z]\le2\exp(-z^2/(8h))$. Choose an integer $z>\sqrt{8h\ln(2/\eta)}$. Replace every negative summand by copies of $1-x_i$ and track the known offset. The resulting count determines the correct answer on $|S|<z$ from its residue modulo the least power $Q$ of $q$ greater than $2z$. The base-$q$ digit at $q^j$ is $\binom{\mathrm{count}}{q^j}$ modulo $q$ by expanding $(1+X)^{\mathrm{count}}$ as a product of powers of $1+X^{q^j}$ in characteristic $q$. Test digits by $1-(x-b)^{q-1}$ and multiply. A residue test has degree at most $Q-1$, and summing selected residues remains Boolean everywhere. For the other bound sum the multilinear indicators of the correct input words. The empty list is constant. Row-dependent coefficients are absorbed by splitting each bit into at most two copies times row masks before applying the construction, and row-dependent target values by a constant number of output masks.

### 1.3. Compressing the row set

A set $U\subseteq\mathbb F_5^n$ of size at least $5^{n-b}$ contains representatives whose inner products simulate the uniform problem on $r=n-b-O(1)$ coordinates up to arbitrarily small fixed missing mass. Indeed for a random linear map $L:\mathbb F_5^n\to\mathbb F_5^r$ and a random image point, the preimage count in $U$ has mean $|U|5^{-r}$ and variance at most its mean. Distinct points collide with probability $5^{-r}$, proving the second moment. Thus some $L$ misses at most $5^r/|U|$ of the points. For present rows $w$ choose $u(w)\in U$ with $Lu(w)=w$, and put $v=L^\top v'$. Then $u(w)\cdot v=w\cdot v'$. Fill missing rows by zeros in test matrices. This costs at most their mass in the prediction bound. For an error averaged over uniform original columns one can first discard rows of high error, then translate $v$ by an independent uniform vector, recording the resulting row offset. We will use exact computation on present rows, or an explicitly bounded error per retained row.

## 2. Isolate a coordinate of a dependence

Use row $(a,u)$ and column $(z,v)$ with each component in $\mathbb F_5^n$. Write
\[
                   T=[a\cdot z+u\cdot v=0].                       \tag{5}
\]
This is a product restriction of $F_m$ with $n=\lfloor m/32\rfloor$. For each field pair use a four-by-four bit grid on each side. Fill the first $x$ rows on one side and the first $y$ columns on the other, using integer representatives $0,\ldots,4$. The number of intersecting ones is $xy$. Zero the padding. All ranks on the restriction are bounded by their original counterparts.

Fix $1\le d\le n/20$ and a prime $p=2$ or $3$. Given any vectors $V_a$ over $\mathbb F_p$ spanning dimension at most $nd/100$, there is a relation
\[
               \sum_{a\in S} c_a V_a=0,\qquad
        1.8d\le |S|\le 2d,\quad c_a\in\{1,-1\},                  \tag{6}
\]
and a $z$ with **one** $a_*\cdot z=1$ and all other $a\cdot z$ in $\{0,2,3\}$. At least a $5^{-2d}$ fraction of $z$ work. The vector indices may even be restricted to a set of density at least $1/2$.

To see this, greedily pack independent $d$-sets so that two packed sets together have dimension at least $1.9d$. For a fixed old set, expose $d$ new independent random draws from the allowed indices, with replacement. At each step the conditional probability of landing in the span of the old and earlier indices is at most $2\cdot5^{2d-n}$. The probability of more than $d/10$ such hits is at most $2^d(2\cdot5^{2d-n})^{d/10}$ by specifying hit positions. The probability the new list itself is dependent is at most $2d5^{d-n}$. Thus for large $n$ one can exceed $5^{nd/40}$ sets by the union bound. There are fewer possible sums of the $V_a$ because $3^{nd/100}<5^{nd/40}$. Subtract two colliding sums. The sets share at most $d/10$ indices. Deleting the intersection loses at most that much dimension. In particular for $l=|S|$ the evaluation code $z\mapsto(a\cdot z)_{a\in S}$ has codimension $k\le d/10$ in $\mathbb F_5^l$.

Take a parity-check matrix for this code, obtained by a basis of its annihilator, with columns $b_1,\ldots,b_l$ in $\mathbb F_5^k$. Start with $D_0=\{0\}$ and put $D_i=D_{i-1}+\{0,2b_i\}$. If $b_i\in D_{i-1}-D_{i-1}$, the representation gives a kernel word with coordinate $i$ equal to 1, earlier coordinates in $\{0,2,3\}$ and later ones zero. Otherwise $b_i\ne0$ and no two points of $D_{i-1}$ differ by $\pm b_i$. In every coset of the line generated by $b_i$ there are at most two such points (an independent set of a five-cycle). A singleton grows to two points, a pair to at least three. Thus every failed step grows size by at least $3/2$. Since $(3/2)^l>5^k$ by $l\ge1.8d$, some step succeeds. Every prescribed realizable word has probability at least $5^{-l}$ under a uniform $z$. This proves the isolation claim, including in ternary characteristic where the signs in (6) matter.

The two residues $W=u\cdot v=1,4$ now give respectively the zero target vector on $S$ and the unit vector at $a_*$. This is the reason for avoiding both 1 and 4 in the other offsets. Merely ensuring that two labels have different histograms would not generally contradict a signed ternary relation.

## 3. The joint rank bound

Suppose on (5)
\[
                  T=\bigvee_{i=1}^t (P_i\oplus Q_i),                \tag{7}
\]
where $P_i$ is Boolean over $p$, and $Q_i$ Boolean over $q=6/p$. Let $R_p$ be the joint row rank of the $P_i$, and $R_q$ the maximum individual rank of the $Q_i$. For sufficiently small absolute $c_0>0$,
\[
 R_p\le nd/100\quad\Longrightarrow\quad
 \log(2t)+\sqrt{d\log(2t)}\,\log(2d(1+R_q))\ge c_0\sqrt n .        \tag{8}
\]
One may interchange the two families and their primes. In particular (1) follows by taking $t=1$ and $d=\max(1,\lceil100 R_p/n\rceil)$ if this fits, with the larger ranks trivial. The same tradeoff for polynomial $t,R_q$ forces joint row rank $\Omega(n^2/\log^3 n)$.

**Row-dependent relations.** For every fixed $u$, apply (6) to the rows indexed by $(a,u)$ of the concatenation. By averaging choose a single $z$ isolating the chosen relations on at least $5^{n-2d}$ different $u$. Compress these $u$ by Section 1.3, losing an arbitrarily small constant fraction and retaining $r=\Omega(n)$ free coordinates. Enumerate each relation in at most $2d$ slots with zero coefficients for padding. A slot selects a row that can depend on the compressed row, and all slots read the same transformed column. Consequently each selected $Q_i$ matrix still has rank at most $R_q$. The signed coefficients in (6) can also depend on the compressed row.

On $W=1$ every $Q_i$ vector equals the corresponding $P_i$ vector on the selected addresses. Thus all of
\[
                   \sum_{a\in S} c_a Q_i(a,u,z,v)=0\bmod p
                      \quad(1\le i\le t)                           \tag{9}
\]
hold. On $W=4$ they still agree off the distinguished address, and at that address there is some mismatch. Its sum in (9) is $\pm c_{a_*}\ne0$. This implication needs neither a unique witness nor a Boolean conversion of a ternary linear relation into a binary one.

In characteristic $q$ apply (4) to each test with error $\eta/t$ for a small absolute $\eta$. To combine all the failure bits, test $O_\eta(1)$ independent random linear forms for zero over $q$. An actually nonzero pattern gives zero with probability $1/q$ per form by exposing one coefficient last. The resulting OR has additional error at most $\eta$. It has log rank
\[
           O_\eta\big(\log(2t)+\sqrt{d\log(2t)}\log(2d(1+R_q))\big)
\]
by the polynomial rank estimate, summing the $t$ matrices first and testing each combined form by degree $q-1$. Fix coins by averaging. Taking $\eta$ and the missing mass sufficiently small contradicts the two-residue consequence of (3) if (8) fails.

**Robustness.** On the uniform field rectangle, (8) still holds for (7) with total output error at most $c_1 5^{-2d}/d$ for a sufficiently small absolute $c_1$. Keep at least half the $u$ with mean row error at most twice the original and for each at least half the addresses with error at most four times the original (averaged over $z,v$). Choose the relation on those addresses. Its union of erroneous slots has mean at most $8d$ times the original. Discard pairs $(u,z)$ with conditional error over $v$ exceeding a small fixed constant $\eta$. Markov leaves at least half the isolations for small enough $c_1$. Fix $z$ by averaging and compress as before. For uniform shift $\tau$ use $v=L^\top v'+\tau$. This retains mean error at most $\eta$ over $\tau,v'$ per present row, so some fixed shift works on average. Apply (3) with the row-dependent shifts of 1 and 4. The error here concerns the restricted field law. The fixed grid alone does not transfer uniform bit error. A random restriction below does.

### Better tolerance on the original target for a binary relation

For $t=1,p=2$ the error allowed in (8) improves to $c_6/d$ **on (5) itself**. For each relation write $C_j(z)$ for the parity of the number of its offsets equal to $j$. With probability at least $2/5$ the five bits are nonconstant. Here is a proof avoiding any independence assumption on all the offsets.

Choose a basis of the address vectors in $S$. The number of remaining vectors is at most $d/10$, strictly less than the basis size. Choose $h$ annihilating those remaining vectors but nonzero on some basis vector $b$, possible by dimension. For uniform $z$ the evaluations on the basis are independent uniform symbols by surjectivity. Condition on all but $j=b\cdot z$. In $C(z+h)\oplus C(z)$ the remaining vectors cancel, so the result is a fixed vector plus $e_j+e_{j+b\cdot h}$ over $\mathbb F_2$. The five possible pairs are distinct since the shift has order five. Thus the difference is nonzero with probability at least $4/5$. Two constant histograms must coincide since their coordinate sums both equal $|S|\bmod2$ and five is odd. Translation invariance and a union bound give the claim.

On a nonconstant histogram choose two residues on which $C_{-W}(z)$ differs. The parity of the selected $Q$ bits must equal $C_{-W}(z)$ because the $P$ parity vanishes. Apply (4) and (3) as before with the chosen residues, allowing them to depend on the compressed row. Replace the isolation probability by $2/5$ in the error argument. This uses a single XOR. For an OR even the parity of the number of successful branches can miss a positive.

**Uniform bit inputs.** A distributional version of the grid makes these error bounds applicable on the fair bit cube. For the address cut, split the $m$ pairs into its first $16\lfloor m/32\rfloor$ pairs and the rest. In each half use disjoint blocks of 16 pairs. Flag a block when each side is in its five-word grid code. The flags are independent with probability $\lambda=25/2^{32}$ and the two symbols on a flagged block are independent uniform. For $k$ the smaller block count take $n'=\lfloor\lambda k/2\rfloor=\Theta(m)$. In either half the flag count is below $n'$ flags with probability at most $4/(\lambda k)$ by the variance bound. Condition on both having enough, an event of probability at least $1/2$ for large $m$. Fix the flags and all blocks except the first $n'$ flagged ones per half, including any padding, by averaging. The mean error on the remaining independent field symbols is at most twice the original. The target is (5) in dimension $n'$ with a fixed additive shift, which just translates the tested residues. The embeddings are separate on both cuts. This gives the robust versions for $1\le d\le n'/20$, changing absolute constants and using $n'$ in the bounds. In particular the binary rank conclusion of (1) survives error $c_7\log^2 m/m$ for a sufficiently small $c_7$ depending on a fixed polynomial bound for $R_3$.

### A second explicit target with inverse-polynomial tolerance

Use the same rows, with column $(z,v)$ where $z$ specifies a uniform affine hash $H_z:\mathbb F_5^n\to\mathbb F_5^b$ given by a Toeplitz matrix and an independent bias. Choose $b$ least with $K=5^b\ge4d$. Set
\[
          T_d'=[u\cdot v=1+[H_z(a)=0]\bmod5].                       \tag{10}
\]
This target uses $O(n)$ field symbols. For any fixed nonzero difference of two addresses the Toeplitz product is uniform. In each consecutive output row, the last nonzero input position in the convolution supplies a fresh diagonal variable, processing the rows in the direction that exposes it last. The uniform bias gives pairwise independence. Thus on any relation of (6) the chance of exactly one hit is at least
\[
              (|S|/K)(1-(|S|-1)/K)\ge 1.8/40 .
\]
Use a union bound conditional on each designated hit and add the disjoint events. The two residues are now 0 and 2. The proof of (8) works at error $c_2/d$ by replacing $5^{-2d}$ with this constant isolation probability. All field symbols can be encoded in three bits, assigning invalid codes arbitrarily, for instance reducing modulo five. For fixed $d=\max(1,\lfloor n/\lceil\log(2n)\rceil^3\rfloor)$ at large $n$ this gives one explicit family in P with $\Omega(n^2/\log^3 n)$ rank in both shares for polynomial-rank XORs at that error. For the sharper $\log^2 n$ denominator one may take $d$ a sufficiently small constant times $n/\log^2 n$ for a specified polynomial rank ceiling. These bounds use the uniform valid-symbol law.

### Two successful branches and all single tables

For two branches let $A_i,B_i$ denote binary and ternary success bits. The output is $\bigvee_{i=1}^2 A_i B_i$. On the compressed rows in the proof of (8) each selected slot has label $[W+b(\mathrm{row})=0]$. The following local reduction works also on an ordinary full field rectangle. On present rows the event $A_1=A_2=0$ misses positives. It is a degree-two test in characteristic two. The analogous event on $B$ is a degree-two test in characteristic three. By (3) both events are exponentially rare on the $\sqrt n$ scale if all four ranks are at most $2^{c_3\sqrt n}$ for sufficiently small $c_3$. Mask all tests to present rows, so missing rows contribute no error to this deduction. On negatives $A_1=A_2=1$ forces $B_1=B_2=0$. Apply (3) on one negative residue, split by the five offsets. This bounds the mass of $11$ in $A$ and by exchange in $B$ by the same order. Hence on present rows
\[
                    T=A_1\oplus B_2=A_2\oplus B_1                 \tag{11}
\]
except on that order of mass. The $2d$ slots lose a negligible total. Select any one of the four signals for (6), using its counterpart in (11) for (9). This proves the claimed two-party lower bounds. The reduction takes place **after** compression, so no exponentially rare conditioning is charged against (11).

For one top table write $U$ for the binary row and $Z$ for the ternary residue. Suppose $U$ and each column indicator have the same low native rank ceiling. If the two accepting row sets $D_0,D_1$ are nested, relabel so $D_0\subseteq D_1$. Seeing a column in $D_0$ or outside $D_1$ fixes the output, so both events are negligible by (3). Elsewhere the output equals the row bit, impossible by (3) on the two labels. This argument applies to all $2\cdot3^3-2^3=46$ nested tables, including constants. For the remaining 18, columns of both switching orientations occur. The six with all columns switching compute exactly $U\oplus D_0(Z)$, with $D_0(Z)$ denoting membership. In each of the other twelve a constant column has negligible mass by (3) on the opposite label. Thus again one can run (6)–(9) using $U$ and $D_0(Z)$ after compression. Every exceptional table can implement XOR on two Boolean signals by choosing the two opposite switching columns. CRT coefficients are lifted by $3x+4y\bmod6$. On the circuit model below a ternary predicate is degree at most two by interpolation, so encoding its value in a score requires at most quadratically many products of terms. Each such product concatenates bottom lists.

## 4. The circuit cut with no fan-in cap

A bottom gate tests any residue set of an integer affine form modulo six on bits. Let $E_j$ be the AND of an arbitrary list of these tests. Scores are affine combinations of the $s$ distinct $E_j$ with arbitrary integer weights and biases. A successful branch tests one specified residue, equivalently a conjunction of one native equation per prime. Repetition, signs, sharing and constants are allowed. A bypass through a counted layer is charged as an identity. Negations at Boolean inputs are reflected in the actual tables. Only the stated polarities are free. In (2) the address consists of the first $16n$ bits on the $x$ side coding $a$. All remaining bits, including $u$, lie on the other side.

Here we choose (6) on the rows of this **address** cut. Hence $S$ is constant, $z$ can be fixed to any isolating offset, and $u,v$ are still full independent field vectors. With the addresses and $z$ fixed, the opposite signals need only be approximable on the $u|v$ cut. The following proof supplies that fact even for arbitrary bottom tables.

### 4.1. Approximating one AND on the field grid

For independent uniform five-symbol coordinates, each bottom test reads a table of a sum of unary functions in each of $\mathbb F_2,\mathbb F_3$. This follows by grouping all bit contributions of each grid symbol. It holds for (10) as well. With error $\epsilon\le1/2$ an AND of any number of such tests has a Boolean replacement of log rank $O(\log(1/\epsilon))$ simultaneously in both fields, across any partition of the symbols.

Here are details to account for the change of alphabet from the fair-bit argument in 43I. Center each unary function at symbol zero, absorbing constants in the table. Each reading has a coefficient for every pair (coordinate, nonzero symbol). A table may have $d'=2,1,0$ readings, at most one per prime, and a list of distinct individual coordinates called guards. Start with no guards. Delete constant true tables and terminate on constant false. Process types in descending order of $d'$ and then guard count, separating the two single-prime types. Put $h_0=200$. Guard bounds in descending reading count are $0,2h_0,3h_0$.

A witness of size $h$ at one type has disjoint guard lists. For each prime present its coefficient rows have $h_0$ invertible $h$-column minors, with all selected coordinates distinct even between primes and disjoint from all witness guards. With no readings require just disjoint guards. Subfamilies qualify by thinning each full-row-rank matrix to a square minor.

A fixed witness passes with probability at most $\exp(-c_4 h)$ under the original product law. Independently for each table its guards select a slice with a forbidden tuple with probability at least $5^{-3h_0}$. Condition on guards and keep the $l$ such tables. For any joint frequency, a coordinate with some nonzero combined coefficient in either prime contributes absolute expectation at most $\gamma=\sqrt{24/25}$. Indeed the five complex phases include the constant one and another sixth root at distance at least one from it, and the squared modulus of their average is one minus the sum of squared pair distances over unordered pairs divided by 25. Coprimality prevents cancellation between prime frequencies. Put $Q$ equal to the product of primes present. By expanding tuple indicators by finite geometric sums, the maximum atom of the $l$ readings is at most
\[
           Q^{-l}\prod_{p\ {\rm present}}(1+(p-1)\gamma^{h_0})^l .
\]
For a prime frequency vector $w$ the designated columns bound its factor by $\prod_j\gamma^{\mathrm{wt}(w M_j)}$ for the thinned minors. Summing over $w$ costs at most $(1+(p-1)\gamma^{h_0})^l$ by Hölder with equal exponents $h_0$ and bijectivity of each minor. Different primes use disjoint coordinates. At most $(Q-1)^l$ tuples pass. Since $(24/25)^{100}<1/40$, the base is at most $(5/6)(41/40)(42/40)<1$. With no readings an active table fails outright. Averaging over guards gives the assertion.

In the absence of such a witness take a maximal smaller one. Query its guards, readings and all minor coordinates, at most $C h$ queries for an absolute $C$. Its tables are settled. An outside table of the same type that shares a guard with the queried coordinates loses a guard. Otherwise try extending each minor in succession by the new row and one fresh column. Subtract the old row combination matching that row on the old minor. Any nonzero residual at a fresh coordinate and symbol extends the minor by elimination. Exclude all queried coordinates, all new guards and previously used extension coordinates. Success throughout contradicts maximality. On the first failure the reading is determined by queried information, own guards and at most $d'h_0$ additional coordinates. Absorb it into the table and lower the reading count, respecting the guard bounds above. At zero readings maximality alone gives a guard hit. This works with an empty witness using empty minors.

With $J_0$ types, choose stage thresholds
\[
 h_i=\left\lceil c_4^{-1}\left(\ln(J_0/\epsilon)+
                    C\ln6\sum_{j<i} h_j\right)\right\rceil .
\]
At a large witness return zero. There are at most $6^{C\sum_{j<i}h_j}$ nodes at stage $i$. A missed positive passes the node's witness even after dropping the path conditions, so an unconditional union bound gives error at most $\epsilon$. This is a constant number of stages and total depth $O(\log(1/\epsilon))$. Every answer indicator has rank at most six by partial residues. Expanding paths gives rank at most 36 to the depth. The construction handles a completely fixed variable by absorbing its contribution first.

### 4.2. Applying the address argument

For $t$ XOR outputs of pairs of native score predicates, use (6) on the concatenation of the $p$-signals across addresses. On each selected slot approximate all $s$ inner terms at total error $\eta/(2d)$ as in Section 4.1. The native predicates are of degree at most two on the replacement list, by the field equality test. Their log ranks are $O(\log(2d(s+1)))$ for fixed $\eta$. Use the same replacement list within a slot. The union error is at most $\eta$. Thus with $R_p^{\rm addr}$ the joint address rank, the conclusion is
\[
 R_p^{\rm addr}\le nd/100\ \Longrightarrow\
 \log(2t)+\sqrt{d\log(2t)}\log(2d(s+1))=\Omega(\sqrt n).           \tag{12}
\]
The relation always uses the actual signals. No exact low rank of a substituted circuit is presumed.

For two successful branches or an exceptional single table take $t=1$ in (12). First obtain (11) or its table counterpart per slot, using (3) with approximations from Section 4.1 at error $2^{-c_5\sqrt n}$ for sufficiently small $c_5$. Under the small-cost negation of (12) the log ranks fit (3). Then use the cheaper constant-over-$d$ error for simulating (9). This separation of error scales matters. Nested single tables require $\log(2(s+1))=\Omega(\sqrt n)$ by the same two forbidden labels argument with $a,z$ fixed. For polynomial $s$, choose $d$ a sufficiently small constant times $n/\log^2 n$, rounded down. This proves (2) because the binary signal is an affine sum over $\mathbb F_2$. If $E_j$ has $w_j$ tests, its address rank is at most $6^{w_j}$ by partial residues. Therefore $1+\sum_j 6^{w_j}=\Omega(m^2/\log^2 m)$, including the trivial case $s>m^2$. A single AND checking bitwise equality of address bits to another bit string gives an identity matrix of exponential rank. This prevents a constant exact rank charge per unrestricted AND. It is a rare event and does not by itself refute a distributional improvement.

**Approximate address rank.** Even replacing the binary signal in (2) by a bit within uniform bit error $c_8\log^2 m/m$ leaves the lower bound on that signal's rank, for small enough $c_8$ depending on the polynomial size ceiling. To see this, first apply the flag restriction to the error of the proposed replacement. On the surviving rectangle use (11) or the single-table reduction for every fixed $a,z$ over the free $u,v$ with the first, high-accuracy approximation of Section 4.2. Averaging gives an XOR at the original replacement error times two plus an exponentially small term. Choose the address relation on good rows of the replacement, use the nonconstant histogram argument of Section 3, and simulate the actual ternary counterpart with the cheaper approximation in Section 4.2. With $d$ a sufficiently small constant times $n'/\log^2 n'$ the sum of the slot errors is as small as required. This controls the approximate rank of the binary signal. It does not distribute a single error allowance independently to all the summands in (2).

**A baseline without a rank premise.** For any postprocessing of the $s$ terms, including either depth and all tables, $s=\Omega(m)$ for exact $F_m$. This recovers the linear baseline of 43I. On (5) take the decision procedure of Section 4.1, querying also a size-$h_i$ witness on a truncation instead of guessing zero. Reject the term on a failure and otherwise mark the trial unresolved. The same unconditional union bound caps the unresolved probability by $\epsilon$. Run successive trials with $\epsilon=2^{-i}$, $i\ge1$. Exchanging partial residues and individual guard values costs $O(i)$ bits per trial, reached with probability at most $2^{1-i}$. Eventually the unresolved mass is below one atom. Expected communication is constant per term. Truncating the whole deterministic protocol at $O(s+1)$ bits gives error at most $1/20$ by Markov.

Every transcript is a rectangle since each message refines just the sender's side. On the two-party partition of (5), with $N=5^{2n}$, the four nontrivial complex phases of the inner product have orthogonal rows of squared length $N$ by summing the geometric series in a differing coordinate. Their normalized sums on any rectangle have absolute value at most $N^{-1/2}$ by Cauchy–Schwarz. Expanding the target by the five phases, the error on a labelled rectangle is at least one fifth of its mass minus $4N^{-1/2}/5$. Summing over at most $2^{O(s+1)}$ leaves gives the claim.

### 4.3. Arbitrary $t$ and arbitrary actual residue tables

For an OR of ordinary successful branches put $P_i=A_i,\ Q_i=1-B_i$. The OR in (7) equals the true output except precisely on
\[
            \{T=0\}\ \cap\ \{\exists i:\ A_i=B_i=0\}.               \tag{13}
\]
Indeed a mismatch means either two successes or two failures. Thus (8) applied contrapositively forces (13) to have at least $c_1 5^{-2d}/d$ mass when both rank costs are small, and at least $c_2/d$ on (10). The same conclusions hold for (12) when its right-side requirement fails. In that application use the good-address argument for the error in (7), now averaging over $(z,u,v)$ for each address, fix a good isolating $z$, and pay the bounded conditional error on the ordinary $u,v$ rectangle. No compression is needed on this cut. Complementing a family of bits increases joint row rank by at most one.

There is a useful parameter for an OR of any of the 64 tables, allowing a different table at every gate. Treat the **zero** entries of each table as edges between its two rows and three columns. Assign distinct binary codes of length three to its connected components, counting isolated vertices. Test inequality of the two endpoint codes by OR of three XORs. Every zero is respected. A one is lost exactly when its endpoints are connected. The bits are native functions of one residue each, hence (8) or (12) applies with $3t$, charging the error event that the original output is one but every accepting edge is lost. In particular the bound is exact when every nonempty component is complete bipartite. Alternatively partition the zero edges into complete bipartite pieces by discarding some edges until the remaining components are complete bipartite. Applying the codes to the **remaining** zero graph preserves all ones and only introduces errors on negatives using discarded edges. For a singleton success, removing the opposite corner of its three-zero Boolean projection square gives (13). On the original two-by-three table the two columns with the same ternary success bit can first be identified. The discarding statement follows because endpoints of a missing cross-edge cannot be in a remaining complete component.

Two examples distinguish this test from the two-branch reduction. With three branches choose the binary support uniformly from two-subsets of three indices. On positives choose the ternary singleton uniformly inside it, on negatives use its unique nonmember. This example actually has **no** double failure on negatives, so it is covered by (13) with zero error despite failing the two-branch proof (11). For a counterexample with genuine slack choose a uniform singleton in each projection, the same one on positives and a uniformly different one on negatives. Both marginal distributions again stay fixed but now every negative has a double failure. These are couplings, without any low-rank realization claimed. They show why an argument based only on marginal laws cannot conclude that the error in (13) is small.

## 5. Depth five

Take $H$ upper ANDs of arbitrary lists of middle singleton equalities on the same $s$ inner terms, and a weighted top score with **any** of the 64 tables. For each upper gate used with nonzero coefficient modulo $p$ let the other prime's equations there have an equivalent affine system of width at most $k$ on the formal term vector. One can always take $k=s$. A basis chosen from the augmented coefficient rows preserves common zeros and has size at most $s+1$. Set
\[
 J=\log(2n(H+1)(s+1)),\qquad
 B=J^2(1+\min(k,\sqrt{kJ})).
\]
For a nested top table, exact computation of $F_m$ forces $B=\Omega(\sqrt n)$. For every exceptional top table the actual binary top row and the ternary row-zero membership bit each satisfy
\[
             R_p^{\rm addr}\le nd/100\quad\Longrightarrow\quad
                               \sqrt d\, B=\Omega(\sqrt n).         \tag{14}
\]
This uses a fixed address versus all other inputs and permits unbounded fan-in in all layers. At polynomial size and bounded $k$ it gives $\Omega(n^2/\log^4 n)$ native address ranks for both top signals. At bounded $k$ the nested conclusion forces $s+H\ge2^{\Omega(n^{1/4})}$. In particular $k=0$ allows arbitrarily dense native equations at singly charged upper gates.

To prove this, after fixing an address and $z$, approximate all $s$ terms by Section 4.1 at aggregate error $\epsilon$, with $\epsilon=\eta/(C'd)$ for small constant $\eta$ and large constant $C'$. In each required characteristic evaluate the native equations directly and the foreign basis rows by (4) with error $\epsilon/(2H(s+1))$ per row (constant output if $H=0$). For each incidence hash all equation failure bits by $O(J)$ independent linear forms over the native prime, testing each for zero. An actually nonzero list slips through with probability at most $\epsilon/(2H)$ by the same last-coefficient argument. Combine by multiplication. In total the error is at most $3\epsilon$ by union bounds and fixing coins. The degree is $O(J(1+\min(k,\sqrt{kJ})))$ in the replacement list, whose members have log rank $O(J)$. Summing $H$ matrices in the indicated prime and applying degree at most two to the score gives log rank $O(B)$. Use (3) with the approximation error to eliminate nested tables or discard the constant column of an exceptional table, just as in Section 3. Under the small-cost negation of (14) the ranks fit (3). The aggregate reduction and approximation error over $2d$ slots is as small as needed by choice of $\eta,C'$. Now (9) with one XOR gives (14). For nested tables it suffices to take $d=1$.

Why the width price survives is already visible in a single full-support affine hyperplane. Any nonconstant affine equation vanishing on it has proportional normal by subtracting a point and taking the annihilator of the kernel. No equivalent system of smaller row width exists on the full formal space. Moreover a final binary parity of two upper singleton ANDs reading one pure binary and one pure ternary score predicate already implements the two-share problem. Elementary CRT lifts give these middle equalities. This leaves a gap for essential dense foreign systems even when the top table is nested.

## 6. An adversarial circuit for the relation argument

The $nd$ rank scale in (6) cannot be raised by an unbounded factor just by demanding a short dependence on large sets of rows. There are circuits of $O(nd)$ shared ANDs whose mask is cheap in both fields and has no row dependence of length at most $d$ in either. After small average error the property persists on at least half the rows. This construction does not compute IP5.

Take $n$ address bits and $1\le d\le n$. At each dyadic scale $h=1,2,4,\ldots,2^{\lceil\log d\rceil}$ take $M_h=Cnh$ independent random affine maps over $\mathbb F_2$ into $4h$ bins, using $2+\log h$ output bits. Each feature tests membership in bin zero. A pair of distinct addresses has independent uniform images, since each row of the random linear part evaluates uniformly on their difference and there is an independent bias. For any $l$-set with $h/2<l\le h$, the probability exactly one hits is at least
\[
                 (l/(4h))(1-(l-1)/(4h))\ge 3/32 .
\]
For $X$ the number of such isolations, $\mathbb E[2^{-X}]\le(1-3/64)^{M_h}$. Thus $\Pr[X<M_h/32]\le(2^{1/32}(1-3/64))^{M_h}$, with base strictly less than one by $(1+3/61)^{32}>2$. A union bound over at most $h2^{nh}$ sets per scale and at most $2n$ scales succeeds for an absolute large integer $C$. Fix these features. Use a separate binary selector to choose one of all the features, padding to the next power of two by zero columns.

Each term is one AND of affine binary equations on the address and literal tests on the selector, using allowed bottom tables. The terms are disjoint by the selector, so their sum in either prime is the same Boolean mask $M$. There are $O(nd)$ terms, each of address rank at most one. On any $l\le d$ rows, a fraction at least $c l/d$ of selector columns isolate a single one for an absolute $c>0$, since the padded column count is at most $8Cnd$. No relation with all coefficients nonzero can survive. Even after an average error below $c/(4d)$, at least half the rows have error at most $c/(2d)$, and their $l$-sets still have an unchanged isolating column by a union bound. This is compatible with rank $O(nd)$.

One can use $M$ in **both** shares, adding a binary predicate on fresh data by XOR on one side and a ternary predicate by XOR on the other. Ternary XOR on bits is $x+y-2xy$, so the expansion costs polynomially many concatenated terms for polynomial term counts. With the extra predicates fixed to zero both address matrices still contain the rows with no short dependence just constructed. The mask cancels in the output. For a finite foreign-rank check take the binary inner product on three bit pairs and the test that a separate three-pair sum equals two modulo three. With one unused pair their native ranks are both three and their foreign ranks are seven and four, respectively. The three-pair ternary **zero** test would have rank seven in both fields. Thus absence of such relations, or a foreign-rank gap in the separate signals, does not suffice to certify a hard output.

## 7. Boundary and finite checks

The proof pays for a relation of length at most $2d$ in the opposite field by degree $O(\sqrt d)$ for one XOR. The available rigidity threshold is on the $\sqrt n$ log-rank scale. Packing the relations above yields a rank threshold proportional to $nd$, so this method stops at polynomial ranks. It neither supplies polynomial-size shares for IP5 nor excludes them. Even a superpolynomial exact rank bound would still require control of the unbounded AND cut in (2). For unrestricted OR there is the additional error in (13) or its table analogue. For full depth five both foreign simulation and exceptional top decoding remain issues. There is no claimed separation for unrestricted $\mathrm{AC}^0[6]$ or $\mathrm{P}/\mathrm{poly}$.

The probe checks finite identities, including all 65,536 masks for a four-direction submatrix with repeated directions, 3,150 kernel isolation tests, 3,028 histogram directions, 573 valid component deletions and 4,352 centered outcomes. The normal and optimized runs produced identical output. Its numerical examples do not establish the asymptotic estimates. From this directory run

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B probe_seam44i.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -O -W error -B probe_seam44i.py)
~~~
