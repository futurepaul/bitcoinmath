# Seam 26A · Passing wide sums, exchanging columns and testing global cancellation

Based on [Seam 25A](../seam_25a_general_fanout_mc_paired_capp_and_aggregate_pcp/SEAM_REPORT.md) at `cd5f345cbc8439162ed4c465ac9b5f529ca1aa98`. These are arguments for review. [Finite audit](probe_seam26a.py). No priority claim.

| Attack | Verdict | Scope |
|---|---|---|
| 1a | **ESCALATE** | Opposite-subtree credit and parity, then a separate rank charge for arbitrarily many transmitted sums. Gives $s+F\ge 2N-o(N)$ for new classes with unbounded operand widths, also with fan-out two. |
| 1b | **KILL** | For every fixed degree $D\ge2$, simultaneous collapse of all gates can already fail at $(1+o(1))N$ products in dense DAGs. A family of width $b$ has sharp leading threshold $s+F=2N$ even for $b\ge3$. Also an obstruction for many quadratic graph equations. |
| 2a | **ESCALATE** | Unrestricted exact translated exponent $999699348429/10^{12}$. A larger saving depends on two sets of independent propagation columns and the actual visible rank of the check characters. The strict worst-case numerical gain comes from rebalancing the envelope. |
| 2b | **ESCALATE / KILL** | Exact feasible interval given per-bin marginals. It suffices to predict one endpoint per bin. Sharp obstruction for arbitrary cheap observations, even allowing nonlinear decoding and a computed phase correction. **MUTATE** general deterministic additive speedup. |
| 3a | **MUTATE** | Small shared rank alone permits exact threshold counting certificates and can rule out every nontrivial grid compression below. No low-rank verifier for the unary hierarchy language is obtained. |
| 3b | **ESCALATE** | Necessary and sufficient linear identities for global signed scores to factor through two lists of overlapping margins. Exact hierarchy barrier after diagonal completion, also a quantitative robust barrier. Arbitrary overlap, interaction degree and signs. **MUTATE** the case failing these tests. |

Bit polynomials use the squarefree ring over $\mathbb F_2$. Matrices of scores, weights, counts, inequalities and probabilities use ordinary arithmetic. Logs are binary. An affine map's rank ignores its constant. A program has $s$ products in order, each with operands affine in the inputs and strictly earlier products, with arbitrary affine readout. A trace use means occurrence in a later operand slot, counting both slots separately and excluding the readout. $F$ counts products with at least two uses. $O^*$ hides polynomial costs in explicit dimensions and description size. Zero dimensions and singular parametrizations are allowed.

## 1 · Which wide sums need sealing?

**External input.** Use the explicit polynomial-time directional affine disperser family of [Braulov et al., Theorem 2.1, citing Li and Zhong](https://arxiv.org/pdf/2612.22834#page=5). In particular it is nonconstant on every $k$-flat for some $1\le k=O(\log N)$ in $N$ input bits. Their Theorem 1.1 gives $3N/2-O(\log N)$ without graph hypotheses. Our positive bounds use only nonconstancy and have hypotheses.

### 1.1 · Credit which survives a bypass

Take any topologically initial subprogram of $n$ gates, possibly the whole circuit. Mark a set $S$ containing every gate used at least twice **within this subprogram**. Additional marks are allowed. Delete outgoing edges of marked gates. This leaves trees, oriented towards later products, with disjoint child lists $L_i,R_i$ per gate. In particular each marked vertex is a root. Write $n_i$ for the original size of the tree below and including $i$ in this forest.

Fix $K\ge1$, and put $p=K+1+(K\bmod2)$. Define
\[
 C(P)=\sum_{j\in P:\ n_j\le K}n_j,\qquad
 v_i=\max\left(1,\ \sum_{j\in L_i}e_j-1-C(R_i),\quad
                       \sum_{j\in R_i}e_j-1-C(L_i)\right).
\]
Take $e_i=v_i$ for $n_i>K$. Otherwise round $v_i$ **down** to the parity of $n_i$, subtracting at most one. Put $J_K=\sum_{i\in S}e_i$. These charges are nonnegative and at most the corresponding charges of 25A (1) for the same forest. There exists a nonempty flat of codimension at most
\[
             (n+J_K+\lfloor n/p\rfloor)/2                         \tag{1}
\]
on which every marked product is affine and every product has degree at most $K+1$.

Here are the details, since unused credit can disappear if the opposite subtree is too large. Work in order, sealing a marked output to an affine function before future use. An ordinary pending value is an affine sum of raw terms and roots of disjoint retained trees. Each retained tree has at most $K$ product vertices, each feeding just one slot inside the forest or pending for a future slot. A tree of size $a$ has degree at most $a+1$ by adding degree bounds at multiplication and taking maxima under addition. Restrictions preserve earlier bounds, also on values used by the readout.

At a new product, order the two sides by total retained sizes $l\le r$ and let $M=1+l+r$. Retain the tree if $M\le K$ and no seal is required. Otherwise apply the following rule.

* If the smaller operand can vanish, choose a witnessing point. Make its $l$ retained vertices affine through the point by pinning one now-affine operand of each in order. Pin the resulting affine sum to zero. At most $l+1$ equations retire $M$ vertices from further nonlinear use. The product is zero.
* If the smaller operand is identically one, discard its representation and pass the larger side's trees separately. Record which side was transmitted. On a seal, instead request affineness recursively of the original children on that side. A previously bypassed child uses its recorded side. Every such request is made on the current or a further subflat.

For each ordinary subtree let $w_i=n_i+t_i-2c_i$, where $c_i$ is the number of equations charged so far there and $t_i$ counts odd ordinary zero retirements. Before recursive requests $w_i$ covers retained size. This follows from $2(l+1)\le M+[M\text{ odd}]$ and nonnegative savings at bypasses. The odd sets are disjoint of size at least $p$. Crucially, if $n_i\le K$, then before a seal request there have been **no** ordinary retirements or bypasses there, so $w_i=n_i$. This proves the guaranteed credit $C$ regardless of restrictions made elsewhere.

A request on any further subflat costs at most $(w_i+e_i)/2$ more equations. Use induction with the predecision credit $1+\sum_j w_j$ also at a new seal. A zeroed gate is free. A retained gate or a new seal using the vanishing rule costs at most $(M+1)/2$. At a past or current bypass, the transmitted side $P$ costs at most $\sum_{j\in P}(w_j+e_j)/2$ by induction. The discarded side supplies at least $C$ of its list, and the bypassed vertex supplies one. Thus $v_i$ suffices in all cases. For $n_i\le K$ the credit is exactly $n_i$, so integrality justifies the rounding. Requests in siblings are sequential on disjoint trees. Summing over roots gives (1). This proof requires no efficient polynomial identity test.

In particular it suffices for $J_K\le |S|$ that at each vertex in the marked trees, in both orientations $P,Q$, one has $|P|\le 2+C(Q)$. This follows by induction. Two arbitrarily wide sides of equal numbers of leaf products qualify even for $K=1$. Also, arbitrarily many even small subtrees of charge zero can be transmitted with **no** opposite children. For instance a two-vertex chain has charge zero for $K\ge2$. A wide sum of such chains passed by multiplying by one may itself be shared. Each chain can be made affine with one equation even on a later request.

### 1.2 · Pass whole linear combinations without making their summands affine

For the remaining $s-n$ gates choose any set $T$ of controlled gates. For each choose one of the two operands or their sum, with **no trace terms outside $S$**. Let $a$ be the rank of these chosen rows in formal raw and $S$ coordinates. It suffices more generally that on the flat from (1) the chosen forms are affine of joint rank at most $a$. This latter condition is semantic and must be established for the flat used. Count the maximum number $h$ of uncontrolled suffix vertices on a directed path in the suffix, including singleton paths and allowing the empty path.

Fix all control values at a common point of the flat. This takes at most $a$ further equations by linear algebra. Each controlled product now computes an affine combination of its operands. In the sum case $A+B=c$ implies $AB=(1+c)A$. Thus even a long chain of constant-one transmissions with arbitrary reuse costs no additional degree. Every product and the readout have degree at most
\[
                    D=(K+1)2^h .
\]
This argument charges rank only once even for controls appearing in many different linear combinations. Neither incoming width nor outgoing multiplicity of transmitted values enters. In particular a wide affine sum of bounded-degree products need never be sealed at the interface. One can minimize over topological orders, marked sets, controlled gates and the three choices per control.

For completeness, if a degree-$D$ polynomial on a $d$-flat has
\[
 d>k-1+W_D(k-1),\qquad W_D(i)=\sum_{j=0}^{D-1}(D-j)\binom ij ,
\]
it is constant on some $k$-flat. Grow an $i$-flat $x_0+Vt$ of constant value from a point. For a new direction $u$ in a complement of dimension $d-i$ require all coefficients in $t$ of $P(x_0+Vt+u)+P(x_0+Vt)$ to vanish. They vanish at $u=0$ and their total sum of degrees is at most $W_D(i)$ by expansion. Multiply one plus each test. Its sum over $u$ is even since every monomial misses a coordinate, so a nonzero solution exists. This also works for simultaneous equations with $W_D$ summed over them.

Consequently the explicit family satisfies
\[
 n+J_K+\lfloor n/p\rfloor+2a
       \ \ge\ 2N-2(k-1+W_D(k-1)).                                  \tag{2}
\]
For $s=O(N)$ and each sufficiently large fixed $K$, one may take arbitrary constant $h=h(K)$. The last loss on the right is $o(N)$. If $J_K+2a\le F+(s-n)+o(N)$, taking $K$ arbitrarily large gives $s+F\ge2N-o(N)$. It suffices to have these witnesses for arbitrarily large fixed $K$ at all sufficiently large lengths. Larger $s>2N$ already satisfies the conclusion. In particular $F\le(1/2-\xi)N$ gives a strict improvement over $3N/2$ for fixed $\xi>0$. Taking $n=s$ includes the full old width-two theorem.

Two separations of the criteria illustrate the range.

* Repeat blocks with two lists of $b\ge3$ private leaf products each and one product of the two sums with arbitrary raw affine contributions. Include each preceding root in both slots of the very next block, and in no other operand. Fan-out is at most two. The old charge is $(b-1)$ per shared root, the new one is one. The old charge can be a linear loss even when every block has fresh arbitrary raw masks. At $b=3$, for instance, the resulting leading bound in this class is $7N/4$, since $s=7t$ and $F=t-1$ for $t$ blocks.
* Start with $t$ groups of $b\ge3$ leaf products each. Transmit each group sum by a product with one. In two later slots per transmitted root, use it in a chain of updates $D\gets c(D+Z_i+\ell)$, starting at zero, with each $Z_i$ used twice and $\ell$ arbitrary affine. All controls $c$ can be arbitrary affine combinations from a raw space of rank $\le t$ including arbitrary constants. This has fan-out at most two, $s=(b+3)t$, $F=t$. Use $n=bt$, $S=\varnothing$, $h=0$, $a\le t$. Even the weaker $s+F$ conclusion holds. In the old forest the charge is $(b-1)t$. Taking $b$ large makes this comparable to the entire program. The update may always transmit, or it may kill the incoming sum. Requiring every $Z_i$ affine in advance can be wasteful.

These statements concern descriptions. There is no assertion that optimal circuits have either shape.

## 2 · A sharp obstruction at every fixed degree

Fix integers $b\ge0$, $D\ge2$, $d\to\infty$ with $d=o(N)$. A block consists of two lists of $b$ fresh private products of raw affine forms, followed by a root with operands
\[
        L(x)+\sum_{i<j} c_i Z_i+\sum_{r=1}^b U_r(x)V_r(x),           \tag{3}
\]
where $j$ indexes the current root, $Z_i$ are earlier roots, and the two sides have separate data. For $b=0$ these are plain dense triangular gates. There exist lists of
\[
                  t=(1+o(1))N/(b+1)
\]
blocks with **no** $d$-flat on which all roots have degree at most $D$. Each preceding root can be required to occur on both sides of the next root. Thus $s=(2b+1)t$, $F=t-1$, and $s+F=2N+o(N)$. Conversely $(b+1)t\le N-d$ always suffices for simultaneous collapse. Work in block order keeping earlier roots affine. Before spending **any** equations in a block, test whether the first side can vanish. If so linearize through that point and force zero. Otherwise linearize just the second list, costing at most $b$. The other private products already have degree at most two.

This puts the all-gates threshold at $N$ to leading order for $b=0$, and at $3N/2$ for $b=1$. The $b\ge3$ cases match the new balanced-width bound. The high fan-out in the random construction is material. The fan-out-two restriction in 25A (5) is not asserted here.

### 2.1 · Two point-mass bounds

On a fixed $d$-flat, independent uniform raw affine forms restrict independently and uniformly by surjectivity. Let $Q$ be the quadratic part of a sum of $b$ independent such products on $r$ bits. Then
\[
              \max_q\Pr(Q=q)=\Pr(Q=0)\le2^{4b^2-br}.               \tag{4}
\]
Indeed every Fourier character of the coefficient vector has nonnegative expectation. On a single product its exponent is bilinear in the two random linear parts, so averaging one gives a zero test. Independence gives the power $b$. Fourier inversion gives the maximum at zero. The coefficient at $ij$ is the symplectic pairing of columns $i,j$ of a uniform $2b$ by $r$ matrix, pairing the two halves. Vanishing means the column span is self-orthogonal, of dimension at most $b$ by nonsingularity. At most $2^{4b^2}$ subspaces occur by listing $2b$ generators with padding. For each such small subspace all columns lie there with probability at most $2^{-br}$. The empty list case is included.

Fix a first operand $A$ of degree $j\ge1$, $j\le D<d-1$. Hold all old-root coefficients in the other operand $B$ fixed. For a prescribed projection of $AB$ onto degrees **above $j$**, the probability is at most
\[
                    2^{4b^2-(b+1)(d-j)}.                          \tag{5}
\]
Use coordinates in which the top part has coefficient one on the initial $j$-set $I$ and zero on each set replacing just one member by an outside variable. To achieve this start with a nonzero coefficient, then add to each inside variable the sum of the outside variables with the corresponding single-replacement coefficients. In degree $j$ the initial product contributes exactly the desired toggles. Terms already using outside variables cannot decrease their number there without dropping degree. This invertible shear preserves uniformity of the second operand's fresh forms.

Condition on the inside columns of its private products. In degree $j+2$ subtract the fixed contribution from old roots. On $I$ plus two outside indices the remaining coefficient equals their outside pairing plus a known sum using inside pairings. Cross pairings have zero multiplier by the shear. This uses only disjoint top-degree products because repeated variables lower degree. Equation (4) now applies on the $d-j$ outside indices. Reveal the rest of the private products. In degree $j+1$, on $I$ plus each outside index, the fresh affine summand of $B$ supplies that outside coefficient with multiplier one, independently. Even if higher-degree old terms occur, their contributions were fixed. This proves (5).

### 2.2 · Filtering the old span at every degree

Choose all data independently uniformly, initially without requiring predecessor edges. Condition on a fixed flat and surviving past with all roots of degree at most $D$. Let $h_j$ be the dimension of the span of earlier roots projected onto degrees above $j$. Set
\[
 H=(b+1)d,\qquad X=DH,\qquad C=8b^2+(b+1)D+D+4 .
\]
An exceptional surviving step increases some $h_j$ with prior $h_j<H$, $1\le j\le D$. There are at most $X$ such steps since dimensions never decrease. At a nonexceptional survival the conditional probability bound, meaning the probability of this event given the past, is $2^{C-H}$ even with the predecessor requirement.

To prove this, take $j$ the maximum operand degree. For $j\ge2$ both operands have no components above $j$ with probability $2^{-2h_j}$ because these projections depend only on independent old-root masks. If $h_j\ge H$ this suffices. Otherwise surviving without exception requires the new projected root to lie in the old $h_j$-space. Choose which operand attains $j$, expose both old masks and the first operand, and apply (5) to each of at most $2^{h_j}$ targets. We may drop the remaining degree restrictions on the second operand. The resulting bound is
\[
            2\cdot 2^{-2h_j}2^{h_j}2^{4b^2-(b+1)(d-j)} .
\]
For $j\le1$ and $b\ge1$, both private quadratic parts must hit prescribed values given the old masks. By (4) this costs at most $2^{8b^2-2bd}$. For $b=0$, the $j=1$ argument is exactly the $j\ge2$ calculation since no private parts occur. Two constant operands cost at most $2^{-2d}$ by the fresh affine terms. Union over degrees and multiply by at most four for conditioning the two predecessor coefficients to be one. The stated $C$ covers these factors.

There are at most $2^{(d+1)N}$ origin and basis lists and at most $2^t$ exceptional-position sets. A union bound has exponent
\[
               (d+1)N+t+(C-H)(t-X).
\]
For $H>C+1$ take $t=X+1+\lfloor((d+1)N+X)/(H-C-1)\rfloor$. This exponent is negative and $t$ has the claimed asymptotic size. The first successful coefficient list in lexicographic order specifies a deterministic family by finite search. No efficiency or minimality is claimed.

Two consequences clarify the barrier.

1. The dense $b=0$ case also extends the cut obstruction of [24A §5](../seam_24a_paired_mc_past_1p5n_and_low_corr_pcp/SEAM_REPORT.md). Use this prefix on $N-1$ bits at $d=k-1$, ignoring $x_0$. Append $\lceil N/2\rceil$ products with raw and prefix contributions $x_0+Z_t,x_1,\ldots,x_{N-1}$ in successive slots, padded by zero if needed. Include the preceding suffix product in one slot of each later suffix gate. In this fixed order, at cuts before $t$, removing suffix products exposes all raw coordinates. At $t$ the map remains injective since $Z_t$ ignores $x_0$. From $t$ on no $k$-flat gives the required prefix degrees, by taking a section of its projection onto the other bits. Thus the conjunction of a full suffix collision and simultaneous bounded prefix degrees can fail at $(3/2+o(1))N$, even without requiring the collision inside the flat.
2. For $b\ge1$ take $r$ independent quadratics $Q_i$ of the type in (4) on $N$ bits, and impose $y_i=Q_i(x)$. A $d$-flat in the graph projects injectively and forces every $Q_i$ affine on the projection. For $bd>4b^2$, taking $r=1+\lfloor(d+1)N/(bd-4b^2)\rfloor$ precludes this for some list by (4) and the same flat count. Conversely $br\le N-d$ always works by making the private products affine. This is sharp to leading order for fixed $b$. Even many **disjoint gate lists** of small quadratic equations can exhaust dimension. For independent coordinate products a single sum of $b$ also costs exactly $b$ pins to make affine, by the same symplectic dimension argument.

These countermodels concern simultaneous degree requirements. They allow cancellations in the readout and give no upper bound on complexity of the explicit disperser.

## 3 · Propagation incidence in exact counting

All statements below are deterministic, with polynomial space except where histogram storage is explicitly mentioned. We sum signs. The number of disagreements is half the difference between total mass and the sign sum.

### 3.1 · Inherited primitives and conventions

Use the following two internal results of [25A §2.1](../seam_25a_general_fanout_mc_paired_capp_and_aggregate_pcp/SEAM_REPORT.md). A single $m$-product sign costs exponent $\gamma_1 m$, $\gamma_1=23210/28371$. Counting $m$ equations of the form $Z=AB$ with all three forms affine in any common free variables, with arbitrary affine side equations and an affine sign, costs $\gamma_c m$, $\gamma_c=18221/20000$. Here and below an exponent $w$ denotes time $O^*(2^w)$. We include a derivation to specify the dependencies.

Quadratic signs with affine tests are polynomial time. Solve the tests, then sum a cross term by
$\sum_{u,v}(-1)^{uv+uA+vB+C}=2(-1)^{C+AB}$ for affine $A,B$ and a remaining quadratic $C$, all independent of $u,v$. Isolated variables give twice an affine test on their coefficient. With external variables this leaves a scalar, a quadratic sign and affine tests. Tests can also be inserted by $[x=0]=\frac12\sum_h(-1)^{hx}$.

For triples in $v$ free bits and affine phase $L$, expand each graph indicator at frequencies $(l,a,b)$ on $(Z,A,B)$. Its normalized coefficient is $F(l,a,b)/4$ with $F(0,a,b)=2[a=b=0]$, $F(1,a,b)=(-1)^{ab}$ by summing the four graph points. Orthogonality enforces $\bar L+\sum(l\bar Z+a\bar A+b\bar B)=0$ on homogeneous rows. If consistent the dimension is $3m-D$ for stacked triple rank $D$. Sum the product of the $F$'s with the sign from all constants and factor $2^{v-2m}$.

Here are the rank budgets for evaluating that sum. Write $(a_*,x_*,b_*)=(11451,8371,3388)/20000$.
For unary weights $w_j(0)=j,w_j(1)=1$, $j=2,3$, with affine arguments and a quadratic sign, the cost on $m$ weights in $k$ bits is at most $\min(k,m\log(3)/4)$. Besides enumeration, group five of a type, put $y_6=\sum_{i=1}^5 y_i$, $Q=\sum_{i<j\le6}y_i y_j$, and use
\[
 \prod_{i=1}^5 w_j(y_i)=w_j(1+y_6)\big((j^3+j)/2+(j-j^3)(-1)^Q/2\big)
 +(j^4-1)[y_1=\cdots=y_5](-1)^{y_1}w_j(y_1).
\]
At total weights $2,4$ the parentheses give $j^3,j$. At $0,6$ the correction yields totals $j^5,1$. Three calls remove four weights net, leaving at most eight in the endgame. Include binary factors $f(l,c)$ with rows $(2,0),(1,1)$ and use budget $a_*k+b_*m$. Independent arguments split into $l=c=0$ or $l=1$, losing $2a_*+b_*,a_*+b_*$. Constant $l$ uses affine tests. If variable $l$ determines $c$, the value at $l=0$ either forces $l=1$ or gives $w_2(l)$. Interpolate the unary bounds with enumeration weight $a_*$.

On $m'$ undecided triples, $h$ already transferred quadratic terms and dimension $k$, use budget $x_* k+(a_*-x_*)(m'+h)+b_*m'$. If the zero triple is impossible force $l=1$. Constant $l=1$ transfers $ab$ to the phase, while $l=0$ requires $a=b=0$ with factor two. These operations never increase the budget. Rank three splits into the zero triple and $l=1$ with losses $2x_*+a_*+b_*,x_*+b_*$. At ranks one and two with zero in the image and $l$ variable one gets $w_2(l)$ and $f(l,c)$ respectively, choosing an independent second argument at rank two. The sign is linear on the support by $lc=c$.

For the remaining $m'$ weights with $d\le2m'$ arguments of rank $t$, keep the variables, expose the arguments and eliminate the old variables, or Fourier-expand the weights and eliminate. The dimensions are at most $k,t,d-t+2h$. The normalized transforms of $w_2$ and $f$ are $w_3/2$ and $f$ with arguments exchanged divided by two, by direct summation. On the radical of the phase's polar form (codimension $\le2h$), translations change the phase by constants. Matching the character to those changes gives at least $t-2h$ independent tests. Thus one can use dimension $\le\min(k,m'+h)$, fitting the budget. Initially the exponent is $(31581m-8371D)/20000$. In an acyclic circuit $D=m+r$ by the trace columns, where $r$ is raw operand rank. A raw readout outside the row span cancels. Otherwise also enumerate the $2^r$ images with uniform fiber multiplicity. Intersecting these lines gives $\gamma_1$.

For the cyclic task solve extra affine tests and split any affine sign by value. Use the preceding dual bound if $D\ge399m/250$. Below that use $v_0 D+(1-2v_0)m$, $v_0=1101/5000$. A rank-three split $A=Z=0$ or $A=1,Z=B$ removes an equation and drops rank by at least two. At rank at most two inspect the local affine image. No solutions fail, one or two give affine tests, and a fully accepted image disappears. A plane with three accepted points forbids one combination of two independent forms. Complement to $ab=0$. For $t$ such pairs of rank $d$ use $\min(p_0 d,2t-d)$ with $p_0=2777/4000$. The first branches $a=0$ or $a=1,b=0$, losing one and two in rank, simplifying degeneracies. The second enumerates surviving frequencies with local coefficients $(3,1,1,-1)/4$. At $d=2t/(1+p_0)$ the primal budget suffices by $p_0(1+2v_0)\le1$, and slopes suffice elsewhere. Both root lines are below $\gamma_c m$ at the dispatch ratio for $m>0$. Empty systems are direct sums.

With $Q_0=10^9$ and $(U,i,j)=(672427206,11451,20000),(748176212,8371,20000),(618030525,2777,4000)$ the exact comparisons are $(U-1)^j2^i<Q_0^j\le U^j2^i$. For $a,x,v$ the respective $U/Q_0$, the recurrence checks are
\[
 (a+a^2)^{20000}<2^{3388},\quad
 [x(1+xa)]^{20000}<2^{3388},\quad 3^{8549}<2^{13552},\quad v+v^2<1.
\]

### 3.2 · Two information sets for the same reverse mask

Use the raw-first instance on $m$ gates
\[
 z_i^\kappa=(A_i+\kappa\alpha_i)(B_i+\kappa\beta_i+E_i z^\kappa),
 \qquad \kappa=0,1.
\]
$E$ is strictly lower triangular. $A_i,B_i$ are raw affine. Require $\alpha_i=1$ whenever $E_i\ne0$, called a live row. Allow both flips freely on the other rows. Let $\ell$ count live rows, $b=m-\ell$. Besides an arbitrary raw affine phase and readout masks $c^0,c^1$, allow $f$ tests of each type
\[
                     Rz^0=Y(x),\qquad R(z^0+z^1)=w,                \tag{6}
\]
with raw affine $Y$ and constant $w$, allowing repeated and zero rows.

Stack $E,R$ into $C$. On live **columns** let $q$ be its rank, and $g$ the rank of $R$ there. Let $q+j$ be the full rank, so $j\le b$. Select a live column basis $I$. Let $r$ be the rank of the remaining live columns, choose a basis $I_2$ there and complete it by $I_0\subseteq I$. Put $I_1=I\setminus I_0$. Thus $I_0,I_1,I_2$ are disjoint of sizes $q-r,r,r$, and $I_0\cup I_i$ is a basis for $i=1,2$. The same $j$ further columns complete either to a full basis. Any initial choice $I$ works.

Set
\[
 A=16/5,\quad \sigma=1-p_0,\quad L_1=5922/10000,\quad L_2=3307/10000,\quad
 G=(q-r)L_1+rL_2 .
\]
The new exponent is
\[
 \frac{AX+\min(Y_*,V_*)}{1+A},\quad
 X=\ell+f+p_0g,\quad Y_*=q+j+G,\quad V_*=\ell+f-q+G .             \tag{7}
\]
In particular, with $\epsilon=48547/10^6$, $\nu=148041/10^5$, $\lambda=1-2\epsilon$, it is at most
\[
 (1-\epsilon)m+\nu f-\lambda b
 -\frac{A p_0(f-g)+(L_1-L_2)r}{1+A}.                              \tag{8}
\]
The saving per exchanged column exceeds $0.062$. For instance take one initial zero row, $2r$ subsequent rows reading that initial bit and $r$ final rows reading disjoint pairs of the middle bits, with $f=0$. Then $q=r$ and one can exchange the whole live basis. In contrast a chain with each row after the first reading just its predecessor has $r=0$ in this notation. No positive density of exchangeable columns is assumed.

**Reverse equations.** Insert two characters $a,h$ for (6), with scalar $2^{-2f}$ and phase $a\cdot Y+h\cdot w$. Back substitution gives unique reverse masks
\[
 \lambda^0=c^0+R^T(a+h)+E^T u,\qquad
 \lambda^1=c^1+R^T h+E^T v,\qquad
 u_i=\lambda_i^0 A_i,\quad v_i=\lambda_i^1(A_i+\alpha_i).
\]
Write $p=u+v$ and
\[
 t=\lambda^0+\lambda^1=c^0+c^1+R^Ta+E^Tp,\qquad p_i=t_i A_i+\alpha_i\lambda_i^1 .
\]
The accumulated additional phase is $\sum_i(p_i B_i+v_i\beta_i)$.

In the scan enumerate $a$, go in reverse order and test $p_i$ only at live positions. There $t_i$ is fixed and $\lambda_i^1$ affine in $x,h$. On a tested branch propagate $v_i=p_i(A_i+1)$ by idempotence. At other positions $p_i$ stays affine and $v_i$ quadratic, with no update. At the leaf sum quadratically under the affine tests. An alternative guesses $t$ in its full affine image and $\lambda^1$ only on the live coordinates in its projected image. On live positions $p_i,v_i$ are then affine. Impose the $t$ equations and the live $\lambda^1$ equations as affine tests on $x,a,h$. Obtain the remaining $\lambda_i^1$ as affine forms from their defining equations since zero rows transmit nothing. The full $t$ guess keeps every $p_i$ affine. Sum the quadratic phase including $a\cdot Y$. Addition gives the omitted side-zero equation. Conversely each $x,a,h$ specifies exactly one guess. This argument retains the $j$ completion columns even if their rows propagate nothing.

**Positive moment.** Let $z$ count live zeros of $t$. For fixed $a$, replace the live $A_i$ by independent formal bits in the scan, which can only add prefixes. Only $g$ combinations of $h$ can affect the live tests, so take these as the effective character variables for counting prefixes. At $t_i=1$ there are two branches on the fresh bit. Among zero positions in a processed live suffix of length $d$, let $F_0$ count forced tests and $U$ count $p_i=0$. Each nonforced test drops dimension by one. Thus the formal fiber dimension is $g+F_0$. Each of the $U$ bits is free because its test ignored it and it transmitted zero. Hence $F_0-U\ge-g$. With $\phi=161804/100000$,
\[
 \sum_{\rm prefixes}(2/\phi)^z\phi^{F_0-U}\le2^d,\qquad
 \sum_{\rm prefixes}2^{\sigma z}\le2^{d+p_0g}.
\]
Indeed the multiplier sum at a zero is at most $(2/\phi)\phi$ when forced, and $(2/\phi)(1+1/\phi)$ otherwise. Both are at most two and $\phi^{4000}<2^{2777}$. Summing over $a$ gives exponent $X$ at full depth. All $h$ are still integrated in the phase.

**Negative moment and enumeration.** On unrestricted strings $(a,p_{\rm live})$, the bits of $t$ on either live basis are independent uniform by rank. Write $z_i$ for zeros on $I_i$. We have $z\ge z_0+z_1+z_2$. Cauchy–Schwarz applied to the two weights with exponents $-A\sigma(z_0+2z_i)$, $i=1,2$, gives
\[
 \sum 2^{-A\sigma z}\le
 2^{\ell+f-q}(1+2^{-A\sigma})^{q-r}(1+2^{-2A\sigma})^r\le2^{V_*}.
\]
The geometric mean of the two weights majorizes the summand. No independence **between** bases is used. For $y=507543/10^6$, the integer checks are $y^{1250}2^{1223}>1$, $(1+y)^{10000}<2^{5922}$ and $(1+y^2)^{10000}<2^{3307}$.

If $V_*<Y_*$ use the full scan. Hölder on positive and negative moments with powers $A/(1+A),1/(1+A)$ gives (7). Each feasible prefix extends by choosing a solution and continuing, so this covers all levels. Otherwise $2q+j\le\ell+f$ and $X\ge Y_*$. Set
\[
                     M=\left\lceil (X-Y_*)/((1+A)\sigma)\right\rceil .
\]
For $z<M$ at least one $z_0+2z_i<M$. Enumerate just these patterns on each basis by choosing the two zero counts then their subsets, complete by $j$ bits and recover $t$ by linear algebra. On the second enumeration reject if the first inequality also held. Check the actual live zero count and use the joint guess stream with $2^q$ side-one masks. Per basis even failed patterns are covered by exponent $Y_*+A\sigma M$ by the same weighted binomial product. This avoids a full sweep over an ambient mask cube.

For $z\ge M$ scan, pruning when current zeros plus remaining live count falls short. At live depth $d$ the positive moment bounds surviving exponent by
$d+f+p_0g-\sigma(M-\ell+d)\le X-\sigma M$.
Omit the scan if $M>\ell$, otherwise this last budget covers even the initial $2^f$ calls. Charge attempted children to their parents. Rounding costs at most $A\sigma<1$ in the other stream. This proves (7).

To see (8), remove the displayed savings in (8) from the comparison, replacing $g$ by $f$ and $G$ by $qL_1$. The lines in the minimum have opposite slopes and meet at $q=(\ell+f-j)/2$. At that intersection the budget is
\[
 (1-\theta)(\ell+f)+\theta j+A p_0 f/(1+A),\qquad
 \theta=(1-L_1)/(2(1+A))\ge\epsilon.
\]
If $j\le\ell+f$ weaken $\theta$ to $\epsilon$. Otherwise use $V_*$ at $q=0$ as upper bound for the minimum, also covered by the weakened expression. Use $j\le b$ and $1-\epsilon+16p_0/21<\nu$. The older no-test clock remains available by taking the better bound on each instance.

### 3.3 · Dispatch for arbitrary programs

The two copies have the same operand masks, with arbitrary extra constants in copy one. This includes translations after any common affine substitution in the seed. Allow different trace readouts and arbitrary raw affine phase. Let $d=z^0+z^1$. Operand differences at a gate are constants plus rows on earlier $d$. Use the following exposure from 25A, restated to track exactly which bill is multiplied by the new bound.

Maintain fresh tested rows $R$, answers $w=Rd$, and the inactive positions $I$ where both differences vanished. The known span includes the unit vectors of $I$. At quotient rank below two put a known row first by swapping or using $UV=(U+V+1)V$ in both copies. Test the first difference. On success (one) leave the second unread. Otherwise test the second and swap on success. Two failures record inactivity. A known test uses combination, a fresh one branches and appends a row. Use deterministic choices. Let $f=|R|$, $u=|I|$. Count in $b$ each active gate with both rows known by the end of its local tests.

For accounting, append a fair $d_i$ when active and zero when inactive. Conditional on each history the processed prefix is uniform on the fresh tests and inactive zeros. This follows by conditioning successively on affine slices. An inactive unit is independent of earlier tests by strict order. Thus each history has mass $2^{-f}$ and final dimension $s-f-u$. Every true input follows one history, without any uniformity hypothesis about its true trace.

* **Fixed differences.** Enumerate this flat. With $z^1=z^0+d$, at an active gate with operands $U,V$ in copy zero and fixed differences $\alpha,\beta$, impose
\[
 d_i=\beta U+\alpha V+\alpha\beta,\qquad
 z_i^0=d_i U\ \text{if }\alpha=1,\quad z_i^0=d_i V\ \text{otherwise}.
\]
Expansion and multiplication of the first identity by the indicated operand give equivalence to both products. The inactive equations are the only remaining products. The cyclic counter gives $H=s-f-\delta u$, $\delta=1-\gamma_c=1779/20000$.
* **Reverse masks.** Introduce $f$ raw bits $y$ for $Rz^0$. Use $y,y+w$ and previous inactive values to replace known rows on both sides, including the second whenever known. All active first rows are now raw after earlier inactive substitutions and flip by one. At each inactive gate pin one of its now equal raw operands in the two copies, substituting that bit times the other operand. For every pin branch impose its affine equations on raw coordinates and $y$ with full multiplicity. For active gates retain the oriented second row when unknown, substituting the earlier inactive values. Impose exactly $Rz^0=y,\ R(z^0+z^1)=w$, moving inactive columns to the raw right side in the first and canceling them in the second. This is (6) on $s-u$ gates with at least $b$ zero rows. All replaced values agree on any solution by these checks, so the two original triangular recurrences and the tests hold. Conversely the true trace supplies unique $y$ and pins. The cost including all pins is bounded by
\[
                L=u+(1-\epsilon)(s-u)+\nu f-\lambda b .
\]
One may use the actual smaller bills (7) on the pin branches. All masks needed to bound (7) for this substitution pattern are independent of pin values, since the removed inactive values are raw. The uniform bill above is enough for the following proof.

Choose the cheaper certified route per history. Put $\mu=6193/10^6$. The sum of costs, using $\min(H,L)\le(1-\mu)H+\mu L$, is bounded up to polynomial overhead by
\[
 2^{(1-\epsilon\mu)s}\mathbb E[B^f Z^u T^b],\quad
 B=2^{(1+\nu)\mu},\quad Z=2^{-\delta+(\delta+\epsilon)\mu},\quad T=2^{-\lambda\mu}.
\]
At rank zero the multiplier is at most one. At rank one a known success costs at most one and a known failure at most $B(1+Z)/2$ in expectation. At rank two the bound is $B/2+B^2(T+Z)/4$. The first success costs one fresh row. A second success after a failure costs two and necessarily adds one zero propagation row. Integer certificates, comparing exponents and then raising to the indicated denominators, are
\[
 B<2^{71/4622}<10107046/10^7,\qquad
 Z<2^{-265/3008}<9407620/10^7,\qquad
 T<2^{-25/4471}<9961318/10^7 .
\]
Both nontrivial bounds are below one even on those upper estimates. Induction gives expectation at most one. Both bills are nonnegative, covering each leaf, and every internal node lies on a leaf path. The empty program is an affine sum. Thus for **all** $s\ge0$ the exact exponent is at most
\[
          \gamma s,\qquad \gamma=1-\epsilon\mu
            =999699348429/10^{12}<19993991891/20000000000.           \tag{9}
\]
All algorithmic comparisons can use rationals. Enumeration can stream depth first with polynomial matrices and dyadic normalization. Local expansions have bounded-size coefficients, depth is polynomial and common dyadic denominators and sums of exponentially many contributions have polynomial bit length. The finite probe materializes small diagnostic sets.

**Transfer.** In [25A §3](../seam_25a_general_fanout_mc_paired_capp_and_aggregate_pcp/SEAM_REPORT.md) keep the same canonical word and replace just the translated counter. The allowed constant is now
\[
             0\le c<10^{12}/999699348429,\qquad
             10^{12}/999699348429>1.00030074 .
\]
For clarity the external inputs there are the unary nondeterministic hierarchy and simulation in [Williams, Theorems 2.1–2.2](https://people.csail.mit.edu/rrw/improved-algs-lbs2.pdf#page=8) and the projected proof in [Ben-Sasson and Viola, Theorem 1.1](https://eccc.weizmann.ac.il/report/2014/017/download/#page=3). Fix the unary language in time $2^m$ outside nondeterministic time $2^{m-\lceil\log m\rceil}$, adjusting small lengths. The smaller clock at $m+1$ is $o(2^m)$. The projected verifier on the computation with guessed choices has $m+O(\log m)$ seed and proof index bits, polynomially many projected reads, a polynomial-size 3-CNF decoder, perfect completeness and soundness at most $1/2$ for large lengths.

Here is the needed compilation. Route each literal occurrence along separate tagged copies from a seed to the proof address by single-coordinate overwrites. Permute one representative per used seed coordinate into place by swaps through a zero scratch bit, fill repeats, constants and complements and restore scratch. Include identity transitions as needed. Charge disagreement per transition, pinning at most two seed bits to make each piece a translation with its actual probability. Honest values read the proof after the remaining overwrites, consistent at collisions. For literal falsities $u,v,w$ at the start and auxiliary $z$ per seed and clause charge $uv-2uz-2vz+3z+zw$. The part before $zw$ equals $3z,z,1-z$ at $u+v=0,1,2$. The charge dominates $uvw$ with equality at $z=uv$. Convert via $2ab=a+b-(a\oplus b)$. Each rejected seed pays at least one for routing or clauses, while honest YES pays zero.

Use recognizable increasing padded widths $N=m+O(\log m)$, the lexicographically first perfect proof and honest auxiliaries on YES and zero elsewhere. Expanding the formula and NP prefix search on it put this single word in $\mathsf E^{\mathsf{NP}}$. An eventual $\lfloor cN\rfloor$ bound would allow guessing a program and checking the signed score below $1/4$ on every guess in time $2^{(1-\Omega_c(1))N}$ up to polynomial factors, contradicting the hierarchy after finite exceptions. Use rational enlargement for real $c$. This improves the algorithmic route to exclusion, while the external unrestricted structural exclusion already has a larger coefficient.

## 4 · Additive counting with different easy endpoints in different bins

### 4.1 · An exact interval for a marginal transcript

For a nonzero translation on a full cube choose an affine transversal, for instance fix a coordinate toggled by the translation. Each unordered pair occurs once and disagreement is unchanged. A zero translation is trivial. The following histogram calculation also works for two arbitrary parametrized sides with common uniform seed.

Write $F_0,F_1$ for the endpoint bits. Choose a common $d$-bit label $U$ and optional masks $H_0,H_1$ whose XOR is a known efficiently computable function $\tau(U)$. The mask relation must be justified, for example by construction with the same mask on both sides. One can dispense with the relation by including the mask difference as another label bit. Let $V_i=F_i+H_i$. Suppose each side can compute $(V_i,U)$ as affine readouts from a program with at most $s+k$ products. Allow different programs on the same seed, with the same label, checked by construction. The bounds include all costs of forming the masks and labels.

In each bin let $M$ be its size and $a,b$ the numbers of ones of $V_0,V_1$. Replace $b$ by $M-b$ if $\tau=1$. The sharp interval for the number of disagreements is
\[
 [\,|a-b|,\ \min(a+b,2M-a-b)\,],\qquad
  \text{half-width}=\min(a,M-a,b,M-b).                            \tag{10}
\]
The overlap of one sets can be any integer from $\max(0,a+b-M)$ to $\min(a,b)$. This gives exactly the counts in the interval in steps of two. Every bin can be filled independently given only these marginals. On an affine transversal the two endpoint tables are disjoint and may be set arbitrarily for this information bound. For restricted programs additional information could narrow the interval.

Sum midpoints and half-widths and divide by total seed count. Accept the estimate at any tolerance at least the resulting radius. In each bin **only one** endpoint needs to be predictable, and the easy side can switch. For example on four representative points with labels $0,0,1,1$ take endpoints $0001$ and $0100$ in that order, without masks. Both individual label predictors have error $1/4$, yet the radius is zero and disagreement $1/2$. A common label with a bit identifying which endpoint is forced and arbitrary behavior on the other endpoint gives the same phenomenon at all scales. A common high-complexity summand shared by the two sides may be removed within the stated readout budget even if it destroys ordinary prediction.

Compute for each side the $2^d$ characters of $U$ with and without the $V_i$ sign using §3.1. Inverse Walsh transformation by $d$ stages of pairwise sums and differences, divided by $2^d$, gives the ordinary and signed histograms by orthogonality. Half their difference gives the one counts. With table space the exponent is $\gamma_1(s+k)+d$. Streaming one bin at a time by character expansion costs $\gamma_1(s+k)+2d$ and polynomial space. For $k\le s/10,\ d\le s/25$ the latter is below $0.981s$ for $s>0$. Both are deterministic. One may try a polynomial list and fall back to (9) on failure.

### 4.2 · Even optimized nonlinear labels can lose essentially everything

Put $Q(u,v)=u\cdot v$ on $2b$ bits. For a program of at most $k$ products on these bits, take **any** affine readouts $H,U_1,\ldots,U_d$ on its raw and trace coordinates and any decoder $P$ on $d$ bits. Then
\[
  \left|\mathbb E(-1)^{Q+H+P(U)}\right|
            \le\min(1,2^{k+d/2-b}).                              \tag{11}
\]
The normalized Walsh coefficients of $(-1)^Q$ at $(a,c)$ equal $2^{-b}(-1)^{a\cdot c}$ by summing over $v$. A flat indicator has Walsh absolute sum one if nonempty, by expanding independent defining tests. Thus the absolute unnormalized-by-the-flat contribution (expectation on the whole cube with that indicator) against any affine sign is at most $2^{-b}$. Partition into at most $2^k$ flats by branching on one now-affine operand per product. On each flat $H,U$ are affine. Expand the sign of $P$ in Walsh characters. Its coefficient absolute sum is at most $2^{d/2}$ by Cauchy–Schwarz and Parseval, the latter following by character orthogonality. Summing proves (11). The proof allows adaptive choices of affine cuts on the branches and separate decoders there.

For even $d=2j$ and $k+j\le b$ equality holds. Compute the first $k$ inner-product terms for $H$, reveal the next $j$ coordinate pairs and decode their inner product. The remaining sign has mean $2^{k+j-b}$. With enough terms and labels the prediction can be exact.

Now take $F(u,v,t)=Q(u,v)+ct$ with translation toggling $t$, $c=0$ or $1$, $s=b$. On either endpoint allow any separately designed $k$-product observation program as in (11), with the common label and appropriate masks. Maximizing the correlation over decoders chooses the majority in each bin. Thus each endpoint's mean absolute conditional sign is at most $\rho=\min(1,2^{k+d/2-b})$. Complementing by a label function changes no magnitude. The radius in (10) is half of one minus the expectation of the **maximum** of the two magnitudes, hence at least $(1-2\rho)/2$, or $(1-\rho)/2$ when the magnitudes coincide. The latter is attained by the equality construction with shared observations. For $k+d/2\le b-\omega(1)$ even optimizing over observation programs cannot yield a fixed radius below $1/2$ eventually in this model. The same unmasked prediction obstruction applies to the prefix labels of 25A, by taking the first $k$ products as the observation program.

The bound on $k$ in this negative result applies to the computation of **the observations and masks**, excluding the target itself. A mask obtained from the whole target trace at no extra evaluation cost need not have low standalone complexity. In fact the displayed instance is easy by canceling $Q$. This is an information barrier for the stated certificates, no lower bound against a general description-aware additive counter.

## 5 · Global signed verification by two lists of margins

### 5.1 · Model and projection

Use the hierarchy language of §3.3 and the language-specific black-box model of 25A §5. There are polynomially many guessed bits, polynomial-time processing, polynomially many possibly adaptive scalar requests and a freely existential word $V$ of signs on $\mathbb F_2^N$, $N=m+O(\log m)$. Each request is a polynomial list of rational signed affine pair, unary, point and constant terms of polynomial bit complexity, summed **before** being returned. Seed widths may be any polynomial. Soundness is against all words. For a pair $Ax+a,Bx+b$ write $h=\dim(\mathrm{row}\,A\cap\mathrm{row}\,B)$ and $h_*$ for the maximum, taken as zero without pairs. No assumption on overlap, local penalty decompositions or interaction degree will be used.

After symmetrizing the two orientations write a scalar as
\[
                        c+L^T V+V^T M V,\quad M=M^T .              \tag{12}
\]
All entries are sums of polynomially many weighted affine-image indicators in one or two address variables. Indeed an affine image has mass reciprocal to its cardinality on each point even for singular seeds. Constants and loops can be retained for now.

Choose two independent direction spaces $U,W$ in the address cube, meaning $U\cap W=0$, both of positive dimension. A coset of $U+W$ is a grid after choosing a complement. Write the two varying indices as $i\in U,j\in W$. Record all sums over $j$ at fixed $i$ and over $i$ at fixed $j$, in every grid. Let $P_U,P_W$ average over the respective translations. These commuting symmetric idempotents have product $P_{U+W}$. Write
\[
            P=P_U+P_W-P_{U+W},\qquad I-P=(I-P_U)(I-P_W).
\]
This is the orthogonal projection onto functions of the form row contribution plus column contribution separately in each grid. It gives row mean plus column mean minus grid mean. Equality of $PV$ is equivalent to equality of all recorded margins.

**Exact characterization on the sign cube.** Choose any nonzero $u\in U,w\in W$. Keep the off-diagonal entries of $M$, replacing the diagonal to obtain $A$ by
\[
                  A_{xx}=M_{x+u,x}+M_{x+w,x}-M_{x+u+w,x}.          \tag{13}
\]
Add $\operatorname{tr}(M-A)$ to $c$ since $V_x^2=1$. Then (12) is constant on each margin fiber of all sign words **if and only if**
\[
                            PL=L,\qquad PA=A .                     \tag{14}
\]
In particular these are conditions on the globally summed coefficients. Testing each original term separately can give a different answer.

Sufficiency follows by symmetry, $A=PAP$. For necessity choose any two distinct rows and two distinct columns of one grid. Put alternating signs on this rectangle and compare with the opposite alternating signs, keeping all exterior signs arbitrary. Margins agree. Internal products are unchanged. The difference divided by two is the alternating sum of the four $L$ values plus twice the sum, against exterior signs $V_y$, of the alternating sums of column $M_{\cdot y}$ on the rectangle. Vanishing for all exterior signs forces every coefficient and the constant to vanish, by averaging and multiplying by single signs. All rectangular differences of $L$ are zero, implying additivity by fixing a base row and column. For column $y$, all differences on rectangles avoiding $y$ vanish. In the grid containing $y$ take as base a row and column different from those of $y$. For any other cell the rectangle to this base avoids $y$ or the cell is on a base line. Hence all observed entries have an additive representation, uniquely filling the missing corner by (13). This includes two-by-two grids. Thus every completed column is additive, including on all other grids where every rectangle avoids the column index. The grid criterion also has a Fourier formulation. A vector lies in the projected space precisely when its address frequencies belong to $U^\perp\cup W^\perp$, because each averaging operator keeps just its annihilator. For the symmetric matrix this restriction applies separately in both address indices after completion.

**Polynomial-time testing.** Averaging any affine-image indicator over a translation subspace gives another weighted affine-image indicator. The weight on the enlarged image is the old weight times the ratio of old to new cardinality, by uniform fibers. Pullbacks under affine substitutions such as (13) give affine systems, possibly empty. Traces can be summed by restricting to the diagonal. The squared Euclidean or Frobenius norm of any such signed list is computable by expanding all pairs of terms and counting intersection sizes by elimination. Zero norm tests (14) exactly. Polynomial bit complexity follows by using common denominators of the polynomial lists and powers of two of polynomial exponent. No dense matrix is formed.

### 5.2 · Exact simulation in nearly linear time in the two margin lists

Let $a=|U|$, $b=|W|$. A grid's sign margins are realizable if the corresponding plus counts, obtained by adding line length and halving, are integers in range, have equal totals, and in decreasing row order satisfy
\[
             \sum_{i\le k} r_i\le\sum_j\min(k,c_j)
                      \qquad(1\le k\le a).                       \tag{15}
\]
Necessity is immediate. To see sufficiency send source capacities $r_i$ to row vertices, unit capacities from every row to every column, and capacities $c_j$ from columns to sink. For a cut with $k$ source-side rows the best choice of side per column costs $\min(k,c_j)$ plus the fixed cost of excluded rows. Thus every cut has capacity at least the total. Starting from zero, augment along residual paths by an integral bottleneck until no path remains. The reachable side then gives a cut of capacity the flow, since all forward edges across it are saturated and all reverse-crossing original edges empty. This proves existence of an integral filling. The simulation only checks (15). Sort the row and column counts, then use prefix sums and a moving pointer through columns for the right sides. This takes polynomial overhead per listed line even on tapes.

Realizing a dense word explicitly would waste the savings. Instead make a sparse **signed integer** vector $Z$ with the same margins. Put each nonfirst row sum in its first column, each nonfirst column sum in its first row, and the unique remaining value at the first corner. Consistency follows from equal totals. There are at most $a+b-1$ entries per grid of bit length $O(N+1)$. By (14) evaluation of the completed expression on $Z$ gives exactly the value on every realizing word. It is essential to use the completed diagonal and adjusted constant, since generally $Z_x^2\ne1$.

To evaluate any signed list on a sparse vector of support size $S$, process unary terms by membership. For a pair, complete a basis of the common row space to separate row bases. Their union counting the common basis once is independent. Each endpoint determines its common $h$-bit label by an affine formula, and conditional on the label the two endpoints are independently uniform on the respective fibers of sizes $2^{d_A-h},2^{d_B-h}$ for image dimensions $d_A,d_B$. Filter the support to each image, group the signed values by label and dot the two lists of sums on matching labels. Multiply by $2^{h-d_A-d_B}$. This handles intersecting images and loops. For an arbitrary joint affine indicator use uniform parametrization of its joint image and multiply by its cardinality. Thus cost is $\mathrm{poly}(m)(1+S)$, **without** an extra $2^h$ factor. Missing labels give zero. All joins, grouping and sorting use polynomial-bit keys and sequential passes.

**Hierarchy consequence.** For some sufficiently large fixed $B$, on infinitely many YES lengths every accepting path has the following property. For every disjoint pair of direction spaces of dimensions at least $B\lceil\log m\rceil$, at least one scalar fails (14). Indeed, otherwise guess the entire proposed transcript and common spaces on one favorable path per large YES length. Reproduce the deterministic computation from the answers, verify (14) for its requests, guess and check one common list of margins and evaluate all scalars. By (15) a single word realizes the entire transcript, so adaptivity is sound. Conversely a favorable word supplies all guesses. The cost is
\[
                  \mathrm{poly}(m)(1+2^N/a+2^N/b).
\]
Choose $B$ after bounding the polynomial and the address padding. This fits the forbidden clock of §3.3. Hardwiring finite exceptions is allowed. The algorithm may cap its time and reject on overflow. This conclusion requires no universal copying promise at a fixed length.

The same proof allows a separate polynomial list of terms supported entirely on a small enumerated dictionary, for example point reads. Shrink the two spaces to equal dimension $B\lceil\log m\rceil$ first, preserving additivity. Guess the entire grid of every dictionary point instead of its margins, sorting grid indices to avoid duplication. For a dictionary of at most $2^m/m^{B'}$ points enumerable with polynomial overhead per point, $B'$ sufficiently larger than $2B$ and all overheads, this fits the clock. Use the actual word on these grids and the sparse vector elsewhere. For this extension the remaining whole expression must satisfy (14), and each separated term must be computably supported as claimed, for instance by explicit enumeration of both of its images under the cap.

This gives a new obstruction even at unbounded overlap. For example, collect all unary means on both levels of each coordinate bit of the address. Their joint labels separate every address and each address has $N$ memberships. Products of any two of these means are independent affine pairs of shared rank zero. Arbitrary signed quadratic combinations and adaptive processing of these statistics fit the grid test by splitting the coordinates into two halves. At $N=m$ there are $2^m$ joint cells, yet the two margin lists suffice. More generally, suppose the affine forms determining membership and conditional labels at all endpoints can be partitioned by endpoint into two groups of joint ranks $\le N-B\lceil\log m\rceil$ each, and their kernels contain disjoint subspaces of the required dimensions. Each conditional image indicator then depends on only one group, so all products of conditional means pass (14) with their natural matrix diagonals. Such subspaces exist automatically if both deficiencies are at least $2B\lceil\log m\rceil$, by extending outside the first chosen space. The signed test (14) acts on the sum. For example write $a,c$ for Walsh coefficients of the word at an allowed and a forbidden frequency respectively. Each is a signed combination of two affine means. The scalar $(a+c)^2+(a-c)^2-2c^2=2a^2$ is computable using independent pairs. Its forbidden components disappear only after combination.

### 5.3 · Quantitative version and failure of a shared-rank-only shortcut

For a scalar with a promised additive robustness tolerance $\tau$, complete as in (13), then replace $L,A$ by $PL,PAP$ keeping the **same adjusted constant**. Put $n_0=2^N$. For every sign word the squared error is at most
\[
             2n_0\|L-PL\|_2^2+2n_0^2\|A-PAP\|_F^2 .                \tag{16}
\]
Use Cauchy–Schwarz with $V$ and $VV^T$ and $(a+b)^2\le2(a^2+b^2)$. These rational tests and the projected expressions are computable by the affine-list operations above. The projected score is exact on the sparse representative for the projected coefficients. If (16) is at most $\tau^2$, use the projected scalar in the simulation. For adaptive use require rejection on NO inputs for every guess and word even under the indicated per-answer perturbations. For completeness require a guess and word on YES inputs that accept under all such perturbations, with one common qualifying grid for all requests along those perturbed paths on the lengths to be simulated. For a nonadaptive score test it suffices to have a fixed threshold separated from each promised side by more than the aggregate error. No approximation of an arbitrary exact branch comparison is implicit.

There are hard limits to inferring (14) or (16) from $h_*$ alone.

* Take all nonzero address masks $w$ of weight one or two and the scalar with linear coefficients $L(x)=2^{-N}\sum_w(-1)^{w\cdot x}$. Each contribution uses two half-space means with weights $\pm1/2$. Thus $h_*=0$ with unaries. For any nonzero directions $u\in U,v\in W$, one of these masks pairs to one with both. Use a shared support coordinate if present, otherwise one from each support. Consequently there is a missing frequency for every such grid. On the sign word equal to that character the score is one and the projection gives zero. Its negative has identical (zero) margins and score minus one. No statistic of those margins has uniform error below one. The coefficients have polynomial total query weight. This kills a general two-margin compression even with an inverse-polynomial tolerance after normalizing the weights.
* Even unaries and negative outer weights on squares can be avoided in the obstruction. For $N\ge7$ take the sum of squared normalized Walsh coefficients of the word on those weight-one and weight-two masks. Expand each square by independent samples on the two half-spaces, using signed pair terms, all with $h=0$. The score is globally nonnegative. There are $2^{N-2}>N(N+1)/2$ masks pairing to one with both chosen directions, since they are independent. The inequality holds at seven and persists by doubling. One such mask lies outside the list and one inside. Both character words have zero margins. Orthogonality gives scores zero and one, excluding uniform margin error below $1/2$. This global nonnegativity makes no assertion of a local decomposition into nonnegative penalties on unrestricted slot cubes.
* More broadly exact existential verification by unaries alone can certify $\#\mathrm{SAT}(\Phi)\ge K$ for a polynomial-size CNF on $N$ bits. Require at least $K$ ones in a bit word and zero ones in every clause's falsifying subcube, ignoring empty subcubes. Each count is a scaled affine mean. Its support is then a subset of satisfying assignments, and any such subset works. This is an embedding of threshold counting in the transcript model. It is neither a hierarchy-language construction nor a time lower bound. The exact cardinality comparison may be sensitive to a single address.

For the construction target, conditioning on the common label gives the inherited evaluation exponent $h+\gamma_1 s$ on a circuit guess by summing the two conditional single means over labels. Under the remaining cost and canonical-word hypotheses of §3.3, $h_*\le0.17m$ would allow $c<0.83/\gamma_1$ with endpoint above $1.01$. The promise $h_*=o(m)$ would allow every fixed $c<1/\gamma_1$ with endpoint above $1.22$. These are implications only. Any successful construction in the exact black-box model must evade **every** common grid in §5.2 on the hard paths. Full joint rank, negative coefficients and high overlap alone do not show this evasion. Conversely the weight-two example evades every grid but supplies no proof of the hard unary language. A trusted constraint on the word or its description can invalidate independent grid filling, as in 25A §6.3.

## 6 · Reproduction and remaining targets

From the worktree root run

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B rhofloor/sketches/blueprints/seam_26a_wide_bypass_mc_propagation_paired_and_global_signed_pcp/probe_seam26a.py)
~~~

The Python 3 standard-library probe checks enabled assertions, warnings as errors, disabled bytecode, niceness at least ten, a $2^{30}$-byte address-space soft limit and exactly one allowed CPU. It uses seed 260426, integers and exact fractions. The Gaussian, affine, exposure and mask code adapts the [25A probe](../seam_25a_general_fanout_mc_paired_capp_and_aggregate_pcp/probe_seam25a.py). Small reference tables, character sweeps and simultaneous evaluation of competing methods are audit costs. The probe uses a direct dual oracle with a primal cross-check for the inherited cyclic primitive. It does not benchmark its optimized implementation.

| Component | Pinned finite audit |
|---|---|
| Structural | 723 restrictions in the first group, then controlled chains, balanced blocks and even subtrees. Checks the equation count and actual degrees via squarefree transforms. |
| Degree obstruction | Exact quadratic distributions through dimension five, orthogonal column recurrences through 35 columns, shear and multiplication tests, exact fixed-first-operand masses including affine shifts, filtered rank increments, graph and block union exponents, parity tests. |
| Counting | Local identities, dyadic normalizations, integer powers, 400 independent cyclic trials, 1,100 raw-first comparisons and 1,048 full joint sweeps. All four-position triangular patterns for the prefix test, plus 315 separate basis-exchange moment tests. |
| Unrestricted | Empty case, 4,096 one-gate, 16,384 two-gate and 1,100 additional descriptions including translations. Both routes compared at each history for all 21,581 descriptions, and 900 further tests of intermediate mass and potential. |
| Additive | All bin margins through size eight, 240 joint histogram checks and bent examples through five coordinate pairs including equality in (11). |
| Signed verification | Exhaustive margin realizability for $2\times2,2\times3,3\times3,3\times4$. Every sign word on eight addresses for 95 scores, with 47 invariant and 48 sensitive. Also 300 affine pair trials, signed-list norms, global cancellation, rank-zero escapes and threshold embeddings. |

The pinned run exited zero. The finite tests support the algebra and check the stated examples. The asymptotic arguments, external theorems and unrestricted open cases are separate from those comparisons.

**Remaining targets.** A general structural improvement still needs to exploit less than simultaneous low degree, or to exclude the dense countermodels for the target output. The new mask savings can vanish with the incidence parameters. The additive interval can remain wide despite easy correlations. A global language-specific low-intersection construction must defeat all common grids, and the signed examples show that this evasion alone need not be hard. No unrestricted structural coefficient above $3/2$, superlinear bound, faster general deterministic additive clock than (9), or impossibility for all globally signed low-$h_*$ verifiers follows here.
