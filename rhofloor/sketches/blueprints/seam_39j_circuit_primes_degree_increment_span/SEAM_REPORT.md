# Seam 39J · Circuit primes and degree increments in one wire span

Stage 1, Core 3. All the bounds below allow free affine operations, unrestricted depth, fan-out and cancellation. These are paper proofs with finite checks in [probe_seam39j.py](probe_seam39j.py). No asymptotic superlinear lower bound for an explicit scalar problem in P or NP follows.

## Results

* **A degree interval can force extra wires even when its endpoints are already paid.** Disjoint intervals give an integer lower bound. On a six-output example it gives the exact cost 8 where the best single Track 61 tail gives 7.
* **There is a ceiling on this method.** For every feasible nonlinear output profile of rank $r$ and maximum degree $D$, the least possible MC among maps with that profile is $\Theta(r+D)$, uniformly in the input width. This includes arbitrarily many outputs. Even retaining all leading forms of the output space and the entire common vanishing ideal can identify a linear-cost example with an exponentially hard one.
* **A conditional meaning of indecomposability survives.** Restrict the shared span to the common zero set. For a complete vanishing ideal the minimum number of extra dimensions is exactly the length of a lift satisfying the separating product tests in §5. For the ideal of all monomials of degree at least three, the exact asymptotic cost is $2^n-1-n-\binom n2+\Theta(\log n)$. A polynomial-time family of only $O(\log n)$ homogeneous cubic outputs has an optimal overhead of $\Theta(\log n)$ gates **above** nonlinear output rank.
* **A sharp factor of two.** Counting the identities needed to cover all outside points as well gives a lower bound within a factor of two of the least MC over lists with prescribed zeros and rank. For any nonaffine scalar $f$ choose a sign whose zero set $Z$ affinely spans the cube. The same invariant satisfies $B_1(Z)\le\mathrm{MC}(f)\le2B_1(Z)-1$, sharp on disjoint pairs.
* **Track 84 improvement.** The full degree profile of the broken-cycle inverse gives $2m-\lceil m/t\rceil-1$ for $2\le t<m$. At 127 input bits this raises the inverse and clean floor from 105 to **116**. The implementation that leaves one garbage bit still uses 72 Toffolis. These numbers are bounds on different tasks.

The starting question and presentation-change test are in [HISTORY, Part 5 §7](../../../../HISTORY.md#L776) and [the earlier circuit-prime discussion](../../../../HISTORY.md#L552). The six rounds below distinguish information about a particular circuit from information determined by its required outputs.

## 1. Count the actual increments, then attack with cancellation

Work in $R=\mathbb F_2[x_1,\ldots,x_n]/(x_i^2+x_i)$, the functions on the cube. The coefficient of $x^S$ is $\sum_{T\subseteq S}f(1_T)$ because every proper subset occurs an even number of times in the double sum. Write $R_d$ for degree at most $d$, $A=R_1$. This agrees with the difference filtration used in the repository. Each difference drops degree and coordinate differences in the variables of a maximum monomial recover its coefficient.

For a list of outputs $F$, multiplicative complexity $\mathrm{MC}(F)$ is the minimum number of binary AND gates with arbitrary affine wiring and readout. A prefix starts at $W^0=A$ and adjoins $g_i=u_iv_i$ for $u_i,v_i\in W^{i-1}$. Let $W=W^s$ and $U=A+\langle F_j\rangle\subseteq W$. A dependent gate can be erased by affine substitution everywhere later. Thus $\dim W-\dim A\le s$, with equality after all such erasures. Every two-bit truth table has the form $c+au+bv+euv$ by interpolation. Hence each MC lower bound applies to the number of nonlinear gates in a full $B_2$ circuit, and therefore to its total size.

For any $V\supseteq A$ use **intersections** for the increasing chain $V_d=V\cap R_d$. Define, for $d\ge2$,

$$
 h_d(V)=\dim V_d-\dim V_{d-1},\qquad
 c_d(V)=\dim V-\dim V_{d-1}=\sum_{j\ge d}h_j(V).
$$

Set $w_d=h_d(W)$, $h_d=h_d(U)$, $r=\sum h_d$, and $D=\max\{d:h_d>0\}$ for $r>0$. The affine case costs zero. The injection $U_d/U_{d-1}\hookrightarrow W_d/W_{d-1}$ gives $w_d\ge h_d$ separately. Each strict extension adds exactly one unit to one grade, namely the least degree of a representative of its new coset. Indeed the new direction appears in every intersection from that degree onwards. In particular the graded dimensions of $W/U$ with filtration $(W_d+U)/U$ are $w_d-h_d$. This subtracts all already required outputs in the **same** space.

[Track 58, `wildExcessRank`](../../../RhoFloor/Frontier/Track58HybridDegDAndUnrestrictedMC.lean#L53) equals $c_{d+1}(W)$ at cutoff $d\ge1$. In $R/R_d$ all clean products and affines vanish, leaving exactly the image of the wild products. Thus this rank and [Track 61's capacity](../../../RhoFloor/Frontier/Track61WireProducts.lean#L166) are consecutive descriptions of the same filtration. Summing capacities would already charge the last gate of an AND chain at every lower threshold. A single product of all $n$ bits also has $2^n-1$ independent first differences over all nonzero translations. They are differences between one point indicator and every other one. A derivative span cannot simply be priced as available wires.

**Cancellation attack.** Reproduce [Track 61's wild circuit](../../../RhoFloor/Frontier/Track61WildGates.lean). For even $m\ge2$ take $p=x_0y_0$, $Y_i=x_i+\sum_{j=1}^m x_j$, $Z_i=y_i$ for $1\le i\le m$. Append $(p+Y_i)Z_i$ and $(p+\sum Y_i)\sum Z_i$. All $m+1$ new gates have degree three. Their cubic coefficients have rank $m$ with one dependency. Summing the gates cancels the cubics and gives $\sum_{i=1}^m x_i y_i$, since the binary matrix $I+J$ with $J$ all ones squares to $I$. Together with $p$ this gives $(w_2,w_3)=(2,m)$. Counting gates by their raw degrees misplaces one direction. Full projection to each isolated homogeneous layer can also overcount, since one vector can have many nonzero parts.

**Transport attack.** In [Track 58's boundary file](../../../RhoFloor/Frontier/Track58BoundaryCertsAndTeleportation.lean#L50) choose disjoint pairs of zeros $p_j,q_j$ of $f$, with point indicators $\delta$ and indices $0\le j<k$. Put $s_j=f+\sum_{i\ge j}\delta_{p_i}$ and $b_j=1+\delta_{p_j}+\delta_{q_j}$. Pointwise $s_j b_j=s_{j+1}$, absorbed by both operands. For nonzero $f$, evaluation at $q_j,p_j$ and a support point proves $1,s_j,b_j$ independent. If $A+\langle f\rangle$ retains full dimension $\dim A+1$ off the pairs, each new state is outside the prior span of $A$, all masks and states through $j$. Off the pairs an expression would have zero affine part and state coefficient sum one. Its difference between $p_j,q_j$ would then be one, whereas the new state has difference zero. Two zeros alone do not ensure strictness. With one pair and $f=b_0$ the result is already present.

The initial span still has to be built. The mask has degree $n-1$ for $n\ge 2$ by the coefficient formula on a coordinate separating the points. For one pair and even weight $f$, $s_0$ has odd weight and degree $n$. A prefix of length at most $n-1-k$ cannot supply the start for $k\ge2$ or for $k=1$ and even weight, by the degree bound proved below. This recovers the precise hypotheses of [Track 61's transport exclusion](../../../RhoFloor/Frontier/Track61Teleportation.lean#L92). No unconditional exclusion for one pair and odd weight is used.

## 2. Charge missing grades between two cuts

**Product peeling.** For a subspace $B$ containing one let $B^j$ span products of at most $j$ members. If $z=uv$ with $u,v\in B$, then $(B+\langle z\rangle)^j\subseteq B^{j+1}$ for $j\ge1$. Expand and use $z^k=z$ for $k>0$. Thus after $p$ gates from $B$, products of $j$ available signals lie in $B^{j+p}$. From $A$ this gives degree at most $j+p$, including degree at most $p+1$ for a single wire. This is the mechanism of [Track 61, `peel_products`](../../../RhoFloor/Frontier/Track61WireProducts.lean#L101). In particular the first $d-2$ gates are below degree $d$, so $c_d(W)\le\max(0,s+2-d)$.

**Interval theorem.** For $1\le a<b\le D$,

$$
 \sum_{a<i<b} w_i\ \ge\ \left\lceil b/a\right\rceil-2 .
 \tag{1}
$$

Stop just before the first raw product of degree at least $b$. Such a gate exists since $U$ reaches $D$. Give this entire prefix the larger starting space $B=W\cap R_a$, including any low directions learned later. Replay the earlier gates in order, erasing dependencies relative to this new start. All resulting directions lie in $W\cap R_{b-1}$, so the number $p$ retained is at most the left side. The crossing gate lies in $B^{p+2}$ by peeling. Its degree is at most $a(p+2)$, proving (1). Granting low functions early is safe here because the argument only upper bounds reachable degree. No degree-ordered realization of $W$ is assumed.

For an interval of integer grades $I=\{a+1,\dots,b-1\}$ put
$L(I)=(\lceil b/a\rceil-2-\sum_{i\in I}h_i)_+$.
Then

$$
 \boxed{\mathrm{MC}(F)\ \ge\ r+\max_{\text{pairwise disjoint }I}\sum_I L(I).}
 \tag{2}
$$

Each deficit uses only slack $w_i-h_i$ inside that interval. The maximum is the **exact** least total nonnegative integer slack satisfying just these interval constraints. Let $P_j$ be the optimum disjoint sum ending at grades at most $j$, with $P_1=0$. Either skip $j$ or use a last interval ending there, giving
$P_j=\max(P_{j-1},\max_{a<j}(P_a+L(\{a+1,\dots,j\})))$ for $j\le D-1$. Thus $P_j-P_{j-1}$ is feasible slack at grade $j$ and telescopes to the optimum. The case $a=1$ recovers the single-tail tests. Filling every grade $2,\ldots,D-1$ with one extra direction satisfies (1), limiting (2) to $r+D-2$.

**Strict gain and sharp instance.** Take independent variables $a,b,y_i,z_i$ for $1\le i\le5$. Form $p=ab$, $g_i=(p+y_i)z_i$, and output the five $g_i$ and $g_1g_2g_3$. Products of the first two and then three $g_i$ have degrees 5 and 7. The terms with exactly one $p$ and all other $y$'s attain the respective maxima and are distinct. So $h_3=5,h_7=1$. The best nonempty tail gives 7. Intervals $(1,3)$ and $(3,7)$ each require one more direction, giving 8, attained by the displayed circuit with extras in grades 2 and 5. Splitting $p$ into five private computations would give a false lower bound.

## 3. Attack the entire numerical profile

**Profile realization theorem.** For every feasible $h$ of positive rank on $n$ bits, the minimum MC over all target spaces with that profile is $\Theta(r+D)$. The constants are absolute. The lower bound follows from $\max(r,D-1)$. For the upper bound it suffices to select distinct squarefree monomials in each requested degree. We may first reduce the working width to $\min(n,D+r)$, since if this is $D+r$ there are at least $r$ subsets of every size $2\le d\le D$. Denote the reduced width by $N$.

Precompute all prefix and suffix products in one variable order for at most $2N$ gates. For each $2\le d<N$ there are $N$ distinct size-$d$ products available at one further gate each. Use the first $i$ and last $d-i$ positions for $0\le i\le d$, and also the first $d-1$ followed by any one further position. Exactly two sets overlap between these lists. Degree $N$ itself is ready. This covers $h_d\le N$ at all degrees simultaneously.

For $N<h_d\le\binom Nd/2$, take further orders just for that layer. A uniformly permuted list of $N$ candidates has each member uniform on the layer. Until done, a random order gives at least $N/2$ fresh candidates in expectation, so some deterministic order does at least as well. Use at most $\lceil 2h_d/N\rceil$ orders, truncating the last one. This costs $O(h_d)$.

For completeness, a dense layer costs $O(\binom Nd)$ in full. Put $k=\min(d,N-d)$. The cases $k<2$ were already supplied. For $2\le k\le N/3$ compute on a balanced binary tree of variable sets, retaining all products of subsets with at most $k$ chosen positions if $d=k$, or at most $k$ omitted positions otherwise. The child products required are retained, so each parent uses at most $S(v,k)=\sum_{i=0}^k\binom vi$ gates on $v$ variables. For $v\ge4$ and balanced child sizes $u,w$ the sum $S(u,k)+S(w,k)$ is at most $4S(v,k)/5$. At $k=2$ this reduces to $6+v+\binom v2\le5uw$ by substitution of the two rounded halves. For each higher term the fraction of subsets confined to one child is at most the fraction for pairs, at most $1/2$. Stopping at $v\le3$ with constant work gives total $O(S(N,k))=O(\binom Nk)$ by the geometric ratio of successive lower terms. For $k>N/3$ just precompute all products on each half and join. This fits because $\binom Nk\ge\binom N{\lfloor N/3\rfloor}\ge3^{\lfloor N/3\rfloor}$ by choosing one point per disjoint triple, which dominates $2^{\lceil N/2\rceil}$ up to an absolute factor. The dense layer cost is $O(h_d)$. Summing proves the theorem.

Thus no sound lower bound determined solely by $(n,h)$ can exceed $O(r+D)$ even if it solves *all* realizability constraints on the intermediate grades. The scalar case is exactly $D-1$ by a monomial. For $r=O(n)$ this rules out superlinear growth by this information alone. The conclusion pertains to MC and its transfer to $B_2$. The monomial realizations themselves use only binary ANDs.

## 4. Replace absolute factors by products available inside a space

Boolean multiplication is intersection of supports. Every $f$ satisfies $f^2=f$ and, if it has two distinct zeros $p,q$, then $f=(f+\delta_p)(f+\delta_q)$ with both factors strictly larger in support. Only complements of single points are maximal proper supports. Factoring by these counts zeros and calls even the cheap function $x_1$ expensive. Ordinary derivations also vanish since $d(f)=d(f^2)=2f\,d(f)=0$. Top homogeneous forms live in a different algebra where repeated variables vanish in the top degree. Dropping lower terms there can destroy the only surviving product after cancellation.

For a proposed containing space $V\supseteq U$, start $B_0=A$ and iterate

$$
 B_{j+1}=B_j+\langle uv : u,v\in B_j,\ uv\in V\rangle.
$$

Write $B_\infty$ for the eventual fixed space. Each generator added in one round really can be formed, and a basis of its new directions suffices. Conversely every circuit staying in $V$ stays inside $B_\infty$ by induction. Thus $V$ is realizable as the final span exactly if $B_\infty=V$. In particular

$$
 \mathrm{MC}(F)=r+\min_{V\supseteq U,\ B_\infty(V)=V}(\dim V-\dim U).
 \tag{3}
$$

This is a rephrasing of the [repository slack formulation, §2.3](../../option_a_mul_mc_paper/paper.md), useful as an exact test. The restriction $uv\in V$ is applied **before** taking the span. A linear combination of forbidden products could otherwise pass the test.

**Attack on a local prime count.** For $F=(abz_i)_{i=1}^q$, $U$ admits no first nonlinear product since it has no quadratic grade. The local deficit $\dim U-\dim B_\infty(U)$ is $q$. One extra direction $ab$ releases all $q$ missing directions. The exact cost is $q+1$ by (2). The smallest strict overestimate by the proposed additive rule $r+\text{deficit}$ in this family occurs at $q=2$, with four inputs and cost 3 versus 4. The same shared-factor effect at degree $d$ gives cost $q+d-2$ for $q$ distinct final variables times a common $(d-1)$-fold product, by the matching tail. Presenting their outputs through any invertible XOR mixing preserves these conclusions.

**A repair for truly disjoint pieces.** On any affine restriction $\phi$, including a parametrized flat with new variables, set $U'=A'+\phi^*U$, $W'=A'+\phi^*W$. The induced linear map $W/U\to W'/U'$ is onto. The restricted program still generates $W'$, after erasing dependencies. Thus
$\mathrm{MC}(F)-r\ge\mathrm{MC}(F\circ\phi)-r'$.
This is the pullback principle in the same §2.3. Let $b$ independent blocks have headers $H_j$ that are products of $d_j-1$ distinct local variables and $q_j\ge1$ outputs $H_j z_{ji}$ with distinct fresh tags, $d_j\ge2$. Zero all tags except one per block. The remaining $b$ outputs multiply to a monomial of degree $\sum d_j$. Peeling with $j=b$ forces at least $\sum d_j-b$ gates there. Adding back the lost rank proves exact cost
$\sum_j(q_j+d_j-2)$, attained by building each header once. This works for mixed presentations too. Multiplying independent outputs uses the mechanism in [7C, Theorem 2.1](../alien_hunter_7c/STRASSEN_UHLIG_PROOFS_7C.md). The proof needs a *single* restriction and a joint product. There is no inference that arbitrary disjoint maps have additive MC.

## 5. Keep the common zero set and test its product identities

Here is an invariant between grade counts and the full optimization (3). Let $Z$ be the common zero set of the chosen outputs. One may first add affine functions or choose a basis of the nonlinear classes with arbitrary affine representatives, since these are free. The lower bounds hold for **each** such presentation, so their maximum is sound. Write $I(Z)$ for all functions vanishing on $Z$, an ideal. For a space $V$, write $V|_Z$ for its image under restriction to $Z$.

A lift of length $k$ is an ordinary $k$-gate circuit with span $H$ in which each product increases rank **on $Z$**. A separating lift satisfies

$$
 Z=\{x: u(x)v(x)=w(x)\text{ for every }u,v,w\in H
                   \text{ with }(uv+w)|_Z=0\}.
 \tag{4}
$$

Let $\sigma(Z)$ be the minimum length of such a lift. The same lift must support every test at every outside point. It suffices to try individual product identities, without closing under sums of arbitrary quadratics.

**Restriction and ideal theorem.** Every circuit with output span $U$ and common zeros $Z$ has
$$
 \dim(W|_Z)-\dim(A|_Z)\ge \sigma(Z),\qquad
 \boxed{\mathrm{MC}(F)\ge r+\sigma(Z).}
 \tag{5}
$$
For a basis of $I(Z)$ as outputs, the MC bound is equality with $r=2^n-|Z|-\dim(A\cap I(Z))$.

*Proof.* Replay the circuit on $Z$, retaining only products that enlarge the restricted span. For each retained gate use the affine representations of its two restricted operands in the current retained wires, extended by the same formulas on the whole cube. This constructs an actual lift. For a skipped gate record the relation $uv=w$ using the two replayed operands and a representation by previous wires on $Z$. At any point satisfying (4)'s tests, every substitution is correct by induction on the original circuit. Each output then equals its replayed representative vanishing on $Z$. Every linear identity $w|_Z=0$ is itself a test with $u=0$. Hence every such point belongs to $Z$. The retained count is exactly the rank increase on $Z$. Since $U|_Z=A|_Z$, the restriction map from $W/U$ onto $(W|_Z)/(A|_Z)$ proves (5).

For the reverse direction take a minimum lift. Since its gates are independent on $Z$ modulo the affine traces, $H\cap I(Z)=A\cap I(Z)$. Start with these free affine residuals. For every valid test add the residual $uv+w$ using one product if it is independent of what is present. Close the residual span inside $I(Z)$ by multiplying available residuals by input variables, again retaining only independent results. This costs at most one gate per new direction. The resulting space is an ideal by linearity and monomial expansion. By (4) every outside point has some residual taking value one there. Multiplying by its point indicator puts that indicator in the ideal. These indicators span $I(Z)$. The exact additional count is $\dim I(Z)-\dim(A\cap I(Z))$. Existence of a separating lift also follows from replaying a complete monomial circuit. $\square$

The projection to $Z$ therefore charges just the directions outside the output ideal. All the gates skipped in the proof can be useful elsewhere. Treating their operands as free on the full cube without checking the skipped equations would invalidate (5).

### Counting tests as well as lift dimensions

A lift alone forgets how many residual directions have to be combined. Let $P$ be the affine hull of $Z$, with the empty hull allowed. All affine equations vanishing on $Z$ can be used at zero cost to cut out $P$. For a separating lift $H$ of length $k$ write $q(H)$ for the fewest tests from (4) whose residual supports cover $P\setminus Z$. Write $C_r(Z)$ for the least MC over **any list** with zero set $Z$ and nonlinear rank $r$. Extra affine outputs are permitted. Put $r_{\max}=\dim I(Z)-\dim(A\cap I(Z))$. The feasible ranks are $1,\ldots,r_{\max}$ and also zero if $P=Z$.

For every feasible rank, with $q=q(H)$ in each minimum,

$$
 \boxed{
 B_r(Z)=\min_H\{k+\max(r,q)\}
 \ \le\ C_r(Z)\ \le\
 \min_H\{k+\max(r,q)+(q-r)_+\}\ \le\ 2B_r(Z).}
$$

Moreover $\min_r C_r(Z)=\min_H(k+q)$, and $C_{r_{\max}}(Z)=r_{\max}+\sigma(Z)$.

*Proof of the lower side.* Replay a minimum circuit as above. Of its $s$ gates, $k$ create independent traces. Just the $s-k$ skipped identities suffice on $P$. Indeed each replayed output vanishes on $Z$, so as a member of $H$ it lies in $A\cap I(Z)$ by independence of the retained traces modulo $A|_Z$. It vanishes throughout $P$. At a point of $P$ satisfying the skipped identities the actual outputs coincide with these representatives, forcing membership in $Z$. Thus $s-k\ge q$, and $s-k\ge r$ by the quotient argument for that same lift.

*Proof of the upper side.* A minimum cover has a private point of $P\setminus Z$ for each test. Its residuals are independent modulo affines, since any linear combination of residuals that is affine vanishes on $P$, and evaluation at private points then removes each coefficient. Compute these $q$ residuals after the lift with at most $q$ gates. Include the affine equations of $P$ as outputs. For $r\ge q$ continue growing the ideal as above, stopping when rank $r$ is reached. The residuals and affine equations already have common zeros exactly $Z$, so they generate the full ideal under multiplication by coordinates and addition. For $1\le r<q$ partition the residuals into $r$ nonempty sets and output the OR of each set. Using $u\lor v=u+v+uv$ costs $q-r$ additional gates and the private points still give independence. Rank zero is possible exactly for affine zero sets, including the empty set. This proves feasibility and the upper bound. Taking $r=q$ for a minimizing lift proves the first minimum identity. At the maximum rank the equality follows from (5). $\square$

**Scalar consequence.** For a nonaffine scalar $f$, one of $f$ and $1+f$ has an affinely spanning zero set $Z$. Otherwise both level sets have size at most half the cube and hence are complementary hyperplanes, making $f$ affine. Use that sign. Every output vanishing on $Z$ that is affine vanishes identically. Consequently any rank-one list cutting out $Z$ consists only of zeros and copies of the unique function with those zeros. Thus $C_1(Z)=\mathrm{MC}(f)$ and every separating lift has $q\ge1$. The preceding bounds sharpen to
$$
 B_1(Z)=\min_H(k+q)\ \le\ \mathrm{MC}(f)\ \le\ 2 B_1(Z)-1.
$$
Equivalently the MC of a scalar predicate is within this factor of the fewest nonlinear gates needed to output **any number of equations** defining that level set. The lift uses the joint rank on $Z$, and the second term counts only additional equations needed at the same lift. A superlinear lower bound on this minimum is therefore both sufficient and necessary up to constants for scalar MC. Evaluating it still quantifies over all the lifts.

**The factor two for $B_r$ is sharp.** Let $Z$ be given by $x_i y_i=0$ on $t$ disjoint pairs. It contains zero and all unit vectors. The empty lift with $t$ tests gives $B_r\le t$ for $1\le r\le t$. Conversely $\mathbf1_Z=\prod_i(1+x_i y_i)$ has degree $2t$. For any separating lift a minimum cover represents this indicator as a product of $q$ terms $1+uv+w$ on the entire cube. Peeling gives $2t\le k+2q$, hence $B_r=t$. In a rank-$r$ output list a basis modulo affines represents all outputs by linear combinations alone, since any affine remainder vanishes on the affinely spanning $Z$. The indicator is a product of $r$ complemented basis outputs, forcing $2t\le C_r+r$. Grouping the $t$ tests into $r$ ORs attains $C_r=2t-r$. In particular the ratio approaches two at $r=1$. This also gives a four-input failure of equality. The probe independently optimizes both sides over all 256 zero sets on three bits, enumerating every attainable span, every output subspace and every cover on the affine hull. The lower value is exact in all 922 feasible rank and set cases. For the direct optimum, work modulo affines and record the minimum size of a reachable span containing each subspace. A class having a representative zero on $Z$ has a unique restriction of that representative to $P$, as the difference of any two is affine and zero there. A subspace is eligible exactly when all its classes admit such representatives and their supports cover $P\setminus Z$. For the lift optimum keep the reachable spans whose nonlinear ranks survive on $Z$. Any strict generating order for one then has independent traces, since the final rank equals the number of gates. Enumerate all possible test supports there and minimize their cover size by repeated unions. For at most two inputs all nonlinear output spaces have rank one and are obtained with one gate, while affine lists cost zero. Hence four inputs is minimal.

The bound concerns the best list with given zeros and rank. For a *specified* list the lower side remains valid. The grouping construction may compute different outputs.

### A lower bound from coordinate subcubes

Suppose all outputs vanish on weights below $d$, and at every point of weight $d$ some output is one, $3\le d\le n$. Then

$$
 n\le(d-1)\,3^{\,\sigma(Z)-d+3},
 \qquad
 \mathrm{MC}(F)\ge r+d-3+\left\lceil\log_3(n/(d-1))\right\rceil .
 \tag{6}
$$

On any $d$ coordinate variables, setting all others zero, the common zeros are the whole subcube except its all-ones vertex. Some test must restrict to its point indicator, of degree $d$. A $k$-gate lift plus a test has degree at most $k+2$, so $k\ge d-2$.

Now successively make the first $k-d+3$ lift gates affine on a coordinate subcube. Suppose the earlier ones are affine there. Label each remaining coordinate by the pair of its coefficients in the two present operands. Keep a largest class among the three lines of $\mathbb F_2^2$, counting the zero label as eligible for every line. Set the other variables zero. At least one third survive and the operands now have dependent linear parts, so their product is affine. If $d$ coordinates survive all steps, their cube would admit the separating degree-$d$ test with only $d-3$ remaining gates plus the test product, impossible. This proves (6). In particular, for $d=3$ the excess grows logarithmically even though every fixed threshold from raw degree only forces one extra gate.

### Two matching logarithmic upper bounds

**A small explicit family in polynomial time.** Repeatedly three-color the $n$ positions to cover all triples by rainbow triples. Each round covers at least $2/9$ of the remaining triples. Indeed this is the random expectation, attained or exceeded deterministically by fixing colors in order to maximize conditional expectation, breaking ties by the first color. Expectations are sums over triples with at most 27 assignments each. Stop after $O(\log n)$ rounds. Output in each round the product of the three color-class parities. It is homogeneous cubic and detects every rainbow triple. Each round has a fresh triple on which all earlier outputs vanish, proving independence, so $r$ equals the number of rounds. The cost is at most $2r$. Applying (6) gives $\mathrm{MC}-r=\Theta(\log n)$. To see this as an overhead on linear rank, include $n-2$ further outputs $x_1x_2x_i$ for $i\ge3$. The added list alone has rank $n-2$ and needs one shared header beyond that rank. Even if it overlaps the original output span, the full rank is at least $n-2$ and cost at most $n-1$ plus twice the number of coloring rounds. This preserves every triple test and keeps $\mathrm{MC}-r=\Theta(\log n)$. The common zero set of the small family may contain heavier points.

**The full ideal.** Take $Z$ exactly the ball of weights at most two. The ideal has basis all squarefree monomials of degrees $\ge3$ by the coefficient formula. We prove $\sigma(Z)=\Theta(\log n)$ even with all heavier points to separate. Label coordinates by distinct nonzero vectors $v_i$ of length $\ell=\lceil\log_2(n+1)\rceil$. On input with support $S$, let $s=\sum_{i\in S}v_i$. In $\ell-1$ products compute $u=\prod_j(1+s_j)$. The identities $x_i u=0$ hold on $Z$ and catch every nonempty $S$ with $s=0$.

For the other points choose a common list of $O(\log n)$ pairs of binary linear functionals $(a,b)$ such that for every $s\ne0$ and every pair $i\ne j$ with $s\ne v_i+v_j$, some pair has

$$
 a(s)=a(v_i)=a(v_j)=1,\qquad b(v_i+v_j)=1.
$$

The three requirements on $a$ are consistent. The only possible odd dependency among these nonzero vectors would be their sum zero, which is excluded. Uniform independent $a,b$ therefore succeed with probability at least $1/16$. Greedily maximize the number of remaining cases covered by enumerating all $2^{2\ell}$ choices. At most $2^\ell n^2$ initial cases shrink geometrically.

For each pair let $p_0,p_1$ be parities in the cells $a(v_i)=1$, $b(v_i)=0,1$ respectively. Use one product $h=p_0p_1$. For every $i$ with $a(v_i)=1$ use the identity
$$
 x_i\big(h+p_{1-b(v_i)}\big)=0.
$$
On $Z$, presence of $i$ and odd opposite parity imply one element in each cell. Thus the test is valid. For $|S|\ge3$ with $s\ne0$ some two members have sum different from $s$, because the sums with one fixed member are distinct. For their chosen row the two cells are both occupied and $p_0+p_1=a(s)=1$. The member in the even cell fails the test. This covers every outside point.

The proposed products need not all be independent on $Z$. To obtain a lift, replay just these products there, recording skipped identities as in (5). At a point satisfying the replayed tests the proposed products are correct, so all original separating tests hold as well. This proves the upper bound. In total

$$
 \mathrm{MC}(\{x^S:|S|\ge3\})=2^n-1-n-\binom n2+\Theta(\log n).
$$

The large leading term counts required outputs. The content of the estimate is the optimum overhead. This full list has exponential length.

**Small exact optima.** A single retained product on the ball can be represented modulo affines by the product of two independent linear forms. Two bases of the same binary plane give the same product modulo affines by $u^2=u$. Conversely the polar matrix $uv^T+vu^T$ has image that plane, so there are $(2^n-1)(2^n-2)/6$ distinct classes. The probe tries each class, enumerating product identities until either every outside point is hit or the list is exhausted. Constants in either operand are absorbed in $w$. The trace of $w$ determines it uniquely because the ball determines every quadratic. It counts outside points hit by at least one valid test.

| $n$ | Classes | Separating classes | Best covered / outside | $\sigma$ | Ideal MC |
|---:|---:|---:|---:|---:|---:|
| 3 | 7 | 7 | 1 / 1 | 1 | 2 |
| 4 | 35 | 10 | 5 / 5 | 1 | 6 |
| 5 | 155 | 0 | 15 / 16 | 2 | 18 |
| 6 | 651 | 0 | 38 / 42 | 2 | 44 |

For $n=5,6$ respectively, two products witnessing the upper bounds use linear operand bit masks $((24,21),(30,17))$ and $((35,44),(7,13))$, least significant bit first. The probe also grows the tested residuals to a basis of the full ideal, checking the constructive implication of (5).

## 6. Attack the repair with changes of presentation and side information

### A sharp loss of information

Even the tuple consisting of the actual graded output subspace $\operatorname{gr}U$ (including the leading **forms**), the entire common ideal $I(Z)$, and the graded span of all Boolean combinations of the named outputs can miss an exponential separation. Take three bits $a,b,c$, another $m\ge5$ bits $x$, $f=abc$, $M=\prod_i x_i$. Compare

$$
 (f,M),\qquad (f,M+fL(x)),\quad \deg L\le m-4 .
$$

Both equations matter for the zero set. When $f=0$ the second is exactly $M$. When $f=1$ the second is nonconstant because its top is still $M$, so it can vanish. Both maps have the same common zeros and hence the same ideal. Their nonlinear leading spaces coincide in grades 3 and $m$. The output algebra has basis $1,f,g,fg$ with $g$ the second output. The four degrees $0,3,m,m+3$ are distinct with identical leading monomials across the family. In particular every nonconstant output selector has matching leading data.

For $L=0$ the exact cost is $m+1$ by peeling the product of both outputs and by two disjoint chains. Some choices have cost $\Omega(2^{m/2})$. Indeed there are at least $2^{2^{m-1}}$ distinct choices for sufficiently large $m$, since the excluded upper four layers contain only $O(m^3)$ coefficients. A circuit of at most $s$ gates on $m+3$ inputs has at most $2^{2(s+1)(m+4+s)}$ descriptions with two outputs by padding, giving both affine operand masks per gate and both final masks. At $s=\lfloor 2^{m/2}/8\rfloor$ this is too few. The exponent is sharp up to constants. Precompute all monomials on each half of the $x$'s, group $L$ by left monomial and multiply each by its right-hand polynomial from the other span, using $O(2^{m/2})$ gates in all. This is an existence lower bound with **no explicit hard choice** of $L$.

This example fixes the common ideal for the given outputs. It does not fix all zero sets obtained by adding arbitrary affine functions to individual outputs. Nor does it fix the full filtered space with the lower coefficients attached. In fact the change $g\mapsto g+fL$ is elementary over the function ring. It is generally expensive in the circuit model. Treating ideal generators as interchangeable for free loses exactly this distinction. Formula (5) is an equality for complete ideals because **every** added residual direction is requested there. For a prescribed small subspace it can cost extra dimensions to connect generators inside that subspace.

### Track 84 · a stronger inverse profile, and why the garbage bit matters

Use the [breaker](../../../RhoFloor/Frontier/Track84Breaker.lean#L41), [one-bit construction](../../../RhoFloor/Frontier/Track84Cliff.lean#L152) and [numerical benchmark](../../../RhoFloor/Frontier/Track84Scale.lean#L43) of [Track 84](../../../RhoFloor/Frontier/Track84.lean). We can retain all marked readouts by using actual ANF coefficients in place of separately pinned slices.

For $2\le t<m$ mark $M=\{\lfloor jm/t\rfloor:0\le j<t\}$ on a ring of $m$ positions. Omit any marked control $a$. There are $m-1$ control inputs $u_i$ and $m$ data inputs $x_i$. Write $H=\prod_{j\in M\setminus\{a\}}u_j$, $c_a=1+H$, $c_i=u_i$ otherwise. The forward map fixes $u$ and sends
$y_i=x_i+c_ix_{i+1}$, with indices cyclic. The product of all marked controls vanishes. Consequently substitution around the ring yields a unique inverse

$$
 X_i(u,y)=\sum_{l=0}^{m-1} y_{i+l}\prod_{j\in[i,i+l)} c_j .
 \tag{7}
$$

Intervals here follow the positive cyclic order, with an empty interval for $l=0$. For each $i$ let $b_i$ be the strictly preceding mark, $d_i$ the positive distance from $b_i$ to $i$, and $S_i$ the unmarked positions of $[i,b_i)$. Thus $d_i$ ranges from one to the preceding gap length, including the full gap when $i$ itself is marked.

**Exact profile theorem.** The inverse nonlinear increments are
$$
 h_e=\#\{i:m-d_i+1=e\}.
 \tag{8}
$$

*Upper degrees.* The term ending at $b_i$ in (7) includes every mark except $b_i$. Its coefficient contains $H\prod_{j\in S_i}u_j$. For $b_i=a$ this is immediate. Otherwise the marked part is
$(1+H)\prod_{j\in M\setminus\{a,b_i\}}u_j=\prod_{j\in M\setminus\{a,b_i\}}u_j+H$ with distinct monomials. A longer path contains all marks and vanishes. Shorter paths involve at most the unmarked variables in $S_i$ and the $t-1$ actual marked variables. The displayed monomial times $y_{b_i}$ has degree $1+t-1+|S_i|=m-d_i+1$, so this is exactly the degree of $X_i$.

*No cancellation among the required top tests.* In row $i$ extract the coefficient of
$y_{b_i}H\prod_{j\in S_i}u_j$ from every $X_j$. The diagonal is one. The $j=b_i$ readout contributes only $1$ as coefficient of $y_{b_i}$, insufficient since $H$ has positive degree. A start strictly between $b_i$ and $i$ picks up an extra unmarked variable, which cannot disappear. A start strictly after $i$ on the path to $b_i$ misses any unmarked variable in $[i,j)$. Thus off-diagonal entries can occur only by stepping over a nonempty run of marks starting at $i$, at most as far as the first unmarked position. This strictly decreases the distance to the next unmarked position, counting zero at an unmarked start. It gives a triangular matrix with diagonal one even for consecutive marks. For each threshold $e$, rows of degree at least $e$ retain an invertible principal submatrix on the corresponding starts. All other readouts have degree below $e$. This proves the tail ranks and (8).

The largest gap is $g=\lceil m/t\rceil$, since consecutive differences of floors, including the closing difference to $m$, are either $\lfloor m/t\rfloor$ or $\lceil m/t\rceil$ and average $m/t$. All $m$ degrees are at least $m-g+1$, so the inverse costs at least
$$
 \boxed{\mathrm{MC}(F^{-1})\ \ge\ 2m-g-1.}
$$
All distances $1,\ldots,g$ occur, so advancing a threshold above the minimum degree loses at least one dimension per step. No single nonempty tail improves this floor.

The forward circuit computes $H$ in $t-2$ ANDs and uses $m$ further products. Its nonlinear rank is $m$ since each $c_i$ varies and multiplies a distinct data variable. A reversible implementation with one garbage bit copies $x_0$, computes $H$ into zero scratch, sweeps the targets in increasing order using the saved bit for the last successor, then uncomputes the scratch. It uses $m+2(t-2)$ Toffolis. A clean circuit can be reversed starting with $y,u$ and zero scratch, giving an inverse MC circuit with at most its Toffoli count. With the saved bit present, reversal starts with $X_0(u,y)$ in addition. That one supplied function can already have high degree. It is invalid to start the reverse filtration at affines or to put the reverse lower bound on the dirty cost. Similarly (4) would need the actual initial space including any advice.

For $m=64,t=6$, the gaps are two of length 10 and four of length 11. The inverse has $h_{54}=4$ and $h_{55}=\cdots=h_{64}=6$. This gives 116 versus the repository floor $128-12-11=105$, forward MC at most 68 and dirty cost at most 72. The probe independently expands (7) for all six choices of $a$ at this width and all 442 choices of $(m,t,a)$ with $3\le m\le14$. It checks the proposed coefficient rows, eliminates the entire sparse ANF matrix in degree order and additionally checks the dirty sweep and inverse on every input through $m=6$.

### Track 90 · common addresses and common wires

The shared header in [15C §1B](../alien_hunter_15c/BEYOND_MOORE_NONTREE_PROOFS_15C.md#theorem-15c-1b-shared-header-and-variable-symbol-region) packs addresses. Independence of wire functions would require a separate argument. The relevant [Track 90](../../../RhoFloor/Frontier/Track90.lean) check is [`shared_book`](../../../RhoFloor/Frontier/Track90Packing.lean#L147). For a patch of size $w$ project earlier faces to the $L-w$ free positions. With at most $L+1$ groups of at most $2^{L-w}/(8(L+1))$ words each, at most $2^{L-w}/8$ projections are blocked. At least half the translates are eligible by hypothesis, so the least unused eligible one exists. Earlier charges are shared across patches. Neither the number of requested orientations nor the number of decodings gives that many independent computed functions.

The probe replays the [scaled marker](../alien_hunter_15c/probe_alien15c.py#L745) at length 12 with eight payloads per orientation, patch sizes 1 then 0, base weight above four. It finds 104 requests and 200 distinct words. The specified intermediate masks of sizes 2 and 3 erase below or at four. This toy uses scaled constants. A second run at length 17 checks the actual group and eligibility hypotheses above with base weight strictly above $416L/1000$, giving 144 requests and 280 words. On the circuit side the shared $ab$ example in §4 has rank four and exactly five ANDs at $q=4$ even though the sum of the four individual costs is eight. It tests the same accounting error without treating addresses as gates.

The controls apply at every round. Intersections and (1) are computed on a generated history, so the abstract transported starting masks cannot enter as free primary inputs. The lift replay accounts for every substituted mask or skipped identity. Changing the starting space as in the dirty inverse changes both the grade and the restriction budget. The shared header can enter a basis or a lift only once, and the disjoint-block proof adds costs only after a common restriction exhibiting distinct surviving factors.

## Verification and remaining quantifier

From this directory run

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 3 python3 -W error -B probe_seam39j.py)
```

The script rejects optimized execution. It uses integer truth-table bitsets, binary Möbius inversion, rank elimination and sparse squarefree ANF sets. It visits all 59 reachable three-input spans and all 67 nonlinear subspaces occurring as subtargets, checks (2), and checks the two-list construction through width 32. For the six-bit transport test take $f=x_1x_2$ on the low two bits and the first $k$ pairs from $(0,1),(4,6),(8,24)$ in integer point notation.

| $k$ | Initial nonzero increments $d\mapsto h_d$ | After the strict suffix |
|---:|---|---|
| 1 | $5\mapsto1,\ 6\mapsto1$ | add $2\mapsto1$ |
| 2 | $5\mapsto3$ | add $2\mapsto1,\ 6\mapsto1$ |
| 3 | $5\mapsto3,\ 6\mapsto1$ | add $2\mapsto1$ and raise grade 5 to 5 |

The redundant one-pair variant also passes. Wild counts 3 and 5 give excess 2 and 4. The finite syndrome constructions use 12 and 14 probes on five and seven bits, and both three-color families have four independent cubic outputs. The disjoint-pair checks range over every positive rank through the number of pairs for one through five pairs. These runs verify examples. The asymptotics, universal inequalities and counting separation use the proofs above.

For an explicit scalar $F_n$, an unrestricted superlinear MC proof via (3) would need to exclude **every** containing space $V$ with $\dim(V/A)\le Cn$, for each fixed $C$ eventually, whose internal product iteration fills it. Excluding every polynomial budget would be needed for a superpolynomial result. Equation (5) offers a sufficient alternative if every small lift fails separation. The examples show exactly why completeness of the ideal cannot be assumed for a prescribed target, and why even identical graded forms and zeros leave the lower terms uncontrolled. A successful further step has to constrain those terms or the simultaneous generation of the chosen outputs inside the shared extension. None of the finite tests establishes that step.
