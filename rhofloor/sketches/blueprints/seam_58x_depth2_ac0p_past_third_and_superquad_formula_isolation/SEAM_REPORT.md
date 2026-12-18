# Seam 58X · Hiding field slopes and testing the number of survivors

Stage 1, Core 4, base `6a6a2926e963760d98f8fc601b5cf4e7c865f11d`. [Exact replay](probe_seam58x.py). I used the X briefing, recall and bridge cards, the [agent card](../../../../tools/AGENT_CARD.md) and [56X](../seam_56x_zero_conjunctions_subquad_witness_secrecy_and_formulas/SEAM_REPORT.md). Logarithms are binary. All constructions allow nonuniform choices. No priority claim.

## Results and qualifications

* **Full-witness secrecy with $O(t\log^3(t+2))$ clauses and variables.** A linear fraction of the clause records can be sampled adaptively, with perfect privacy even given one whole witness. Upgrading a label preserves every bit of every old witness. The construction uses ordinary Reed–Solomon evaluation. A single random field slope per site suffices even though there are many binary selectors on each field symbol. Local binary encodings make the privacy radius a fraction of the **bit** cost.
* **Unrestricted private formulas.** On linear-clause 3-CNFs, the worst-input isolation probability is $O_\epsilon(1/\log n)$ for $n^{3-\epsilon}$ De Morgan leaves or $n^{2-\epsilon}$ full-basis $B_2$ leaves per candidate. This is a power gain in the reader size with a weaker success bound than the polynomial decay in 56X. With a polynomial bound in $t$ on the **number of possible positive output counts** specified below, success is $n^{-\Omega_\epsilon(1)}$ for the same leaf budgets (exponent also depends on the count bound). This includes retained sets that are always empty or affine, even of unbounded dimension relative to $\log n$.
* **Depth and zero tests with a count restriction.** With $t^{o(1)}$ possible positive counts, degree-$t^{o(1)}$ zero conjunctions and polynomial-size depth-two and depth-three $\mathsf{AC}^0[p]$ have value $n^{-1/2+o(1)}$ on the indicated families. At fixed depth $d\ge3$ the exponent is $1/(2d-4)$. The family uses many disjoint majority groups. The proof also gives an explicit tradeoff for polynomially many counts. It only needs the count condition on the old side of a comparison.

The last item **does not break $1/3$ for unrestricted outputs**. Neither the polynomial success bound for uncapped superquadratic De Morgan or superlinear $B_2$ formulas nor linear clause cost for secrecy is proved here. The privacy and isolation families are separate. No unrestricted class separation or formal IPS consequence is claimed.

### Experiment

An instance-independent tape specifies an arbitrary reader $R_x(C)$ for each full candidate $x$, with the input CNF $C(x)$ checked for free. Success means exactly one $x$ satisfies $C(x)\land R_x(C)$. All upper bounds apply to the minimum over instances for any such randomized filter. Budgets apply to each reader with the candidate and tape fixed. Constants, repeated inputs and unrelated wirings are allowed.

Use $t$ binary tags with the first $j$ free and the others independently forced to fair labels. There is one witness per legal tag. For Loops 1–4 each label has its own independent word, drawn conditionally on a balanced status bit being zero for a legal label and one otherwise. Guard the two implications copying each bit of the chosen word to scratch by the tag, evaluate the status on scratch and pin zero. There is a fresh output per gate and at most four clauses forbidding wrong tuples per binary gate. Width is at most three, with repeated literals allowed. Each varying description bit is a constant or signed projection. Each local solution set has one or two points, so their product is binary affine despite nonlinear computations. All scratch, gate and padding variables count toward $n$.

Upgrade the next forced position by replacing its inactive word by a fresh active one. All old candidates stay fixed. Given the new data either child is equally likely to be old, since both active words have the same independent law. Write $q_j,s_j$ for nonempty and singleton probabilities, $q'_j$ for nonemptiness on the old candidates with the new description. A singleton leaves one child empty. Hence $s_0=q_0$, $s_{j+1}\le2(q_{j+1}-q'_j)$ and
\[
 2s_0+\sum_{j=1}^t s_j\le2+2\sum_{j<t}(q_j-q'_j).                    \tag{1}
\]
Thus losses $o(1/t)$ give $(2+o(1))/t$. Requiring a random pattern on the first $k$ tags, choosing each $0\le k<t$ with mass $1/(t+2)$ and $k=t$ with mass $2/(t+2)$, attains $2/(t+2)$ since the conditional payoff is $[k\ge j]2^{j-k}$. This uses constants per candidate and has one possible positive count in each comparison. Rational tape laws can be rounded with negligible error.

Fix the tape, forced labels and all words except the one changing. There are $K=2^j$ old candidates. On the uniform changing word $z$ let $Y(z)=\sum_{i=1}^K R_i(z)$ count their hits, with $f(z)=1$ on the old side. The **count condition** of order $H$ means
\[
                 |\{Y(z)\mid f(z)=1,\ Y(z)>0\}|\le H,
\]
where the set consists of distinct positive integers $Y(z)$, for each such fixing. Equivalently take the image of the old fiber under $Y$ and remove zero. This allows any magnitudes up to $2^j$. A bound on the total number of positive counts over all legal instances per tape suffices. In particular affine outputs give at most $t+1$ positive counts. The condition need not hold on a newly evaluated subface.

## Loop 1 · One-sided interpolation and its obstruction

Let $A$ be those positive integers for the fixing above. Over the **reals** use
\[
 P(y)=1-\prod_{a\in A}(1-y/a)^2 .
\]
This equals $[y>0]$ at zero and on $A$, and is at most $[y>0]$ on nonnegative integers. If $A$ is empty the loss is nonpositive. In general the loss is at most $\mathbb E[P(Y)\mid f=1]-\mathbb E[P(Y)\mid f=0]$. A negative value on the new side is safe. For example without squaring, $A=\{2\}$ gives $P(3)=3/2$ and the inequality goes the wrong way.

Expand each power as a sum over **ordered tuples with repetition**. The absolute sum of coefficients on nonempty products is at most
\[
                     \prod_{a\in A}(1+K/a)^2\le 2^{2H(t+1)}.       \tag{2}
\]
Put $T=(t+1)H$, $H\ge1$. It suffices that each product of at most $2H$ private readers has absolute conditional gap at most $2^{-6T}$. For any Boolean test $B$ that gap is $|\mathbb E(-1)^{B+f}|$ on the whole uniform cube by balance. The argument even permits replacing the square product by any square $Q^2$ with $Q(0)=1$, paying the extra old-side error $\mathbb E[Q(Y)^2[Y>0]\mid f=1]$ and using the actual weighted coefficient norm.

**Self-attack.** Perfect agreement on all small intersections by itself cannot remove $H$. At nodes $0,2,8,\ldots,2r^2$ let $w_j$ be the Lagrange weights evaluating at 1, indexed by $j=0,\ldots,r$. The signed measure $\sum_j w_j\delta_{2j^2}-\delta_1$ kills every moment through $r$. Its mass at zero is $\prod_{j\ge1}^{r}(1-1/(2j^2))\ge1/4$ by separating the first factor and using $\sum_{j\ge2}j^{-2}\le1$. For $j>0$,
\[
 |w_j|\le(2j^2)^{-1}\prod_{i\ne j,\ i\ge1}^{r}i^2/|i^2-j^2|
       = (2j^2)^{-1}\frac{2(r!)^2}{(r-j)!(r+j)!}\le j^{-2}.
\]
Normalize positive and negative parts separately. Their common pre-normalization mass is at most three. These count laws differ by at least $1/12$ at zero. Given a count, choose a uniform subset of that cardinality among $K\ge2r^2$ positions. Every specified pattern of $h\le r$ bits with $a$ ones has probability $(Y)_a(K-Y)_{h-a}/(K)_h$ using falling factorials. These laws therefore match even all such patterns. At $r=3$ the zero gap is $85/213$. This is an obstruction to a moment inference, without a realization by small readers.

## Loop 2 · An exponential correlation budget with one fewer randomized layer

Take $H$ polynomial in $t$, $d\ge2$ fixed, $a=\max(0,d-3)$ and a fixed prime $p$. I claim the product gap required in Loop 1 on a word of length $T^{1+2a+o(1)}$. For arbitrary-length degree-$D_0$ zero conjunctions use instead $O_p(T(1+D_0)^2)$ bits. The following estimates explain the saving even when the desired error is exponentially small.

Use [Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola, Theorem 1, revision 1](https://eccc.weizmann.ac.il/report/2026/208/revision/1/download/#page=2). On uniform bits, XOR of $k$ independent majorities of odd length $\ell$ has absolute sign correlation at most $(4D/\sqrt\ell)^k$ with any Boolean-valued polynomial of degree $D$ over any field. For any list of field polynomials,
\[
 [\forall i,\ P_i=0]=1-\frac p{p-1}\mathbb E_\lambda
                            [\textstyle\sum_i\lambda_i P_i\ne0] .   \tag{3}
\]
The coefficients are independent uniform field elements. A nonzero vector has a uniform dot product. Power by $p-1$ to test nonzero. By balance a single conjunction of such equations costs only the factor $p/(p-1)$ and degree $(p-1)\max_i\deg P_i$ in the sign estimate. This handles the product of **any** number of zero conjunctions directly. Use $k=\lceil 12T\rceil$ and odd $\ell\ge64(p-1)^2(1+D_0)^2$ rounded up, with single-bit votes. Infinite lists reduce to finite ones on a finite cube.

For circuits take $k=\lceil T\log^2(T+2)\rceil$, $\ell$ the next odd integer at or above $T^{2a}\log^6(T+2)$ and votes equal to parities of disjoint bundles of $\lceil\log^3(T+2)\rceil$ bits. A group uses $O(\ell)$ gates after the parities by tree addition, since height $i$ costs $O(i\ell/2^i)$ gates with zero padding. These words are balanced. We will average over independent restrictions of combined star density $\Omega_p(1/\log(T+2))$, with constants allowed to depend on the size exponent. All stars are completed fairly.

### A signed expansion in detail

View the Boolean product of up to $2H$ circuits as a single function of their disjointly named gates. Use the thinning, common trees and affine-system scan from [56X, Loops 2–3](../seam_56x_zero_conjunctions_subquad_witness_secrecy_and_formulas/SEAM_REPORT.md), **before** its final field simulation. Here are the budgets and modifications for real signed sums. Enlarge the combined polynomial size bound to $S\ge T+2$.

1. At density $1/8$ remove $O(T)$ exceptional live bits to make every remaining literal AND or OR at height one constant or width $w=O(\log S)$ after each assignment. The greedy bound for $wu$ removals is $(S(2/9)^w)^u$, by scanning $w$ fresh stars before a fixed falsifier in each of $u$ specified gates. Choose $w=\lceil 2\log(2S+2)\rceil$, $u=\lceil C T/w\rceil$. At height two, up to complementation, AND/OR gives the product of a width-$w$ CNF and a system of affine residue membership tests from the MOD children. MOD itself has degree $O_p(w)$ by powering. These statements allow repeated wires and skipped heights.
2. At density $1/(1000w)$ grow a common tree for all those CNFs per exceptional assignment. Its depth is $O(T)$ and the remaining individual decision trees have depth $O(\log S)$. The failure bound from 56X (7) for width $w$, density $\rho$ and depth limit $L$ is $\sum_{q\ge L}(64w\rho/(1-\rho))^q$ when individual depth is at least $\lceil\log S\rceil$ as a cutoff. Take the constant in $L$ large enough for a union over the exceptional assignments. Discard a failed restriction with error at most $2^{-12T}$ including step 1. A path and the exceptional assignment will be literal pins. Each individual tree has exact field degree at most its depth by summing disjoint path products.
3. Along a path apply the affine-system scan on the remaining fair variables. Choose $b_0$ constant with $\eta=(1-1/p)(1+(p-1)\theta^{b_0})<1$, where $\theta=\max_{v\ne0}|(1+e^{2\pi iv/p})/2|$. A list of $r$ nonvacuous passing tests whose linear parts have $b_0$ disjoint invertible column bases has probability $\le\eta^r$. Indeed the product of residue indicators has each normalized field Fourier coefficient bounded by $(1-1/p)^r$. At frequency $u$ the bit average pays $\theta^{|u^\top A|}$ for row matrix $A$. Drop all but the bases and use Hölder on the $b_0$ factors, each having sum of $b_0$-th powers $(1+(p-1)\theta^{b_0})^r$. This uses no conditioning on the passed tests.
4. To extend a basis subtract the unique old row combination agreeing there. Require at least $b_0$ residual nonzeros outside the **union** of the bases for each basis, then reserve distinct pivots greedily. On failure the row is a combination plus coordinates of that union and fewer than $b_0$ further coordinates. Tentatively extend per system until $u_0=\lceil C_p\log S\rceil$ new rows have been chosen or no extension remains, rescanning on additions. The latter case below $u_0$ keeps the new rows and pivots private to that system and restores the previous state. In the former case expand on the formal system bit $I$ by
\[
                   F=F(0)+ I\big(F(1)-F(0)\big).
\]
   Commit the rows only with the prefactor $I$. This identity is over the reals even for a shared input and a product of many roots. Expand until $J=\lceil C'_pT/u_0\rceil$ commitments, dropping branches at that threshold. At a drop, the unexpanded function is still Boolean on each substitution. The absolute expected error is bounded by $(2S+2)^{J+1}\eta^{u_0J}$ by specifying committed indices and difference signs. Take $C_p$ then $C'_p$ sufficiently large for $2^{-12T}$. The estimate averages over reached paths from step 2, since before the scan the variables off each path are still fair. It charges the magnitude of the discarded signed sum.
5. For each retained summand enumerate final common row values and pivot bits, $p^{O_p(T)}$ choices. Evaluate each private system using the common state **when it was scanned** and its own private rows and pivots. Per system there are $p^{O_p(u_0)}$ private assignments, hence polynomially many bounded-width residual CNFs after treating the indicated values as constants. Expand no Cartesian product of these assignments. Apply a final independent density $1/(1000b_0)$ common-tree restriction to this collection for each common choice. With depth cutoff $O_p(T)$, the failure probability summed over the $2^{O_p(T)}$ paths, assignments and summands is $\le2^{-12T}$ by step 2's bound with width $b_0$. One may set each failed contribution to zero before expanding that tree, charging at most one per failed summand and common choice. The earlier path pins are retained if consistent. Summing each private tree indicator times its private pin indicators gives degree $O_p(\log S)$, Boolean even off the common pins by uniqueness of the private assignment. The prefix systems, common values, pivot values, exceptional bits and common paths are all **conjoined equations** of degree $O_p(1)$ each. No degree proportional to the length of this list is needed.
6. There are now at most $2^{O_p(T)}$ signed terms. Within each root the remaining height is at most $d-2$ on exact degree-$O_p(\log S)$ inputs, including products of the system bit with the low-degree factor from step 2. Simulate **only gates strictly below each remaining root**. At AND/OR use $C''_pT$ independent combinations of their violations or hits and multiply the zero indicators, complementing for OR. On true Boolean inputs this costs error $\le p^{-C''_pT}$, with a degree factor $O_p(T)$. MOD is exact by powering. With $C''_p$ chosen last, union bounding over true gates and summing the absolute errors of terms costs $\le2^{-12T}$. Each last AND or complemented OR is a zero conjunction, with complement represented by one minus a conjunction if needed. A last MOD or an exact output uses a single equation. Distribute the product of roots at cost $\le2^{2H}$. The degree per equation is $O_{p,d}(T^a\log S)$. There are at most $a$ simulated layers even when a root was already reduced at height two.

An expansion here represents a function on a restricted cube with mean absolute error on the joint restriction and completion experiment. The last restriction can be sampled on all coordinates independently of the earlier fair completion, using that completion's values on newly fixed positions. This leaves the earlier estimates unchanged. No estimate needs uniformity conditional on a field pin. After the constants are fixed, the final signed norm is bounded by $2^{O_{p,d}(T)}$.

**Self-attack.** Requiring *every* bundle to survive gives a failure bound much too large after (2). Instead mark a group bad if any vote has no survivor. Its probability is at most $\ell\exp(-\Omega(\log^2 T))=o(1)$, independently across groups. Thus at least half the groups survive except with probability $2^{-\Omega(k)}$ by the binomial bound. Freeze bad groups and extra stars in good bundles fairly, choosing positions from locations alone. Now each remaining vote is a signed literal. The original product is bounded by one on a failed restriction. On success use (3) separately per signed term, since all pins stayed inside its conjunction. Eventually $4D/\sqrt\ell\le1/2$ even after powering. Hence $2^{O_{p,d}(T)}2^{-k/2}$ and the accumulated errors give the claimed $2^{-6T}$ gap.

For $H=t^{\beta+o(1)}$ the resulting exponent in $n$ is
\[
             1/\big(1+(1+\beta)(1+2\max(0,d-3))\big).            \tag{4}
\]
For zero conjunctions it is $1/(2+\beta)$ when $D_0=t^{o(1)}$. The CNFs have $O(n)$ clauses with $n$ of order $t$ times word cost. For $\beta=0$ this saves a power of $t$ over 56X at every depth $d\ge2$ **under the count hypothesis**. Dropping the hypothesis would require controlling an exponential-size OR of these conjunctions. The obstruction in Loop 1 explains why estimates only for polynomial products do not suffice as a black box.

**A second tradeoff, from a cap on the actual count.** If $0\le Y\le B$ on the old side, $B\ge2$, one can use $H=\lceil 4\sqrt B\log(t+2)\rceil$ even with all $B$ positive counts present. In the square variant of Loop 1 take
\[
 Q(y)=\frac{T_H((B+1-2y)/(B-1))}{T_H((B+1)/(B-1))},
\]
where $T_H$ is the Chebyshev polynomial. Its numerator is bounded by one on $[1,B]$. The denominator equals $(v^H+v^{-H})/2$ for $v=(\sqrt B+1)/(\sqrt B-1)$, by the Chebyshev recurrence. Since $\ln v\ge2/\sqrt B$, the extra error is $o(1/t)$. The coefficient norm $\sum_i |c_i|K^i$ is submultiplicative. The affine argument has norm $\le3+2K$, so the recurrence bounds the numerator norm by $(7+4K)^H$. Thus the square costs at most $2^{2H(t+4)}$, still absorbed by $2^{-6T}$. In (4) this uses $\beta=\eta/2$ for $B=t^{\eta+o(1)}$. In particular at depth two or three any fixed $0\le\eta<2$ gives a strict gain over $1/3$. This is an upper bound for the cap variant. The matching pattern strategy for the distinct-count restriction may violate an absolute cap.

There is no automatic count restriction even for literals. At a fixed old face partition $2^j-1$ candidates into groups of sizes $1,2,\ldots,2^{j-1}$ (powers of two), leaving one always off. Let each group read its own word bit. All $2^j$ totals occur on the inactive side when an extra complete majority group is available to arrange the status. This attacks an attempted inference from reader size to count support. It does not give a successful isolator.

## Loop 3 · A table given by a short polynomial and many surviving directions

Fix $0<\epsilon<1$. The following single-formula statement will be used for both arbitrary and constrained output counts. Put $\delta=\epsilon/100$, take a large power of two $m$, $r=\lfloor m^\delta\rfloor$, $L=\lceil m^{2\delta}\rceil$ and use $m+1$ independent uniform bits $(z,e)$. There is a balanced status
\[
                  f(z,e)=e+\pi(P(Az))\pmod 2                      \tag{5}
\]
with $O(mr^2)$ binary gates. Here $A$ is a binary $r$ by $m$ matrix, the address is identified with $\mathbb F_{2^r}$, $\pi$ is a fixed nonzero binary linear functional and $P$ is a fixed field polynomial of degree $<m$. Evaluate by Horner, using ordinary polynomial-basis multiplication and reduction at $O(r^2)$ gates each. Hardwire the coefficients. The circuit and all $m+1$ input signs are public.

For $\gamma=2$ in the De Morgan basis and $\gamma=1$ with **all binary gates**, every formula of at most $m^{\gamma+1-\epsilon/2}$ leaves has absolute sign correlation $\le2^{-r/6}$ with (5) eventually. Here are details including the survival issue for a table encoded over a large address space.

**Choosing the table.** Choose $A$ so that each nonzero row combination has weight at least $m/3$. Independent fair columns work by a union bound over $2^r-1$ binomial tails. For every surjective affine map $U$ from an $l$-cube to the $r$-cube, $r\le l\le L$, and every Boolean formula on that cube of size $\le m^{1-\epsilon/4}$ over the full basis, require absolute sign correlation with $\pi(P(U))$ at most $2^{-r/4}$. There is one $P$ for all these tests.

Indeed a uniform polynomial of degree $<m$ gives $m$-wise independent uniform table signs by interpolation at distinct points. Average a formula sign over each fiber, obtaining weights in $[-1,1]$. The $m$th moment of the normalized weighted sum over $2^r$ addresses is bounded by $(m/2^r)^{m/2}$, since nonvanishing tuples can be paired and there are at most $m^{m/2}$ pairings. Thus failure per test is $2^{-\Omega(mr)}$. Binary tree shape, leaf names, gate tables and $U$ give log count $O(m^{1-\epsilon/4}\log m+r(L+1)+\log m)=o(mr)$. This also covers constants and functions selected after the table is known.

**Shrinking while preserving all address directions.** Fix $e$. Always maintain an exact formula on the surviving variables, choose rules by deterministic tie-breaking, and only use revealed bits in these choices. Write $s$ for current size and $l$ for the number of live coordinates, including unused ones. Count constants as size zero, propagating them and contracting unary chains before counting tree shapes. Use $A_0=\lceil\log^2 m\rceil$. Stop at $l\le L$. If $s\le m^{1-\epsilon/4}$, just trim uniformly to $L$ variables if needed, fixing the rest fairly. Otherwise, when any variable has more than $A_0 s/l$ occurrences, fix a most frequent one fairly and simplify. This costs at most $(1-A_0/l)s$ leaves afterwards. In all other cases take an independent batch of constant star density $\lambda$.

For clarity, the batch estimate inherited from [56X, Loop 5](../seam_56x_zero_conjunctions_subquad_witness_secrecy_and_formulas/SEAM_REPORT.md) is
\[
 \Pr[s'>C\lambda^\gamma s]\le
              \exp(-\Omega_\lambda(\min(s,l/A_0))).              \tag{6}
\]
For $B_2$ count surviving leaves without simplification, an expectation $\lambda s$. For De Morgan use [Tal, Theorem 1.2](https://eccc.weizmann.ac.il/report/2014/048/download/#page=3), giving expected restricted minimum size $O(\lambda^2 b+\lambda\sqrt b)$ for size $b$. Push negations down. Cut at the lowest subtrees reaching $b=\lceil\lambda^{-2}\rceil$ leaves, replacing each by a port and repeating. Each cut removes at least $b-1$ leaves net. In each piece isolate the forks joining port paths, leaving $O(1+\#\text{ports})$ ordinary pieces with at most one port and at most $2b$ leaves. This costs $O(s/b)$ pieces in total in the range used. A one-port piece is $F(0)\lor(y\land F(1))$ by monotonicity in the port $y$. Hence the sum of the two restricted minimum sizes, or just the restricted size for a no-port piece, pays for an exact reassembly using the descendant only once. Pure port forks add no leaves. These bounded costs are $\le4b$, with sum of means $O(\lambda^2s)$.

In either case each independent restriction symbol enters at most $R=\lceil A_0s/l\rceil$ costs. For costs $Y_i\in[0,M]$ with $M=4b$ or $1$, generalized Hölder gives
\[
 \mathbb E\exp(\sum_i Y_i/(MR))\le
 \prod_i(\mathbb E\exp(Y_i/M))^{1/R}
 \le \exp((e_{\rm nat}-1)\sum_i\mathbb E Y_i/(MR)).
\]
Eliminate one independent symbol at a time by Hölder with ones added up to $R$ factors, then use the chord of the exponential. Markov gives (6). Keep the trivially restricted tree whenever smaller so size never increases. No analogous monotone port formula is used for $B_2$.

Except with probability $\exp(-\Omega_\lambda(l))$ per batch, $l'/l$ lies in $[\lambda/2,(1+\lambda)/2]$. Terminate on bad counts or a failed (6). Choose $\lambda$ small enough that $C\lambda^\gamma\le(\lambda/2)^{\gamma-\epsilon/8}$. Outside failures, before early trimming,
\[
             s\le m^{\gamma+1-\epsilon/2}(l/m)^{\gamma-\epsilon/8}
\]
by induction, including heavy steps. At $l\le L$ this is $\le m^{1-\epsilon/4}$ eventually since $2\delta\gamma<\epsilon/8$. There are at most $m+1$ steps including any failure, so the failure probability is $\exp(-\Omega_\lambda(L/A_0))$.

**Self-attack.** A small surviving formula does not suffice. For instance, deleting all columns carrying one address bit can make a restriction land inside a special slice. For each nonzero row combination follow the fraction of its support still present among live columns. Each heavy step loses at most $1/(l-1)$. The sum of $1/l$ over heavy steps before the last possible collapse is $\le\ln(\max(1,s_{\rm initial}))/A_0$ by multiplicative shrinkage and nonincrease. A final collapse costs at most $1/L$ more. Thus total heavy loss is $o(1)$.

Conditional on the batch count, the survivors are uniform. Regard the deleted columns as removed in uniformly random order, including during early trimming. Each fraction increment then has conditional mean zero and absolute value at most $1/(l_{\rm current}-1)$. Stop before removal on a bad count, and check size failure only **after** that batch. No completion values are used to condition the random order. All counts down to $\lambda L/2$ are passed at most once, so the sum of squared bounds is $O_\lambda(1/L)$. The conditional exponential moment bound $\mathbb E e^{uX}\le e^{u^2b^2/2}$ for a centered increment with $|X|\le b$ follows by the chord and $\cosh$. Multiply by the predictable compensators and optimize to bound a net negative fluctuation of $1/8$ by $\exp(-\Omega_\lambda(L))$. Union bound over $2^r-1$ combinations. Thus all directions survive with rank $r$ except within the stated errors. At successful leaves the unrevealed bits are still independent fair, so the table property applies with the appropriate translation and sign from $e$. Averaging proves the claimed $2^{-r/6}$ estimate. The proof uses no common simplification across candidates.

## Loop 4 · Turning the table bound into isolation and testing both donor bridges

Use (5) in the experiment, padding to $n=\Theta(tmr^2)$ for exact accounting. For an arbitrary fixed count exponent $c\ge0$ assume $H\le t^c$ and take $t=\lfloor m^{\delta/(4(c+1))}\rfloor$. Each product of at most $2H$ readers of size $n^{\gamma+1-\epsilon}$ has an AND tree of size
\[
  2H n^{\gamma+1-\epsilon}\le m^{\gamma+1-\epsilon/2}
\]
eventually, since $H\le m^{\delta/4}$ and $n=O(m^{1+9\delta/4})$. Also $(t+1)H=o(r)$. Loops 1 and 3 give sharp $(2+o(1))/t$ isolation. Products can have different adaptive simplifications. There is no union bound over restriction paths or table choices after the individual correlations are proved.

For **unrestricted** counts instead set $t=\lfloor(\epsilon/8)\log m\rfloor$. Form the actual OR of up to $2^t$ private readers. Its size is at most $2^t n^{\gamma+1-\epsilon}\le m^{\gamma+1-\epsilon/2}$ eventually. Apply Loop 3 directly and then (1). This gives $(2+o(1))/t=\Theta_\epsilon(1/\log n)$, including unrestricted $B_2$ and De Morgan gates at their respective leaf budgets. With $t$ a fixed power of $m$ the same aggregate size argument is invalid. For either regime, successive powers of two in $m$ give bounded ratios of padding budgets. Using a smaller fitting power and pinned variables fills the intervening lengths, with constants absorbed in the slack. The same padding convention works for fixed power and logarithmic budgets in Loop 2.

### Donor tests

* [56F, Loop 6](../seam_56f_beyond_halfk_universal_comp_and_unrestricted_b2_formulas/SEAM_REPORT.md) bounds the number of disjoint changing blocks by the square of real degree. For $b$ disjoint sensitive pairs and independent star density $\rho$, the expected intact count is exactly $b\rho^2$. At the spectral density $\rho=O(s^{-1/2})$ of 56X, this is $O(m/s)$ even for $b=\lfloor m/2\rfloor$. For $s\ge m^2$ even one intact pair is unlikely. The parity of $m$ bits has a linear XOR tree and real degree equal to every surviving length. These are direct failures of the proposed sensitivity transfer. The table construction uses the rank of the address map instead.
* The [56W, Loop 5](../seam_56w_stddev_correlated_ltf_multiorder_and_l2_rank_tc0/SEAM_REPORT.md) private-order split **does** give another application of Loop 1. Use a word of $m$ vertex bits plus independent pad $e$, status $e+\sum_{i<j}G_{ij}z_i z_j$ modulo two. Choose a simple graph with binary cross rank $\ge q/2$ for all disjoint $q$-sets where $q=\lfloor m^{7/8}/4\rfloor$. Each fixed cross matrix is uniform for a random graph. Rank $h$ has at most $\binom qh 2^{qh+h(q-h)}$ possibilities by choosing basis columns. A union bound over $3^m$ choices works. Allocate $\Theta(m^2)$ gates per word, giving $n=\Theta(tm^2)$.
* Allow each reader a deterministic read-once program on the changing **source bits** in a private permutation, width $W$ polynomial in $n$, after the other data are fixed. Repeated sign copies in a CNF do not automatically give this property. For $H\le\lfloor(\log m)/16\rfloor$ any product in (2) has at most $(\log m)/8$ orders. Start with disjoint sets of size $\lfloor m/2\rfloor$. For each order take the first half of their union. At least half of one set is there and at least half of the other in the last half. Retain equal floor halves, preserving previous separations, then trim to $q$. Fix all other bits, including the pad. Each program now has one boundary state between the two sides. Enumerating them gives at most $W^{2H}$ rectangles, disjoint by determinism. Pinning contributes only local terms to the bilinear sign. Over uniform sides any rectangle has absolute normalized sign sum $\le 2^{-q/4}$ by Cauchy–Schwarz and character orthogonality at rank $\ge q/2$. Indeed two rows agree as characters precisely when their difference is in the left kernel. Applying this also to the whole rectangle gives product sign correlation at most $(1+2W^{2H})2^{-q/4}$. Taking $m=t^2$ beats the **whole** price (2), so the optimum is $(2+o(1))/t$ under this count condition, with no common order across candidates.

**Self-attack.** Trying to separate all $2^t$ orders at once can exhaust the pool. With all permutations present, even two pairs of vertices can be interleaved. The product-local split does not imply a shared cut for an arbitrary OR. Likewise the polynomial success result for formulas depends on the count condition, including when a formula can perform XOR at every level.

## Loop 5 · Hide a field slope while exposing one coefficient per bit

Choose the least power of two $u\ge\max(2,t)$, $N=4u$, $r=\log N$, $F=\mathbb F_{2^r}$ and a binary basis $\beta_0=1,\ldots,\beta_{r-1}$. The $N$ by $u$ matrix $E$ maps $u$ values on a dimension-$(r-2)$ binary subspace of $F$ to all $N$ evaluations of their unique interpolant of degree $<u$. Order those systematic rows first. Pad the binary tags $x$ to $u$ with zeros and embed them as field symbols $0,1$. Let $X=Ex$. Use only bit $\ell=0$ at each systematic site, all $r$ bits elsewhere. Denote these index sets by $L_j$. Thus $X_j=\sum_{\ell\in L_j}\beta_\ell X_{j\ell}$.

Use independent uniform masks
\[
 b\in U=\{b\in F^N:E^\top\operatorname{diag}(b)E=0\},\qquad
 a\in V=\{a:E^\top(\textstyle\sum_{\ell\in L_j}a_{j\ell})_{j=1}^N=0\}.
\]
Let $d_{jc}$ be the inactivity flag for each label $c$, with both zero beyond the $t$ real tags. At most one flag per site is one. The logical records are pairs of field symbols
\[
          z_{j\ell c}=a_{j\ell}+c\,\beta_\ell b_j+
                               [j\le t]d_{jc},\qquad c=0,1 .       \tag{7}
\]
Here sites are indexed from one. Select $v_{j\ell}=z_{j\ell,X_{j\ell}}$ and require
\[
              E^\top(\textstyle\sum_{\ell\in L_j}v_{j\ell})_j=0.  \tag{8}
\]
In fact the left side is the padded vector $(d_{j,x_j})_j$. The contributions of $a$ and $b$ vanish and the flag changes are systematic. This proves exact acceptance on **every** tag. All bits of $X$ are binary linear and each selected coefficient is affine in its selector with the description fixed. Implement selection by separately gating the two constant records and adding their outputs. Every valid tag has one affine full trace. In an upgrade, delete a flag with the same masks. Only an unselected coefficient at that systematic site changes on any old witness, so all old wires stay literally fixed. The two forced choices also couple to the very same upgraded law.

**Joint distribution with a full witness.** Fix a tag valid for the private data, with masks uniform conditional on both. Given this tag, on the valid side
\[
   v_{j\ell}=a_{j\ell}+X_{j\ell}\beta_\ell b_j,\qquad
   z_{j\ell,1-X_{j\ell}}=v_{j\ell}+\beta_\ell(b_j+D_j),
   \quad D_j=d_{j0}+d_{j1}.                                      \tag{9}
\]
The second equality uses $\ell=0$ wherever $D_j$ can be nonzero. The shift of $a$ in the first equality lies in $V$ by $E^\top\operatorname{diag}(b)Ex=0$. Hence $v$ is uniform on $V$, independent of $b$. The unsplit witness reveals exactly $x,v$ up to deterministic functions. The hidden vector at a site can have very strong dependencies among its coordinates. It is enough that the entire vector is determined by one translated slope and visible data.

Indeed $U$ is the field orthogonal complement of the span of coordinatewise products of pairs of codewords. This span is exactly the evaluation code of polynomials of degree $\le2u-2$ by splitting each monomial between two factors. Its distance is $D_*=N-2u+2$, by the root bound with equality attained by distinct roots. Every projection of $U$ on fewer than $D_*$ field positions is onto, since a nonzero annihilator of such a projection would extend by zeros to a shorter word of that span. Thus even given $x,v$, all hidden records on any such set of sites have the same joint law for every compatible face. An arbitrary linear constraint on the full hidden array need not be private.

**Self-attack.** Treating selector bits as independent field coordinates in the dual is wrong. At a nonsystematic site all $(z_{j\ell,1-X_{j\ell}}+v_{j\ell})/\beta_\ell$ are identical. Packing independent flags on several selector bits of one systematic symbol would in general leak differences of these ratios. We spend one field site per tag. Moreover, projection privacy on $\Omega(N)$ symbols alone would pay for only a vanishing fraction of a binary 3-CNF with $N\,\mathrm{polylog}(N)$ clauses.

## Loop 6 · Make the privacy radius pay for the entire verifier

**Public linear transforms.** Let $V_i$ be the binary span of the first $i$ basis vectors, choose the systematic subspace to be $V_{r-2}$ and set $S_i(Z)=\prod_{\alpha\in V_i}(Z-\alpha)$. Then $S_0=Z$ and $S_{i+1}=S_i^2+S_i(\beta_i)S_i$ by splitting the cosets. Thus $S_i$ is additive, constant on each coset of $V_i$, and distinguishes two different cosets. For degrees $j<u$ use the monic basis $\prod_{i:\,j_i=1}S_i$ indexed by the bits $j_i$ of $j$. At a node of length $2^{i+1}$ split $f=f_0+S_i f_1$ by the top bit. On the child cosets use the two coefficient vectors of $f_0+c f_1$ for distinct known $c$. This butterfly is invertible by subtraction and division by a fixed nonzero difference. Recursing computes evaluation and inverse evaluation in $O(u\log u)$ field additions and fixed multiplications on a coset of size $u$. Invert on the information coset and evaluate on four cosets. Reverse the circuit over the **field** to apply $E^\top$, accumulating contributions at fan-out, with one contribution per wire. This is the field transpose, which need not equal the Boolean transpose of the expanded matrix. Field operations here are fixed binary linear maps costing $O(r^2)$ XOR gates. Total public cost is $O(Nr^3)$.

**First attempt, encoding each coefficient separately.** Choose a full-row-rank binary $r$ by $M$ matrix $B$ with $M=8r$ and row-code distance $d_B\ge M/8$. For independent fair entries any nonzero row combination is uniform. The probability its weight is $\le M/8$ is at most $2^{-M}(1+1/7)^M 7^{M/8}$ by the binomial generating function. Union over $2^r-1$ choices is less than one. For each logical coefficient separately take a uniform $w$ with $Bw=z$ in basis coordinates. Then split each bit of $w$ into $R=r$ uniform bits of prescribed XOR. Only these final bits are printed, one fixed-size record per bit, with independent local coins conditional on logical coefficients. A coupling for all upgrades chooses uniform kernel elements once, uses a fixed linear right inverse for $B$, and inserts a change to a split sum in its first copy. This preserves the specified conditional distributions simultaneously.

**Clause order matters.** For each printed bit force a new wire to the corresponding selector $[X_{j\ell}=c]$ if the bit is one and to a pinned zero otherwise. Two binary implication clauses suffice, using a public zero variable. The layout and lengths are fixed, and every varying identifier bit is a constant or signed copy of that one printed bit. With fixed indices, use a pinned true variable and two guarded implications to force the output to the printed bit on a true selector, plus one implication to force zero on a false selector. Use one separate product wire per printed bit. Only **after** those products, sum copies by XOR chains, apply $B$, add the selected records and check (8). Each binary XOR takes four forbidden-tuple clauses. All public computations have unique traces. Every unselected product and its own partial sums are zero, including after each upgrade. With fixed printed data the wires are affine on the tag cube. There are $\Theta(Nr)$ coefficients, each with $MR=O(r^2)$ product and summation wires and an $O(rM)$ decoder. Together this uses $\Theta(Nr^3)=O(t\log^3(t+2))$ variables and clauses including public work.

The witness now reveals all the selected **splits**, from which the selected values can be decoded. All other wires are recoverable from them and the tag. These splits are conditionally independent uniform encodings of $v$ and hence reveal nothing more about $b$ or the face. Conditional on them, apply (9) to the hidden side.

A proper subset of the copies of a given sum is independent of that sum. Any fewer than $d_B$ complete sums in one coefficient are uniform independently of its value by the same annihilator argument applied to $\ker B$. A site needs at least $R d_B$ sampled hidden bits before any coefficient there can depend in law on the slope. For a fixed sample of fewer than
\[
                            R d_B D_*=\Omega(Nr^2)                 \tag{10}
\]
records, fewer than $D_*$ sites can be so exposed.

**Self-attack and correction of the accounting.** Equation (10) by itself is **one log short** of the entire verifier cost. The $r$ selector bits at a nonsystematic site all use the same slope. In fact the sampler can read all hidden copies for $\ell=0$ at every site, using $O(Nr^2)$ queries. By (9) and the visible vector this gives $b+D$. Then $E^\top\operatorname{diag}(b+D)E$ is the diagonal matrix of systematic flags. We therefore change the printed representation as follows.

### Final construction · Share the multiplication matrix jointly

Replace the separate encodings above, including the logical selector pairs, by one local linear map per field site. Keep $E,U,b$ and (8) with the site output in place of $\sum_\ell v_{j\ell}$. In binary column coordinates write $M_s$ for the $r$ by $r$ matrix of multiplication by $s\in F$, so $M_1=I$. Choose $M=64r^2$ pairs of binary columns $(u_k,v_k)$ of length $r$ such that
\[
 \mathcal L(h)=\sum_{k=1}^M h_k u_k v_k^\top
\]
is onto the binary matrices and every nonzero matrix functional on this output induces a word of weight at least $M/8$ on the $h$ coordinates. Indeed for a nonzero matrix $W$ and independent uniform columns, $u^\top Wv$ is one with probability at least $1/4$. Over $M$ trials the probability of weight below $M/8$ is at most $2^{M/8}(7/8)^M$ by the expectation of $2^{-\mathrm{weight}}$. Union bound over $2^{r^2}-1$ functionals gives less than one, proving both requirements. Fix any $\kappa$ with $\mathcal L(\kappa)=I$.

Use $h_j$ independently uniform given $\mathcal L(h_j)=M_{b_j}$ conditional on the slopes. Choose independent uniform binary offsets $a=(a_{jk})$ subject only to
\[
           E^\top(\textstyle\sum_k u_k a_{jk})_j=0,               \tag{11}
\]
interpreting the sum at each site as a field element. Write $\sigma_{jk}(x)=v_k^\top X_j$ in bit coordinates. At a forced site let $\tau_{jk}$ be that selector evaluated on its allowed bit (the field element 0 or 1). Else take $\tau_{jk}=0$. For the same forced-site indicator $D_j$ as in (9), the two **binary** logical records are now
\[
         z_{jkc}=a_{jk}+c\,h_{jk}+D_j\kappa_k[c\ne\tau_{jk}].      \tag{12}
\]
Split each of these individual bits directly into $R=r$ uniform XOR copies. There is no additional $B$ layer. Gate each copy by $[\sigma_{jk}=c]$ **before** summing as above. Let $w_{jk}$ be the selected bit. The site output is $\sum_k u_k w_{jk}$. Pin the field transpose of these outputs to zero.

For any tag the contribution from $h$ at site $j$ is $\mathcal L(h_j)X_j=b_j X_j$. The offset and slope sums vanish after the transpose. At a forced site with legal label $y_j$ the additional site vector on any input is
\[
          \sum_k u_k\kappa_k\,v_k^\top(X_j+y_j)=X_j+y_j .
\]
It is precisely one on a wrong label and zero on a right label. The systematic rows therefore enforce the intended face exactly. A selector may be constant on both labels. Even there the prescription in (12) changes only an unchosen coefficient when removing a flag. Couple by keeping all masks and split coins, inserting the bit change in the first copy. Every old product, accumulator, selector, public transform and trace bit stays fixed. Only binary linear operations and products by fixed description constants are used, so the unique traces remain affine.

For fixed valid $x$ we have $w_{jk}=a_{jk}+\sigma_{jk}h_{jk}$. This shift lies in the kernel (11). Thus $w$ is uniform on that kernel independently of $b,h$, even conditional on the face and tag. The opposite logical bits are
\[
          z_{jk,1-\sigma_{jk}}=w_{jk}+h_{jk}+D_j\kappa_k.          \tag{13}
\]
Given the full witness, the selected splits are known, and the remaining wires are deterministic from them and $x$. Conditional on $w$ the selected splits have independent uniform laws with those sums. Hence $b,h$ retain their original joint law. The hidden coefficient differences $h_j+D_j\kappa$ are uniform preimages of $M_{b_j+D_j}$ independently given $b$. In particular each site's fewer than $M/8$ coordinates are uniform independently of that site's slope and flag by the annihilator argument for $\ker\mathcal L$. Translation must be by a preimage of the **whole identity**, including contributions on selectors constant at a systematic tag. Omitting them merely because they do not affect (8) could spoil the hidden law.

For a fixed query set charge a site only if it completes at least $M/8$ hidden logical bits there. Proper subsets of any split give independent uniform observations, regardless of the sum. Uncharged sites' observations are therefore independent of the translated slopes even when all charged sites are fixed. Fewer than
\[
                      R(M/8)D_*=\Omega(Nr^3)
\]
record queries charge strictly fewer than $D_*$ sites. On those sites the entire vector of translated slopes is uniform by Loop 5. This proves equality in law jointly with the whole witness, including observations of visible copies, public clauses and repeated queries. A clause record reveals at most one printed bit. Fix the sampler's coins, then each transcript determines a fixed queried set, proving the same conclusion for adaptive sampling.

Selectors and site sums cost $O(Mr)$ XOR gates per site and copies and gating cost $O(MR)$. Together with both transforms the cost is $\Theta(Nr^3)$ binary variables and clauses. Hence the privacy radius is a **constant fraction of the entire cost**. The masks and local lifts are sampled when constructing the instance and are never supplied as auxiliary witness variables. No efficient sampling assumption is needed.

This is single-description privacy for any common valid tag sampled independently of the masks conditional on the private data. In particular with fair forced labels and an independent uniform witness from the solution set, the tag is uniform at every level, so the level itself is hidden. A tag selected by inspecting the masks, or a second reference description revealing changes, is outside this guarantee. The bound concerns clause records, not arbitrary parity queries. Independent constant-many copies for different flag bits preserve the asymptotic cost and privacy fraction, with an upgrade allowed to remove all flags for the unchosen label at once.

**One simultaneous application.** Use $D+1$ independent copies indexed by bits of inactive words, where $D$ is fixed. A legal label has word zero. The other label, when present as an inactive option, has a uniform nonzero word. In a bit-copy set a flag exactly for a one of that word. This gives the same privacy conclusion for every compatible data string. In a random order of upgrades stop at $\lfloor t/2\rfloor$. Conditional on the masks, split coins, old free set and forced labels, every old witness is fixed independently of the inactive words. In (12) a changing flag only toggles the designated copies of records for the known opposite selectors. Each description bit is therefore constant or a signed single-word-bit projection, even on the zero substitution. The [55X punctured phase inequality and rejection-list reduction](../seam_55x_witness_hidden_3cnf_deg4_phase_and_ac0p_isolation/SEAM_REPORT.md) apply unchanged for any fixed prime to readers accepting when **some** degree-$D$ polynomial is nonzero. They give average loss $O_{p,D}(1/(t-j))$, hence $O_{p,D}(1/t)$ by (1) stopped at half. For the reverse bound choose a random binary affine hash of tags and a uniform length in $1,\ldots,t+1$. At length $j+1$ the expected number of zeros is $1/2$ and expected ordered distinct pairs at most $1/4$, so singleton probability there is at least $1/4$. Thus these private instances have value $\Theta_{p,D}(1/t)=\Theta_{p,D}(\log^3 n/n)$ for that gate direction. This consequence uses 55X as a lemma. It does not establish the zero-conjunction conclusion without the count assumption.

## Replay, mutation audit and scope

I used `spectre` for the signed spectrum, puncture and Lagrange checks, `margins` for finite matching experiments, and `echelon.py` and `peak.py` for the small moment system and its exact LP certificate. The probe has no project imports. The outside theorem statements in Loops 2 and 3 are inputs to the arguments. The finite cases cannot certify those theorems or the asymptotics.

Run from the repository root.

```sh
p=rhofloor/sketches/blueprints/seam_58x_depth2_ac0p_past_third_and_superquad_formula_isolation/probe_seam58x.py
taskset -c 4 ./tools/mutate "$p" --core 4 --seed 58 --limit 8 --check-opt
taskset -c 4 python3 "$p"
taskset -c 4 python3 -O "$p"
```

Both modes exited zero with empty stderr and identical **196 bytes** on stdout. SHA-256 of stdout is `01812aa1486ecbd47dfcbaa5fd63c6080eb12e30f3c5ddb1afeb41704737a26c`. SHA-256 of the probe source is `e89a98886d3af76fae4d6f11aff9e102dd9069200e1ee6ee6bb73f459be83bdf`. Final mutation sample **8/8 killed** in each mode, seven by exception and one by changed stdout, from 1,549 candidate edits.

Two earlier survivors were examined. Changing the upper feasibility guard $K-r$ to $K+r$ admitted impossible counts whose binomial coefficients were zero anyway. The probe now checks the boundary separately and compares each individual probability to the hypergeometric formula. Changing the affine permutation offset from $+3$ to $-3$ supplied another valid order that passed the separation theorem. The test now independently inverts the intended permutation, including its offset. An intermediate run flagged a difference between two killed fourth-moment mutants. The truncated tracebacks included different temporary directory suffixes, with identical failing values.

The **362,376** exact checks in 91 groups include the following.

* All ordered count powers on four bits for three spectra, pattern matching through degree nine, the first unequal moment, Chebyshev values inside and outside the interval, and separate marginals of both paired puncture orientations.
* Every proposed ternary row on nine coordinates after two commitments with three disjoint bases, binary rows and the repeated-pivot trap. The tests check union size, ranks, residual width and 170,687 individual unit-coordinate identities. They check signed substitutions and compression at primes 2, 3 and 5.
* The four-point interpolation distribution, pullbacks by surviving columns, exact fourth moments, adaptive fraction changes, signed Walsh inversion, pair survival, private-order splits and every rectangle for every two-by-two binary cut.
* The field transform on four subspace sizes in $\mathbb F_{16}$ against direct Lagrange interpolation. A smaller $\mathbb F_4$ instance with $N=4,u=2$ uses a different constant rate to make exhaustive tests small. It checks the adjoint identity, the square dual, all 1,024 mask choices of Loop 5 across all nine faces, 16,384 upgrades and 65,536 hidden vectors. The separate-coefficient test has first distinguishing weight eight.
* For the **final** lift, all nine nonzero outer products in binary dimension two give 512 coefficient vectors and 32 preimages per matrix. The probe checks all local projections below distance four, the full identity shift including constant selectors, both gated outputs on upgrades, opposite bits and site syndromes. At two systematic sites with two copies per bit it computes the first distinguishing character weight **16** by exact local Fourier sums and checks an adaptive transcript. The field, lift and copy tests are modular, without enumeration of all their joint random tapes.
