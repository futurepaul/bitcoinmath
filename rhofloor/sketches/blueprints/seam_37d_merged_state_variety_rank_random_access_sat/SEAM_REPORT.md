# Seam 37D · Merged states, local rank and random-access SAT

Stage 1. Base `8e930a5776e0155a9e57bab58bb0bee205bf45de`. Starting point is Seam 36D, *Transition certificates for random-access SAT*, especially sections 3 and 9, read in the sibling checkout. [Exact finite probe](probe_seam37d.py). All logs are binary. No priority claim.

## Answer and boundary

There is a padding-invariant charge giving polynomial time bounds for a **strict extension of the zero-terminal-degree affine search model** of 36D §3 and for a second class allowing noncommuting three-state permutations. Both permit unrestricted vertex addresses. The selector version in §9 even allows the entire answer of the first test as a free sign and improves the degree dependence of the signed bound of 36D §7 on a different family. There is also a counterexample to obtaining the charge upper bound from correctness of a fast SAT solver on all instances. **The unrestricted small-space time problem remains open here.**

Let $T$ count encoded bits, $t$ probes, $S$ persistent bits at a cut, $L=T$ the maximum epoch length and $e$ the number of epochs. For time consequences use $e=\lceil t/T\rceil$ or a decomposition with $e=O(1+t/T)$. All programs are nonuniform leveled bit branching programs (BPs) with free clock. Store all information crossing a cut. Unless specified otherwise the whole state also fits the claimed space. A bounded-word simulation must justify the same transition hypotheses and charge the bit probes. No RAM simulation theorem is assumed.

| Main conclusions on ordinary 3-CNF families | Hypotheses |
|---|---|
| A product of two mean path loads is at least $2^{(\sqrt2-1)n}$, with $n=\Omega(T)$ | §4. Exact suffix identities over $\mathbb F_3$, arbitrary cancellation, any one balanced split chosen after inspecting the program. Uses the spectral-plane theorem. |
| $2^a(K+R+1)=\Omega(T)$ | §5. Real bounded terms with $K$ bits of normalized cost, adaptive codimension-$a$ searches with $R$ hits. Even **different** balanced splits per complete term. Includes arbitrarily overlapping sound indicator covers and bounded-error signed computations. Elementary matrix proof given the expander. |
| $4^a(K+R+1)=\Omega(T)$ | §6. Ternary-field signed identities with the same adaptive searches, one split, using Fourier rigidity. For constant error or arbitrary existential overlap the right side in the corresponding bound with $2^a$ is $\Omega(\sqrt T)$. |
| $e[S+1+q\log(2+T/q)]=\Omega(T)$ | §7. Within each epoch up to $c$ ternary streams, at most $r$ rank-two layers in their relevant suffixes in total, $q=c+r\ge1$. Arbitrary single-bit addresses per vertex, even after adding the constant-codimension searches at $O(S+1)$ hits per epoch. |
| $(r+1)\log(2+t/(r+1))=\Omega(T)$ | §8. **Every** exact total deterministic width-three BP has an input with at least this much cost in its surviving rank-two layers. No epoch assumption. Matching order on the family by explicit ternary programs. |
| $2^{a+\lambda}(\lambda+2)(K+R+1)=\Omega(T)$ | §9. Selector family. Real terms can include arbitrary signs of the old data, all degree-$(\lambda+1)$ binary signs, and low rank with access to every selector. Independent of the spectral-plane theorem. |

For example, with $S=O(T^\delta)$, $0<\delta<1$, one gets $\Omega(T^{2-\delta})$ with $O(S+1)$ bits of local cost per epoch and constant-codimension searches at $O(S+1)$ hits. With $q=O(T^\delta)$ one gets $\Omega(T^{2-\delta}/\log T)$ in the ternary model. The family itself has a linear-probe constant-width solution outside those restrictions.

## 1. Loop I · behavioral equivalence passes the padding test

At a clock boundary let $f_u(z)$ denote the final sign from state $u$ on the same full read-only input $z$. Use $(-1)^{\text{answer}}$ for deterministic decisions. For nondeterministic programs the answer is existence of an accepting continuation. For outer randomness fix the coins first. Equality of these functions on a specified input set merges states. The choice of set matters. We use the whole encoded family, without conditioning on how $u$ was reached.

This relation need not respect individual edges. One vertex dispatches on $x$ to the two constant residuals $0,1$ in bit notation. A second always goes to a vertex whose residual is $x$. Both have behavior $x$. Their next classes differ. This precludes a mechanical inference of a unique transition on the quotient. Representatives work for a deterministic replay because each replacement preserves the answer on the **same input**.

Here is a more permissive rule. At each cut choose a nonempty list of actual residuals with duplicate functions identified. Use the initial function alone at the first cut and constants at the end. For every listed function require an identity on the family
\[
                    f_{iu}=\sum_{v,j} C_{iuvj}\, f_{i+1,v}.             \tag{1}
\]
Products are pointwise. We may use the reals or $\mathbb F_3$ throughout. Each coefficient is a function on inputs. A deterministic replay groups outgoing endpoints by their future, giving indicators of unions. One may instead route to **any** endpoint giving the right future on that input, split coefficients, cancel, or omit all unused states. Existence in a nondeterministic BP alone does not justify summing path counts. We give separate cover results.

Prepend the scan, hold and clear of 36D §9, joining at the single original start vertex. Every new cut before restart has exactly one residual, the old initial function. All new links can be the constant one. Conversely, on deleting the prefix up to the restart cut every identity below it is still available. In the local bound of §4 the product of the two new factors at each link is at least one. In its mean formulation the total coefficient along each new scalar link is identically one, since the residual is nowhere zero. The local loads then have product at least one as proved there. Thus the infimum is **unchanged** for aligned cuts, including arbitrary subdivisions of the new prefix. With an epoch spanning the join one may insert the restart cut at cost one additional epoch for the upper-bound construction. No fixed-clock phase convention is needed. The same reasoning discards any inserted segment whose new residuals merely duplicate the old lists with identity links when the old cuts are retained. We only assert exact equality of the infima for the single-residual prefix.

**Attack.** Make a counter decide the answer. Force the public dictionary values of short binary names to the bits of their weight modulo three. Read named entries, add the residues with constant-size tables and force the output. Section 3 gives the packing details with another dictionary function. All three states at a cut with at least two bits remaining have different futures. After at least two scanned bits they are all reachable. Similarly use six states with five bits on each side.

The old degree problem survives on these residuals. For a nonzero support on one residue, write $z_i=\omega^{x_i}$ with $\omega$ a primitive cube root in an extension in characteristic two. Each of $z_i,z_i^{-1}$ gives an invertible affine basis change per bit. Multiplication by $\prod_i z_i$ takes degree-$b$ expansions in inverse coordinates to monomials of sizes $\ge m-b$ in forward coordinates, on $m$ live bits. On the support this multiplication is scalar. Hence $b\ge m/2$. For modulo six in other characteristics use $z_i=(-1)^{x_i}$ and the forced parity. Even the merged endpoint can require linear degree. But across **every** split the residue indicator is the sum of at most six products of two one-sided predicates.

## 2. Loop II · ordinary rank, a useful comparison, then a folded stream

For a split into $x,y$ use matrix rank with rows $x$ and columns $y$. A sum costs at most the sum of ranks. Entrywise multiplication costs at most their product by distributing rank-one decompositions. Thus with one coefficient of rank $\le 2^b$ per pair in (1) and at most $2^S$ next states, the initial sign has rank $\le 2^{e(S+b)}$. This proof is self-contained. It tolerates arbitrary one-sided preprocessing, alternating literal sums modulo six and any amount of dead state.

**Attack A.** Compare two $n$-bit strings for equality by streaming matching pairs, remembering an accumulated mismatch and the current first bit. The equality matrix is the $2^n$-dimensional identity. A strict comparison has rank $2^n-1$ by triangularity. Both answers can be implemented as ordinary SAT outputs, packing short-word comparisons and combining the equality and order flags lexicographically. Each comparator state can matter. Equality is a sum of singletons, one possible label on each side. Strict comparison has rectangles indexed by the first differing bit and common prefix, at most $n$ choices per side. Counting **local** choices in place of total rank will absorb both examples.

**Attack B.** Label the three states by $\mathbb F_3$. For a pair of bits $x,y$ perform translation by $-x$, conditional negation by $y$, translation by $x$, conditional negation by $y$. The net translation is $((-1)^y-1)x=xy$ in the field. Repeat this without compression. The zero predicate for $w=\sum_i x_i y_i$ has rank $1+n+\binom n2$ over $\mathbb F_3$ by $1-w^2$. Its rational rank is
\[
             \sum_{0\le j\le n,\ j\not\equiv3\bmod6}\binom nj .
\]
Indeed the subset incidence matrix is invertible by triangularity. Expanding in squarefree products of the $x_i y_i$ diagonalizes the matrix by incidence congruence. For degree $j$ the rational diagonal entry is $\sum_{3\mid h}(-1)^{j-h}\binom jh$ with $0\le h\le j$. For $j>0$ it is $((\omega-1)^j+(\bar\omega-1)^j)/3$ over the complex numbers, zero exactly at $3\bmod6$. This motivates the field choice.

Now append the map $D=(0,1,0)$ in image-list notation **after each pair**. On starts $0,1$ the result is XOR by $xy$. Consequently a linear stream on three states gives the Walsh sign $H_n(x,y)=(-1)^{x\cdot y}$, of full rank in odd characteristic since $H_nH_n^\top=2^n I$. The third state is scratch space that is repeatedly recycled. It cannot just be deleted. Grouping both members of each pair on the same side makes that particular stream cheap. The next target lets the analyst choose the split after seeing the machine, including such regroupings.

## 3. Loop III · change the split, keep a linear bit count

Use $d=m^2$ raw bits, $m=2^h$. Take the eight-regular Margulis graph on $(\mathbb Z/m)^2$ from Hoory, Linial and Wigderson, *Expander Graphs and their Applications*, Construction 8.1 and Theorem 8.2. Its four forward maps are
\[
 (i,j)\mapsto(i+2j+b,j),\quad (i,j)\mapsto(i,j+2i+b),\qquad b=0,1,
\]
and the other four are the inverses. We use the cited nonconstant eigenvalue upper bound $5\sqrt2$. Remove loops and identify parallel edges **before** forming the binary polynomial. Write $E$ for the resulting simple edge set and
\[
                    Q(z)=\bigoplus_{\{u,v\}\in E}z_u z_v .
\]
Choose either polarity. On the SAT test enforce $Q=1$ and on the UNSAT test enforce $Q=0$, so positive answers have $Q=1$ in both tests. The sign is $(-1)^Q$. Swapping either polarity changes only a global sign.

For any split $X,Y$ each of size at least $d/3$, applying the eigenvalue bound to the centered indicator of $X$ gives at least $(8-5\sqrt2)|X||Y|/d$ crossing edges counted with multiplicity, by the Laplacian quadratic form. Each simple edge accounts for at most eight. Greedily choose a crossing edge $xy$, deleting all crossing edges whose left endpoint neighbors $y$ or whose right endpoint neighbors $x$. This deletes at most $128$ edges including $xy$. It gives a matching of size
\[
               n\ \ge\ (8-5\sqrt2)|X||Y|/(1024d)=\Omega(d)             \tag{2}
\]
with no extra **cross** edges among the chosen endpoints. Within-side edges are harmless. Every fixing of the other bits yields $H_n$ times row and column signs. Thus the cross adjacency over $\mathbb F_2$ has rank $h_X\ge n$. In fact the full sign matrix has rank $2^{h_X}$ over every field of characteristic different from two. Remove local signs. The rows are characters of $Y$, with $2^{h_X}$ distinct choices, each repeated $2^{|X|-h_X}$ times. Orthogonality proves the claim and gives real operator norm $2^{(d-h_X)/2}$. Write $n_*$ for the minimum size from the greedy construction over balanced splits.

### Packing and ordinary SAT correctness

Take $w=2\lfloor h/2\rfloor$ at large $h$. A public dictionary has $2^w$ variables, with a dedicated name prefix followed by $w$ address bits. Force each by a unit to the XOR of the paired products of consecutive bits in its address. Group edges in public order in batches of $w/2$. Put their endpoints' **raw bits** in consecutive address positions, filling the last batch with zeros. Introduce a wire per batch, equated to its named entry by the two implications. Use the same name in both clauses. An XOR chain on these wires computes $Q$. Exclude each of the four wrong triples of a binary XOR by one clause and pin the final output by a unit. Repeat the last literal to fill a short clause. Every raw bit occurs because every vertex has a neighbor. Dictionary units force all reads, and the chain forces a unique extension on mentioned variables exactly when the pinned equality holds. No witness can supply false read answers.

Here $2^w\le\sqrt d$, so the record count is $O(d/\log d)$ and each name takes $O(\log d)$ bits. High prefixes and unused name positions are public. Use a fixed-width clause encoding with a delimited core and ignored length padding, or fill extra complete records by tautologies. For a fixed sufficiently large constant $C$ choose the largest $h$ with $C4^h\le T$. Then $d=\Theta(T)$ at every large padded length. Every private pin is **one projection**, with only a constant number of occurrences per bit. No XOR label or lookup result is supplied in the input. Throughout, partitions refer to the independent coordinates, with all occurrences identified. CircuitSAT can use constant gates for dictionary values and a projection from each named gate. The counter and comparison examples in sections 1–2 use a constant number of dictionary bits and a constant gate table per batch.

**Attack.** The program can simply visit the edges in public order, running the folded stream of §2. All balanced partitions are now expensive simultaneously. The family is hard for the proposed cheap *description* of an epoch, yet easy for an unrestricted epoch. We must identify what the fold changes and how often a real machine must use that resource.

## 4. Loop IV · a rank charge for locally selected continuations

Fix a balanced split and abbreviate $N_x=2^{|X|},N_y=2^{|Y|}$. For a link in (1) allow a matrix $M$ on $A\times B$ extended by zero, with $A$ a set of left inputs and $B$ a set of right inputs. Omit zero links. Attach positive weights $l,r$ with $lr\ge\operatorname{rank} M$. Multiple links between two vertices, even with cancelling signs, are allowed. A path uses one link per epoch. Its two sets are the intersections on the two sides, its weights $l_P,r_P$ are the respective products, and its matrix is the entrywise product times the terminal constant. The rank on its rectangle is $\le l_Pr_P$. Empty intersections have zero contribution to the matrix sum.

Define
\[
 L(x)=\sum_{P:x\in A_P} l_P,\qquad R(y)=\sum_{P:y\in B_P} r_P,\qquad
 \mathcal B=\sqrt{\mathbb E_x L(x)\,\mathbb E_y R(y)} .
\]
One can minimize over all the lists, identities, weights and the common split. For a local sufficient condition bound the outgoing version of each sum (one step at a time) by $L_i,R_i$ at **each** vertex and own input. Then $\mathcal B^2\le\prod_i L_iR_i$ by induction. Taking $\max(1,L_iR_i)$ also works. For a scalar identity link with total coefficient one, each pair $x,y$ sees some nonzero term. Hence its two local sums have product at least one for every pair, even at their separate minima. This proves the claim in §1 for mean loads as well. Here one retains all formal paths, including ones whose opposite-side intersections happen to be empty, in defining the padding-invariant infimum.

For complete terms $P$ put $r(P)=\operatorname{rank} M_P$ and
\[
         B_0=\sum_P\sqrt{\frac{r(P)|A_P||B_P|}{N_xN_y}}\ \le\ \mathcal B.       \tag{3}
\]
The inequality is Cauchy–Schwarz. It also holds with product upper bounds on ranks. For example equality of arbitrary strings computed on the two sides is a family of matching-label rectangles with local loads one. Whole lists of equalities can be concatenated. On each matching label the matrix may be different, even a separately chosen matrix of rank $b$ at cost $\sqrt b$. An order comparison on two $k$-bit local keys costs at most $k+1$ by the first-difference expansion. Dense arbitrary interactions still cost at most the square root of ordinary rank. Locality concerns **representations**, with no count of visits to either side.

### The spectral input and its application

The following exact field argument uses a recent external theorem. For precise references, OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors* and *The logarithmic exponent of finite Fourier transforms* (November 24, 2026), as stated together in Cao, Qi and Wang, *Separating PHcc from PSPACEcc via Walsh-Hadamard Rigidity*, arXiv:2612.21418v1, Theorem 2.1 and the axis identities in §2.1. Compare Tomar, *Lower bounds for inner product and Kronecker powers*, arXiv:2612.00720v5, Theorem 4.5 for the depth-two linear circuit application. We take the spectral-plane and Fourier results as inputs, including in §6. They are preprint dependencies. No numerical tensor-price experiment is used as a proof.

For clarity, place the indices of $\sum M_{ij}e_i\otimes e_j\otimes e_i\otimes e_j$ at the corners of a unit square in reading order. The cited spectral point $\Phi$ over the algebraic closure is subadditive, and
\[
  \Phi(H_n)=N^{(1+\sqrt2)/2},\qquad
  \Phi(M)\le \sqrt{|\operatorname{supp}M|\operatorname{rank}M},\quad N=2^n.       \tag{4}
\]
Indeed the base-two log price at unit height and width is $2\log\Phi$. By convexity and homogeneity it is at most the sum of the prices at the two axes. Those collapsed tensors are an entry diagonal and a duplicated-basis matrix, of ranks support size and matrix rank. The Fourier formula gives price $(1+\sqrt2)n$ since two is invertible. Scalar extension does not change matrix rank.

Restrict to any matching in (2) and multiply out the one-sided signs. Rank and support size of each restricted term cannot increase. On every pinned slice (4) applied to the sum forces the analogue of $B_0$ with denominator $N^2$ to be at least $N^{(\sqrt2-1)/2}$. Average over pins. Each rectangular fraction on a side has mean its original fraction. Cauchy–Schwarz on the square roots bounds the mean restricted sum by (3). We get
\[
                 \boxed{\mathcal B^2\ge B_0^2\ge 2^{(\sqrt2-1)n}}.             \tag{5}
\]
If only entry ranks are of interest, §2 and the exact $2^{h_X}$ rank give the stronger $e(S+b)\ge h_X$ directly. Equation (5) buys equality guards, local branching and weighted sums. Its coefficient is the square-price gap. We do not claim an optimal decomposition constant.

**Attack.** A last mismatch may occur in any of $T$ positions. Even with equality guards one can pay a factor $T$ per two-state scan by listing last resets. Also, any bound on mean products for one common split may fail in the presence of record-dependent splits. We next remove the location cost and, over the reals, the common-split requirement.

## 5. Loop V · affine decisions over a locally selected matrix

A complete term is now $M\,g$, where $M$ is as in (3) and $g$ is a Boolean tree on the **raw cube**. A node tests membership in an affine subspace over $\mathbb F_2$ of codimension at most $a\ge1$. On paths reaching one there are at most $R$ memberships, called hits. Tests may depend on previous outcomes. Different terms may have different trees. In (3) charge **the ungated** $M$, using its full rectangle. Set
\[
 K=\lceil\log\max(1,B_0)\rceil,\quad s=K+R+10,\quad j=128\cdot 2^a s .
\]
In a path expansion use a fixed tree per link term and concatenate the trees, stopping at the first rejection. The sum of hit budgets suffices. A later matrix depending on an unrecorded tree leaf would need a separate argument.

### Uniform truncation with nonuniform term selections

Resolve each test by independent binary equations conditional on the current affine space, stopping at a mismatch. Skip implied answers and use forced test outcomes. Each fresh answer is fair under uniform input conditional on the past. Write a match as one. On an accepting run a completed stretch of $a$ consecutive fresh ones entails a hit, even starting inside a test. An inconsistent test is skipped as a whole, so a fresh match cannot finish in a forced failure. The mean waiting time from $i$ trailing matches is $2^{a+1}-2^{i+1}$ by the first-step recursion with zero at $a$. Hence a block of $4\cdot 2^a$ fresh answers contains such a stretch with probability at least half. Pad the random stream independently after stopping. Count successes in the first $32s$ disjoint blocks by $Z$. A positive run using at least $j$ fresh answers has $Z\le R$. Since $\mathbb E 2^{-Z}\le(3/4)^{32s}$, Markov's inequality gives
\[
        \tau=\Pr[g=1,\ \text{at least }j\text{ fresh answers}]
              \ \le\ 2^R(3/4)^{32s}.                                      \tag{6}
\]
This is the search argument of 36D §3. Its uniform law **does not hold conditional on an arbitrary rectangle**.

Instead, if $p=|A||B|/2^d$, the lost mass intersecting a term is at most $\min(p,\tau)\le\sqrt{p\tau}$. Sum this over nonzero matrices. Thus all terms together lose at most $2^K\sqrt\tau\le 2^{-s}$, by $(3/4)^3<1/2$. This bounds the mass of the union of changes, even under cancellation. In a bounded real sum it also bounds the mean absolute loss when each matrix has entries of magnitude at most one. No count of the terms was used. In the weighted real version below apply this argument to the absolute weighted loss, without asserting the union bound for weights below one. Each retained tree has at most $2^j$ positive leaves, each an affine conjunction of codimension at most $j$.

### Real theorem with a different split per term

Let $\chi=(-1)^Q$. For a real matrix of magnitude at most one on its rectangle and an affine conjunction $C$,
\[
 |\mathbb E \chi M 1_C|
   \le 2^{-n_*/2}\sqrt{p\operatorname{rank}_{\mathbb R}M}.                  \tag{7}
\]
Expand $1_C$ as an average of signs of the binary linear combinations of its equations, with constants included. Each such sign separates across **any** split. Thus the signed target has the same operator norm as in §3. In the matrix inner product use that norm times the sum of singular values of $M$, at most $\sqrt{\operatorname{rank} M}\,\|M\|_F$, and $\|M\|_F\le\sqrt{p2^d}$. Normalize by $2^d$. Nonnegative or signed scalar weights may also be absorbed by multiplying the corresponding summands of (3) by their absolute values in this real argument.

The absolute correlation of a sum, or the sum of the absolute term correlations, is therefore at most
\[
                  2^{K+j-n_*/2}+2^{-s}.
\]
For a sign decision with error at most $1/3$ this must be at least $1/3$ after averaging coins. For an exact existential cover use indicator terms, each supported on positive inputs. Their absolute correlations equal their masses and must sum to at least the positive density, $1/2\pm 2^{-n_*/2-1}$ by the same norm estimate. This includes arbitrary overlap without using path counts as answers. It also works with perfect soundness and constant completeness by adjusting the additive constant in $s$. We obtain
\[
                    2^a(K+R+1)=\Omega(T).                                \tag{8}
\]
Here $K,R$ may be uniform upper bounds for every coin fixing. For path costs from §4 use a common split along a complete path, or establish (3)'s normalized **sum** bound directly in the different splits. Arbitrarily switching splits inside products does not preserve rank.

This strictly extends the zero-terminal-degree, affine-search record hypothesis of 36D §3 on the raw inputs. Every old record is obtained with $M=1$. With $e$ epochs, at most $2^g$ local choices per fixed boundary pair, local loads at most $2^b$ on each side per fixed boundary pair and choice and $r$ hits per epoch, $K\le e(S+g+b)+O(1)$ and $R\le er$. The product of per-link normalized sums alone would be insufficient because the same small rectangle can recur. For sound covers this count applies when the local factors multiply to indicator terms with replay soundness, using a fixed split for their rank calculation. For signed decisions it applies to (1) with bounded individual products. Thus at constant $a$ and $g+b+r=O(S+1)$ we obtain $t=\Omega(T^2/(S+1))$ for $S=o(T)$.

To see strictness at the level of allowed transitions, test weight modulo six on one side. Rank is one. A fixed residue has constant density asymptotically by the six-root filter. No nonempty affine leaf inside it can have codimension $<|X|/2$ after pinning the other side, by §1 applied to the product of its affine literals. Formula (6), with the number of complete blocks through $|X|/2$ in place of $32s$, excludes even a union of $2^{o(d)}$ old sound trees with $o(d)$ hits and constant $a$. The same applies if duplicated literal endpoints are merged but the two different output residuals must be told apart. This separation concerns descriptions of a transition on a common domain. It makes no claim about a separation of general SAT complexities.

**Attack.** The uncompressed ternary commutator of §2 has exponential real rank. Changing the field loses both the real norm argument and the right to identify a union with its sum. We now deal with these two losses separately.

## 6. Loop VI · compress even a large list of ternary-field terms

Use one balanced split and $M$ over $\mathbb F_3$. For any $\epsilon>0$ there is a matrix of rank at most
\[
                         2^{2K+2j}/\epsilon                               \tag{9}
\]
agreeing with the sum of gated terms outside fraction $\epsilon+2^{-s}$. Indeed discard terms with $\sqrt p < (\epsilon/2^K)\sqrt{\operatorname{rank}M}$. Their total area fraction is at most $\epsilon$ by (3). The sum of remaining ranks is at most $2^{2K}/\epsilon$. Truncate their trees as before. An affine conjunction of codimension $\le j$ says that two vectors of syndromes coincide, after moving the constants to one side. It has ternary rank at most $2^j$. Sum over at most $2^j$ leaves and use the entrywise product bound. If there are no trees take $j=0$ and omit $2^{-s}$. The discard and truncation decisions work simultaneously for **any choice of scalar coefficients**.

The additional external input is Cao–Qi–Wang, arXiv:2612.21418v1, Theorem 3.1 (5), on the same spectral-plane foundation as §4. For $n\ge100$ and $1\le u\le n/100$, a matrix within fraction $2^{-9u}$ of $H_n$ over $\mathbb F_3$ must have rank greater than $2^{\sqrt{nu}}$. Apply this after choosing a matching slice with at most the global error by averaging over pins, and removing the one-sided signs. The comparison requires **agreement of field values**.

* For exact signed identities take $\epsilon=2^{-s}$. Then $\log$ rank is at most $260\cdot 2^a s$ and the error is at most $2^{1-s}$. Take $u=\lfloor(s-1)/9\rfloor\ge s/18$. If $u>n/100$ the conclusion already follows. Otherwise squaring the comparison gives
\[
                         4^a(K+R+1)=\Omega(T).                            \tag{10}
\]
  In particular affine searches and low ternary rank can coexist at the full polynomial time exponent for constant $a$. Equation (5) is sharper without the trees.

* For bounded-error signed decisions fix coins of at most $1/3$ uniform error. For an existential decision, even after such a coin fixing, assume acceptance is the union of the **nonzero supports** of the terms. Use two independent uniform ternary linear combinations of the retained terms and test whether either is nonzero. A nonzero vector is missed with probability $1/9$, and the zero vector is always rejected. The test $1-(1-z_1^2)(1-z_2^2)$ has constant degree. Convert the result to the desired sign. This works with arbitrary overlap, including three identical witnesses which cancel in an unweighted sum. Replay for existential records requires both soundness and completeness. In particular it is insufficient that a merged vertex has one accepting continuation on some other input.
* With $\epsilon=1/100$ in (9), both cases admit a fixing with uniform error $\le 1/3+1/9+1/100+2^{-10}<0.46$ and $\log(1+\operatorname{rank})=O(2^a s)$. Take a good slice. For completeness, a ternary value zero can be replaced by $+1$ using $z+1-z^2$. Randomly translate the Walsh inputs by independent uniform $b,c$ and correct the sign by $(-1)^{b\cdot y+c\cdot x+b\cdot c}$. This preserves rank after the initial replacement and makes error at most $0.46$ at each entry. A sufficiently large constant odd majority of independent copies has error $\le1/512$ by the variance bound. Interpolate that fixed Boolean table on $\{\pm1\}$ over $\mathbb F_3$ and use entrywise products. The log rank stays $O(2^a s)$. Fix the copies by averaging and apply the cited comparison with $u=1$. Therefore
\[
                         2^a(K+R+1)=\Omega(\sqrt T).                      \tag{11}
\]
  For example $K+R+1=O(eT^\delta)$ gives $\Omega(T^{3/2-\delta})$ time for $\delta<1/2$ at constant $a$. The exact linear comparison (10) cannot be inferred by treating a constant outer error as exponentially small.

**Attack.** Even (10) would be vacuous as a structural theorem if the only efficient examples were known low-rank matrices supplied as primitives. The next step extracts the terms from actual arbitrary-address three-state code, including code with very many nonpermutations.

## 7. Loop VII · extract only the ternary maps that still act

Fix the incoming state of an epoch and a stream of length $\ell$. Its three vertices at each level may independently choose their queried bits, and both outgoing targets of each vertex are arbitrary. On each input this specifies a word of total maps $\sigma_1,\ldots,\sigma_\ell$ on $\mathbb F_3$, with later maps acting on the left. The map rank in this section is **image cardinality**. Matrix rank always refers to a communication matrix. In fact the extraction also works if each vertex's controlling bit is an arbitrary function of just one side of the chosen split. Such a function would still have to be computed and paid for by an actual BP.

### Permutation intervals

For a particular layer, consider all possible permutation tables. Their edges form matchings of a bipartite graph with three left degrees at most two. There are at most two perfect matchings. To see this, fix one matching, contract it, and orient the unused choices out of their sources. A different matching switches a union of disjoint directed cycles of length at least two. Outdegree is at most one, so there is room for just one such cycle.

With no permutation the interval is impossible. With one, its test fixes the controlling bits of nonconstant vertices. With two, choose a vertex where the tables differ. Its bit selects the permutation. Every other nonconstant vertex's bit must equal a fixed bit, that selector or its complement. Thus the condition of being a permutation throughout an interval is a single equality $U(x)=V(y)$ of local strings, with one-sided checks included. This is true even when input occurrences repeat. On that event extend the selected table to an unconditional choice of permutations controlled by a **single** local bit per step. The extension need not be correct off the event.

Every permutation of $\mathbb F_3$ is $z\mapsto a_i z+b_i$ with $a_i=\pm1$. Over an interval of length $l$ the product has
\[
                a=\prod_i a_i,\qquad b=\sum_i b_i\prod_{j>i}a_j .
\]
The first matrix has rank one and the second rank at most $l$ because each product separates. The predicate of a specified product $(a_0,b_0)$ on the extension is
\[
                   \frac{1+a_0 a}{2}\big(1-(b-b_0)^2\big)
\]
of rank at most $2(1+l^2)$. A length-zero gap can simply be checked against identity. This accounts for noncommuting permutations even when there is no simultaneous diagonalization of the state updates.

### Erasing earlier merges

On a given input take the **latest** start $p$ of a constant suffix product, or $p=0$ if none exists, indexing layers from one. If $p>0$ the map there is singular, and the suffix strictly after it is nonconstant. If $p=0$ the whole word is nonconstant. Record $p$, the map at $p$ when present, and the positions and full tables of all singular maps strictly after $p$. They all have image size two. Call their number $r(z)$. Also record every intervening permutation product, including end gaps. When $p>0$ do not inspect any earlier layer.

Verify the specified singular tables by local bits, and the gaps by the preceding tests. Compose the recorded products. Require the suffix after $p$ to be nonconstant and, when $p>0$, the product including $p$ to be constant. This suffices for the **latest** condition, since a later constant suffix would force the tested nonconstant product to be constant. Thus a valid signature is unique. The product when constant works for every earlier state. Otherwise apply the full product to the specified start. This proves completeness and soundness, including when the last collapse is caused by a pair of rank-two maps separated by a long word. Charging only the last single rank-one layer would miss that case.

The equality labels of all the gaps concatenate. For one signature each side has at most one matching label candidate. The remaining matrix has rank at most the product of the gap bounds. Hence the contribution to each local load can be taken at most the square root of this product, regardless of the number of different labels. Many early singular layers, even an arbitrarily complicated discarded computation, have disappeared without guessing their values.

### Several streams and the time bound

Here is a concrete sufficient architecture. An incoming state fixes code for up to $c$ ternary streams and optionally $b$ total deterministic binary streams, with later code, starts and durations selectable by previously reported stream outputs. Other controller information crossing epochs is stored in the $S$ bits. Within a stream there is no other evolving control used in its updates. For every history being expanded the total stream lengths fit $T$, and the sum of $r(z)$ on the actual streams is at most $r$ on every represented input. For a row-by-row extraction require this bound from the starts being represented, or justify (1) on the required domain. The controller may use arbitrary cost-free fixed maps of its recorded data in the description. On the physical machine all work still fits the clock and space. Allow also $2^g$ explicitly specified alternatives per boundary pair and multiplicative factors of additional per-entry local loads at most $2^b$ on either side, provided the resulting identity is correct. These last allowances are optional.

A binary stream step is $s\mapsto f_0+(f_0+f_1)s$ over $\mathbb F_2$, with constants or signed literals for $f_0,f_1$. Search backwards for the first $f_0+f_1=0$. At a hit use its $f_0$, otherwise the start, and XOR all subsequent $f_0$'s. A final affine comparison verifies the reported bit. This uses at most two hits. In particular $b$ binary streams cost $O(b)$ output bits and hits, independent of their lengths. Additional affine searches may be attached as in §5.

Put $q=c+r\ge1$. For fixed reported outputs there are at most $\prod_i(1+\ell_i)\le (1+T/c)^c$ choices of starts $p$ (one if $c=0$). At most $\sum_{j\le r}\binom Tj\le [3(1+T/q)]^q$ choices specify the rank-two positions. For the latter bound weight the binomial sum by $z^j$ with $z=q/(T+q)$ and use $z^{-q}(1+z)^T\le z^{-q}\exp(q)$. There are at most $q$ specified singular maps and $q$ gaps, so at most $27^q6^q$ table choices. Products of square-root gap bounds are at most $2^{q/2}(1+T/q)^q$ by the arithmetic-geometric mean, padding with zero lengths. This bound also dominates $\prod_i(1+\ell_i)$ up to the displayed constant. Output histories cost at most $2^{O(c+b+1)}$ by padding the controller tree. For each fixed history these arguments use its own schedule. No extra stream length can be selected from unrecorded data.

The resulting local bounds and §6 give, for exact signed computation with at most $r_0$ extra hits per epoch of bounded codimension,
\[
            e\big(S+g+b+r_0+1+q\log(2+T/q)\big)=\Omega(T).                \tag{12}
\]
For $q=0$ drop its term. With no affine trees use (5), or the elementary ordinary-rank argument if each gap is always a permutation and no large matching-label guards are needed. Arbitrary splits can be chosen **once** for the entire ternary expansion. Prepending inert computation as in §1 costs nothing in the semantic version, whether or not the prefix has this architecture. With $g+b+r_0=O(S+1)$ this gives the advertised time because $t>(e-1)T$ whenever the lower bound on $e$ diverges.

The models allow very long nontrivial straddling computations. For example one may verify a trace of equality between two adaptively computed local data structures, multiply by the answer of the uncompressed commutator, then choose further streams from the reported bits. The trace labels can range over exponentially many values. They must agree for a term to be used. Unchecked independent path choices on the two sides do not qualify.

## 8. Loop VIII · test sharpness, then attack the SAT quantifier

### A necessary resource at width three

Take a single total deterministic width-three BP, with no internal checkpoints, of any finite length $t$. Let $r$ be the **maximum over family inputs** of the number of rank-two layers strictly after the latest start described in §7, counting from the very beginning if no constant suffix exists. Apply that section to this one stream with length cap $t$, no search, constant starts and terminal sign. Equation (5) implies
\[
                   (r+1)\log(2+t/(r+1))=\Omega(T).                       \tag{13}
\]
There is no small-$r$ premise in (13). For linear length some input needs linearly many surviving singular layers. At polynomial length the requirement is $\Omega(T/\log T)$. With $r=0$ the length must be exponential, even though arbitrary nonpermutations can occur in the discarded prefix. The maximum concerns the simultaneous maps defined by the level, not just the edge taken by the current state. It is a necessary resource for **this implementation**. The semantic load infimum need not count all such layers.

### Matching construction

Partition the $O(d)$ edges into blocks of $k$ edges. For the at most $2k$ distinct bits of one block let $f$ be the Boolean XOR of its edge products, viewed in $\mathbb F_3$. On $b'\le2k$ bits,
\[
             f(z)=\sum_{A\subseteq[b']} c_A(-1)^{\sum_{i\in A}z_i},
      \qquad c_A=2^{-b'}\sum_z f(z)(-1)^{\sum_{i\in A}z_i}.
\]
This is Walsh inversion because two is invertible. Negate conditionally on each bit of $A$, translate by $c_A$, then undo the negations. This translates the trit by the corresponding summand. All such steps are permutations. Follow the block by the single fold $D$ of §2. On $0,1$ this XORs the answer bit with $f$. Every suffix is nonconstant, since the whole word maps the two starts to distinct states. For $1\le k\le |E|$ the length is $O(T4^k)$ and the number of rank-two layers is exactly $\lceil |E|/k\rceil$. At constant $k$ use the linear commutator construction as well. This realizes the tradeoff order in (13), with constants in the exponent. For a fixed polynomial time allowance $T^{1+\eta}$ take $k=\lfloor(\eta/4)\log T\rfloor$ eventually.

There is a matching epoch example too. For $1\le S\le T^\delta$ choose $k$ a sufficiently small positive constant times $\log(T/(S+1))$, rounded down at large $T$. Pack $S$ such blocks per length-$T$ epoch, carrying one parity bit across epochs. Indeed $S\,O(k4^k)\le T$ eventually for fixed $\delta<1$. Idle probes align epochs. Each epoch can be a single ternary stream with at most $S$ folds. The time is $O(T^2/(S\log(T/(S+1))))$ on the family and the actual working state fits $O(S+1)$ bits. Consequently simply attributing one unit of rank cost per fold, without its length-dependent factor, would overstate the lower bound. This is a matching result on the packed test, not a general SAT upper bound.

### A useful prefix on a solver correct on all instances

Suppose a solver of a proposed speed exists on **all** strings. Make the following modification, at each length. Compute $Q$ by the folded stream using the public first occurrence of each bit. Check membership in the projection family. Compare every public pin to its prescribed value, and each repeated pin to its first occurrence by rereading the pair. The free clock determines all locations. Keep the answer, membership flag and one scratch bit. On membership return the computed answer with the chosen polarity. Otherwise run the original solver from its initial state. This preserves correctness on arbitrary strings, including on formulas with opposite output unit and on malformed strings under any fixed convention. It also preserves a worst-case error guarantee and works for existential decisions with a deterministic dispatch. It adds $O(T)$ probes and $O(1)$ bits. For the following cut argument the order matters.

Hold the result for $T$ levels **before** checking membership, with only the two answer states at each hold level. A subdivision into intervals of length at most $T$ must have a cut there. On family inputs the later check always succeeds from either state, so these states have **different constant futures**. Every signed description through that boundary must already pay (5) on the preceding segment, even allowing alternative continuations and the most favorable balanced split. If the check had been done first, a waiting fallback vertex might still have the original solver's answer as its residual. This would invalidate the claim about the preceding segment.

This obstructs a solver-specific assertion that every fast implementation admits cheap local representations on this family. It is conditional on the speed class being nonempty. The promise algorithm itself is unconditional. In contrast to the discarded scan of 36D, deleting the computation of the saved bit while keeping dispatch would give a wrong answer. Replacing the entire dispatch by a different solver remains possible. A universal extraction needs additional information, for example a hard family on which the high-cost interaction cannot itself be evaluated with the available resources, or a bound after changing implementations. The expander removes the escape by regrouping disjoint pairs. It does not remove the escape by repeated folds.

## 9. Loop IX · let the entire folded computation be free

The obstruction in §8 suggests a stronger class. Allow an arbitrary Boolean function of **all** the vertex data as an uncharged sign, even when it has full rank across every split. Can a linear-bit test still force large local loads when such functions mix with genuinely two-sided processing of fresh inputs?

Give edge $e$ its own $\lambda\ge1$ independent selector bits $t_{ei}$, collectively denoted by $v$ to distinguish them from probe time. Replace $Q$ by
\[
               Q_\lambda(z,v)=\bigoplus_{e=ab\in E}z_a z_b\prod_{i=1}^\lambda t_{ei}.
\]
Here $d$ still counts vertices and the selector bits are new input positions, independent of the vertex bits. For $1\le\lambda\le(\log T)/8$ choose the largest $d=4^h$ with $C(\lambda+2)d\le T$ for a sufficiently large constant. In §3's dictionary pack $\lfloor w/(\lambda+2)\rfloor$ groups per name, each an edge and its selectors. The dictionary returns the parity of the group products, ignoring any unused positions, with zero-filled last batch. This uses $O((\lambda+2)d/\log d)$ records including the dictionary, and $\Theta(T)$ independent pins counting multiplicity one per variable. The same forced-assignment argument works for both polarities. Now $n_*=\Omega(T/(\lambda+2))$.

### Larger real class

Keep §5's normalized cost, with a balanced split of the **vertices** per term. Rectangles refer to vertex coordinates. The bounded real matrix $M_v(x,y)$ may depend arbitrarily on all selectors. Use its maximum rank over $v$ and a containing rectangle independent of $v$. One may take a full rectangle. In addition allow multiplication by signs $(-1)^P$ obeying the following bound over $\mathbb F_2$.
\[
 \deg_v\!\left(P(x,y,v)+P(x',y,v)+P(x,y',v)+P(x',y',v)\right)<\lambda      \tag{14}
\]
for every four vertex inputs. The following functions qualify.

* **all** functions of the vertex data, including the whole folded answer in §8,
* arbitrary dependence on all data as coefficients of selector monomials of degree $<\lambda$, and arbitrary functions of $(x,v)$ or $(y,v)$,
* every polynomial of total degree $\le\lambda+1$, since surviving monomials use both vertex sides.

The property survives multiplication of signs. A conjunction of any number of equations satisfying (14) is an average of such signs by random binary linear combination. Allow signed expansions with absolute weights included in (3), and affine searches as before. In particular one need not pay per output bit of a system of these equations. For an existential cover the **whole expanded record** must equal its indicator and be sound. Individual signed summands need not be sound. Use one split throughout any path product invoking (14), or bound the cost of the final terms directly.

### A fourth moment with an elementary binary derivative estimate

For one such phase put $W_v(x,y)=(-1)^{Q_\lambda+P}$ and $D_0=N_xN_y=2^d$. We claim
\[
    \mathbb E_v\,\frac{\|W_v\|_{\rm op}^4}{D_0^2}
        \ \le\ \left(1-\frac{1}{8\cdot2^\lambda}\right)^{n_*}.              \tag{15}
\]
Bound the fourth power by the sum of fourth powers of singular values, $\operatorname{tr}((W_vW_v^\top)^2)$. After normalization this is the average of the four entries multiplied around a rectangle of independent uniform $x,x',y,y'$. Within-side edges disappear. For fixed corners the exponent is a polynomial of degree $<\lambda$ in $v$ plus the XOR of $a'$ disjoint selector products. An edge contributes exactly when it crosses and both endpoint bits differ between copies.

For the sign $f$ of this exponent, $|\mathbb E f|^{2^\lambda}$ is bounded by the average sign of its $\lambda$-fold additive difference with independent uniform directions. Indeed square the mean to average $f(v)f(v+h)$, and at each next squaring move the square inside the previous shift averages by Cauchy–Schwarz. This kills the lower-degree part. On each active product the difference is the determinant of the $\lambda$ by $\lambda$ binary direction matrix on that edge. Expansion keeps exactly the choices using each of the $\lambda$ directions once, and permanent equals determinant in characteristic two. The matrices are independent. The nonsingularity probability is $\prod_{i=1}^\lambda(1-2^{-i})$ by sequential independence of the rows. It is at most $1/2$ and at least $1/4$ by bounding the remaining product below by one minus the tail sum after the first factor. Thus $|\mathbb E f|\le 2^{-a'/2^\lambda}$.

The matching gives at least $n_*$ independent chances of probability $1/4$ to be active. Other contributions can be ignored in this **upper bound**, even if dependent. Average and use $2^{-1/L}\le1-1/(2L)$ for $L=2^\lambda$ by concavity to obtain (15).

Use the singular-value argument of (7) for each $v$, followed by the fourth moment bound. An affine leaf only adds phases obeying (14), including when the tests involve selectors. Equation (7)'s decay factor becomes at most $2^{-n_* /(32\cdot2^\lambda)}$. The search tail (6) uses the entire independent cube $(z,v)$. Its intersection argument uses only the rectangle on vertices. For weighted sums use mean absolute loss in (6), multiplying each term's bound by the absolute weight. The positive class has density $1/2$ up to half this decay factor by taking $M=1$. Hence in the regime $n_* /2^\lambda\to\infty$,
\[
            \boxed{2^{a+\lambda}(\lambda+2)(K+R+1)=\Omega(T).}             \tag{16}
\]
This includes arbitrary overlapping exact indicator covers and worst-case bounded-error signed decisions. With constant $a,\lambda$ and $O(S+1)$ bits and hits per epoch it retains $\Omega(T^2/(S+1))$. With $\lambda=\lfloor\alpha\log T\rfloor$, $0<\alpha\le1/8$, $\delta+\alpha<1$, it gives $\Omega(T^{2-\delta-\alpha}/\log T)$.

### Strictness for signed computations

At $a=1,R=0$ and $D'=\lambda+1$ the denominator in the resulting lower bound for $K+1$ is $O(D'2^{D'})$, compared to $4^{D'}$ in 36D §7 for a different SAT test. The comparison is confined to signed computations. The separate one-sided equation covers of 36D §6 have polynomial dependence on degree.

For fixed $D'$ the allowed expansions also strictly grow. A weight-modulo-three zero indicator on the vertex data is the half sum of one and an allowed data sign. Its correlation with $\omega^{|z|}$ for a complex primitive cube root tends to $1/3$. Each degree-$D'$ sign has correlation in absolute value at most
\[
                   (1-3/2^{D'+2})^{d/2^{D'+1}} .
\]
Apply the same difference argument to the complex product, conjugating at odd corners, with $D'+1$ shifts. The binary phase disappears. In one coordinate only the all-ones shift pattern survives in the alternating exponent, then the exponent is $\pm 2^{D'}$ with equal probabilities, of mean phase $-1/2$. Multiply over coordinates. Fixing selectors first is allowed. This is the 36D §7 estimate and rules out total absolute weight $2^{o(d)}$ for the old representation of this transition.

In BP terms a length-$T$ epoch can now include many actual folded updates with **no charge for their number**. For example, an XOR of arbitrarily chosen quadratic contributions, even involving selectors, costs one phase at $\lambda=1$. Allowing a prescribed output bit costs an average of two phases. More generally the sequence of choices may be fixed by previously reported outputs with those outputs charged. A fixed low-degree expression chosen after reading the entire input for free would violate the quantifiers.

**Last attack and boundary.** The dependence on selector degree has a real threshold. If one relaxes (14) to allow degree $\lambda$, $P=Q_\lambda$ is allowed and makes $W_v$ constant. Indeed the test itself can be computed in $O(T)$ probes by keeping one running edge AND and one global XOR, resetting the AND at each edge. The template dispatch of §8 applies verbatim. Thus (16) evades the old folded counterexample and permits full-rank interactions on the previous data, while identifying a new cheap interaction outside its hypotheses. Iterating by simply increasing the number of controls never proves the general lower bound. Neither low space nor correctness on all formulas currently supplies a bound on the selector degree of useful interactions.

## 10. Reproduction and checks

Run from the checkout root.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B rhofloor/sketches/blueprints/seam_37d_merged_state_variety_rank_random_access_sat/probe_seam37d.py)
~~~

The command exited zero with empty stderr. The optimized-mode negative control stopped at the assertion guard. The script checks CPU affinity, niceness and the address-space limit. Arithmetic uses integers and rational numbers. Finite checks do not prove the external expander, spectral-plane or rigidity theorems, certify general algorithms, or establish asymptotics by extrapolation.

| Check | Observations |
|---|---|
| Packing and rank | 13,002 balanced cuts in even or near-even sizes on three small graphs, 3,204 pinned Walsh slices. 1,056 explicit base CNFs, exactly 528 satisfiable, and 3,564 rejected single-pin changes. |
| Quotient | 4,608 live replays, prefix collapse at all tested cuts and 168 full-column-rank checks excluding low-degree supports. |
| Matrices | Exact rational and ternary ranks, incidence coefficients, comparisons and 5,460 orthogonality checks. 37 weighted products, 23 complete records, 10 truncations and 432 ambiguous nonzero tests. |
| Ternary | All 729 local selector specifications. Of 551,881 map words through length four, 272,979 allow an earlier singular layer to be ignored. 452,709 signature/word disjointness tests, 768 permutation products, 5,460 commutator examples and 2,232 block translations. |
| Searches and counting | 2,097,152 binary reset replays, eight run lengths, 360 binomial tails, 192 affine scales and 6,432 counting checks. |
| Selectors | 768 additional CNFs, 1,118,208 four-corner products, three averaged fourth moments, 69,700 determinant/difference checks, 2,080 signed controls and 64 dispatch cases including formulas outside the template. |
