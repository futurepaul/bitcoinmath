# Seam 66W · Prescribed signed digits and depth two beyond sparse Walsh scores

Stage 1 manuscript on `ceacfb5`. [Standalone exact probe](probe_seam66w.py). Logs are binary. Inputs are independent uniform bits. A threshold accepts equality and a weak sign takes value $+1$ there. Matrix norms below divide the function matrix by the square root of its entry count. Statements are paper arguments for review.

**A.** [65W, (7)–(11)](../seam_65w_worstcase_top_capp_and_nonsymmetric_d2_rank/SEAM_REPORT.md) needs an independent random direction even after the geometric removal. **STOP** for `65F.rectlist → 65W.recttop`. On a full affine dimension bank of distinct gates, nearly all the mass can reach diffuse residuals inside a single prescribed band. Every nonempty rectangular thinning of the band retains a collision with probability one. This holds through the actual removal procedure. A separate algorithm **keeps the supplied vector** on any polynomial halfspace bank. It learns affine predictors on adaptively queried cells of each signed digit, decodes in the observed residue class, and certifies the error by exact counting. It permits arbitrary signs, independent bit lengths and moving cutoffs, conditional on an explicit prediction error bound. The obstruction example passes with zero error for **all** top vectors. An elementary example defeats this decoder even with adaptive pins. Unconditional worst-case pair CAPP remains open.

**B.** For two separately encoded feature pools, a depth-two **integer top score** of mass $W$ on arbitrary bottom halfspaces, factoring exactly through coupled inner-product letters, has letter degree $O(\log(nW)/d)$ for $d$-bit letters, including untagged and asymmetric scores. With independent tags on every letter, **every** left permutation admits one approximant of squared error $\zeta$ and rank $2^{O_\zeta(\log^3(nW))}$ on every physical split. The same applies to local cyclic letters with any tag subset. A second bound allows real top weights with a one-sided gap in probability, via tag autocorrelation (13b). No condition on the collected Walsh support is made. There is an explicit polynomial-mass threshold of thresholds with **$2^{\Omega(n)}$ collected score support** and all-balanced-split squared error at least $1-\zeta$ through rank $2^{\Omega_\zeta(\log^2 n/\log\log n)}$. It has a matching upper exponent at fixed error. This broadens the ceiling and keeps the lower exponent of [65W, Loop 6](../seam_65w_worstcase_top_capp_and_nonsymmetric_d2_rank/SEAM_REPORT.md). The integer mass and the exact score factorization matter.

## Loop 1 · Can a second draw replace random signs?

[65F, Loop 3, “Encoding the selected sums”](../seam_65f_centered_bernstein_to_twothirds_and_multiparty_b2/SEAM_REPORT.md) says verbatim

> In each eligible slot with nonempty list of length $m_i\le H$, replace the sum by $m_i$ times the empirical mean of $b_*=\lceil N^z\rceil$ independent uniform draws from that list, with replacement. Make the draws independent across slots. The original signed sum is their expectation. By Jensen it suffices to bound the expected square of the new sum.

For a kernel $K$ on two lists, write $E_i$ for averaging slot $i$, and $A$ for the average on the Cartesian product of two independent resamples of lengths $b_1,b_2$. Conditional on the lists, set $p_i=1/b_i$. Expanding in the two draw indices gives
\[
 \mathbb E A^2=p_1p_2 E_1E_2 K^2+
 p_1(1-p_2)E_1(E_2K)^2+(1-p_1)p_2 E_2(E_1K)^2+
 (1-p_1)(1-p_2)(E_1E_2K)^2.                              \tag{1}
\]
A coincident draw **index** is the diagonal. Two distinct indices may give the same word. The same expansion holds over any number of slots. It preserves the fully off-diagonal mean term. In 65F the later sign estimate has fresh randomness. For a prescribed direction even deleting all but one position per slot can leave every term at its maximum.

Take independent inputs $x_1,\dots,x_m,b$ and $l\ge1$ control bits. Let $z$ be their AND, and take the $M=2m+1$ rows
\[
       x_i,\qquad k_i=(1-x_i)(1-z),\qquad b.                    \tag{2}
\]
Each $k_i$ tests $(l+1)x_i+\sum\mathrm{control}<l$. These are distinct nonconstant LTFs. In any affine relation, setting $z=1$ eliminates all coefficients except those of $k_i$, which vanish on varying $x$ at $z=0$. Use **unit positive** weights and cutoff $m+1$. On $z=0$ the score is $m+b$, so both ties and strictly rejected points occur with mass $(1-2^{-l})/2$ each. On $z=1$ the score is $|x|+b$. For either a fixed $l$ or $l=\lceil\log m\rceil$, $m=\Theta(n)$, allowing unused input padding to meet even $M\le n$.

### Does the procedure just remove this law?

Use the one group, no exceptions, all metric scales one case of 65W. Recall $T\asymp n^c$, $q=T^3$, $k=T^{80}+1$, $\tau=T^{-14}(2M+2)^{-q-2}$, $h=T^{-12}$, $\beta=T^{-6}$. Take $0<c<1/210$. Until radius $R\le T^{18}$ no row is exposed. Starting at $2^{\lceil\log(M+1)\rceil}$, each removed child halves the radius, has relative mass at least $\tau/2$, and satisfies the conditional $4k$ moment bound of 65W (4) with a binary center. Thus even the **first** node reaching $R\le\sqrt m/8$ would have absolute mass at least
\[
                  (\tau/2)^{O(\log n)}=2^{-o(m)}.
\]
No exposure occurs on the way to this node. At least half that node is at distance $\le2R$ from its center by the moment bound. Project to the $x$ rows. A fixed Hamming ball of radius $m/16$ under uniform $x$ has mass $2^{-\Omega(m)}$ by the binomial bound. This is a contradiction for each possible center separately, without a union over centers. No such node occurs, regardless of successful search order. All mass reaches terminal residuals with live rows, and truncation to $D\le2R$ there loses at most $O(\log n)2^{-4k}$ in aggregate by the incoming moments.

For each terminal residual use 65W's subprobability $\nu_0$ relative to its incoming node of absolute probability $p_\nu$. Subtract its center subtotal from the true cutoff and divide by $R$ to get $t_\nu$, doing the same with the score to get $Z$. Then
\[
      \sum_\nu p_\nu\nu_0\{|Z-t_\nu|\le h\}
             \ge 1-2^{-l}-o(1),                               \tag{3}
\]
since $1/R<h$. This even defeats the two certificates in 65W (11) taken together. If its moment test passes, exterior cuts $|t_\nu|>B_0/2$ account for $o(1)$ of (3) by $|Z|\ge B_0/2-h$ there. On the remaining band the grid maximum with shifts $\pm8h$ charges at least one by rounding the cut to mesh $h$. Use the legal grid multiplier one and zero drift. This contradicts the $3/T$ budget.

**What the samples see.** In a piece where the truncated $z=0$ mass exceeds $T^{-3}$, $q+1$ draws restricted to that event satisfy the leave-one-out distances $>\beta R$ with probability at least $1-(q+1)T^{-11}$ by 65W (5), conditioning on the other draws. Pieces below this mass account for at most $O(T^{-3}\log n)$ globally. Yet *every* tuple in the event has all normalized score differences $\le1/R$. For the kernel testing the $20h$ box in 65W (8), every nonempty trimming of any lists from this event gives $K=1$ on their full product, even after the second draw. If the kernel also requires geometric separation, independent untrimmed lists followed by drawing one uniform position per list already have expected value $1-o(1)$ by the same leave-one-out calculation. Discarding all the mass is unaffordable. **STOP** concerns deriving anti-concentration from this resampling and geometry alone. The bank itself admits easy exact counting. The Gram determinant argument controls the volume of a box preimage in random directions. It gives no estimate on a specified direction inside it.

## Loop 2 · Learn digits without any random top direction

Fix $A$, $M\le n^A$, arbitrary bottom LTFs $h_i$, and prescribed rational weights, polynomial bits each. Clear the weights by a common positive denominator and scale the cut correspondingly. Use a polynomial length signed binary expansion
\[
 w_i=\sum_{j<L}2^j c_{ij},\qquad c_{ij}\in\{-1,0,1\},\qquad
 D_j(x)=\sum_i c_{ij}h_i(x).
\]
Ordinary binary of the absolute value times its sign works. A supplied redundant expansion also works. Let $Q$ be a power of two of order $n^\delta$ for sufficiently small constant $\delta>0$. Use a fixed dictionary of at most $2^Q$ predicates of fixed depth $\mathrm{ACC}[2]\circ\mathrm{THR}$ and size $\le2^Q$ each, for instance the input bits and all given rows. For each $j$ and residue $r=D_j\bmod Q$ permit **a different adaptive tree** of depth $\le Q$ on the dictionary. On its leaves predict $D_j$ by an arbitrary affine function $a(x)$ of the original input bits. Empty leaves cost zero. Put
\[
 \mathcal R=\sum_{j<L}\sum_{r<Q}\min_{\text{tree, affine leaves}}
      \mathbb E\, [D_j\bmod Q=r]\,(D_j-a_{\mathrm{leaf}}(x))^2.  \tag{4}
\]
These are unnormalized losses. The algorithm computes the exact optima in (4), and can choose trees minimizing a sharper charge among trees fitted by least squares.

**Claim.** It deterministically computes a surrogate score $\widehat S$ and a rational $C$ in $2^{n-n^{\Omega(1)}}$ bit time with
\[
 \Pr[\widehat S\ne S]\le C=
   \sum_j\mathbb E (D_j-\widehat D_j)^2/Q^2
     \ \le\ 4\mathcal R/Q^2,\qquad S=\sum_j2^jD_j.              \tag{5}
\]
One may cap the returned error at one. In particular $\mathcal R\le Q^{2-\alpha}$ for any fixed $\alpha>0$ gives inverse polynomial error. No sign is changed. The test concerns the **aggregate prescribed digits on the bank**. No individual row approximation or gap around a cutoff is required.

For a fixed path and residue, fit $a$ by the normal equations using the vector $(1,x)$ and the path indicator times the residue indicator. The entries require exact counts of intersections with at most two input bits or bottom rows. A singular system is consistent by orthogonality to the nullspace, and setting free variables to zero after elimination suffices. Take $\widehat D_j$ to be the nearest integer to $a(x)$ in $[-M,M]\cap(r+Q\mathbb Z)$, breaking midpoint ties downward, including saturation at both ends. The true digit is a candidate, hence
\[
 [D_j\ne\widehat D_j]\le (D_j-\widehat D_j)^2/Q^2
                  \le 4(D_j-a(x))^2/Q^2.                       \tag{6}
\]
The second constant is attained at a midpoint when the truth is the upper candidate. Compute the middle charge exactly by expanding the square on each predicted-value region. Such a region adds at most two linear comparisons on the original bits. Empty cosets have no inputs. At each path take the lesser of stopping and the sum of the two optimal child prices for the best query. This recursion can use either loss separately. Minimizing the middle charge for the fitted leaves is at least as good as using the trees optimal for (4), which proves (5) by a union bound. In particular the computed charge can vanish despite positive regression loss.

### Counting and arithmetic costs

For each $j$ repeat $h_i$ exactly $c_{ij}\bmod Q$ times. For $0\le t<\log Q$ the parity of all $2^t$-fold products over distinct **positions** is bit $t$ of this unary count, by expanding $(1+X)^a=\prod_{t:a_t=1}(1+X^{2^t})$ over the binary field. This costs $(MQ+1)^{O(Q)}$ size and constant depth, including negative contributions. Paths are flat intersections. The search over all paths has at most $(2^{Q+1}+1)^{Q+1}$ nodes per digit and residue, even with adaptive choices. The selected tree is flattened as a disjunction over paths. Affine coefficients have polynomial bit length by clearing the count denominator and bounding determinants. Rational comparisons cost polynomial bits. Whole-tree prices for decoded digits have common denominator $2^n Q^2$. For (4) even the product of denominators of all leaves has bit length bounded by the total search size times a polynomial.

To compare $\widehat S=\sum_j 2^j\widehat D_j$ exactly, add $M$ to each signed digit, compensating by $M(2^L-1)$ in the cut. Pack $b=\lceil\log(2M+1)\rceil$ positions at a time. The shifted subtotal in radix $2^b$ is below $2^{2b}$ and is tabulated on $(2M+1)^b$ cases. Put the low halves in one word and the high halves in another word one block higher. This leaves just one binary addition and comparison. Each carry is an OR of generate positions with all intervening propagates, so depth is fixed. Round rational cuts upward after scaling. Constant banks are immediate.

Use [Williams, Theorem 1.2, p. 3](https://theoryofcomputing.org/articles/v014a017/v014a017.pdf#page=3) for exact counting at this fixed maximum depth and modulus two. Write $\gamma>0$ for its exponent. Taking $\delta<\min(\gamma/5,1/10)$ absorbs all $2^{O_A(Q^2+Q\log n+\log^2 n)}$ overhead including the number of calls, leaving $2^{n-\Omega(n^\gamma)}$ time. Small lengths can use exhaustive evaluation. All counts retain the original $n$ inputs.

### Adaptive cutoffs and a pair

A single score certificate holds simultaneously for any cuts, including an arbitrary polynomial-bit cut per pattern of $Q$ additional LTFs, specified after training. These allow arbitrary exceptional weights. Flatten the table by cases. For two banks evaluate any Boolean predicate of the two surrogate comparisons and constantly many input parities by the same counting theorem. The additive bound is $C_1+C_2$ even under complete dependence. An additional useful certificate is $\mathbb E(S-\widehat S)^2$ in integer units, computed by the same squared expansion over pairs of digits. Taking the better bound detects cancellation of digit errors. The sign of a tie is preserved exactly wherever the score is correct.

## Loop 3 · How much freedom does the decoder buy?

* **No condition on the bottom bank.** If the sum of magnitudes in each signed digit column is $<Q$, the residue determines the column exactly since its range has width $<Q$. One can also subtract a known integer-coefficient affine contribution before taking the residue, decoding the remainder on a known interval of width $<Q$ and adding back the affine value. Here assume polynomially bounded affine range so its value can be tabulated by LTFs. This is a separate exact variant. More generally, on each tree leaf let a digit equal an affine input function plus an arbitrary signed sum of row values from an interval of width $B_j$. The interval and affine function may depend on the path. Using the midpoint proves $\mathcal R\le\sum_j B_j^2/4$. The first case also follows with $\mathcal R=0$ by the residue-dependent constant fit. Unlimited columns within the polynomial bit budget can implement independent signed blocks at widely separated scales. These are sufficient conditions. Column width alone gives little for a dense unit-weight vote.
* **Dense columns, all magnitudes.** On (2), query $z$ (one extra LTF in the dictionary). Each digit becomes affine, so even arbitrary dense independent weights give exact pair counting. More generally use any polynomial number of banks allocated disjoint digit intervals, each bank of rows affine after its own depth-$Q$ query tree, with no bound on the union of the queries. All signed magnitudes fitting their allocated intervals work. The trees need not be supplied if the queries belong to the dictionary. One can also take $n^A$ distinct rows with dense top digit columns by gating arbitrary coordinate literals by different Boolean conditions on the same $Q$ controls, provided the gates are LTFs, for instance a conjunction with a prescribed control pattern. The controls are read by one tree. Individual row affinity is unnecessary. Summing all $k$ nested threshold tests of a count of $k$ bits gives the affine count, on any overlapping sets, with arbitrary signed coefficient per such bundle. These identities can coexist with arbitrary residual banks in the preceding width bound.
* **Why the new certificate can beat (4).** For a digit $D$ with error-free affine fit on typical inputs but unpredictable on a small exceptional set, (4) can overprice rare aliases. Conversely, on the cell with $Q=4$ and observed values $0,0,4,8$ the best constant is $3$, the decoder gives $4$, and three observations are wrong. One must measure the actual alias price. A positive-loss exact-decoding example on a single residue uses a non-affine nearest-integer function of an affine total. Take three fair bits, $D=4[|x|\ge2]$ (four repeated rows), $Q=4$. Its least-squares affine fit is $2|x|-1$, by symmetry and orthogonality. Decoding gives $0,0,4,4$ on the four layers. This example concerns a fixed leaf without further queries. An adaptive advantage already appears for $D=4(x_0 x_1 x_3+(1-x_0)x_2 x_4)$, a sum of repeated conjunctions with constant residue at $Q=4$. Query $x_0$ and then $x_1$ or $x_2$ respectively, leaving an affine digit. Among fixed pairs of input queries the best expected least-squares loss is $1/2$ by the exhaustive Walsh check in the probe.

### An almost complete failure for any pin tree

Take $m$ disjoint pairs $(x_i,y_i)$, one AND row per pair, unit weights, one digit $D=\sum_i x_i y_i$, cap $m$. Use the dictionary of input bits and those ANDs. For **any** depth-$Q$ tree per residue and **any** affine leaves, not just least squares, the exact digit success of the decoder is at most
\[
           O\big(Q(Q+1)/\sqrt{m-Q}\big)+e^{-\Omega(m)}
                \quad (Q=o(m^{1/4})).                           \tag{7}
\]
Indeed outside $Q\le D\le m-Q$ the binomial tail is exponentially small. Inside this interval both neighbors in the coset exist, so success forces $|D-a(x,y)|\le Q/2$. Fix a candidate residue and run **its** tree on the unconditioned distribution. Fix a path and reveal both bits of each touched pair. At least $m-Q$ complete independent pairs remain. On each, the four values of $xy-\alpha x-\beta y$ have alternating sum one, hence range at least $1/2$. Pair a minimum and maximum and separately pair the other two entries. A fair coin chooses which pair, then an independent fair bit chooses an entry. Except with exponentially small probability a constant fraction select the extreme pair. Conditional on the remaining choices the variable part is a fair subset sum with all increments at least $1/2$. In an interval of length $Q$ each increasing maximal chain has at most $2Q+1$ hits. Averaging a uniformly permuted chain gives cardinality at most $(2Q+1)\binom{a}{\lfloor a/2\rfloor}$ for $a$ free bits, proving the interval bound. Average over paths, then union over the $Q$ possible residues. Conditioning first on the true residue would invalidate independence.

This example is easy to count by other methods. It blocks a blanket guarantee for this dictionary and expansion. It does not preclude better dictionaries, alternative signed encodings, or a direct threshold method that avoids learning counts.

## Loop 4 · Can gate mass force low letter degree with dense Walsh support?

Use separate onto binary linear maps on two disjoint physical pools into left features $(u,z,a)$ and right features $(v,b)$. Here $u,v$ each have $m$ blocks of $d\ge2$ bits, $s=2^d$, $z$ is optional extra workspace, and $a_i,b_i$ are independent tags when present and zero otherwise. For each $z$ let $U_z$ be **any permutation** of the entire $u$ cube. Set
\[
 Y_i=(-1)^{U_{z,i}(u)\cdot v_i+a_i+b_i},\qquad
 p(Y)=\sum_{S\subseteq[m]}p_S Y_S,\quad Y_S=\prod_{i\in S}Y_i.
\]
The hypothesis on the physical score is the exact identity
\[
 p(Y(x))=w_0+\sum_{\ell=1}^N w_\ell h_\ell(x),\qquad
 w_\ell\in\mathbb Z,\qquad W=\max(1,\sum_{\ell=0}^N|w_\ell|),    \tag{8}
\]
with arbitrary bottom halfspaces. The output is $\operatorname{sgn}p$. A common positive scaling is allowed before setting $W$. No separate symmetry, locality or Walsh restriction is needed for this loop. The proof also works for an integer-valued $p$ represented by real coefficients of the stated total magnitude. A polynomial number of arbitrarily large integer top weights need not have polynomial $W$.

### Factor a threshold across every split at once

For any function define its cost by the infimum of $\sum|c_t|$ over finite sums of atoms $c_t\prod_{j=1}^n f_{tj}(x_j)$ with complex factors of modulus at most one. We use explicit representations, so attainment is immaterial. Cost is subadditive and submultiplicative, physical XOR translations preserve it, and every Walsh character has cost at most one.

Every bottom bit has cost $O(n\log(2n))$. An equivalent integer form with coefficients of $O(n\log(2n))$ bits exists by moving the cut to a strict separation on the finite cube, scaling to unit margins, splitting variables into positive and negative parts and taking a basic feasible solution. A nonzero basis minor has size at most $(n+1)^{(n+1)/2}$ by Hadamard, and clearing it leaves the same bound for the Cramer numerators. Handle constants directly. Take a cyclic modulus $P$ larger than twice the largest absolute integer affine value plus two. The acceptance indicator is an interval on this cycle. Its normalized Fourier coefficients have magnitudes at most $1$ at zero and $\le 1/(2\min(j,P-j))$ elsewhere by the geometric sum and the sine chord. Thus their absolute sum is $O(\log P)$. Each exponential of the affine form factors over the **physical input bits**, even for arbitrary bottom orientations. In particular (8) has cost at most
\[
                  H=C W n\log(2n),\qquad B=\log(2+H)             \tag{9}
\]
for an absolute constant $C$. There may be exponentially many frequencies.

### Obtain a weighted letter spectrum without tags

Set the workspace and tags to zero. Select one left physical preimage for each tuple of **nonzero** labels $\lambda_i=U_{0,i}(u)$ and one right preimage for every $v$. The two pools being separate is crucial. On this rectangle the normalized nuclear norm of the score is at most $H$ since every atom restricts to a rank-one matrix of normalized Frobenius norm at most one. The selection may be nonlinear.

Let $r=s-1$, $A_{\lambda v}=(-1)^{\lambda\cdot v}$ on the $r$ nonzero labels and all $s$ columns, and $J$ the all-ones matrix of the appropriate size. In uniform normalizations the letter factors are $A/\sqrt{rs}$ and the inactive factors are $J/\sqrt{rs}$. On both left and right project each block either to constants or to their orthogonal complement. Keep the diagonal blocks with the **same active set** of complements on both sides. This cannot increase nuclear norm, by averaging common independent random signs on the two copies of each subspace. A monomial $T$ contributes to block $S$ only when $T=S$. A missing active letter is killed by centering and an extra active letter by right averaging, since every row of $A$ is balanced. In one active factor $AA^\top=s I_r$. After left centering the nonzero singular values are $1/\sqrt r$ repeated $r-1$ times, and right centering has no further effect. Inactive constant factors have nuclear norm one. Add the nuclear norms of the diagonal blocks to get
\[
     \sum_S |p_S|\,t^{|S|}\le H,\qquad
                  t=\frac{s-2}{\sqrt{s-1}}>1 .                   \tag{10}
\]
This estimate includes $d=2$. Keeping a single maximal monomial would only give $(t/2)^k$ after paying for its denominator, which is insufficient at small $d$.

### Pay for integer values once per degree

All letter assignments occur on the rectangle, so $p$ is integer valued on the full letter cube. Let $k$ be its degree, ignoring a zero score. The weighted sum in (10), denoted $\|p\|_t$, is at least $((1+t)/2)^k$. Induct by picking a variable of a degree-$k$ monomial. Write $p=A'+Y_i B'$ and $p_\pm=A'\pm B'$. Then
\[
 \|p\|_t\ \ge\ \max(\|p_+\|_t,\|p_-\|_t)
                  +\tfrac{t-1}{2}\|p_+-p_-\|_t .
\]
The difference has degree $k-1$ and integer values. At least one restriction has degree at least $k-1$ and may retain degree $k$. Induct on the number of variables with base the nonzero integer constants, using the bound only for nonzero restrictions. This yields the asserted factor. Since $\log((1+t)/2)=\Omega(d)$ uniformly for $d\ge2$,
\[
                         kd=O(B).                               \tag{11}
\]
Also $2^k p_S\in\mathbb Z$ for every $S$. Expand in the bits $(1-Y_i)/2$ by integer finite differences and then revert to signs. Thus the number of nonzero terms is $\le 2^k H$. These conclusions used the physical score itself, regardless of where large cancellations take place.

## Loop 5 · Recover letters by physical translations, then sample once

Under (8) take **either** of the following hypotheses.

1. Each letter has an independent tag on at least one side. There is no locality assumption on $U_z$.
2. The active letters have cost $2^{O(B)}$ individually. This includes every subset of tags on the cyclic permutation of [64W, (16)](../seam_64w_moonshot_unrestricted_thr_capp_and_nonproduct_d2_rank/SEAM_REPORT.md), and more generally letters local on $O(B)$ binary linear features. Expand their truth tables in Walsh characters and use (11). For the cyclic map each block's final bit is shifted by the zero test of the next prefix, using at most $3d+2$ features per letter.

In case 1 fix an active $i$ and one nonzero coefficient $p_S$ with $i\in S$. Average translations by all tag displacements on one chosen tag per letter against the character $S$. Lift displacements through a right inverse of the onto maps. This projects the physical score to $p_S Y_S$ at cost $\le H$, hence $Y_S$ has cost $\le 2^k H$. **Do not set other feature bits to zero inside an arbitrary physical atom.** That substitution could mix its physical factors. Instead translate just $v_i$ by a constant vector $c$ on the feature cube, lifted to a fixed physical XOR $\Delta_c$. Then
\[
             Y_S(x)Y_S(x\oplus\Delta_c)
                      =(-1)^{U_{z,i}(u)\cdot c}.                 \tag{12}
\]
Multiply by $[v_i=c]$ and sum over $c$. Each equality has cost at most one by its affine character expansion. Restore any tags by a physical character. Thus $Y_i$ has cost at most $s(2^k H)^2=2^{O(B)}$. The estimate is independent of how the right linear encoding mixes blocks.

### Truncation under the correct law

Conditionally on $z$, the transformed left vectors are uniform independent blocks. The letters have the same product law for every $z$, with means $\mu_i=0$ for tagged letters and $1/s$ otherwise. For completeness use [Average sensitivity of polynomial threshold functions, Theorem 1](https://github.com/openai/math/tree/main/preprints/Average-Sensitivity-of-Polynomial-Threshold-Functions-September-25-2026) and the reduction in [65W, (17)](../seam_65w_worstcase_top_capp_and_nonsymmetric_d2_rank/SEAM_REPORT.md). The theorem gives average sensitivity $\le8k\sqrt a$ for degree-$k$ threshold on $a$ fair signs, with weak ties, using the trivial bound when $k>a$.

For each letter freeze at $+1$ independently with probability $\mu_i$, otherwise use a fair sign. Assign free signs independently to $a\ge2$ colors and multiply them by a common fresh sign per color. Flip one uniform color. Given the original signs and colors, the sign as a function of the color signs has degree at most $k$ before thresholding. Hence the flip changes it with probability at most $8k/\sqrt a$. The starting free point after multiplication is uniform independent of the coloring and the chosen color. Thus the free flips are independent with probability $1/a$. The two copies of a letter have centered correlation $\rho_i=1-2/(a(1+\mu_i))$, and the pairs are independent across letters. With $\psi_i=(Y_i-\mu_i)/\sqrt{1-\mu_i^2}$, write $F=\operatorname{sgn}p=\sum c_S\psi_S$. Consequently
\[
 \tfrac12\sum c_S^2(1-\prod_{i\in S}\rho_i)
       \le 8k/\sqrt a.
\]
The bracket is at least $1-e^{-1}$ for $|S|\ge a$. For fixed $0<\zeta<1$, retaining degrees through $D=\min(m,\lceil C_\zeta k^2\rceil)$ gives squared error at most $\zeta/4$. Treat constants exactly. Every centered active factor still costs $2^{O(B)}$. Since $m\le n$ and $\sum c_S^2=1$, even the triangle bound for the truncated physical polynomial gives cost
\[
                 K\le 2^{O_\zeta(B k^2)}
                         \le 2^{O_\zeta(B^3/d^2)}.              \tag{13}
\]

**One common approximant.** Use an actual expansion with this cost bound, absorb coefficient phases into the atoms, and sample an atom with probability proportional to magnitude, multiplying by the total magnitude. Take the real part of the average of $J$ independent samples. Its expected squared error from the real truncation is $\le K^2/J$ by the variance identity at each input. At $J\ge4K^2/\zeta$ some one sample list gives RMS error at most $\sqrt\zeta/2$ from the truncation. Each real part has real matrix rank at most two on every split, by multiplying the two complex side factors. Hence the very same real approximant has squared error $\le\zeta$ and rank $2^{O_\zeta(B^3/d^2)}$ simultaneously on **all** splits. A zero truncation needs no samples. There is no union over cuts or hidden requirement of a short list for each bottom threshold separately. This is an existence statement.

**Attack.** Without tags an arbitrary nonlocal permutation may be invisible on part of a monomial's domain. For $p=(1-Y_1)(1-Y_2)$ with untagged letters, changing $U_1$ only at $U_2=0$ leaves the score unchanged. This is the hidden-letter obstruction in 65W, Loop 4. The degree bound (11) still holds. Equation (12) needs an isolated product, which the untagged hypothesis alone does not give. Nor does a small number of gates force small $W$ after clearing denominators. A representation merely agreeing after thresholding does not give (10) for the desired score.

### Real top weights by averaging products over tags

There is also a margin version with **no integrality assumption**, even if the exact degree of $p$ is large. Keep the exact factorization in (8) with real weights. For $0<\Delta\le1$ suppose
\[
        \Pr[-\Delta<p(Y)<0]\le\zeta/128,\qquad
        B'=\log(2+H/\Delta).                                   \tag{13a}
\]
In the fully tagged case or for the local cyclic map, the simultaneous rank bound becomes $2^{O_\zeta((B')^3/d^2+1)}$. This covers arbitrarily many exact ties. Only the claim about the sign extends. For instance, an arbitrarily small nonzero multiple of a full monomial can have tiny cost and high exact degree.

First $t>1$ in (10) satisfies $\log t=\Omega(d)$ even at $d=2$. Keep degrees through $k'=\min(m,\lfloor\log_t(8H/\Delta)\rfloor)$. The discarded terms have absolute sum at most $\Delta/8$ by (10). Add $\Delta/2$ to the score to protect positive ties. If $k'=0$, the resulting constant already has the right sign off the exceptional interval. In the local cyclic case the retained letters are cheap since $d=O(B')$ when $k'>0$.

For arbitrary fully tagged permutations we cannot divide by tiny coefficients one at a time. Write $E_i=\sum_{S\ni i}p_S^2$ over the **original** score. Let $T_\omega$ denote the physical translation adding the tag pattern $\omega$ to the chosen tags, and $g_i=(p-T_{e_i}p)/2$, of cost at most $H$. Averaging over a uniform common tag displacement gives the identity
\[
 \mathbb E_\omega\,
       (T_\omega g_i)(x)\,(T_\omega g_i)(x\oplus\Delta_c)
                   = E_i\,(-1)^{U_{z,i}(u)\cdot c}.              \tag{13b}
\]
Here $\Delta_c$ still denotes the translation in (12), unrelated to the gap parameter. Tag orthogonality kills unequal sets. Each equal pair contains $i$ and contributes the same phase, including terms of degree above $k'$. The cost on the left is at most $H^2$.

Discard from the degree truncation all terms meeting an index with $E_i<\Delta^2\zeta/(8192m)$, taking $m\ge1$. The deleted squared norm is at most $\Delta^2\zeta/8192$ by fair-letter orthogonality and a union bound on the spectral sets. Thus this second change exceeds $\Delta/4$ in absolute value on mass at most $\zeta/512$. For every surviving index the construction after (12) using (13b) costs at most $sH^2/E_i=2^{O_\zeta(B')}$ per letter. The shifted truncated sign differs from the true weak sign on mass at most $5\zeta/512$ by (13a) and the two changes. This costs less than $\sqrt\zeta/4$ in RMS. Apply the preceding truncation and sampling proof to that low-degree sign with squared budget $\zeta/4$ and use the triangle inequality. For the local cyclic case no second change is needed and the same bound holds under its possibly biased law.

The assumption is scale-sensitive. A tiny last surviving difference of large cancelling scores may require exponentially small $\Delta$ after fixing $W$. A gate count alone does not establish (13a) at polynomial relative precision.

## Loop 6 · An exponential Walsh bill that survives collection

This example forces a dense spectrum in the **given score** and changes a selector on a substantial fraction of inputs. It also gives an all-balanced-split lower bound matching the earlier exponent. No claim is made about the cheapest alternative sign representation.

For fixed $0<\zeta<1$ take an integer $C_0\ge 8/\zeta$. With $\lambda=\lceil\log(n+2)\rceil$ take
\[
 d=\lceil\log\lambda\rceil,\quad
 a=\lfloor\lambda/(512C_0 d)\rfloor,\quad m=2a^2,\qquad
 l=a^2-C_0a,\quad r=a^2+C_0a .
\]
Here $m$ is the length of **each** of two disjoint windows $I,J$, with a further selector letter $0$. Work at sufficiently large $n$. Use both tags on all $2m+1$ letters. Let $z$ be an odd number $h$ of raw left bits, $h$ the largest odd integer at most $n/8$. Set $G=[|z|>h/2]$, shift $u_0$ by $G e_1$, and keep every other block unchanged. This is a permutation at each $z$. Write $t_K$ for the number of negatives on $K$ and
\[
 P(t)=(-1)^r\prod_{j=l}^{r-1}(2t-2j-1),\qquad
 V=\tfrac12((1+Y_0)P(t_I)+(1-Y_0)P(t_J)).                       \tag{14}
\]
The selector obeys $Y_0^{(1)}=Y_0^{(0)}(-1)^{v_{0,1}}$ for the two fixed values of $G$. This change reverses the chosen window on half the feature assignments. Compared with the permanently unshifted selector, the actual selector changes the window with probability $1/4$.

### Encoding, including the overlapping raw bits

Use pools of sizes $\lfloor n/2\rfloor,\lceil n/2\rceil$. To encode the $b=(2m+1)(d+1)$ vector and tag bits per pool of size $N$, use the array of [65W, Loop 6](../seam_65w_worstcase_top_capp_and_nonsymmetric_d2_rank/SEAM_REPORT.md). In the field of order $q=2^{\lfloor(\log N)/4\rfloor}$ use all columns indexed by $(t,v)$ with row $i$ equal to the binary dot product $v\cdot t^i$, $0\le i<b$, $t^0=1$. Repeat the whole array $\lfloor N/q^2\rfloor$ times and zero pad. Every nonzero combination of rows has absolute character bias at most $b/q+q^2/N=o(1)$, by averaging over $v$ and counting roots. Fields can be built in polynomial time by trial division. This proves onto-ness. It also proves that the map is still onto after deleting the $h$ designated positions in the left pool, since a nonzero label vanishing on that complement would have bias at least $1-2h/N$ bounded away from zero. Hence the **joint** map to the encoded features and raw $z$ is onto. In particular the feature law used above is exact, and distinct characters on these variables stay distinct after pullback.

### Lower and upper costs of the score

Write $V=V_0+G(V_1-V_0)$ using fixed selectors. The difference is nonzero, for example at $v_{0,1}=1$ and windows on two adjacent central layers. For every nonzero frequency of $G$ and any single nonzero frequency coefficient of $V_1-V_0$ the tensor coefficient survives collection. For $h=2b'+1$, the probability-normalized Walsh coefficient of $G$ at weight $2j+1$ is
\[
       -2^{-h}(-1)^j\binom{2b'}{b'}\binom{b'}j/\binom{2b'}{2j}.
\]
Indeed differencing a chosen input bit leaves minus one half of the central layer indicator on the other bits. On the layer the sum over all size-$2j$ characters is the coefficient of $X^{2j}$ in $(1-X^2)^{b'}$. Thus all $2^{h-1}$ odd masks survive. This argument applies to any positive clearing of the score.

For each fixed selector the letters depend on $2d+2$ bits each. Expand them exactly in characters and use $2t_K=m-\sum_{i\in K}Y_i$. Before collection both fixed scores have at most $2^{O(C_0a(d+\log m))}$ terms, common denominator dividing $2^{1+(2d+2)(2C_0a+1)}$, and absolute coefficient sum after clearing $2^{O(C_0a(d+\log m))}$. For the last claim each factor has constant of size $O(m)$ and sum of absolute nonconstant coefficients at most $m2^{2d+2}$. These bounds are polynomial in $n$. Compile the fixed expansions by the following identity for a physical mask $B'$ and $L=|x\cap B'|$.
\[
 G(-1)^L=\sum_{j=0}^{|B'|}(-1)^j
     \left([(h+1)(L-j)+|z|\ge(h+1)/2]-[L\ge j+1]\right).        \tag{15}
\]
The bracket is $G$ exactly at $L=j$, zero elsewhere, even when the mask overlaps $z$. For an ungated character use $[L\ge j]-[L\ge j+1]$. This gives the exact cleared form (8) with polynomial integer top mass, polynomial bottom magnitudes and polynomially many gates, hence literal $\mathrm{THR}\circ\mathrm{THR}$. No claim of unit input magnitudes is needed.

### Rank on an arbitrary hostile split

On $[l,r]$ the sign in (14) equals $(-1)^t$ with no ties. Variance $m/4$ of each independent count gives
\[
 \left\|\operatorname{sgn}V-F_*\right\|_2\le2/C_0,\qquad
 F_*=\tfrac12(Y_I+Y_J+Y_0 Y_I-Y_0 Y_J) .                        \tag{16}
\]
Here $Y_I,Y_J$ are the respective products. Replacing $G$ by zero changes $F_*$ with probability $1/8$, by the independent fair window parities, so it changes the sign in (14) with probability at least $1/8-2/C_0^2$.

For either fixed selector value the normalized feature operator norm of each product for $S$ in (16) is $s^{-|S|/2}$. Remove local tags by diagonal signs. Rows are right characters with labels uniform on their $|S|$ active blocks, so groups of equal rows are orthogonal to the other groups. The fixed target has norm at most $2s^{-m/2}$. For a split with each side of size at least $\eta n$, $0<\eta\le1/2$ fixed, orient the pools to keep at least $\eta n/3$ bits of one on the first side and of the other on the second. Each side has some qualifying pool and the same pool cannot be the only choice of both, since the other pool would then have size below $2\eta n/3$.

Pin the remaining bits. On a retained fraction $\alpha$ of a pool the kernel $K$ of restriction on frequency labels has $\alpha\le1/|K|+o(1)$ by averaging the original column characters over $K$. Hence each side's Walsh frequencies merge in fibers of bounded size. Pinning contributes diagonal phases followed by summation in each fiber, an operator of norm at most $\sqrt{|K|}$ by disjoint rows. Orthonormal Walsh change of basis identifies this coefficient matrix with the normalized table up to isometries. This bounds the norm on every pinned rectangle by $O_\eta(s^{-m/2})$, including the reversed orientation. The global norm obeys the same bound by applying the block bounds to a pair of unit vectors, summing their slice norms and using Cauchy with the square-root normalization of the number of slices on each side.

Finally multiply by $G$ or $1-G$ **after** this argument. Each has cost $O(\log n)$ by the cyclic expansion on the small range $0,\ldots,h$. Multiplication by one atom acts by left and right diagonal contractions on any split. Thus
\[
          \|F_*\|_{\rm op}\le O_\eta(\log n)\,s^{-m/2}.
\]
We need no independence of the control bits within a pinned rectangle. Orthogonal projection onto any rank-$R$ column space captures at most $R\|F_*\|_{\rm op}^2$ squared norm. Subtracting the RMS cost of (16) shows squared error at least $1-\zeta$ eventually for $R\le 2^{md/2}$. Here $md=\Theta_\zeta(\log^2 n/\log\log n)$. For the matching upper bound expand both fixed **sign** tables on $2b$ linear features, then multiply by the two selector indicators. This costs $2^{O(md)}O(\log n)$, so the sampling argument of Loop 5 gives rank $2^{O_\zeta(md)}$ at fixed error. The exponentially large Walsh support is real, yet by itself does not force a larger rank exponent.

## Replay, attacks and limits

Run from the repository root.

~~~sh
d=rhofloor/sketches/blueprints/seam_66w_worstcase_top_capp_and_high_walsh_d2_rank
p="$d/probe_seam66w.py"
taskset -c 3 python3 "$p"
taskset -c 3 python3 -O -W error -B "$p"
taskset -c 3 ./tools/mutate "$p" --seed 66 --limit 16 --check-opt
taskset -c 3 ./tools/mutate "$p" --seed 66 --limit 16 --check-opt --data-checks
~~~

The two stdout byte strings compared equal at 271 bytes, SHA-256 `ab9124c02acd803600e53036221b70ca3a86c612fb4348a212bbcb44fc5c27a7`, both with empty stderr. Probe SHA-256 `ceadcf13945cf907a49294df7e38ca79bf1d67d3887b7f69f2d1bebfc041582a`. The final seed gave **16/16 KILLED_EXC** sampled from 2,004 candidates and the separate data run gave **43/43 TARGETED** at the named first failure in each mode.

* The 64 rectangular tensors use unequal list lengths with an exhaustive second draw. The 6,400 trim and resampling cases include repeated positions, both labels, and the closed boundary. The separate geometric fixture has difference Gram matrix $2I+vv^\top$ with $v=(0,1,0,1)$. The nine-row bank has 62 distinct patterns on 64 inputs, and its unit band counts 38 inputs against 17 exact ties. Strict and weak mask majorities and nontrivial odd majorities are distinguished.
* The signed residue check has 7,776 cases. The quarter-step grid includes 72 low saturations, 72 high saturations and 11 midpoint ties in the specified ranges. The mixed signed columns are decoded on the whole six-bit cube. There are 49 ordered cutoff pairs with 64 joint inputs each. The parity-filtered agreement and disagreement counts are $(791,777,910,658)$. The individual decisions are also checked against a direct scalar formula to detect a polarity swap invisible after summing over both cutoffs. The 51 pin cells compare exact least-squares elimination with the residual Walsh energy. Adaptive losses at depths zero through two are $(2,1,0)$.
* Both $s=4$ and $s=8$ check the centered Gram identity, including trace normalization. The two-letter test compares 144 projected entries and all 80 nonzero ternary score tables for the integer inequality at rational $t=9/8$. The cyclic inversion test uses exact reduction modulo $X^8+1$ with both negative and zero affine values. A separate fourth-root test computes real and imaginary products in all 14 nontrivial orientations on four inputs and gets two-draw mean squared error $7/2$. The biased noise test has disagreement $41/128$. Tag autocorrelation recovers the three different energies $81/169,99/169,61/169$.
* The small selector uses one-bit blocks to test the identities, outside the $d\ge2$ degree theorem. It checks all 4,096 assignments, both selector polarities, 2,048 changes under reversal, 88 collected terms and the exact translated products. The majority transform is tested on all masks for lengths 3, 5, 7, 9. There are 1,024 overlapping gated character checks with individual firing positions, and 128 pinned transforms in both orientations, 115 changed by dropping pin phases.

Earlier source samples found changes to four deliberately corrupted control values that were still different from the truth. The probe now checks their intended values as well. Replacing multiplication by floor division on signs was algebraically invisible, so the same projection is also tested with nonunit signed data. A separate in-memory replay rejected **18/18** edits by explicit `RuntimeError` in both modes, including those five edits, the clip rule and its tie, grid coarsening, inverse normalization, parity filter, selector reversal, strict weak-sign boundary, omission of pin phases, skipped mutation comparisons, reversed adaptive cuts, reversed coset tie and two tag-correlation errors. The sampled audit is not exhaustive.

The finite checks do not run the asymptotic counting theorem, enumerate the large removal tree, or prove the large-$n$ rank estimates by experiment. The remaining gaps are a small-error guarantee for arbitrary prescribed dense columns without a prediction hypothesis, and compression or a stronger lower bound without the structural score identity and mass or gap assumptions. No general lower bound for CAPP algorithms follows from either failure example.
