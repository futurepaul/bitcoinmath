# Seam 54W · Verified signed sums, sparse scores and the quadratic bank

Stage 1 research manuscript for audit. [Exact finite checks](probe_seam54w.py). All probabilities use uniform inputs unless otherwise specified. Logs are binary. Pair counting permits any Boolean function of two outputs together with constantly many input parities. Each circuit can have its own features, partition, messages, coefficients and cutoff. CAPP gives additive error $o(1)$. The algorithms are deterministic and run in bit time $2^{n-\Omega(n^a)}$ for a fixed $a>0$ on a random-access machine.

## Results and limits

* **Exact joint counts on the whole all-move bank.** The $\Theta(n^{2.9})$ distinct shifted quadratic bits of [53W, Loop 4](../seam_53w_multiblock_predictors_and_higher_order_flips_tc0/SEAM_REPORT.md) take only $O(n)$ weighted table lookups. All top weights are independent and unrestricted. Every move still changes at least $3/8$ of the bank. The same algorithm works on a union of $n^{2-\epsilon}$ small affine families of arbitrary binary quadratic polynomials, with explicit tables as in Loop 2.
* **Exact joint counts for dense zero-cut majorities.** A family of $\lfloor n^{11/4}\rfloor$ distinct gates has $\Omega(n^{9/4})$ changes between **every** two inputs, constant relative distance between orientations and the nonlinear-summary obstruction of 53W, Loop 2. Its weighted sums have a short list of table lookups for **all** choices of top weights. Each bundle may have separate statistics. No common sketch of all the directions is used.
* **Net cancellation.** A centered signed column of radius $n^{1-\epsilon}/4$ is usable even with quasipolynomially many opposite contributions. A squared-error test certifies the result without matching any terms, including carries across columns. A different algorithm allows an input-dependent set of at most $k$ nonzero signed totals per circuit, from a list of arbitrary length within the description bound. For arbitrary LTF rows the latter gives pair CAPP up to $n^{5/2+1/(2k)-\epsilon}$ rows per circuit. For $k=1$ the exponent approaches three. This second theorem has a **semantic sparsity hypothesis** on the weighted representation, checked by the algorithm.
* **Barriers.** For independent uniform zero-cut rows the exact real separation rank of the weighted score on every balanced full split with shorter side $s$ is $(s+O(1))M$ for $M=\lfloor n^{11/4}\rfloor$ nonzero weights, with high probability simultaneously for all weights. Even rank $o(M)$ plus a small mean-square error fails on dense signed planes. A separate four-corner argument survives an arbitrary short common message and rules out certain simultaneous net decompositions even on the easy bundled example.
* **Transfer.** One advice-free language in $\mathrm E^{\mathrm{NP}}$ has constant-error uniform hardness infinitely often against any fixed finite list of the certified pair classes below at the stated size bound.

The initial project checks for **thr** and **all_move** left unrestricted pair CAPP open and excluded small raw movement on the all-move bank. The results here **do not** give an unrestricted $n^{5/2+\delta}$ theorem for arbitrary top weights on arbitrary LTFs, or unrestricted polynomial-size depth three. In particular the rank barrier concerns numerical scores before thresholding. No circuit lower bound for an individual example follows from its movement or rank. For context, the unrestricted benchmark used by 53W is [Chen–Tal–Wang, Theorem 6.1 and Corollary 6.2](https://eccc.weizmann.ac.il/report/2026/039/download/). The sampling and prime reconstruction here build on 52W and its discussion of [Nag's localization approach](https://github.com/devnag/wire4_gate3/blob/main/paper/paper.tex). No priority claim is made.

## Loop 1 · Decode net signed columns and check the whole word

Use the conventions of [52W, Loops 2–5](../seam_52w_arbitrary_top_weights_past_n52_and_depth3_tc0/SEAM_REPORT.md) and [53W, Loop 1](../seam_53w_multiblock_predictors_and_higher_order_flips_tc0/SEAM_REPORT.md). For $\lambda=\lceil\log(n+2)\rceil$ put $S(n)=2^{\lambda^{\lceil\log\lambda\rceil}}$. Descriptions include all gates, lists, arithmetic widths, wires, tables and certificates. Allow $S(n)$ bits for hardness and $S(O(n))^{O(1)}$ for the algorithms. In particular their log lengths are $n^{o(1)}$. Fix the constants of all size bounds in advance. For hardness charge any required table dimensions against $S(n)$ even when the tables are constructed from the gates. Check dimensions before allocation. The algorithms may use a fixed polynomial in the description budget for derived tables and arithmetic. Depth bounds, $k\ge1$ and rational $0<\epsilon<1/10$ are fixed. Round upper bounds down. Use sufficient integer widths with a separate sign where needed and weak threshold comparisons. Clear rational denominators. In the classes with free weights on bounded features one may also allow real weights nonuniformly. Shift to separate the finite accepting and rejecting score sets strictly, scale margins to one, split signed unknowns into nonnegative parts and take a basic feasible solution. Clearing determinants costs $O((f+1)\log((f+2)(B+2)))$ bits per entry for $f$ inputs of magnitude at most $B$, by the determinant bound. Conditions on particular digits or identities apply to the supplied integers.

### Binary operations used below

At length $q$ after pins, $n/4\le q\le n$, a basic bit may be an LTF, a binary polynomial of fixed degree given by its monomials, or a constant-depth AND/OR/NOT circuit on those and local bits. Allow parity gates in the binary algorithm. A local bit is an explicit Boolean circuit of arbitrary depth on one block and one common additive message, as in 53W. Each partition has at most 64 blocks of size at most $n/32$ and each message is an affine sum in a product of cyclic groups of total ceiling-log width at most $n/8192$. After pins allow $q/8$ and $q/2048$. With no local bits take any dummy partition and an empty message. A word of basic bits can include arbitrary explicit lookups on $n^{o(1)}$ basic bits when the full table fits. Certainly this includes a table on $O(\log^2 n)$ bits. A weighted sum of local words on single blocks splits into two local words after guesses. A separate sum of up to $q^{2-\delta}$ basic words for fixed $\delta>0$ is also printable bit by bit. A constant number of these sums can be added, signed and compared. On the same footing allow a constant number of such sums as intermediate words followed by shallow Boolean operations. There is only one large count stage along any path here.

We recall why these claims give exact counts, including the numerical precision required. Use $\delta=\epsilon/2$ at comparable lengths, decreased by a constant factor if necessary. Choose $H\ge100$ larger than all fixed shallow layer counts, $a=\delta/(10^6H)$, $b=\lfloor q^a\rfloor$, $k_0=\lfloor q^{4a}\rfloor$, $k_1=\lfloor q^{8a}\rfloor$. In each print, group $g\le k_1$ input bits inside the product. We take $g=b$ for the final counts and reserve larger groups for searches. The print gives at every assignment of the other bits (a column) the number of its $2^g$ rows passing a Boolean test. Put aside $o(q)$ prescribed coordinates if needed. Color the blocks in each partition independently red or blue. The expected product of the sizes of the red-red and blue-blue sets among remaining coordinates is at least $(q-o(q))(q-o(q)-2q/8)/16>q^2/32$. Count ordered pairs in different blocks in both partitions. Try all colorings, trim to sides of size $s=\lfloor q/32\rfloor$ and enumerate other coordinates outside the print. No block touches both sides. Guess the two partial messages per circuit on these sides, at most $2^{q/512}$ choices jointly. With outer bits and row fixed this determines all messages. Each guess is checked locally on its own side.

An LTF compares two local partial sums. Binary addition of two words and comparison have constant Boolean depth by carry generation and propagation. For a sum of many words, count positive and negative contributions separately at each digit, then collect consecutive digits in radix $2^w$ exceeding the count cap plus one. Each group fits two radix digits, tabulated on $O(w^2)$ bits for $w=O(\log q)$, so two shifted words per sign suffice. A fixed-degree binary polynomial has that degree on the input bits over $\mathbb F_2$. An XOR of many bit polynomials costs no extra degree.

Here and below we use the integer clipped-count construction proved in 52W, Loop 4. For clarity, thin an $m$-bit population through $\lceil\log(m+1)\rceil$ fresh fair masks with even independence $R$, a sufficiently large constant times $k_1$. The $R$th sign moment and the final factorial moment give $|s'-2t'|\le2R\sqrt{s'}$ at each parent-child count and final population at most $R$, except with probability $O((1+\log m)2^{-R})$. At cap $D'=\max(D,R^2)$ child overflow implies parent overflow. Otherwise the allowed parent interval around twice the child has radius at most $6R\sqrt{D'}$. Interpolate each transition on this integer interval in the forward-difference basis $\binom{s'-l}j$ at its left end $l$. Expand by Vandermonde in elementary symmetric polynomials $\binom{s'}i$ with integer coefficients. Multiply by the child indicators and add, so degrees add over levels. This gives one-hot counts through $D$ and overflow at degree $O((1+\log m)R^2\sqrt D)$. Cap one supplies OR. Masks from degree below $R$ evaluations on distinct binary field elements have seed length $O(R(1+\log m)^2)$ across levels. Reuse randomness on true inputs and union bound the first fault. Log size per branch before expansion is $q^{o(1)}$. Pointwise failure is at most $2^{-10k_1}$ with $r\le q^{8a+o(1)}$ seed bits.

Expand over $\mathbb F_2$, lift coefficients to integers and apply
\[
 L_t(V)=\sum_{i=t}^{2t-1}\binom{2t-1}i V^i(1-V)^{2t-1-i},
 \qquad t=g+r+3.
\]
Modulo $2^t$ this is the parity bit of $V$ even for faulty seeds, by the binomial theorem. Insert the two local selectors for the guessed messages **after** the lift. Exactly one branch per row and seed survives on each input. Concatenate over rows, seeds and guesses. The base degree, including the new operation below, is at most $O(q^{1-\delta/2})$. The layer and lift overhead is at most $q^{40Ha}$ eventually. Expansion with like terms merged and truncated generating products thus costs $2^{o(q)}$ per branch, since log alphabet size is $q^{o(1)}$. Each monomial separates across the sides. Inner dimension is at most $2^{q/512+o(q)}\le (2^s)^{1/10}$. On bit planes use [Williams, Corollary 4.4](https://people.csail.mit.edu/rrw/acc-lbs-journal-final.pdf#page=16), integer zero-one products in $O(2^{2s}\operatorname{poly}(q))$ time. Even linear work per term per side assignment fits. Recombine and take the least residue. It is the exact seed-row count since that is at most $2^{g+r}$. Divide by $2^r$ and round with error at most $2^{g-10k_1}<1/2$. Summing outer costs gives $2^{q-g+q^{o(1)}}$ per print. This uses the polylogarithmic overhead in the matrix theorem.

### Signed decoding without seeing a pairing

Let the true score be $W=\sum_i w_i h_i$ with basic bits. A certificate gives a sum $P$ of local words, a sum $B$ of at most $n^{2-\epsilon}$ basic words, and any explicit list of signed columns
\[
 Z_j=c_j+\sum_i c_{ji}f_i,\qquad m_j=2^{l_j}\le n^{1-\epsilon},
 \qquad T_j=\operatorname{center}_{m_j}(Z_j).
\]
Here $f_i$ are basic bits, coefficients arbitrary integers, $l_j\ge1$, and the representative interval is $[-m_j/2,m_j/2)$. At comparable lengths use slack $\delta$. The proposed word is
\[
                 \widehat W=P+B+\sum_j \mu_j T_j .                 \tag{1}
\]
For the last sum take $\mu_j=2^j$ with one column per position, or allow at most $(1+\log S(n))^3$ overlapping contributions per position **after expansion** of the multipliers and the signed words. Use signed contributions for the high (negative) bit. A table on all the bits of one $T_j$ may supply its product with $\mu_j$ with the same overlap rule. Thus radix addition here needs only subpower base degree along the residue path. All caps on logs or overlaps can use the original description bound after restriction.

Compute the polynomial
\[
        (1+z)^{c_j\bmod m_j}
        \prod_i\big(1+f_i((1+z)^{c_{ji}\bmod m_j}-1)\big)
                     \pmod {2,z^{m_j}}.                            \tag{2}
\]
On true inputs it equals $(1+z)^{Z_j\bmod m_j}$ since $(1+z)^{m_j}=1$ in this ring. Factoring by binary digits shows that the coefficient of $z^{2^d}$ is exactly bit $d$. Every selected nonconstant factor consumes at least one power of $z$, so degree in the basic bits is at most $2^d$. Truncate after every multiplication. No bound on positive or negative populations is needed. If the true residual is $\sum_j2^j Z_j$ with $|Z_j|\le n^{1-\epsilon}/4$ choose the smallest power of two strictly above twice the radius. This yields (1). The **linear** exponent on radius is deliberate.

Verify (1) by expanding
\[
                 \sum_x(W(x)-\widehat W(x))^2.                     \tag{3}
\]
Write both words as integer linear combinations of bits, including the true $h_i$. Each cross term needs only an exact binary conjunction count. There are $S(O(q))^{O(1)}$ calls and polynomial work in the description and $q$ for the outside signed arithmetic. Zero certifies the entire word, including any permitted cross-column carries. The same test on each $Z_j-T_j$ certifies no wrap if desired. For a mean version allow (3) divided by $2^n$ at most $n^{-\epsilon}$, directly checkable. Integer disagreement costs at least one so two queries lose at most $2n^{-\epsilon}$. No marginal approximation to a sign at a tie is used.

For example, a block of pairs can first tabulate the two weighted outputs jointly, irrespective of how often both bits change. More generally, (2) can recover a sum with $L$ active pluses and $L-1$ active minuses at radius one without locating any of them. If the true sum instead equals $m_j+1$ the same residue would be returned. Test (3) detects this when uncompensated. Clipping the two populations separately at one gives identical data for $(L,L-1)$ and $(L-1,L)$ when $L>2$. Simply asserting a net cap of $n^{2-\epsilon}$ does not pay for (2). On independent bits the top residue bit modulo $2^l$ already has exact multilinear degree $2^{l-1}$ when there are that many bits, by its elementary symmetric formula. Loop 4 treats a different kind of sparsity.

### Long cancellation with no identically zero sublist

For a concrete depth-two example choose a path of $L=\lfloor n^{11/4}\rfloor$ edges on distinct triples of coordinates. Consecutive triples are disjoint and all consecutive unions are distinct. Greedily extend from any triple. There are $\binom{n-3}3$ candidates disjoint from the tip. Used vertices forbid at most $L+1$ and each used union forbids at most one more, so this succeeds eventually. Write $f_A=\prod_{i\in A}x_i$ on zero-one inputs. On each directed edge $A,B$ take two bottom gates
\[
 h_{AB}=[4\sum_{i\in A}x_i-\sum_{i\in B}x_i\ge10]=f_A(1-f_B),
 \qquad h_{BA}=f_B(1-f_A).
\]
A missing bit in $A$ gives score at most eight. With all three present the first gate accepts exactly when at most two in $B$ are present. Put signs $+,-$ respectively. Each population has mean $7L/64$, while their net sum is the first vertex bit minus the last, always in $[-1,1]$. Thus (2) with modulus four suffices. All $2L$ gates are linearly independent as real functions. In a zero relation the unique degree-six monomial for each union forces opposite coefficients on its two gates. The remaining relation is on distinct degree-three monomials with the incidence matrix of a path, forcing all coefficients zero starting at the first endpoint. In particular there is no nonempty sublist to delete as an exact cancellation, even with arbitrary new nonzero coefficients. A single pair need not cancel when active. The cancellation proceeds through the entire path.

With up to $n^{2-\epsilon}$ such paths, each carrying its own arbitrary multiplier, compress to two weighted endpoint bits per path and count by the basic-word rule with constant-factor slack. This even permits that order of **net magnitude** in a digit via the supplied path decomposition, despite much larger raw counts. Verify edges syntactically or check the scalar by (3). The paired weights inside a path are constrained. Loops 2 and 3 remove weight constraints under different structural hypotheses.

## Loop 2 · Factor the all-move bank before comparing

Consider a bundle of binary polynomials
\[
       h_i(x)=d_i\oplus p_0(x)\oplus\bigoplus_{j=1}^r a_{ij}p_j(x)
\]
of bounded degree, with $p_0$ optional. Tabulate one entire signed word $\sum_{i\text{ in bundle}} w_i h_i$ indexed by the $r+1$ bits. Permit at most $n^{2-\epsilon}$ bundles with total explicit or constructed table cost $S(O(n))^{O(1)}$. The table indices can equivalently be arbitrary basic bits with a supplied truth table per gate. The syntactic polynomial identities can be checked by comparing monomial coefficients modulo two. Arbitrary local terms and the other corrections of (1) still fit the joint budget. For the pure bundle case all top weights are free. Even a single table lookup need not give a local word. The count layer sees **one** word for the entire bundle.

For even $n$ write $Q(x)=\binom{|x|}2\bmod2$, $B_0=I+\mathbf1\mathbf1^\top$ over $\mathbb F_2$. Then $B_0^2=I$ and
\[
 Q(x+u)=Q(x)\oplus Q(u)\oplus x^\top B_0u .
\]
Take exactly the last bank of 53W. Put $r=\lceil\log(4n)\rceil$, $N=2^r$, $j=\lfloor(9/10)\log n\rfloor$, fix a binary basis of the field of size $N$ and a nonzero binary linear functional $\ell$. The shifts start with the bits of $a,b$ and an arbitrary $j$-bit $c$, followed by $\ell(ab),\ell(ab^2),\ldots$ up to length $n$. For fixed $b$ this is
\[
              u_b(z)=v_b+L_bz,\qquad z=(a,c).
\]
Thus each of the $N$ bundles uses only the bit $Q(x)\oplus x^\top B_0v_b$ and $L_b^\top B_0x$. A literal formula for its two table entries at address $y$ is
\[
   W_b(e,y)=\tfrac12\left(\sum_z w_{bz}
       -(-1)^e\sum_z w_{bz}(-1)^{Q(u_b(z))+z\cdot y}\right).         \tag{4}
\]
Both signs and the constant offset matter. The numerator is even. Each bundle has $2^{r+j}=O(n^{1.9})$ addresses per sign. Direct tabulation suffices, or use Walsh butterflies. One may recover $Q$ from $|x|\bmod4$ or use its degree-two polynomial. Actual shifted chains from 53W are included by checking the literal orientations, all coefficients one modulo four, and that the prefix outputs at every integer score give the second low bit. Check the span against the explicit cutoff list before iterating, or use the prescribed consecutive even cutoffs and alternating signs through the largest even score. Constants from pins are retained. This realizes a literal threshold-of-threshold-of-threshold example.

Distinct shifts give distinct functions by invertibility of $B_0$. For each nonzero test mask, a nontrivial test on $c$ is balanced. Otherwise the coefficient of $a$ under $\ell$ is $d+\sum_{i\ge1}d_i b^i$, by nondegeneracy of the multiplication pairing. Unless identically zero it vanishes for fewer than $n$ values of $b$, and all other fibers are balanced. If identically zero, only a nontrivial test on $b$ remains. Both answers thus occur on at least $3/8$ of the shifts. Apply this to $B_0v$ in the derivative $Q(v)+(x+u)^\top B_0v$ for any $v\ne0$. The movement bound holds at every input including adaptive choices, while (4) always works. The same grouping applies to shifts of **any** common quadratic with affine terms and possibly singular polar form. Only the movement proof used nonsingularity.

**Hostile generalization.** A parity character factors over any two sides. This gives the score matrix by one rectangular product per fixed row, which by itself would still spend $2^n$ entries across all rows. Summing rows before thresholding loses information, as scores $(-1,1)$ and $(0,0)$ show at cutoff zero. In fact independent uniform parity masks in polynomial number almost surely defeat covering by $n^{2-\epsilon}$ affine flats of dimension $d=n^{o(1)}$ when the population is $n^{2.9}$. With probability $1-o(1)$ every $d+2$ sampled points are affinely independent, by a union bound $M^{d+2}2^{d+1-n}$ on the last point lying in the affine span of the preceding ones, including all orderings. Each flat then covers at most $d+1$. This also applies in larger coefficient spaces of quadratics. The theorem uses an affine cover or another certificate, beyond mere factorization of each term.

## Loop 3 · A dense majority bank beyond the nonlinear-summary converse

A general depth-two format is a partition into at most $n^{2-\epsilon}$ bundles. In each, the affine forms defining the LTFs are supplied linear combinations of integer affine forms whose joint box of possible values fits the table budget. Compute extrema of each form exactly, verify coefficients including constants and test the box volume before enumerating it. Each score bit can be tabulated by LTF interval tests. The weighted subtotal per box entry is unrestricted. Even more generally, a separate arbitrary block-local computation at each table address can return part of the word, subject to Loop 1's block rules. In the example no local terms or messages are needed.

For even $n$ take $M=\lfloor n^{11/4}\rfloor$ and $R=\lceil M/n\rceil$ bundles, sizes $n$ except possibly the last. Split coordinates nearly equally into $d=\lceil 100\log n\rceil$ tiles. Choose $n$ tile sign strings with pairwise distance in $[d/4,3d/4]$. Uniform sampling and the binomial exponential tail suffice. In each bundle choose an independent uniform orientation $\sigma\in\{-1,1\}^n$. For each of its tile strings $\tau$ use
\[
        h_{\sigma,\tau}(x)=
         \left[\sum_{j=1}^d\tau_j\sum_{i\text{ in tile }j}\sigma_i x_i\ge0\right]
\]
on sign inputs. There are at most $(2n+1)^d$ index tuples per bundle. Every gate is regular, with every variable pivotal by setting the other signed contributions to $-1$. Within a bundle the orientation distances lie in $[n/5,4n/5]$ eventually. Across bundles this holds with high probability by independence of each pair and a union bound. Different orientations give different functions by pivotality and the direction of monotonicity.

Here is the uniform sampling argument, also used in Loop 5. For a fixed event on a single orientation and a fixed input configuration, let the marginal probability be $p$. Divide each bundle's number of successes by $n$. The resulting independent variables are in $[0,1]$ with total mean $Mp/n$. The usual multiplicative lower tail follows by the chord bound on the exponential. The exponent for a constant relative loss is $\Omega(Mp/n)$. In particular all $2^{O(n)}$ configurations can be handled together even for $p=\Omega(1/\sqrt n)$, since $M/n^{3/2}=\Theta(n^{5/4})$. The argument uses independence only **between** bundles.

For any two inputs at distance $h>0$ the scores of one marginal orientation are $C+D,C-D$, independent parts of lengths $n-h,h$. If $h$ is odd, $C=1$ and $|D|\ge1$ suffice with the weak tie convention. For even $h$, use $C=0,D\ne0$. The central binomial bound and the largest atom for a nonempty even sign sum give probability $\Omega(1/\sqrt n)$, including $h=n$. Thus at least $\Omega(n^{9/4})$ gates change on every distinct pair. For $h/n\in[1/80,1/16]$ the probability is uniformly $(2/\pi)\arcsin\sqrt{h/n}+o(1)$ by the two independent central limit theorems and the normal angle of $|D|>|C|$. A convergent subsequence of ratios gives uniformity since ties have limiting probability zero. Simultaneously the empirical fractions are at least $(2/\pi)\sqrt{h/n}-1/100$ there.

For any proposed prediction scheme with an arbitrary $n/8192$-bit common message and one private block of size $\le n/32$ per gate from one partition, sort nonempty blocks by gates reading them per coordinate. Take the shortest prefix of size $s\ge n/32$. It has $s\le n/16$ and at most $Ms/n$ readers. Fix the complement. A message class has size at least $2^{s-n/8192}$, larger than a ball of radius $2s/5$ by $H_2(2/5)<0.98$. At two points in it farther apart than $2s/5$ the predicted vectors differ in at most $Ms/n$ places. Subtract this from the true separation. The concave function $(2/\pi)\sqrt{2z/5}-1/100-z$ exceeds $1/100$ at both endpoints of $[1/32,1/16]$. At least one point therefore has at least $M/200$ prediction errors. This reuses the counting argument of 53W with different sampling. The table algorithm works even for these banks. The construction is existential and the certificate is syntactic.

## Loop 4 · Many signed totals with only a few nonzero **per input**

Fix $k\ge1$ per circuit and put $d=2k$, $\rho=2+1/d$. Use
\[
    W=P+B+\sum_{j=1}^J\mu_j Y_j,\qquad
    Y_j=c_j+\sum_{i=1}^m c_{ji}h_i,\qquad c_{ji}\in\{-1,0,1\},
    \qquad |\{j:Y_j(x)\ne0\}|\le k.                                \tag{5}
\]
Here $P$ is a local sum and $B$ is a sum of at most $n^{2-\epsilon}$ basic words. For this loop use only LTFs, input parities, local bits and bounded-depth AND/OR/NOT for those words, with a parity of original bits computed from two local parities. This keeps the construction valid over odd primes. Each $h_i$ is an arbitrary LTF. The offsets may be large, as may the $\mu_j$. For the sparse part allow
\[
                 m\le n^{\rho+1/2-\epsilon}.                       \tag{6}
\]
The coefficients can be signed digit planes of the actual top weights. Equivalently check equality to a supplied weighted basic score by (3) expanding all the $Y_j$ **linearly** on the right of (5). The two queries can use completely unrelated lists. More explicitly the free-weight part $B$ can have an arbitrary multiplier for each Boolean feature or each pretabulated bundle, with those multipliers absorbed into the basic words. The theorem gives pair CAPP. Restricting the top to $k$ fixed scales was sufficient in 52W. Here even the active **locations** may depend on the input. It would be incorrect to charge just $k$ without verifying (5).

**Verification and inversion.** For every $(k+1)$-subset $I$ check
\[
                    \sum_x\prod_{j\in I}Y_j(x)^2=0 .
\]
Expand before printing. There are only $S(O(n))^{O_k(1)}$ conjunction counts, no signs left to interpret after computing the exact nonnegative sums. This is equivalent to the support bound. Write $J_1,J_2$ for the disjoint label sets. For a subset $A$ of their union let $f_A(x)$ be the desired Boolean predicate using only those labels in (5), leaving biases, free words and parities intact. Pointwise the answer is
\[
 \sum_{\substack{I:\ |I\cap J_1|\le k\\ |I\cap J_2|\le k}}
       \sum_{A\subseteq I}(-1)^{|I|-|A|} f_A(x).                  \tag{7}
\]
Any $I$ containing an inactive label cancels by toggling that label. Summing over subsets of the true support leaves exactly the full value by binomial inversion. This also works for shifted thresholds, arbitrary Boolean combinations and ties.

Applying a separate $o(1)$-error algorithm to every term of (7) could lose all accuracy. Instead we compute all terms **exactly on the same retained rows of every good column**, add over the integers and only then clamp to the interval from zero to the number of rows. Here are details of that guarantee. Write $q$ for the input length and $\delta$ for the slack in (6) and the word budget at this length. Take $0<\delta<1/10$, decreased if necessary. Use $b,k_0,k_1,a$ from Loop 1.

**One common population.** Concatenate the two raw LTF lists with total length $m_*$. Pad each coefficient row by zeros. Select $b$ grouped input coordinates and one fixed anchor on them, writing $x'$ for replacement of those coordinates. Put
\[
       a_i=h_i(x)-h_i(x'),\quad A_*=\sum_i |a_i|,\quad
       D_j=\sum_i c_{ji}a_i=Y_j(x)-Y_j(x').
\]
There is a choice with $\mathbf E A_*\le bm_*/(2\sqrt q)$. Orient each LTF monotonically on signs. For its sign output the correlation with each oriented input equals the corresponding influence by conditioning. Cauchy–Schwarz against the sum of those inputs gives total influence at most $\sqrt q$. Resample uniform chosen coordinates successively, changing the bit with probability $1/2$, and average. Find a minimizing choice by exact counts at grouping $k_0$ over the $2^{O(b\log q)}$ choices and all terms. Pins do not affect the LTF argument.

Set
\[
 U=\lfloor q^{\rho-\delta/2}\rfloor,\qquad
 K=\lfloor q^{2-\delta/4}\rfloor,\qquad r=b.
\]
If $U\le K$, retain $A_*\le U$ and compute each $D_j$ there by clipping the two signed populations at $U$. This costs one count stage. Each summand of (7) uses at most $d$ such numbers. Enumerate actual $Y_j$ values in $c_j+[-m_*,m_*]$ for those labels, filtering on the free-word comparisons for those values and on guessed differences. Select the correct entries using $Y_j(x')$ computed once per column. This avoids feeding a column-dependent threshold into a matrix product. Lost mass is $O(bq^{-\delta/2})$.

**Otherwise sample once, with a checkable objective.** Let $s$ be the least power of two at least $U/K$. Use $4r$-wise independent selectors $B_i$ of mean $1/s$ on the raw list, from a random polynomial of degree below $4r$ evaluated at distinct points of a binary field of size at least $\max(m_*,s,2)$, testing the first $\log s$ bits. Define
\[
      Z=\sum_i B_i |a_i|,\quad X_j=\sum_i B_i c_{ji}a_i,\quad
      E=[Z\le\lfloor2U/s\rfloor],\quad L=\lceil r^3\sqrt{sU}\rceil .
\]
Choose a seed minimizing the following exact rational expression over the uniform cube,
\[
 \mathbf E_x\left[1-E+
          2^{10b} E\sum_j (s X_j-D_j)^{2r}/L^{2r}\right].          \tag{8}
\]
The rejection term has seed mean at most $\mathbf E A_*/(2U)=O(bq^{-\delta/2})$ by Markov. To bound the other term at a fixed input, for any coefficients $v_i\in\{-1,0,1\}$ supported on the changed rows write $T=\sum_i(sB_i-1)v_i$. For $l=r,2r$,
\[
 \mathbf E_B T^{2l}\le (2l)^{2l}\sum_{h=1}^l 2^h A_*^h s^{2l-h}
             \le (Cl)^{2l}(s\max(A_*,s))^l.
\]
In the expansion singletons vanish, at most $l$ distinct indices remain, and each absolute moment of order $z\ge2$ is at most $2s^{z-1}$. If $A_*\le4U$ this gives $\mathbf E_B E T^{2r}\le(C'r)^{2r}(sU)^r$. For $A_*>4U$ the mask implies $|sZ-A_*|\ge A_*/2$. Bound its indicator by $(2(sZ-A_*)/A_*)^{2r}$ and use Cauchy–Schwarz with both $4r$th moments. The result is at most $(C'r)^{4r}s^{2r}\le (C'r)^{4r}(sU)^r$. Hence the mean of the second term of (8) is bounded by
$2^{10b}(|J_1|+|J_2|)(C'r)^{4r}/r^{6r}=o(1)$ by the description bound. The minimum is $o(1)$. It loses $o(1)$ uniform mass and on retained rows the probability of **any** $|sX_j-D_j|>L$ is at most $2^{-10b}$ eventually. Columns containing such a row have fraction at most $2^{-9b}$.

For (8), enumerate $2^{O(b\log q)}$ seeds and expand the moment into at most $(2m_*)^{2r}$ signed products per label (use zero if the list is empty). Each needs the mask and an AND of $O(r)$ true feature bits, after expanding differences. Count exactly by the **binary** algorithm at grouping $k_0$, absorbing enumeration in that saving. Products can use a shallow AND. Integer arithmetic outside these counts has polynomial cost per term in the description, $q$ and $r$. This masked moment argument avoids having to estimate a moment dominated by discarded rows.

**Tomography on that mask.** For each term of (7) at most $d$ labels occur. Use zero coordinates to pad to dimension $d$. For a fixed column and a guessed sampled tuple $X$, the differences $D$ on its retained rows in a good column are in the box $sX+[-L,L]^d$. For all primes through $P_*=\lfloor q^{1-\delta/10}\rfloor$ print the joint residue histogram of those differences, filtered by $E$, the guessed $X$ and the desired test with guessed **actual** totals $Y$. The sampled tuple is in $[-2K,2K]^d$ on $E$ and is obtained by clipped counts. Guesses for $Y$ are as in the direct case. Only polynomially many guesses per term are needed. The masks, free words, parity tests and sampled counts are Boolean filters independent of the prime. Compare to the bias adjusted by $\sum\mu_j Y_j$ using the guessed values. After recovering each histogram take only the bin $D=Y-Y(x')$.

We use [52W, Loop 3, (4)](../seam_52w_arbitrary_top_weights_past_n52_and_depth3_tc0/SEAM_REPORT.md), the injectivity of these separate joint prime histograms on a box of side
$c_d P_*^{1+1/d}/(\log P_*)^{(d+1)/(2d)}$ for fixed $d$. The proof there projects along short perpendiculars and counts distinct Laurent binomial divisors. Here $s<2U/K$ gives
\[
          2L+1=O(q^{1+1/d-3\delta/8+3a}),
\]
strictly inside that bound. Translate the box, solve over the rationals and check consistency, integrality and the possible mass range, defaulting on failure. Polynomial dimensions and minor bounds suffice. The selection of matching entries gives the exact masked sum on good columns. Use (7) there before normalizing. Clamping the **combined** column result bounds the damage of other columns by their fraction regardless of the length of the lists.

For precision, the odd-prime implementation is [52W, Loop 4](../seam_52w_arbitrary_top_weights_past_n52_and_depth3_tc0/SEAM_REPORT.md). A residue equality costs degree $p-1$ by Fermat on a linear combination of true bits. The base degree is $O_d(\max(P_*,\sqrt{2K},q^{1-\delta/2}))$. The Boolean filters are parallel to these residue factors. Integer forward differences in Loop 1 work over every field, with the parity of input bits split locally. A faulty seed over an odd field might yield neither zero nor one. Use masks of independence a sufficiently large multiple of $k_0$ for the intended print. Boolean tests may use the constant-degree identity $a\oplus b=a+b-2ab$ for the two partial input parities. For each seed mark a last count above the initialization limit or a transition outside its allowed interval when its child fits, on **true** primitive inputs. Clipping the child at $D'$ and the parent at $2D'+\lceil6R\sqrt{D'}\rceil+1$ suffices, with $R$ now this independence. This replaces a count stage by comparable counts and shallow tables. Binary prints at $k_1$ find a seed with fraction at most $2^{-10k_0}$ marked, by averaging. The larger group extends the smaller and can be chosen outside the special positions. For this seed locate columns with any mark by binary printing at $b$, evaluating those columns directly at fraction $\le2^{b-10k_0}$. On the others lift the field polynomial by $L_{b+3}$ modulo $p^{b+3}$, inserting any message selectors after lifting. The lift is correct for inputs zero or one modulo $p$. Sum over rows, with no seed averaging. This gives exact bins. The extra degree overhead is covered by the $40Ha$ allowance in Loop 1, using the stated slack, including binary fault tests. All field constructions fit by exhaustive search for irreducibles and trial division. The $2^{q^{o(1)}}$ many final calls, tuple operations and arithmetic per column fit the $b$ saving. This proves (5)–(6).

**Examples and boundaries.** An address $u$ can turn on a different large signed sum at each address. For a concrete LTF realization take $J$ addresses and integer tests $g_{ij}$ on the remaining bits. A difference of two LTFs can equal $[u=j]g_{ij}$ by using $[C(u-j)+L_{ij}\ge0]-[u>j]$, with $g_{ij}=[L_{ij}\ge0]$ and $C>\max|L_{ij}|$. Use any signs in the sum for that address. All earlier addresses may have both terms firing. One can also replace the second test by $[C(u-j)+L'_{ij}\ge0]$ to realize arbitrary differences. This illustrates cancellation and varying support, though that example alone admits branching on the address. No address is supplied to (7). Different masks really can break inversion. On a row with an inactive label the terms $f_{\{j\}}-f_\varnothing$ vanish together, but keeping only the first can add one.

The exponent calculation for this particular approach has rows $2m'-s'-2w'\le1$, $s'\le2$, $dw'\le d+1$ for raw exponent, sampled cap exponent and window exponent. Multipliers $(1/2,1/2,1/d)$ give $m'\le5/2+1/d$, attained at $(5/2+1/d,2,1+1/d)$ before slack. The first row prices the square-root sampling window after the half-power change saving. The last row follows for full histogram recovery from rank at most $1+\sum_p(p^d-1)$. This is a bound on this calculation only. In particular it says nothing about a better direct comparison test.

## Loop 5 · Two adversaries for numerical decompositions

### A short message and two additive local words

Use either the bundled distribution of Loop 3 or $M$ fully independent uniform sign rows. With high probability the following holds simultaneously. For every base input and every two disjoint flip sets of sizes between $n/32$ and $5n/32$, let $v$ be the mixed difference of the $M$ gate bits on the four corners (signs $+,-,-,+$). Then
\[
                       \|v\|_2^2\ge cM                             \tag{9}
\]
for some absolute $c>0$. Indeed the three independent marginal sign sums on the two flip sets and their complement can all lie in $[\sqrt n,1.1\sqrt n]$ with probability bounded below, by the binomial central limit theorem uniformly over those sizes. Then three corners accept and the double flip rejects. Apply the bounded-variable argument of Loop 3 over exponentially many choices. This event can be intersected with the earlier high-probability events for the respective distribution.

For a proposed partition take two disjoint unions of whole blocks of sizes in $[n/8,5n/32]$ by accumulating to $n/8$ twice. Equivalently use any two disjoint sides of these sizes over which the proposed local words separate. Allow an arbitrary common message of at most $n/8192$ bits, even one depending on both sides. In any simultaneous success set of density at least $2^{-n/1024}$, fix outside variables preserving that density and choose a largest message class of successful points. Its rectangle density is $\alpha\ge2^{-n/1024-n/8192}$. Sampling two independent rows and two independent columns gives all four corners in that class with probability at least $\alpha^4$ by Cauchy–Schwarz twice. On either side of length $s$ the chance of distance below $n/32$ is at most $2^{-s(1-H_2(1/4))}$. The two excluded probabilities together are less than $\alpha^4$ eventually. Hence there is a rectangle satisfying (9). Every additive combination of private block functions of the message and block, even with a different function per digit, has mixed difference zero there.

Let $N$ be the next power of two at least $M$ and $H$ the first $M$ columns of the order-$N$ Walsh sign matrix. Take **ordinary positive binary weights** whose digit rows are $(1+H_{ji})/2$ over gates, one position for each $j$, plus one all-ones position. If all true plane totals equal additive local predictions plus errors of magnitude at most $D$ on this success set, then $|(Hv)_j|\le12D$ by doubling a plane and subtracting the all-ones plane. Since $H^\top H=NI$,
\[
                       D\ge\sqrt{cM}/12.                            \tag{10}
\]
This excludes even $o(n^{11/8})$ simultaneous column radii in this model on all but exponentially small success sets. It covers the usable modular radius of Loop 1. The order $\sqrt M$ is attainable in mean square **averaged over signed Walsh planes** by zero prediction, since $N^{-1}\sum_j(Hh)_j^2=\|h\|_2^2\le M$. No matching maximum-error bound is inferred.

There is also a scalar obstruction to replacing all of (5) by a short list of possible corrections to two local words. Give gate $i$ weight $5^i$ for $0\le i<M$. Since $|v_i|\le2$, the highest nonzero term dominates the sum below it. Refine each message by the value of any proposed correction taking $2^{o(n)}$ distinct values. The rectangle argument still applies and the correction now has zero mixed difference, a contradiction. The $k$-sparse part of (5) has so few possible values by the count of supports and the polynomial ranges per chosen offset. This argument allows arbitrary independent choices of the two local words but **does not** include the extra global bundle sum $B$. Equation (10) fixes the supplied planes. It cannot exclude recoding, moving carries between them or certifying a different scalar by (3).

### Near-maximal real rank on every full split

Let $n$ be even, $M=\lfloor n^{11/4}\rfloor$ and take fully independent orientations $\sigma_i$. Fix any constant $0<\eta<1/2$. With probability $1-o(1)$ the following statements hold simultaneously on every full partition into two sides of sizes $s\le t$, $s\ge\eta n$, and for **all** real coefficient vectors with $m$ nonzeros. For the matrix of $W(x)=\sum_i w_i[\sigma_i\cdot x\ge0]$,
\[
         (s-11)m-2n(s-11)\ \le\ \operatorname{rank}_{\mathbb R} W
                            \ \le\ (s+1)m .                        \tag{11}
\]
For $m=\Omega(M)$ and all nonzero $|w_i|\ge1$, any approximation of rank at most $m/2$ has uniform mean squared error $\Omega_\eta(m)$ (with the threshold for large $n$ depending on the density). This applies even to a single dense zero-one plane. Rank is the minimum number of products of arbitrary real side functions. The upper bound groups each gate by the $s+1$ possible first-side sign sums.

**Walsh coefficients.** Use probability-normalized characters on each side. For $h=[\sum x_i\ge0]$ put $p_0=2^{-n}\binom n{n/2}$. Its coefficient at level $k\ge1$ is
\[
  c_k=\tfrac12 p_0(-1)^j r_j,\qquad j=\lfloor k/2\rfloor,\qquad
  r_j={\binom{n/2}j\over\binom n{2j}} .                            \tag{12}
\]
For positive even levels average $h(x)$ with $h(-x)$, leaving half the tie indicator plus a constant. The tie's symmetric generating function is $(1-z^2)^{n/2}$. For odd levels condition on one included coordinate. The difference between the two outcomes is the event that the other sum is $-1$, of probability $p_0$. Its even character average on the remaining included coordinates equals the tie average conditioned on that coordinate being positive, which equals the unconditional tie average by negation. This proves (12), including $k=1$. An orientation multiplies each coefficient by the product of its signs on the chosen set.

Let $I=\{6,\ldots,s-6\}$. The square matrix $C=(c_{a+b})_{a,b\in I}$ is invertible. Indeed $r_j$ is the $2j$th moment of the probability density proportional to $(1+z^2)^{-(n+2)/2}$ on the real line. Integrating the derivative of $z^{2j-1}(1+z^2)^{-n/2}$ gives ratio $(2j-1)/(n-2j+1)$ through $2j\le n$, with zero boundary terms. Conjugate by the diagonal signs $(-1)^{\lfloor a/2\rfloor}$. The even-even principal block is a positive multiple of the moment Gram matrix of the distinct even monomials $z^a$. The odd-odd block is the **negative** of the corresponding positive definite Gram matrix. The Schur complement of the positive block is negative definite regardless of the mixed block. This proves full rank.

**Simultaneous column control.** For any side of size $u\ge\eta n$ and $6\le l\le u-6$, form the matrix of level-$l$ sign products, one column per orientation, normalized by $\sqrt D$ for $D=\binom ul$. The columns are independent unit vectors with second moment $I_D/D$ by orthogonality. Call a column bad if its squared projection on the span of earlier columns exceeds $1/n$. Its conditional probability is at most $nM/D=O_\eta(n^{-9/4})$. The probability of at least $n$ bad columns is bounded by
\[
               \binom Mn (nM/D)^n\le (O_\eta(n^{-1/2}))^n.
\]
This absorbs all $2^n n$ choices of side and level. Removing bad columns leaves independent columns, and so does taking any subset of those. All simultaneous assertions henceforth are on this event.

Transform $W$ on both sides to its Walsh coefficient matrix. Keep only the indicated levels. It factors as the left and transposed right block diagonal sign-product matrices (now unnormalized, restricted to the support) around $C\otimes\operatorname{diag}(w_i)$. The two outside factors each lose at most $n|I|$ ranks. The inner factor is invertible of order $m|I|$. The rank inequality for a product gives (11). In particular the loss relative to the elementary upper bound is $O(M)$ for full support.

**Stability.** Keep only the block of levels $(6,7)$, with normalized columns. The multiplier
$|c_{13}|\sqrt{\binom s6\binom t7}$ is bounded above and below by positive constants depending on $\eta$ by (12) and the central binomial estimate. Remove the union of the two bad sets, at cost at most $2n$ rank-one terms. For each surviving side matrix with $m'$ columns, Gram–Schmidt in original order gives an orthonormal matrix within squared Frobenius distance $2m'/n$, since the squared projection at each step is at most $1/n$. On a subspace of codimension at most $8m'/n$ the difference has operator norm at most $1/2$ by summing squared singular values. Thus all but $O(m'/n)$ singular values of each factor are at least $1/2$. On a subspace of dimension $m'-O(m'/n)$ the transposed right matrix expands by at least $1/2$ and its image after diagonal weighting lies in the left good subspace, by intersecting with its preimage. The diagonal never contracts there. The product therefore expands by at least $1/4$ on that subspace. Intersect further with the kernels of the removed terms and of the proposed rank-$m/2$ approximation in this block. Dimension $\Omega(m)$ remains. Sum squared norms on an orthonormal basis there. Parseval makes the resulting Frobenius lower bound a uniform mean-square lower bound for the full truth table. This proof makes no independence assumption about the chosen weights.

A rank of order $nM$ is still polynomial and fits the inner dimension of **one** product. The barrier is to compressing the unthresholded planes to few separable scalars, including after small residuals. It does not handle arbitrary message cells in (11), approximate signs or another representation of the output.

## Loop 6 · Restriction, advice and soundness

Fix a finite list of the above pair models with fixed parameters. We give the transfer explicitly to record what is verified and where the two-query algorithm is necessary. We use the framework of [53W, Loop 6](../seam_53w_multiblock_predictors_and_higher_order_flips_tc0/SEAM_REPORT.md).

**Cofactors.** At $m=4u$ input bits pin any complement of $q=u+O(\log u)\ge u$ seed positions. Keep constants and the old tables, including impossible addresses. The free inputs in any block and the message width now fit Loop 1. Literal LTFs and binary polynomials specialize, and a bundle's number of parameters cannot increase. For tables on integer forms one may keep the original box, checking that it contains the new extrema. Keep all constant rows as needed, with syndromes and literal translations as affine offsets. Every pointwise identity and sparse support bound persists. All power budgets fit at slack $\epsilon/2$ eventually since $m/q\le4$. For the mean-square version the average over uniform pins of the normalized (3) is exactly its original value. At most $O(u^{-\epsilon/2})$ of the pins fail the relaxed budget by Markov, and these may be replaced by constants. At length $q$ permit explicit constants and descriptions up to $S(m)^{10}$, with generated tables of the same subexponential log-size convention (or keep the original lists and generate as needed). Verify syntax, size, all required energy and support tests. Use fixed integer powers to compare rational power budgets. No oracle promise on an unchecked guess is used.

**A fast nondeterministic test.** Take unary $L\in\mathrm{NTIME}[2^u]\setminus\mathrm{NTIME}[2^u/u^{10}]$ by Žák's hierarchy as stated in [Williams, proof of Corollary 4.2](https://people.csail.mit.edu/rrw/natural-journal.pdf#page=18). Apply the [Ben-Sasson–Viola verifier as stated in Murray–Williams](https://people.csail.mit.edu/rrw/easy-witness-nqp.pdf#page=16) to a deterministic verification of choices in time $2^u\operatorname{poly}(u)$. Reverse the output to use acceptance. Pad the seed and proof table address lengths uniformly to $q$ as above, ignoring extra bits or fixing extra address bits to zero. On YES some table accepts every seed. On NO every table rejects at least half the seeds eventually.

Guess an ordinary circuit of size at most $G=S(m)^{100}$ for that oracle and substitute it. Encode each seed by its systematic bits followed by the binary Hadamard encodings of all evaluations of the polynomial with the seed bits as coefficients over a binary field of size in $[4q,8q)$. Every position is a parity. Distinct polynomials agree at fewer than $q$ points, and distinct symbols give relative distance $1/2$, so the combined code has distance at least $1/4$ eventually. The circuit checking a legal encoding with an accepting systematic seed has size $\operatorname{poly}(G,u)$. Use [Chen–Williams, Lemma 24](https://drops.dagstuhl.de/storage/00lipics/lipics-vol137-ccc2019/LIPIcs.CCC.2019.19/LIPIcs.CCC.2019.19.pdf#page=15) at proximity $1/8$. Enumerate its coins to get a power of two, $\operatorname{poly}(G,u)$, of three-literal clauses on parity and proof bits. On accepting seeds a deterministic polynomial-time perfect filling exists. A rejecting seed's codeword is far from all legal accepting words, so every proof violates at least a fixed rational fraction $\gamma>0$ of clauses.

For each clause on signed literal values $a_i$ use fresh $t$ and the ten clauses
\[
 (a_i),\quad (t),\quad(\neg a_i\vee\neg a_j)\ (i<j),\quad(a_i\vee\neg t).
\]
At $z=\sum a_i$ satisfaction is $z+t+3-\binom z2+3(1-t)+zt$. The maximum is $6+[z>0]$. Use the least maximizing $t$ for the honest extension. There are exactly 16 unsigned occurrence slots including repetitions. Guess one model from the list and one certified circuit per distinct auxiliary name including the new names. Reuse it at every occurrence, compute parities exactly and estimate each violation by pair CAPP. Accept if the average **number** of violations per original clause is below $3+\gamma/4$. The ten estimation errors total less than $\gamma/32$ eventually. On NO every valid branch has true average at least $3+\gamma/2$. All branches reject.

The $2^{u^{o(1)}}$ calls and guessing costs fit $2^{q-\Omega(q^{a'})}$ with a common $a'>0$ after shrinking the exponent. To simulate bit-cost random access nondeterministically, guess read values, verify the computation and sort the address-time transcript to check initialization and most recent writes. Sequential merge passes on polynomial-width addresses cost polynomial overhead in $u$ with long data split into bits. The result fits $2^u/u^{10}$ eventually. Thus infinitely many YES lengths have no accepting branch, or hardwiring finitely many exceptions would contradict the hierarchy.

**One uniform hard language.** Give zero off lengths $m=4u$, on NO lengths and on a fixed finite prefix. On YES choose the lexicographically first perfect table, then search for the first ordinary circuit of size at most $G$ for that particular table. These choices are computable by exponential-length padded NP queries for existence and successive prefixes. Given the witnesses one checks all seeds or addresses in $2^{O(u)}$ time, and even exponentially many such queries stay in $\mathrm E^{\mathrm{NP}}$.

If there is such a circuit, return the honest unsigned occurrence bit indexed by seed, clause address and four-bit slot, ignoring padding to $m$. The total address length fits since the clause log count is $u^{o(1)}$. With uniform approximation error $e$, fixing all but seed and making the exceptional replacements gives mean occurrence error at most $e+o(1)$. For each auxiliary name choose a least-error circuit over its occurrences and paddings. The honest bit depends only on that name and seed. Reuse therefore cannot increase the average. With exact parities, violations average at most $3+16(e+o(1))$ by the union bound on changed slots. At $e\le\gamma/128$ this yields an accepting guess eventually, impossible at the failing YES lengths.

Otherwise store the perfect oracle on a zero-padded grid of side $h=2^{\lceil\log u\rceil}$ in $l=\lceil q/\log h\rceil$ dimensions. Interpolate to degree below $h$ per variable over the binary field of size $P$ the least power of two at least $100lh$. Return a specified Hadamard bit of the value at a specified point. This takes $(l+1)\log P=(2+o(1))u$ bits plus ignored padding and $2^{O(u)}$ time by direct interpolation. At error $\le1/1000$ fix padding preserving that bound. Nearest Hadamard decoding errs on at most $4/1000$ of field points. For any desired grid point choose a uniform direction. Each nonzero line parameter gives a uniform point, so at least a quarter errors on the line has probability at most $16/1000$ by Markov. Use the nonzero parameters to solve $B(t)=E(t)y_t$ with $E$ monic of degree $\lfloor(P-1)/4\rfloor$ and $\deg B\le l(h-1)+\deg E$. On a good line the padded error locator gives a solution. Every solution has $B$ equal to the true line polynomial times $E$ by the root bound. Divide before evaluating at zero, with default on failure. Majority over sufficiently many $O(q)$ independent directions fails with probability below $2^{-q}$ per address by the binomial tail. Fix directions good on all addresses simultaneously. The resulting ordinary circuit has size at most $\operatorname{poly}(u) S(m)^{10}<G$ by direct simulation of the explicit gates, arithmetic and lists, a contradiction. These fixed directions occur only on the contradicting circuit side.

Consequently $\min(1/1000,\gamma/128)$ gives constant uniform hardness on the same infinitely many lengths for the whole list. No machine advice is needed.

## Reproduction and audit boundary

From this directory run

~~~sh
taskset -c 3 python3 probe_seam54w.py
taskset -c 3 python3 -O probe_seam54w.py
~~~

Both runs used Python 3.14.10 and a 1 GiB virtual-memory limit. Both exited zero with empty stderr. The 409 bytes of stdout matched by byte comparison. Each has SHA-256

~~~text
95a328d142a7db02289dc106b5e3abdef9e2323e8947fa5383582e3e994a233e
~~~

The [standalone source](probe_seam54w.py) has SHA-256

~~~text
d2c2d7b2cddd03d70a13bea008e2fe19253a4083b5205145fac3547ffbdccff3
~~~

* The signed tests cover 1,280 input/modulus cases including 1,208 wraps, whole-word carry identities and a rejected alias. The ten-bit path has 100 edges, exact rank 200 and 11,200 firings per sign over all 1,024 inputs. The small print checks every column with one faulty seed-row pair per column.
* In the twelve-bit field example the prefix uses four bits each for the two field elements, one free bit and three tail bits. Its parameters test the finite identities directly. The field size 16 is below the asymptotic prescription for 12 bits. All 512 shifts, all 4,095 nonzero masks, all table entries, all 4,096 inputs and all 8,386,560 unordered pairs are checked. The minimum smaller side is 208. The two weight vectors are different and every two-output predicate is tested with a parity filter.
* Two tile orders cover all 256 orientations of the eight-bit majority example. The check includes 3,052 disjoint ordered flip pairs at the base zero, 21,840 Walsh coefficients across six even lengths and all 4,096 transformed entries of a two-sided weighted matrix with a rank-12 restriction. These are finite identities independent of the large random constructions.
* The support checks expand products of squared totals and corrupt candidates. Inversion retains 96 of 128 inputs and checks all 16 predicates per column. The primes 3, 5, 7, 11 and 13 recover a signed 15 by 15 box. The probe checks every measurement on every unit vector, all 225 inverse columns, a dense test histogram and 2,400 conditional histograms. Modular elimination at 65,537 is exact for these small nonnegative bin masses. The asymptotic algorithm uses rational elimination. The probe also checks 264 sample moment cases, an exact seed choice, 18 exponent calculations, every clause gadget assignment, code distance and locator identities on 4,096 field polynomials.
* The built-in manifest has 45 different fault names and 45 different required failure labels. Both runs caught all 45. An additional development check applied 23 individual in-memory source changes in each mode, testing signs, carries, word verification, selectors, field powers, transforms, residue indexing, support verification, sampling and the gadget. Each failed at its intended check. Those edits were outside the archived source. No finite probe verifies asymptotic complexity, concentration, hierarchy, PCP or matrix multiplication theorems.

The initial discovery calculations used the project gauge and recall tools, the typed join for 50W, exact rank and exponent checks with echelon and peak, and the four-record equal-marginals example with margins. In that example the opposite diagonals of a two-by-two binary table have identical marginals and completely different XOR. This is why the tests compare joint entries.

## Round 55

Try to **locate large residual columns without paying for their joint box**. A precise test is (5) with a dense background of small centered residues and only $k$ exceptional planes per input, at the same raw exponent as (6). The binary side can decode the background by (2). The prime histograms would need the *same* comparison filters including that background. A power-of-two residue predicate cannot just be inserted in an odd field. Even parity of $m$ unrestricted bits has full multilinear degree there by expanding $(1-\prod_i(1-2x_i))/2$. A useful target is a common filter with a verifiable error budget before (7), or a way to reconstruct the threshold without those mixed filters. Another test is a parity bank with no low-dimensional affine cover. Factoring the score alone leaves the grouped comparisons unpaid.
