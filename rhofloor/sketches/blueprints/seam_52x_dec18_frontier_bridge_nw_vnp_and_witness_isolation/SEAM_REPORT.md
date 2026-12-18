# Seam 52X · What a circuit reader can hide, and what a Boolean proof must retain

Stage 1 on `6dd4c0d6af8d54df8419623ad3a512e062dae7fa`. [Exact replay](probe_seam52x.py). All complexity bounds are nonuniform. No priority claim.

## Results

* **Isolation.** For every fixed prime $p$ and depth $d\ge1$, on the explicit family of satisfiable circuits below with $n$ inputs and polynomial length, the asymptotically optimal worst-case success for polynomial-size $\mathsf{AC}^0[p]$ filters reading the entire description is $(2+o(1))/n$. The same conclusion holds for arbitrary unate tests per candidate (including independent arbitrary-weight thresholds) and for filters of description degree at most $n^d$ over $\mathbb F_p$. The adversary depends on the class. The upper bound is for each fixed polynomial-size family as the input length tends to infinity. The positive side can use dyadic tapes up to negligible error.
* **Locally checkable version.** On width-three CNFs with $n$ variables and $O(n)$ clauses the same method gives $\Theta(n^{-1/(2d+6)})$ for the same depth and unate classes on a structured family, with polynomial degree measured in the number of tags for the degree class. It even bounds the success of an arbitrary sound pruner whose **evaluated output** on each fixed candidate has the stated complexity. Both families have affine solution sets. On the same encodings a different MOD gate gives deterministic isolation. A restriction solely on the compiler emitting an arbitrary circuit cannot yield this separation.
* **Full polynomial witnesses, using DG.** Restricting lists in a fixed table suffices to transfer the isolation bound to filters given the full fitting polynomial, including its entire graph. The success parameter is the number of free tag positions in the encoding. A different universal template transfers the unrestricted equivalence with BD.
* **Andreev.** Put $k=D_J(q)$ at the strict Johnson cutoff. Already without any external hardness theorem, $q^{k+1}$ gates are necessary in binary decomposable negation normal form for existence, parity or exact polynomial graphs. A quantitative extension charges the description of variables reread outside a gate. There is also a $(1-O(1/q))q^{k+1}$ rank minor across **every** balanced partition of individual cells. These are restricted lower bounds.
* **Formal transfer.** Suppose the multilinear representative of a Boolean function has a homogeneous component projecting to directed $\mathrm{HC}_m$. For a formal representative $G$, impose rank at most two across **each single variable versus all others in the formal coefficient tensor**. Degrees and the number of repeated variables may be unbounded. A small circuit for that representative would give small full border cost for a characteristic power of HC by inequality (6) below. A bound on inseparability is needed in positive characteristic. This yields a conditional superpolynomial lower bound even for lifts with distinct nonlinear rational changes in every coordinate. It also gives a restricted nonlinear IPS lower bound, with explicit small escapes at rank three and at pivot degree five. A separate ordered IPS bound is independent of the frontier papers.

No separation of general Boolean circuits or proof systems follows. In particular a lower bound for one proof system alone would not rule out every polynomially bounded propositional proof system.

## Source and model audit

The first lookup was `tools/recall ask '39A'`. The [39A report](../seam_39a_nov2026_vp_vnp_mod_x2_minus_x_boolean/SEAM_REPORT.md) and the [retirement entry](../../../../HISTORY.md#L876) give the all-cuts rank match and the stopped-gate reuse problem. Exact recall searches for `39B` and `40A` returned no indexed matches in either checkout. I used the related [39F, §§2–3](../seam_39f_unrestricted_depth_ips_from_nov2026_vp_vnp/SEAM_REPORT.md) for the pivot and projection controls and [40F, §1](../seam_40f_easy_input_fixed_f2_ext_roabp_ips/SEAM_REPORT.md) for the distinction between single and independently ordered programs. `gauge hunt nonuniform` marks the general goal HARD. The new worktree had an empty outside index. The main checkout's `recall show` resolved all three handles. I inspected the following v1 PDFs directly. The imports below concern their stated results, without a recheck of their full proofs or ancillary formalizations.

| Handle and source | Scope used | PDF SHA-256 |
|---|---|---|
| `4d9ad09ecbd3` · [Dolotov and Gorev, Theorem 1, Corollaries 1–2, equation (2), pp. 2–4](https://arxiv.org/pdf/2612.29353v1) (DG) | At $D_J(q)=\max\{k\ge0:4k^2\log_2 q<q\}$, $q\ge C s^2\log^3 s$ suffices for size $s\ge2$ including inputs. Prescribed finite field, two disjoint labeled lists per data row, both maps deterministic in $\mathrm{poly}(q)$. Index field and coefficient field are independent. The PDF is dated December 17, the recall announcement December 18. | `f72f8c6949533664b385afedafb2965da1817ecc5bb74f4e457098e96158ea49` |
| `9d80733604a4` · [Alderliefste, §I.4 and Theorem VII.17.1, p. 506](https://hexagonmath.org/pdf/2612.02958v1) (A) | Full geometric border bound for nonzero multiples with controlled characteristic part of the multiplicity. The homogeneous polynomial-degree case also has a component bound. The fixed-distance clique exponent comparison and the pair-table bound are VII.16.5 and VII.18.1. We only need VII.17.1. | `32c48103abda983d60c0b2fd2ebbbf68435ecdbc0c689a4998327b938636b54b` |
| `5b0bd6cea522` · [Ben Daniel, Definition 2.1, Theorem 1.1, Lemmas 3.2 and 5.2](https://hexagonmath.org/pdf/2612.03796v1) (BD) | Arbitrary output circuit, same ordered variables, containment on every tape, polynomial budget in description length $L$. The success threshold $2^{-C(\log_2\log_2(n+4))^a}$ is required on nonempty affine solution sets without a basis, for all large $n$ **at all description lengths**. Theorem 1.3 has a different, all-input hypothesis. | `32f01280bf4e0f8a3bfc29bf47727d5b7925cf3ac37eee20c9ffbfb8782da0d7` |

The algebraic separation is background. No other conjectural premise goes into the elementary parts. We give the needed private-region argument explicitly, sharpen its game value, and use explicit residue distributions instead of indistinguishability derived from a SAT assumption.

## Loop 1 · Charge exactly for a hidden affine dimension

A description $H$ and tape $\rho$ define a retained subset of $\mathrm{Sol}(H)$. Allow a filter
\[
                     H(x)\ \wedge\ R_\rho(H,x).
\]
Reading $H$ here means reading its **bits**, including constants and wiring. For fixed $x,\rho$ we bound only the function of those bits in $R$. The filter may depend arbitrarily on the candidate. We even permit unrelated tests for different $x$. A sound output evaluator satisfying the same restriction is a special case, by taking $R$ to be that evaluator. The usual global size and randomness budgets can be imposed as well. Upper bounds on success below hold even if unlimited preprocessing independent of the input is free.

**Exact game.** Use $t$ blocks with two distinct candidate points per block, labeled 0 and 1. The points can be bit strings. Identify a tuple by its labels. For $0\le j\le t$, fix labels above $j$ to a uniform suffix of $z\in\{0,1\}^t$, calling the resulting face $F_j(z)$. A player chooses a retained set $T$ without the face. Against all faces the mixed-strategy value is
\[
              v_t=\frac{2}{t+2},\qquad
              \Pr[j=0]=v_t,\quad \Pr[j=i>0]=v_t/2.                \tag{1}
\]
The probabilities in (1) are a minimizing distribution. Indeed, reveal the nested faces from largest downwards. At the first singleton at level $h$, the point and event are determined by bits above $h$. At level $j\le h$ it survives with probability $2^{j-h}$. The conditional expected payoff with unnormalized weights $1,1/2,\ldots,1/2$ is
$2^{-h}+\frac12\sum_{j=1}^h2^{j-h}=1$.
If no singleton occurs the payoff vanishes. Thus the expected payoff is $v_t$ times the probability that the chain ever has a singleton. Equality requires this event on every path. A nonempty set need not suffice. At $t=2$, the two tuples with the last tag zero give payoff $1/4$ because half the paths jump straight from two hits to zero. This reweights BD's flag argument.

For the other direction choose $k=t$ with probability $v_t$, each smaller $k$ with probability $v_t/2$, and keep exactly the tuples matching a uniform pattern in the first $k$ bits. Against any face at level $j$ the conditional payoff is $[k\ge j]2^{j-k}$. Summing gives $v_t$ for **every** face. Rounding the distribution of $k$ to multiples of $2^{-t^2}$ loses at most $(t+1)2^{-t^2}$. With the tags exposed in the witness, this strategy needs no description bits at all. The exact game also allows rational coins.

**Leakage.** Even $b$ bits of unrestricted common side information can increase the upper bound to at most $\min(1,2^b v_t)$ by a union bound over answers. Revealing a bucket of the level $j$ into $B\le t+1$ consecutive intervals achieves at least $2/(\lceil(t+1)/B\rceil+1)$ by applying (1) to the varying coordinates and forcing the always free ones to zero. This is sharp to constant factors for $B=2^b\le t+1$. In contrast, a single **candidate-dependent** extra membership query defeats the game on ordinary bit faces. Accept the all-zero candidate if present. For any other surviving $x$, flip its first one and keep $x$ iff the neighbor is absent. Precisely the tuple with zero free prefix survives. This is why a free pass through the original verifier at the current point must be specified carefully.

## Loop 2 · Can exponentially many candidate tests recover a hidden residue?

Take $y\in(\mathbb Z/r)^m$ uniform conditioned on $\sum y_i=b\bmod r$, for $b=0,1$. Description bits may be arbitrary functions of **one** symbol each. For a Boolean test $P$ write $\Delta(P)$ for the absolute difference of its two acceptance probabilities. We need a bound for testing **exactly one** among $K\le2^t$ acceptances. Bounding the marginal bias of every candidate is insufficient. On two uniform bits conditioned on parity, both coordinate tests are individually unbiased, but exactly one succeeds iff parity is odd.

### A degree argument over each fixed prime field

Take $r=2$ when $p$ is odd and $r=3$ when $p=2$. Suppose a randomized polynomial over $\mathbb F_p$ of degree at most $D$ in the symbol indicators computes $P$ with error at most $\eta$ pointwise. Then
\[
                 \Delta(P)\le O_r((D+1)/\sqrt m)+2\eta.           \tag{2}
\]

Here are details of the dimension argument. Work over the algebraic closure with a primitive $r$th root $\omega$. The characters $\chi_a(y)=\omega^{a\cdot y}$ form a basis by summing geometric series, since $r$ is invertible. Indicator degree $D$ gives frequencies of Hamming weight at most $D$. Fix a deterministic approximant. Orient the two slice labels so $P$ predicts them with average success $(1+\Delta(P))/2$. Let $A$ be the points on those slices where the polynomial is exactly the correct label. Let $W$ consist of frequency words with zero count beating **every** other symbol count by more than $2D$.

For $a\in W$ and $1\le i<r$, on $A$ the character $\chi_{a+i\mathbf1}$ equals $\chi_a$ times an affine function of the polynomial, since the two labels determine the two character values. The resulting frequencies still have a strict zero plurality. All $(r-1)|W|$ shifted words have a different strict plurality and are distinct. Thus the remaining characters span all functions on $A$ by restriction. Consequently
\[
                   |A|\le r^m-(r-1)|W|.
\]
By symmetry $r|W|/r^m\ge1-O_r((D+1)/\sqrt m)$. Indeed, for a pair of symbols, their total count $N$ has mean $2m/r$ and variance at most $m$. Except with probability $O_r(1/m)$ it exceeds or equals $m/r$. Conditional on $N$ the split is by fair coins. The largest atom is $O(1/\sqrt N)$, e.g. $\binom{2h}{h}/4^h=\prod_{i\le h}(1-1/(2i))\le(h+1)^{-1/2}$, and an extra coin cannot increase it. Union bound over the pairs. Averaging $|A|$ over the approximants gives at least $(1+\Delta(P)-2\eta)r^{m-1}$, proving (2).

For an OR of Boolean inputs use $1-\prod_{\ell=1}^u(1-L_\ell^{p-1})$ with independent uniform linear forms. It is exact on zero and fails on a nonzero input with probability $p^{-u}$. Complement for AND. A MOD-$p$ gate is exact by testing its sum. At each gate one can charge failure on the *true* input vector before union bounding. For a depth-$d$ size-$S$ $\mathsf{AC}^0[p]$ circuit per candidate, use
$u=\lceil\log_p(2K(S+1)/\eta)\rceil$
for all gates. Compute exactly-one as OR of the answers times the complement of OR of pair products. Each of these two final ORs needs only $\lceil\log_p(4/\eta)\rceil$ trials regardless of fan-in. With the empty OR zero this gives pointwise error at most $\eta$ and degree
\[
       D=O_{p,d}\big((1+\log(K(S+1)/\eta))^d(1+\log(1/\eta))\big).
\]
For already exact Boolean polynomials of degree $D_0$ per candidate, replace the first factor by $D_0+1$. All estimates permit deterministic advice and hardwiring other blocks. The wrong choice $r=p$ fails even for a linear parity computation on binary inputs.

### Arbitrary unate tests, with different orientations for every candidate

Use binary sources and parity. For a test $P$ on the sign cube its parity gap is at most $\mathrm{AS}(P)/m$, where average sensitivity counts changing single-coordinate flips. A random flip of a uniform even input gives a uniform odd input and the edge disagreement is the same in either direction.

For completeness, we use the argument of [Kane, Proposition 3](https://arxiv.org/pdf/1309.2987) for OR of $K$ unate predicates. Add them in order. Write $S_i$ for the indicator that $i$ is the first hit, $\sigma_i$ for its predicate's increasing directions. Along an edge oriented from low to high for this predicate, the increase in absolute endpoint difference of the running OR is at most $S_i(\mathrm{high})-S_i(\mathrm{low})$. If the new predicate hits either endpoint it hits the high one, which proves the inequality directly. Sum over edges and steps to obtain
\[
 \mathrm{AS}(\mathrm{OR})\le 2\,\mathbb E\sum_i S_i(x)\langle\sigma_i,x\rangle
 \le 2\sqrt{2m\ln(K+1)}.
\]
For the last step take the maximum including zero, use $\mathbb E e^{\lambda\langle\sigma_i,x\rangle}\le e^{m\lambda^2/2}$ by the power series of $\cosh$, and minimize $\ln(K+1)/\lambda+m\lambda/2$.

Now independently retain each predicate with probability $1/2$ and take OR. On an edge where the singleton test changes, one set of hits has one member. If the other is empty, the OR changes with probability $1/2$. Otherwise discard the singleton's member and retain some different member of the other set, with probability at least $1/4$. Thus singleton sensitivity is at most four times the mean thinned OR sensitivity. We get
\[
                    \Delta(\mathrm{exactly\ one})\le
                     8\sqrt{2\ln(K+1)/m}.                         \tag{3}
\]
Every threshold in the raw binary description restricts to a threshold in one source, even when a bit is used many times with either polarity. More generally we require unateness after the one-source restriction. For arbitrary unate readers, mixed polarities of repeated occurrences could violate this condition. The next construction specifies how to handle this detail.

## Loop 3 · Give the reader real circuits, then real 3-CNFs

**Construction.** Fix $d\ge1$, $m=t^{2d+5}$. For each position $i\le t$ draw two length-$m$ words $y_{i,0},y_{i,1}$. Call a branch active if its sum is zero. Draw $(j,z)$ as in (1). Both branches are active for $i\le j$. At later positions only branch $z_i$ is active. Independently sample each active word conditioned on sum zero and each inactive word conditioned on sum one. No activity flag is given. The layout, length, and gates are fixed before the samples.

1. **Circuits.** The inputs are the $t$ tag bits. For each position, require the branch selected by the tag to have zero sum. Use constant gates containing the letters and fixed bounded-fan-in arithmetic on the constant-size residue alphabet. A binary letter appears at a single constant gate with one varying description bit. The gate can have arbitrary fan-out. For ternary letters use indicator bits. There are $O(tm)$ gates. Here $n=t$.
2. **3-CNFs.** Include a unit truth variable. At each position use one tag, shared scratch letters for the selected branch and one-hot states for the partial sums at steps $1,\ldots,m-1$. Use the fixed zero state at steps $0,m$ via the unit and its negation. Enforce one-hot by an at-least-one clause and pair exclusions. For binary letters use one scratch bit per step, pin it to the chosen letter by two implications (one per tag value), each a binary clause. Each hidden binary description bit thus occurs **once**, in a literal sign. For ternary letters use three scratch indicators and pin all three by implications, each sign depending on one letter. With $L_{h,b}$ the literal for scratch letter $b$ at step $h$, include for every $a,b$
\[
                 \neg S_{h-1,a}\ \lor\ \neg L_{h,b}\ \lor\ S_{h,a+b}.
\]
Addition here is modulo $r$. All clauses have width at most three. Each active branch has a unique trace, each inactive one has none. The $t$ factors use disjoint variables apart from the forced truth bit. Each factor is one point or two points differing at least at the tag. Their product with the forced bit is affine over $\mathbb F_2$. There are $n=\Theta(tm)$ variables and $O(n)$ clauses. To realize every sufficiently large $n$, take the largest fitting $t$ and pad by forced zeros. This keeps $t=\Theta(n^{1/(2d+6)})$.

Use fixed-width records for literals and gate types, with the indicated constant/sign bit conventions. Thus syntactic positions themselves do not encode the hidden level. For both versions an ordinary verifier at the current candidate may be passed through unchanged. The CNF version has the further advantage that even evaluating the verifier on a fixed candidate is elementary.

**Theorem.** For either family and every tape distribution independent of the input, some input has success at most
\[
                 \frac{2}{t+2}+O_{p,d,S}\big(\log(t+2)/t^{3/2}\big) . \tag{4}
\]
Here $S$ denotes a fixed polynomial size bound. Each fixed-candidate test can be any one of the following types, with the type and source distribution chosen for the class.

* Depth at most $d$, polynomial-size AND/OR/NOT/MOD-$p$ circuits. Negations may be pushed to wires or charged as degree one.
* Exact $\mathbb F_p$ description degree at most $t^d$, without a monomial budget. In the CNF case this is a degree bound in terms of the number of tags, so it can grow as a power of the total witness length.
* Arbitrary unate functions for binary words, including a separate linear threshold with arbitrary real weights for every candidate. Orientations may vary with candidate and tape.

**Proof.** Test whether exactly one of the $2^j$ tuples of the originally active branches survives. This equals success initially. Replace the inactive words one at a time by independent sum-zero words. In each step fix the tape, face and other words. **Every tested witness is now fixed**, including all auxiliary scratch and state bits. Its validity remains true regardless of the changed branch, so even a free verifier pass gives no information here. Equations (2)–(3) apply directly to this private test. For the degree argument take $\eta=t^{-3}$, with large $t$. Since $S$ is polynomial in a length polynomial in $t$, $D=O(t^d\log(t+2))$. Thus each gap is $O(\log(t+2)/t^{5/2})$ or smaller. The unate gap is $O(\sqrt{(t+1)/m})$. There are at most $t$ replacements.

At the end every word has sum zero. The input and both candidate strings per position are independent of the private face. For any fixing of this reference input and tape the retained tuples are simply some $T$, as in (1). Average and undo the replacements to obtain (4), then choose an input no better than the average. The prefix strategy attains (1) up to the rounding error and uses just the exposed tags. This proves the claimed leading constant on the structured families. The polynomial decay is below every fixed BD threshold eventually, since $(\log\log n)^a=o(\log n)$.

**Where more power helps.** An $\mathsf{AC}^0[r]$ filter computes, in parallel, whether branch zero is active at each position and chooses zero exactly then. Sum the literal indicators with constant multiplicities to test the ternary residue. Intersect with $H$. This gives success one on both encodings. Uniformly spaced threshold tests for every possible integer sum followed by an OR of the allowed exact values also give a polynomial-size constant-depth threshold circuit. A balanced tree of constant-size modular adders suffices at logarithmic depth. Thus this explicit family separates the readers and also identifies its limitation. It cannot witness hardness of unrestricted polynomial-size isolation.

**Compiler attack.** Suppose only the map writing the output description must be shallow. For each length hardwire the circuit computing an arbitrary polynomial-size pruner's description from $H,\rho$, followed by a polynomial-size universal evaluator on $x$. Write this fixed circuit with $H,\rho$ supplied at constant gates. The writer is a projection up to fixed wiring and bit complementation. Evaluation gives the original retained set for every tape. This is a lossless simulation, including containment. In particular with BD Theorem 1.1 as import, excluding **even such writers** with unrestricted outputs at its guarantee already implies $\mathsf{NP}\not\subseteq\mathsf{P}/\mathrm{poly}$.

**Short common output, unrestricted decoder.** The witness-length exponent in this intermediate model is independent of the fixed reader depth. Let a polynomial-size $\mathsf{AC}^0[p]$ reader emit at most $t^c$ control bits ($c\ge1$ fixed) to an arbitrary decoder of those bits, $x$ and the tape, with the current-point verifier pass allowed. The same control bits are used at all candidates. After fixing the private region the *whole singleton test* is one Boolean function of those bits. It has an exact multilinear polynomial of degree at most $t^c$ by interpolation, regardless of decoding cost. Approximate just the reader bits jointly to error $t^{-3}$ by the gate construction. Total degree is $O(t^c(\log t)^d)$. With $m=\lceil t^{2c+5}\rceil$ the final error is $O((\log t)^d/t^{3/2})=o(1/t)$ for every fixed depth. This covers arbitrary-depth circuits selected through a short description. Passing the original description for unrestricted reuse would invalidate the proof.

## Loop 4 · Transfer the reader to separate rows, then forget the source

**Conditional bridge using DG.** For each pair $(L,n)$ use a fixed bounded-fan-in universal Boolean circuit $U(h,x)$ evaluating length-$L$ descriptions on $n$ inputs. Such a circuit can select each predecessor by a multiplexer in topological order, with polynomial cost. Use DG Theorem 1 at polynomial $q$ (e.g. a sufficiently large power of two), and pin the $L$ description rows to the lists for $h$. Only the $n$ data labels of $x$ remain free. Every table bit is now a constant, a description bit or its complement. The unchanged rows can be hardwired. Existence of a fitting polynomial with labels $x$ is exactly $H(x)$ and the polynomial is unique for accepting $x$. This projection uses one table for a length, avoiding any assumption that the DG *construction algorithm* runs at low depth.

* The lower bounds (4) apply to $\mathsf{AC}^0[p]$, polynomial and threshold filters reading **every table cell** and a candidate's free labels, with feasibility of that candidate passed through. Substitute the projection into the reader. Arbitrary unate readers on duplicated table bits need not stay unate. The argument also does not provide all evaluations of the fitting polynomial as extra inputs to a weak reader.
* **DG + BD.** Restrict to these fixed templates, measuring success by the $n$ free bits, requiring it at every $L$, on nonempty affine sets of **labels**. Even with arbitrary output circuits on full polynomial encodings (one canonical coefficient vector per polynomial), the BD guarantee here is equivalent to $\mathsf{NP}\subseteq\mathsf{P}/\mathrm{poly}$. In the forward direction compile the template pruner, conjoin $H(x)$ and evaluate its result at the unique coefficient vector computed by the forward DG map on $(h,x)$. On rejected inputs the map may be totalized arbitrarily within its time bound. In the reverse direction small SAT circuits find a lexicographically first fitting vector by prefix queries to the polynomial-time fit verifier, with an empty output on infeasibility. The pinning and the conversions have polynomial cost in $L$ and the table has room for the description rows. Neither direction assumes that the set of coefficient vectors is affine. A success bound measured only in $q$ or the table's bit length need not meet BD's quantifier at very long descriptions.

### Repair for full polynomial witnesses on the hard family (DG only)

Pinning a program into the polynomial can expose the very inactive word that the hybrid must hide. Instead put just the **chosen** branch symbols in the polynomial. Use one fixed verifier for $t,m,r$. Its input contains tags $x_i$ and bits
\[
             w_{i,h,b,c}\qquad(i\le t,\ h\le m,\ b=0,1,\ c\in\mathbb Z/r).
\]
For each $(i,h)$ require exactly one marked $(b,c)$, with $b=x_i$. Require the sum of the marked symbols in each block to be zero. This verifier never sees the source words. Use DG once. In the data row for $w_{i,h,b,c}$ keep the zero list, and keep the one list **only if** $y_{i,b,h}=c$. Thus every input cell depends on at most one source symbol. Equivalently for an arbitrary fixed-width CNF family one can verify a fixed witness together with indicators of all possible clause violations, forbidding the one list for each clause actually present. The block version above keeps all the labels local.

There is exactly one fitting polynomial for each tuple of active tags. The set of full data labels is even affine, being a product of sets of size one or two. The DG polynomial for each originally surviving tuple stays **identical** throughout a hybrid step. Its complete input word to the fixed verifier is unchanged and the original table had a unique fitting polynomial for that word. Restricting lists only deletes polynomials. Thus every coefficient, graph cell and auxiliary label of each private witness can be hardwired in the singleton test. No shallow DG encoding algorithm is needed.

Consequently (4) applies on these Andreev inputs to filters given the **whole table and the entire candidate polynomial**, under the same fixed-candidate $\mathsf{AC}^0[p]$, degree or threshold bounds. This also covers the short shared control model with its indicated parameters. The unate caveat about complementary copies persists. A full graph as candidate may be passed through an arbitrary fixed decoder of that graph alone. All lengths are polynomial in $t$. Success is $(2+o(1))/t$ at optimum with a feasibility pass. In an encoding of length $N'$ polynomial in $t$, the upper bound is at most $(N')^{-\Omega(1)}$. This does not change the witness-length quantifier of BD. The strong reader can read the symbols back from the masks, since each potential marked bit occurs on some accepted word before pinning (complete the sum in another position, $m\ge2$). Then it recovers the preferred active tag as in Loop 3. This family by itself admits perfect polynomial-time isolation.

**Small mask test.** Over $\mathbb F_{19}$ take one binary tag $b$ and two binary steps. A selected zero-sum word is $(c,c)$, giving the line $b+(c-b)z$. Restrict rows 0 and 1 to bits. In each row 2 through 9 these four lines have four distinct values. Assign those eight rows bijectively to triples $(h,b,c)$, one per marked bit. Forbid the value on the designated line if the letter condition fails. The probe tests all sixteen source pairs, compares the entire graphs after changing each inactive word and catches a missing mask. This finite construction needs no DG import.

### Unconditional graph bounds

Write $M=q^2$ and $P=q^{k+1}$ for $1\le k<q/3$. Each graph has weight $q$, and any two distinct graphs share at most $k$ cells by the root bound. Consider **any** Boolean predicate accepting every exact graph and rejecting every other input of weight $\le q$. This includes existence, exact graphs and parity. No behavior above weight $q$ will be used.

1. **Every cell cut.** Across a red/blue partition with each color at least $M/3$, a uniform graph has expected red count between $q/3$ and $2q/3$ and variance at most $q/4$. Evaluations at two rows are independent since even the constant and linear coefficients give a bijection to their two values. For $k=o(q)$, all but $O(P/q)$ graphs have more than $k$ cells of each color by Chebyshev. Use their red parts as rows and blue parts as columns, ordered by increasing red size. Indices on either side are distinct. Above the diagonal a splice has size at most $q$. If it were a graph, more than $k$ cells on each side would force both originals equal. The diagonal is one. This triangular minor works over **every** field. A width-$w$ ordered arithmetic branching program has rank at most $w$ at its prefix cut by factoring through its states. Boolean deterministic ordered programs likewise have at most $w$ different residual rows. This gives the bound in every order. For a pure row cut with both sides larger than $k$ the minor has size $P$ exactly.
2. **Adaptive read-once paths.** In a syntactic read-once branching program, even nondeterministic, take an accepting path for each graph. Every positive cell must be queried or deleting it would still pass. Mark the state just after the $(k+1)$st positive query. If two paths share a mark, splice their prefix and suffix. Syntactic read-once ensures consistency. Set unqueried bits to zero. Exactly $q$ positives are used, including more than $k$ from either side, impossible for distinct graphs. Hence at least $P$ states are required.
3. **Overlapping AND gates.** Consider an AND/OR DAG with binary ANDs and negations only at leaves. A trace keeps one successful OR child and both AND children, unrolling sharing. All graph cells must occur positively, again by deletion. Mark a gate occurrence carrying between $k+1$ and $2k$ **distinct positive cells** by descending to a last occurrence above $k$. Its outside trace carries at least $q-2k>k$ positives. Write $S$ for the variables read outside that are in the **whole syntactic variable set** of the marked gate. If each graph has such a trace and mark with $|S|\le b$, the number of gates $s$ satisfies
\[
                   s\sum_{i=0}^b\binom Mi2^i\ \ge\ P.             \tag{5}
\]
Indeed record the gate, $S$ and its values. Two marks with the same record can exchange inside traces with no literal conflict. Count inside positives outside $S$ and insert the smaller into the context of the larger. The union then has at most $q$ positives, since all inside positives on $S$ are already positive in that context. Set everything else to zero. Acceptance forces an exact graph extending both sets of more than $k$ cells. Hence there was no collision. For decomposable ANDs $S$ is empty by disjointness at every ancestor, giving $s\ge P$. At $D_J(q)$ any polynomial-size DAG needs $\Omega(k)$ reread cells on some graph under this measure. A full DNF listing the graphs uses $O(qP)$ binary gates for existence.

The bound on overlap is substantive. Inserting an inside trace with a literal contradicted by a context need not give a valid proof of acceptance. Also at $q=3,k=1$ a two-cell part can be extended by one shared cell from a different line. The $q-2k>k$ condition in the mark argument cannot just be deleted. These lower bounds spend disjointness or state separation on **the computation**. High rank of the target alone has no general size implication.

## Loop 5 · Try to remove the powers in a Boolean representative

For $f:\{0,1\}^N\to F$, let $M_f=\sum_a f(a)\prod_i X_i^{a_i}(1-X_i)^{1-a_i}$ be its multilinear polynomial. This is the unique remainder modulo the Boolean axioms, by successive interpolation. Put $[M_f]_D$ for its degree-$D$ component. A formal polynomial $G$ representing $f$ may have arbitrarily different coefficients.

**First failures.** In characteristic two $G^2$ has the same Boolean values when $f$ is Boolean. Every nonconstant squarefree formal coefficient of $G^2$ is zero. Over $\mathbb F_q$ even agreement at every field point misses $x^q-x$. In general replacing $G$ by an arbitrary member of the coset loses both divisibility and degree. Already $x^2-x+y$ agrees with $y$ on the cube and is not divisible by $y$. A free multiplier in A's Theorem VII.17.1 only helps if the *formal* factor and its multiplicity are established.

For the directed tour predicate $J$ testing whether the available arcs are **exactly** one tour, $[M_J]_m=\mathrm{HC}_m$. Checking the degrees and following the successor is polynomial time. In characteristic two the truth table of tour parity is the subset sum of $J$. This applies the invertible matrix $\left(\begin{smallmatrix}1&0\\1&1\end{smallmatrix}\right)$ in each bit simultaneously, preserving every value flattening rank (39A). Likewise for the exact-graph predicate of Loop 4 versus parity of the fitting count. Exact graphs are easy to recognize by one-hot checks and interpolation. Existence and parity can differ even on DG data rows. At $q=19$, $D_J=1$, restrict rows $0,1$ to bits and row 2 to $\{2,18\}$, leaving the rest free. The two lines have labels 01 and 10. Weighting the data rows gives two distinct monomials. At all unit weights their sum vanishes in characteristic two, while feasibility holds. Raising the degree cap admits $z(z-1)$ with labels 00. A row bijection enforces neither disjointness in a Boolean circuit nor a formal lift of its gate operations.

### A local rank condition that does yield a formal reduction

Let $\rho_i(G)$ be the dimension over $F$ of the span of the univariate coefficients of $G$ when expanded in monomials of the other variables. Equivalently it is the rank of the matrix of **formal** coefficients, row indexed by exponent of $X_i$. This restriction on the representative is meaningful even though the corresponding Boolean rank is always at most two. Work over the algebraic closure for border cost. Write $B_{\rm all}(G)$ for the smallest gate budget whose binary arithmetic circuits have $G$ in the Zariski closure of their full coefficient vectors, with free inputs and constants. All constructions also work on exact circuits over this closure.

**Local inversion lemma.** Assume the Boolean cofactors at 0 and 1 are linearly independent for each coordinate, and $\rho_i(G)\le2$. Suppose $[M_f]_D$ projects to $\mathrm{HC}_m$ by variables and constants 0 and 1. Then for the characteristic power $Q$ specified below,
\[
        1+B_{\rm all}(\mathrm{HC}_m^Q)
        \ \le\ \operatorname{poly}(N,D,Q)\big(1+B_{\rm all}(G)\big).       \tag{6}
\]
No factor depending on $\deg G$ occurs. The same conclusion holds for any such projection to a polynomial with prime-field coefficients.

**Proof.** Evaluation at zero and one has rank two on each local span. Otherwise the two specializations of $G$ would be formally dependent, contradicting their Boolean restrictions. Choose the unique basis $a_i,b_i$ evaluating to $(1,0),(0,1)$ respectively. Reconstruct successively in the different coordinates to get
\[
 G(X)=\sum_u f(u)\prod_{i:u_i=0}a_i(X_i)\prod_{i:u_i=1}b_i(X_i)
     =\left(\prod_i s_i(X_i)\right) M_f(h_i(X_i):i\le N),\quad
 s_i=a_i+b_i,\quad h_i=b_i/s_i.                                    \tag{7}
\]
Each $s_i$ is one at both endpoints. Each $h_i$ is nonconstant. Denominators need not be constant, and no syntactic decomposition of the given circuit is supplied.

In characteristic zero put $q_i=1$. In characteristic $p>0$ let $q_i$ be the greatest power of $p$ for which $h_i(X)=g_i(X^{q_i})$ with $g_i$ rational. A nonconstant reduced fraction has finite degree, so the maximum exists. The derivative of $g_i$ is nonzero as a rational function. Indeed a zero derivative of a reduced fraction forces numerator and denominator to divide their own derivatives, hence both derivatives vanish. All their exponents would then be divisible by $p$. Put $Q=\max q_i$, a multiple of every $q_i$.

Choose a common shift $\beta$ outside a finite set in the algebraic closure. For every $i$ choose a preimage $\alpha_i$ with $h_i(\alpha_i)=\beta$, $s_i(\alpha_i)\ne0$, $g_i'(\alpha_i^{q_i})\ne0$ and no pole. Such choices exist since the equation numerator minus $\beta$ times denominator has a finite root for all but finitely many $\beta$, and bad points exclude only finitely many further values. Solve
\[
             g_i(U_i(w))=\beta+w,\qquad U_i(0)=\alpha_i^{q_i}
\]
as formal series. Each next coefficient enters linearly with the nonzero derivative as multiplier. In $U_i((T Z_i)^Q)$ take the $q_i$-th roots of coefficients and divide exponents by $q_i$ to get $X_i(T)$ with constant $\alpha_i$. This operation is on **scalar series**. Frobenius gives $h_i(X_i(T))=\beta+(T Z_i)^Q$. In characteristic zero no roots are taken.

Substitute into $G$, multiply by the scalar-series factors $1/s_i(X_i(T))$ (univariate series in $T Z_i$), and retain through order $DQ$ in $T$. The result at that order is
\[
        [T^{DQ}]\, M_f\big(\beta+(T Z_i)^Q:i\le N\big).             \tag{8}
\]
All substitution and inverse-factor series needed here have only $DQ+1$ scalar coefficients per variable. They can be supplied as constants regardless of the original exponents. Truncate at every wire, using ordinary convolution at cost $O((DQ+1)^2)$ per product. Expression (8) is polynomial in $\beta$ of degree at most $N$. Interpolate at $N+1$ good common shifts to recover its value at zero. This removes contamination by higher degrees even if zero is a ramified value. We obtain $[M_f]_D(Z_i^Q)$, and **now** project, giving $\mathrm{HC}_m(Z)^Q$ by Frobenius or $Q=1$.

For border inputs fix all series and interpolation constants using the limiting polynomial $G$. The resulting operations on its coefficients are linear and continuous in the Zariski topology at each fixed size budget (circuit output degree is bounded by $2^s$ at size $s$). The same circuit transformation on every approximant has the displayed polynomial overhead. No rank assumption on approximants is needed. This proves (6).

If up to $b$ named coordinates are unrestricted, first interpolate them by $2^b$ Boolean substitutions. Other local spans can only shrink, as the operation acts on the opposite side of each flattening. The overhead is $O((N+1)2^b)$ times the initial size plus one. In (7) one can also choose the ordinary affine bases for exceptional coordinates after interpolation. For a Boolean-valued function a dependent cofactor pair means one is zero or both are equal. One may factor out the forced literal or drop an irrelevant bit and reconstruct the multilinear answer with that literal, using a restriction of $G$ and including the literal as an affine basis. In this case measure $Q$ on the remaining independent coordinates after the restrictions. Restoring a forced literal costs one affine factor and can be done inside the substitution before taking the component.

**Imported consequence.** A, Theorem VII.17.1 states that for fixed characteristic there are absolute $a,c>0$ and a characteristic-dependent size threshold such that, for $u=\ln(2Q)\le a\sqrt{\ln\ln m}$,
\[
                  \ln(1+B_{\rm all}(\mathrm{HC}_m^Q))
                        \ge (\ln m)^{1+c/u}.                       \tag{9}
\]
Here we take the pure characteristic power, a special case of the stated multiples theorem. We use (9) for **bounded** $Q$, giving a superpolynomial lower bound when $N$ is polynomial in $m$ and $b=O(\log m)$. More generally the reduction preserves the explicit right side minus $O(\log(NDQ+2)+b)$ up to constant factors. Through the stated range, $(\ln m)^{c/u}\ge\exp((c/a)\sqrt{\ln\ln m})$ diverges. A bound allowing all $Q$ would require additional work. The radical in the hypothesis of VII.17.1 is visible in the typeset statement on page 506.

Examples include distinct substitutions $X_i^{e_i}$ with the $p$-parts of the $e_i$ bounded, even if every variable repeats and the other parts of the exponents grow arbitrarily. In characteristic zero the separability condition is automatic. A common final square is covered in characteristic two. Simply taking ordinary derivatives would miss it. On the other hand $X\mapsto X^{p^h}$ fixes Boolean values and can make $Q$ arbitrarily large. The argument does not extract general circuit roots.

**Applications.** For the three predicates of Loop 4, the degree-$q$ component of the multilinear polynomial is exactly the full-length $\mathrm{NW}_{q,k}$. This follows by subset inversion since all smaller inputs vanish. Every cell occurs on a graph, and some graph avoids it. Deleting the cell from a graph through it witnesses a nonzero difference, and the avoiding graph excludes a zero 0-cofactor. For a possible zero 1-cofactor the graph through it suffices. For **DG + A**, take a polynomial-size verifier of single directed tours, pin the forbidden cells in the DG table to zero, set allowed cells outside data rows to one, weight each allowed arc-bit label zero by one and label one by its edge variable. Equation (2) of DG then projects this component to HC, once per tour. Choose $q$ polynomial in $m$ at the cutoff. Thus (6) applies even to *existence* on the full Boolean list domain. It concerns formal representatives of restricted local rank. For exact directed tours, existence of a tour and its parity, degree $m$ already gives HC on the loopless arcs without DG. Likewise the minimum layer of clique existence on edge inputs is the edge-variable clique polynomial for $k\ge3$. The same proof with the clique target in VII.17.1 works when $\min(k,m-k)\ge\lceil(\log_2 m)^{A_\chi}\rceil$. No claim about growing $k$ follows solely from a fixed-$k$ exponent.

**Finite adversary.** The probe uses the two orientations at $m=3$. In $\mathbb F_5$ it substitutes $2x/(1+x),x^5,x^2$ on each triple in $M_J$, multiplying by $(1+x)(1+2x)$ on rational coordinates to clear denominators and normalize endpoints. Every mode has rank two. It solves the local equations to order 15 by exact scalar tests. For this tiny case the probe uses two good choices independently per coordinate and multiaffine interpolation on the resulting 64 shifts. All 64 single coefficients are contaminated, while interpolation recovers exactly $\mathrm{HC}_3^5$. A proposed target order one at the fifth-power coordinate fails. The proof above uses a common shift to avoid an exponential number of interpolation nodes.

## Loop 6 · Force the representative from an IPS proof and try to escape

We give one polynomial-size main equation with Boolean axioms. The input is circuit-encoded. The construction gives no lower bound for propositional CNF refutations. The pivot argument simplifies the construction of 39F. The new resource in (6) is local formal rank with possible inseparability, allowing every coordinate to repeat at once.

### Two multilinear tests and their intersection

Start with a polynomial-size bounded-fan-in Boolean circuit checking one of two exact languages on its data bits.

* **Graph version.** Check one symbol per row and that the polynomial interpolated on the first $k+1$ rows has all the selected values. For instance Lagrange coefficients from these rows to each other row are fixed constants. Products by constants, additions and symbol tests have polynomial-size lookup circuits in $q$.
* **Tour version.** Check exactly one outgoing and incoming edge per vertex and first return to vertex 1 after $m$ steps, using a multiplexer for each step.

Make an independent pair of indicator bits at every gate port, one for each Boolean value. Give each input a source port, and each gate output its own port, with separate ports at its uses. Include an output test. A flag $A$ is a product of local tests for one-hot input source ports, gate truth tables on their ports and the accepting output test on a fresh port. A second flag $D$ is a product over wires of tests that all their ports are one-hot and select the same bit. Each local test is a sum of full literal products for allowed patterns. Large fan-out costs just two patterns for its wire. All groups are disjoint **within** each flag. Thus both flags are multilinear and polynomial-size, with values zero or one. Write $g=AD$ and $f$ for its Boolean function.

Every accepted input gives exactly one accepted full trace by deterministic evaluation. If there are $l$ ports, all accepted traces have weight $l$. Therefore $[M_f]_l$ sums the distinct monomials of these traces. Send the one-indicator of each data source port to its data variable, all other indicators to one. The result is NW in the graph version and HC directly in the tour version. This last projection uses no DG theorem. Forced or unused coordinates can be treated as in Loop 5.

The polynomial $g$ itself has individual degree at most two and hence $\rho_i\le3$. It has a polynomial-size circuit regardless of the hardness of the projected component of $M_f$. Thus raising the rank allowance from two to three in the general implication would already hit an explicit escape. For example the product of the equality tests on $(a,b)$ and $(b,c)$ has rank three at $b$ even in characteristic two. Its Boolean interpolant has rank two there. The probe checks this in three characteristics.

### One main equation

Use $B(v)=v^2-v$, a new variable $t$, $U=1+B(t)$, $V=1+tB(t)$, and
\[
                      F=U+(V-U)g=0.
\]
Include all Boolean axioms on $X,t$. In particular $F$ is one everywhere on the cube. An IPS proof is an arithmetic circuit $C(X,t,y,w,z)$ with formal identities
\[
     C(X,t,0,0,0)=0,\qquad C(X,t,F,B(X),B(t))=1.
\]
The placeholders may occur nonlinearly. Define
\[
 K=1-C(X,t,0,0,B(t)),\qquad G=[t^3]K+2[t^4]K .
\]
Assume $\deg_t K(a,t)\le4$ at each Boolean $a$. This condition allows formal terms of any degree vanishing on the $X$ cube. After fixing $a$, subtract the specialization defining $K$ from the proof identity. Every remaining term contains the main equation as a factor, so $K(a,t)$ is divisible by $U$ when $f(a)=0$, by $V$ otherwise. At zero and one the value is one. In the first case the quotient must be $1+cB(t)$, in the second it must be one. The functional $[t^3]+2[t^4]$ kills $UB(t)=t^4-2t^3+2t^2-t$, takes value zero on $U$ and one on $V$. Thus **$G$ represents $f$** over every field. Computing $G$ costs constant overhead by retaining five coefficients per gate, even with unlimited degree in the placeholders.

**Consequences.**

1. **Unconditional ordered proof bound.** In the graph version let $C$ be a width-$w$ read-once oblivious algebraic branching program, a matrix product in one arbitrary variable order with arbitrary univariate polynomial entries, including placeholder layers. For $k=D_J(q)$ we have $5w\ge(1-O(1/q))q^{k+1}$. Cut its order after half of the data one-indicators. Set the indicated placeholders to zero or $B(t)$. Across the cut the specialized output is a sum of $w$ left/right products, both sides allowed to depend on $t$. The functional on $K$ annihilates the initial one, and for each product pairs left coefficients of orders $0,\ldots,4$ with fixed linear combinations of right coefficients. This gives rank at most $5w$ on Boolean evaluations. Complete each good graph in Loop 4 to its unique full trace and use those two halves as the indices. The same triangular minor survives because the data one-indicators alone must describe an exact graph. This result is for one order. The unrestricted proof is short.
2. **Using A.** In the tour version impose $\rho_i(G)\le2$ and bounded $Q$ from (7), allowing $O(\log m)$ exceptions via interpolation. By (6)–(9) every such arbitrary-depth proof has superpolynomial size, in fact $\ln(1+|C|)\ge\Omega((\ln m)^{1+\delta})$ for some fixed $\delta>0$. In characteristic zero no restriction on $Q$ is needed. **Using DG and A** gives the same result for the graph version at polynomially related field orders chosen in Loop 5. The degree condition is on the single pivot. The rank condition is on the extracted polynomial, and can also be guaranteed by rank at most two for each $X_i$ versus all other variables of the formal proof before extraction, since the extraction acts on the other side.
3. **No pivot in a linear variant.** Over any field with more than two elements choose $\lambda\ne0,-1$. Replace the main equation by $1+\lambda g=0$. For an IPS proof linear in all placeholders the main multiplier $R(X)$ must take the Boolean values $1-\lambda f/(1+\lambda)$. The constant term in its multilinear representative drops out at degree $l>0$, leaving a nonzero scalar times the desired projection. Apply (6) to $R$ with the same rank and inseparability restrictions, absorbing the scalar after extraction. In detail, at a relevant bit the two cofactors of these values might be proportional if the values swap everywhere with constant ratio. Here each port bit has an assignment of all other bits making **both** values one (violate another one-hot port) and some assignment distinguishing the values (flip that bit in an accepted trace). Thus the cofactors are independent. Extraction of the multiplier uses $y=1,w=0$. The linear restriction matters. An interpolating polynomial $P(y)$ with $P(0)=0$, $P(1)=P(1+\lambda)=1$ gives a small nonlinear proof after Boolean correction as below.

### Exact escapes and nonvacuity

Write $\widetilde R(w)$ for a placeholder version of a Boolean-ideal representation of $R(X)$ vanishing on the cube, so $\widetilde R(0)=0$ and $\widetilde R(B(X))=R(X)$. Such a representation exists by monic division. For $g-g^2$ it is small. In squaring each local test, different patterns have a conflicting literal pair $x(1-x)=-B(x)$. For the square of a single product telescope the squares of its literals against the original literals, using $B(1-x)=B(x)$. Telescope again over the factors of $A,D$ and their product. Thus any fixed-degree expression in $g$ vanishing at 0 and 1 has a small correction. This also applies to $1-P(1+\lambda g)$ above.

* **Keep the pivot, relax rank.** $C=y-z(1+(t-1)g)$ works as a formal identity at every input. It has $K=F$, pivot degree three and $G=g$, with local ranks at most three. For the linear variant the small multiplier $R=1-\lambda g/(1+\lambda)$ likewise works after correcting $1-(1+\lambda g)R$.
* **Keep rank, relax pivot by one.** Use
\[
 C=y\big(V+(U-V)g\big)-z(1+t+tB(t))-(V-U)^2\widetilde{(g-g^2)}(w).
\]
The main product equals $UV+(V-U)^2(g-g^2)$, and $UV-1=B(t)(1+t+tB(t))$. Now $K=UV$ has degree five, and $G=-2$ is constant, zero in characteristic two. This short proof is independent of any claimed external lower bound.
* **Meet both conditions.** Take
\[
 C=y-z(1+(t-1)M_f)-(V-U)\widetilde{(g-M_f)}(w).
\]
The residuals cancel formally. This gives $G=M_f$ with pivot degree three, local rank at most two and $Q=1$ on independent modes. It may require exponential size. Every finite polynomial can also be expressed as a sum of monomials in one ordered program of sufficiently large width. Thus the ordered restriction with the pivot condition is nonempty.

This pinpoints a limitation of purely functional arguments. The Boolean inverse of $F$ is the constant one, and the unrestricted short proof exists explicitly. The lower bounds concern which **formal** dependence is needed in a specified proof slice. They do not establish general IPS or Polynomial Calculus size lower bounds.

## Next targets and replay

A next isolation target is an $O(1/n)$ bound on **linear-size 3-CNFs** for depth-$d$ $\mathsf{AC}^0[p]$ fixed-candidate readers, with $n$ counting all auxiliary variables. Here the linear-size CNF bound loses $m$ variables per free position. With $t=\Theta(n)$ our private-region test would still inspect $2^{\Theta(n)}$ witnesses, and a constant-length residue block could be read exactly. A better construction needs a way to share verification work without changing the originally active witnesses in a hybrid, or a different singleton test. The masking result handles the candidate encoding issue but cannot defeat even one appropriate MOD layer on this family. The unrestricted BD threshold remains a general nonuniform separation target.

On the algebraic side, the sharp local question is to control the third direction in a rank-three span that vanishes at both Boolean endpoints. One must exploit a restriction absent from the two-flag example, or use a different Boolean target. Rank alone on the formal proof slice at three is demonstrably insufficient. Removing the pivot cap independently fails at five.

The probe uses only integers, fractions, exhaustive enumeration and arithmetic modulo primes. It checks the finite game including a reversed dual, conditional residue gaps, unate edges, mixed and reference populations, explicit 3-CNF traces, row projections and splices, all HC3 bit cuts, the local inverse and interpolation, and formal IPS identities with and without corrections. The tests are finite controls and do not certify the imported asymptotics. Both commands below produced byte-identical stdout with SHA-256 a2927503989eb76c5dbb85872fd46eed89c514e676648b37281574db43761542 and rejected 19 mutations.

```sh
taskset -c 4 python3 probe_seam52x.py
taskset -c 4 python3 -O probe_seam52x.py
```
