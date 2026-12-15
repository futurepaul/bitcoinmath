# Seam 17B · From two projected answers to the influence of one bit

## Four-part compatibility ledger at entry

| Item | Fixed contract |
|---|---|
| 1. Upstream | [Track 88](../../frontier_tracks/track88_alien15b_full_degree_quad_counting_and_pair_penalty/BRIEF.md) and [15B §3](../alien_hunter_15b/STRUCTURED_TSEITIN_PROOFS_15B.md) use one guessed description on $N=m+O(\log m)$ bits, $s_N=3N$ binary ANDs, free affine forms of all inputs and earlier products. The original sufficient counting budget is two copies, $6N$. The desired exclusion is for $\mathrm E^{\mathrm{NP}}$ in the eventual nonuniform sense. |
| 2. Acceptance | Original uniform seeds, perfect completeness, every no-instance guess incurs total expected penalty at least $1/2$. The original $8L$ bit means need additive error $1/(48L)$ each, total error at most $1/8$, threshold $1/4$. Charge every new constraint and its precision. |
| 3. Clock | Deterministic numerical work in $2^{N-\omega(\log N)}$ after construction, aggregation and polynomial overhead. Nondeterministic guesses are allowed in the hierarchy simulation and must be read and used within this clock. No extra uniform transcript. |
| 4. Adversary | All dense triangular masks, arbitrary permutations, repeats, constants, wrong tags and inconsistent guesses. Preserve a common proof. Allow basis changes, asymmetric cuts, sharing, cancellation and group evaluation. |

**Decision. Escalate the verifier change, keep the general lower bound open.** It suffices to approximate **the influence of one designated coordinate** on descriptions with $3N$ products (§1). Every pair can even be neighbors in the address cube of the single stored proof. This still asks for a two-value statistic. Ordinary one-output CAPP at $3N$ does not follow as a sufficient hypothesis.

There are two algorithmic consequences. First, arbitrary $F,G$ in the two-block phase of [16F §5](/home/futurepaul/dev/bitcoinmath-wt-leap16f/rhofloor/sketches/blueprints/leap_16f_verifier_that_forgets/LEAP_REPORT.md) admit exact counting with a fixed exponent saving, by the known binary inner-product algorithm. Second, shift compatibility lets the simulation guess a single set of slice factorizations, even with an unknown affine basis and sparse exceptions (§2). The missing implication is a representation bound or influence algorithm for general linear MC. There is an exact $c^*=1/2$ for failure of the **direct phase form on every useful linear split** (§3). This threshold does not measure the complexity of counting. Neither SAT density nor standard cryptographic assumptions supply such a complexity threshold (§5).

## 1 · Compile every numerical query to a unit shift

### External inputs and the distinction between projection and shift

Use [Žák's unary hierarchy in Williams, Theorem 2.1](https://people.csail.mit.edu/rrw/improved-algs-lbs2.pdf#page=7) and [Ben-Sasson–Viola, Theorem 1.1](https://www.ccs.neu.edu/home/viola/papers/AC0PCP.pdf#page=2) exactly as in 15B. There is a unary $H$ in nondeterministic time $2^m$ outside time $2^{m-\lceil\log_2 m\rceil}$ on the same nondeterministic model. At length $m$ we have a projected PCP with proof and random addresses padded to $r=m+O(\log m)$, polynomially many queries and a fixed 3-CNF decoder of $L\ge1$ clauses. On yes lengths one proof works for every seed. On no lengths every proof fails on at least half the seeds for sufficiently large $m$.

The ACSP part of [Ben-Sasson–Viola, pp. 5–6 and §4](https://www.ccs.neu.edu/home/viola/papers/AC0PCP.pdf#page=5) does use $\alpha+\sigma_i$. The low-degree subroutine in [§6, Claims 6.3–6.4](https://www.ccs.neu.edu/home/viola/papers/AC0PCP.pdf#page=19) permits path-dependent permutations. A projection can discard or repeat bits. The theorem does not promise equal linear parts for every pair. [Rectangular PCPs](https://arxiv.org/abs/2005.03123) separate row and column randomness, which is a different promise. A Hadamard test reading $x,y,x+y$ has variable offsets, and a line test with fresh direction $d$ has offsets depending on $d$. Fixing an entire random direction by enumeration would require a separate clock analysis. The construction below uses only the stated projection guarantee.

### 1a · Route the value, preserving the original seed distribution

Write $P$ for a common proof. Make disjoint logical tags for each literal occurrence's initial value, its intermediate values, and each clause's $z$. There is **one** final proof tag. Data have $r$ bits plus a scratch bit initially zero. For a projected proof address $q(x)$, factor the padded map $(x,0)\mapsto(q(x),0)$ into $O(r)$ elementary operations, each replacing one coordinate by a constant or a possibly complemented current coordinate.

1. For each source used in the output designate one representative destination. Move those sources by a permutation extended arbitrarily on the rest. A transposition copies one value to scratch, writes the two destinations and resets scratch.
2. Fill duplicate positions from the representatives, fill constants and apply complements. Add an identity step to the common proof tag. This also handles the identity projection.

Let $A_i(x)$ be the actual prefix address at step $i$, and $T_i$ the table at that tag. Charge the mismatch bit
$$
d_i(x)=T_i(A_i(x))\oplus T_{i+1}(A_{i+1}(x)).
$$
The honest filling at tag $i$ applies the remaining suffix of operations to its address and looks up $P$ there. This is a function even when the prefix is many-to-one. For any filling, initial and final answers disagree only if some $d_i(x)=1$. **Use the same original $x$ throughout.** Charging on a fresh uniform intermediate address could hide a defect on a small image.

For each transition, condition only on the old and new bit in the changed position. These depend on at most two original bits in total. Enumerate their source bits, at most four branches with their exact probabilities. The data on either side now agree or differ in one pinned position. No conditioning accumulates down a path. Tags contribute fixed additional differences. Within a branch the two addresses are $A(y), A(y)+\delta$ with **identical** linear parts. Here $y$ contains the remaining free seed bits. This alone removes the incompatible-cut issue. In particular a fixed row space $B$ used to cut the witness pulls back to the *same* $BA_{\rm lin}$ on both sides. The constants select possibly different old cosets.

### 1b · Enforce the nonlinear decoder

Use the signed initial answers as the false bits $u,v,w$, with a separate arbitrary $z=z_j(x)$. Write $K$ for the number of logical route transitions over the occurrences, before conditioning. Use
$$
 S=\sum_j E(u,v,w,z)+\sum_i d_i,\qquad
 E=uv-2uz-2vz+3z+zw.
$$
The part before $zw$ equals $3z,z,1-z$ at $u+v=0,1,2$ respectively. Thus $E\ge uvw$ with equality at $z=uv$. On every seed rejected by the decoder on the final proof, either some transition fails, or the initial answers agree with that proof and at least one penalty is at least one. An honest proof, its suffix tables and the correct $z$ give zero. This is pointwise soundness before taking expectations.

By $2ab=a+b-(a\oplus b)$,
$$
2E=-u-v+w+3z-(u\oplus v)+2(u\oplus z)+2(v\oplus z)-(z\oplus w).
$$
Singles have absolute coefficient sum 3 per clause in $E$, pairs also 3. The preliminary budget is $6L+K$. The numerical tests form a signed sum. They do not constitute a two-query Boolean PCP with constant rejection probability on one randomly chosen edge.

### 1c · Genuine nearest neighbors on one stored word

The following refinement keeps even the **unsubstituted** edges at Hamming distance one, eliminates unary numerical calls and uses no extra products. In the probe the score is doubled for integer arithmetic.

For each logical pair term $a(\sigma\oplus D(s)\oplus D(t))$, $D$ denotes a decoded table bit, $\sigma$ the fixed sign, and $a$ its signed real coefficient. Include the route mismatch terms. Tags of the endpoints are distinct by occurrence duplication. Allocate two additional tag fields, an initially zero edge identifier and a flag initially zero. Give each pair and conditioning branch its own nonzero identifier. There are polynomially many. Ignore branch probability in $a$ until aggregation.

* Walk from $(s,0,0)$ by setting the identifier one bit at a time, then raise the flag. With the flag raised, flip the pinned data bit if needed and change the source vertex tag to the destination tag one differing bit at a time. Lower the flag and undo the identifier steps at $t$. The length is at most $J=2\lceil\log_2(M+1)\rceil+3+\lceil\log_2 V\rceil$ for $M$ identifiers and $V$ vertex tags. Choose the first edge within the raised-flag section as the interaction.
* Put the original signed XOR term on the interaction. Put $|a|$ times unsigned mismatch on every other edge. Any mismatch away from the interaction pays for the largest possible decrease of the signed term. If all these other edges agree, the endpoints of the interaction have exactly the original values.
* For honest filling, copy the source up to the interaction and the destination after it. At flag zero the copies are functions of the vertex tag and data only, so shared portions of different walks agree. At flag one the identifier is private. The central tag changes monotonically. If the data flip uses the same tag twice, the two pinned values distinguish the sides. On a branch the data maps differ by a constant, so coincident intermediate data never require two different values. These facts cover repeated and discarded seed bits.

Finally give the stored word $C$ one extra reference bit in its address. Decode $D(s)=C(s,0)\oplus C(s,1)$. A unary term is now a reference-bit edge. On each path edge $s,t$ with coefficient $b$ and sign $\tau$, use
$$
 b\big(\tau\oplus C(s,0)\oplus C(t,0)\big)
 + |b|\big(C(s,1)\oplus C(t,1)\big).
$$
This dominates the decoded term, since disagreement of the two references can change the first indicator by at most one. Honest references are all zero. This avoids needing any trusted zero bit or global reference consistency. In particular the triangle of logical interactions in $E$ causes no bipartiteness problem on the cube. Equality edges are charged.

Call the resulting score $\widetilde S$. It is zero on the honest assignment and dominates $S$ on **every** assignment. Its expected absolute coefficient budget, after weighting branches, is at most
$$
 B=3L+2J(3L+K).
$$
Use bit error $1/(8B)$ or sign error $1/(4B)$, reserving part for rounding if needed. Equivalently set $L'=\lceil B/6\rceil$ and retain $1/(48L')$ bit accuracy. The gap and threshold stay $0$ versus $\ge1/2$ and $1/4$. Branches, walks, signs and aggregation are polynomial. Every pair is an edge from the dictionary $\{e_1,\ldots,e_N\}$, with a common signed projection fixing the direction bit. A single universal shift without reparameterization would give disjoint two-point orbits, insufficient for routing this graph.

### 1d · What solver now suffices

For a fixed coordinate, say the last, define
$$
 I_t(F)=\Pr_{y,t}[F(y,t)\ne F(y,t\oplus1)].
$$
In each compiled edge replace the differing pinned bit of its address by $t$, leaving all other coordinates equal to their common signed projection of $y$. Ignore unused uniform bits. The two orientations give the same XOR. The resulting $F$ is a **single signed projection of the very same guessed circuit**, on $N$ inputs with at most $3N$ products. There is room for $t$ in the tag padding. Complement a numerical answer if its sign calls for it. Even the preliminary constant-offset pairs could use $C(A(y)+t\delta)$ by free affine substitution. The walk has the stronger stored-address property and preserves pure signed projections.

Define the canonical language on these lengths by taking the lexicographically first proof passing every seed, the suffix and auxiliary tables above, honest walk copies and zero references. Return zero if no such proof exists, on unused positions or at other lengths. Take a fixed sufficiently large logarithmic padding so $N(m)$ increases strictly. As in 15B, write the explicit all-seeds constraints in $2^{O(m)}$ time and use at most $2^r+1$ NP prefix-extension questions to recover the proof. Even filling all tags by visiting all seeds is within $2^{O(m)}$. Thus this one language belongs to $\mathrm E^{\mathrm{NP}}$.

**Conditional transfer.** A deterministic inverse-polynomial additive algorithm for $I_t$ on arbitrary $N$-input $3N$-product descriptions in $2^{N-\omega(\log N)}$ time implies $\mathrm E^{\mathrm{NP}}\not\subseteq\mathrm{MC}(3N)$. Guess one syntactically checked circuit for the canonical word, never independently chosen projections. Run the estimator on each derived input. Every wrong guess on a no length still defines a common proof and incurs the gap. The polynomial call count and padding fit $o(2^m/m)$, contradicting the hierarchy under eventual containment. The NP oracle is confined to defining the canonical word. No NEXP or superlinear MC conclusion follows from this fixed-ratio conditional.

**Why the statistic matters.** For $G(y,t)=t f(y)$, $I_t(G)=\Pr[f=1]$ with one extra bit and one product. Thus this influence problem already contains ordinary CAPP at the single-copy ratio, even as the derivative of a neighbor pair. Conversely evaluating $F(y,0)\oplus F(y,1)$ in the original syntax by duplication still costs up to $6N$. A fixed shift changes raw input masks by constants, but on $Y=LR$ the difference is $L\Delta R+R\Delta L+\Delta L\Delta R$. Already $Y=t x$ gives $\Delta_tY=x$. No general compilation back to ordinary $3N$ CAPP is proved. In a prefix of $p$ input-only products, each translated product is the original plus an affine form, so one may share that prefix and pay at most $2s-p$ products. A dense deep chain need have only one such gate.

Pure unary additive penalties cannot realize $uvw$ even after minimizing over fresh independent auxiliaries. Their mixed integer difference in $u,v$ at $w=1$ is zero. More generally a conjunction of unary requirements on polynomially many affine query images with fixed allowed sets is decidable in polynomial time. Check empty allowed sets and solve linear equations for intersections of opposite pins. The same works on affine conditioned branches. For an unrestricted one-bit PCP with perfect completeness and arbitrary efficient seed-dependent predicates, nonexistence has a short certificate of at most two conflicting seeds at the same address, or one impossible seed. This places such languages in coNP for polynomial seed length. It cannot cover all NEXP, since that would imply NP = coNP then NEXP = NP. None of these arguments rules out a description-aware one-output simulation using a different method.

## 2 · Count all two-block phases and use shared tables on the actual verifier

### A known counting primitive closes the support issue

[16F's implementation](/home/futurepaul/dev/bitcoinmath-wt-leap16f/rhofloor/sketches/blueprints/leap_16f_verifier_that_forgets/probe_leap16f.py) pays for the guessed parities using characters. It then moves a bilinear term to exploit $\operatorname{supp} F(a)\subseteq\operatorname{supp} a$. Its $0.9591479\ldots$ exponent is better than the conservative constant below on that family. For arbitrary tables, absorb the shift matrix into $F$ and write
$$
 f(a,b)=l(a)+r(b)+F(a)\cdot b+a\cdot G(b)
       =l(a)+r(b)+(F(a),a)\cdot(b,G(b)).
$$
This is **binary inner-product counting**. Use [Chan–Williams as developed in Alman–Chen, Appendix A.2, Theorems A.2–A.3](https://chen-lijie.github.io/documents/FOCS_2019_rigidmatrix.pdf#page=28). The following direct binary calculation records the saving, weighted signs and precision. The rectangular multiplication input is [Coppersmith as specified by Williams, Lemma 4.2, proof 2](https://people.csail.mit.edu/rrw/acc-lbs.pdf#page=15). For multiple residual predicates see also [Sheshadri, §11, especially the rank and region hypotheses of 11.8](https://arxiv.org/pdf/2612.00999#page=175). No algorithm for unrestricted DAGs is imported here.

On lists of length $2^k$ with vectors $u_i,v_j\in\mathbb F_2^D$ and arbitrary local signs or zeros $\alpha_i,\beta_j$, sum $\alpha_i\beta_j(-1)^{u_i\cdot v_j}$. Form buckets of size $2^b$, set $p=2b+2$. For $I,J$ the signed bucket total equals, modulo $2^p$,
$$
 \sum_{|S|<p}(-2)^{|S|}
 \left(\sum_{i\in I}\alpha_i\prod_{\ell\in S}u_{i\ell}\right)
 \left(\sum_{j\in J}\beta_j\prod_{\ell\in S}v_{j\ell}\right).
$$
Expand $\prod_\ell(1-2u_{i\ell}v_{j\ell})$ to see this. The signed answer lies in $[-2^{2b},2^{2b}]$, so centered recovery is exact. This operation discards no mean. Compute all bucket sums by one thin matrix product with outer dimension $M=2^{k-b}$ and inner dimension $D'=\sum_{j<p}\binom Dj$. When $D'\le M^{0.172}$ the product takes $O^*(M^2)$ time. The integer entries before reduction have $O(p+b+\log D')$ bits. Use polynomially many small odd primes and Chinese remaindering, with product larger than twice the integer bound, then center again modulo $2^p$. The primes can be generated by a polynomial sieve, by the usual primorial growth bound. This avoids assuming the field algorithm works over the residue ring. Building the moments costs $O^*(2^k D')$ for polynomial $D$, or an extra polynomial in $D$ if listing every vector entry for every mask. Enumerating subsets by indices needs only $O(p)$ lookups per monomial. All bounds here include listing the supplied factors.

* **Balanced.** At $D\le 2k+O(1)$ take $b=\lfloor k/128\rfloor$. Then $\log_2 D'\le (k/64)\log_2(128\mathrm e)+o(k)<0.134k$ by the binomial bound. This fits $0.172(k-b)$. The total is $O^*(2^{2k-2\lfloor k/128\rfloor})$, exponent $0.9921875$ per input bit, with no support condition or search for corrections.
* **Unequal.** For sides $n-k,k$ with $k\le n/2$, subdivide the long list into $2^{n-2k}$ equal chunks. If $k=\epsilon n$ the same proof works with $b=\lfloor\gamma_\epsilon k\rfloor$ for a sufficiently small positive constant, since $D\le k/\epsilon+O(1)$. In general $b=\lfloor k/(64\lceil\log_2(D+2)\rceil)\rfloor$ works when $\log(D+2)=o(k)$. Indeed $D'\le (D+1)^p$ and $\log_2 D'\le k/32+o(k)$. Thus $k\gg\log^2 n$ suffices at $D=O(n)$ for the Williams clock. These are bounds once the factors are available. Guessing $g$ arbitrary bits and enforcing them by $g$ independent full character expansions can cost $2^{2g}$ and must come out of the $2^{2b}$ saving.

### One-sided transfer with a basis chosen by the witness

This is the part where shift compatibility changes the hypothesis. Use the freedom in [16D, shared-gate truth tables](/home/futurepaul/dev/bitcoinmath-wt-leap16d/rhofloor/sketches/blueprints/leap_16d_sabotage_compass/LEAP_REPORT.md) directly on a **single stored word**. Do not try to check the gates of a circuit computing it. The rank below is that of a **bit** matrix over $\mathbb F_2$, independent of real sign rank.

Consider any word addressed by $N$ bits which admits an invertible affine reindexing to $(c,a,b)$ of lengths $N-2k,k,k$ such that
$$
 D(c,a,b)=u_c(a)\cdot v_c(b)\pmod 2,\qquad u_c(a),v_c(b)\in\mathbb F_2^R .
$$
Use one common basis, independent tables per slice, and one common exception list. To give integer caps, put $w=\lceil\log_2 N\rceil$, $w'=\lceil\log_2 w\rceil$ and $q=\lceil\log_2(2R+2)\rceil$. Allow all integers $R\ge1$ and $w^3\le k\le\lfloor N/2\rfloor$ with $qww'\le k$ at large $N$. Allow up to $\lfloor 2^{N-w^2}/R\rfloor$ arbitrary bit flips on the whole word. Define $b_0=\lfloor k/(64q)\rfloor=\omega(\log N)$ uniformly in this range.

**Claim.** Subject to the named external hierarchy, PCP and multiplication inputs, the canonical $\mathrm E^{\mathrm{NP}}$ word of §1 is outside this union at infinitely many lengths. In particular containment of *all* $3N$-product words in this representation would suffice for the desired MC result. I do not know such containment.

**Verification.** Guess the basis, $k,R$, the two tables of total size $2^{N-k+1}R$, and sorted distinct exceptional addresses. Check the dimensions, caps, invertibility and list syntax. Every such guess is a word. The simulator requires no proof that it arose from any particular MC description. The total length is $2^{N-\omega(\log N)}$. The following is a deterministic algorithm on that representation.

For a compiled edge, the first address is uniform on an affine flat $A$ of codimension $d$, and the second is $x+\delta$ for $x\in A$. Compute equations and the transformed shift by Gaussian elimination. Repeated preimages have equal size. Work with the **sum** of the pair signs on $A$, dividing at the end by $|A|$.

1. In the uncorrected tables, for each fixed $c$ concatenate $u_c(a)$ with $u_{c+\delta_c}(a+\delta_a)$ and similarly concatenate the right factors at $b,b+\delta_b$. This gives width $2R$ for the XOR. One $2^k$ by $2^k$ slice count costs $O^*(2^{2k-2b_0})$ by the preceding moment formula. Here $\log_2 D'\le k/32+2q$ and $q=o(k)$. Even forming the lists with an extra factor $R$ per feature fits the slack in the preprocessing exponent.
2. For $d\le b_0$, one option is to expand $[Hx=h]=2^{-d}\sum_\lambda(-1)^{\lambda\cdot(Hx+h)}$ for independent flat equations. Each character separates on $c,a,b$. Time including slices is $O^*(2^{N-2b_0+d})$. The probe checks this version.
3. More generally for **all** $d\le k/2$, in a fixed slice sort the two sides by $H_a a$ and $h+H_c c+H_b b$. Only equal keys pair. Each nonempty group is a rectangle with sides powers of two of length at least $2^{k-d}$. Tile it by squares of its shorter side $2^\ell$. Use $b_0$ unchanged, since $k/32+2q<0.172(\ell-b_0)$ eventually and $\ell\ge k/2$. Moment preparation also fits since $\ell+k/32+2q+\log_2 R<2(\ell-b_0)$ eventually. The total area is $|A|$. Sorting and reading all factors cost $O^*(2^{N-k}R)$. This step matters when $b_0<d\ll\log R$, where paying even $R$ per address could lose the saving.
4. If $d>k/2$, directly enumerate $A$ in $O^*(2^{N-d}R)$ time. In either method correct the answer on $A\cap(E_0\cup(E_0+\delta))$, where $E_0$ is the sparse flip list. Deduplicate, test the linear equations and toggle the sign exactly when one endpoint flips. The allowance includes a divisor $R$ to pay for these lookups. The extra work is $O^*(2^{N-w^2})$ plus reading the tables. All table accesses can be batched by sorting requests and merging with a sequential copy of the factors. Rectangular multiplication can use the cited small-field implementation. Alternatively nondeterministic RAM simulation with polynomial-logarithmic overhead suffices in this hierarchy argument [Williams, Theorem 2.2](https://people.csail.mit.edu/rrw/improved-algs-lbs2.pdf#page=7).

All costs fit the entry clock. Apply the argument of §1d to every guessed representation. An ordinary pair of unrelated projections could mix one copy's row with the other copy's column. The shared affine basis would then have no reason to work. Here translation only changes the slice index and translates the two local coordinates. This is an advantage over the original sufficient pair contract, with no assertion of a strict complexity separation between the estimation problems.

## 3 · A sharp obstruction for the direct grouped phase

### Scope and threshold

Call a split useful for the direct method when both dimensions are $\omega(\log n)$. Listing a whole long-side table with a shorter side of $O(\log n)$ already costs $2^n/\operatorname{poly}(n)$. Test whether, in **some** affine basis on all live inputs, the exponent itself has the form
$$
 l(a)+r(b)+F(a)\cdot b+a\cdot G(b). \tag{1}
$$
An arbitrary family of corrections $M_j a$ transferred as $a\cdot M_j^\top b$, even chosen by row, preserves (1) identically. So the following obstruction works for every dictionary size for this rule. It does **not** cover arbitrary mixtures of phases after guessing internal wires, changing the two nonlinear tables independently in each group, or a low-rank decomposition as in §2.

**Threshold for failure on all useful splits, counting ordered products, is $c^*=1/2$.** At any fixed $c<1/2$ the $2s$ raw input masks have joint kernel dimension at least $n-2s=\Omega(n)$. Every product is constant on each coset by induction. The output may add an affine form. A subspace of that kernel of dimension $\min(n-2s,\lfloor n/2\rfloor)$ and any complement give a useful split with no mixed term and an immediate count. At $s=\lfloor n/2\rfloor$ there is a dense-basis example for which every split with both dimensions greater than $O(\log n)$ fails (1), even up to sufficiently small inverse-polynomial Hamming error. This supplies a counterexample under every tested budget $1,1.5,2,3,6$ times $n$ without padding the gate list. With the strict helper convention the example has $s-1$ helpers and the asymptotic threshold is the same.

### Construction

Take the full binary heap with root 1, internal vertices $1,\ldots,s$ and leaves $s+1,\ldots,2s+1$. Put a fresh bit $x_i$ on every nonroot vertex. Ignore one spare input for odd $n$. Write
$$
 Y_i=x_i\quad(i>s),\qquad
 Y_i=x_i+Y_{2i}Y_{2i+1}\quad(2\le i\le s),\qquad f=Y_2Y_3 .
$$
There are exactly $s$ products. To make the raw masks dense apply $I+\mathbf 1\mathbf 1^\top$ on the $2s$ active inputs before the heap, an involution in even dimension. All affine splits are still tested. The nonroot $Y$ coordinates form a bijection by descending triangular substitution. Thus $\Pr[f=1]=1/4$. This is a deliberately easy count. It also has a cheap split by subtrees for general binary rank. The point is to isolate the structural assumption of (1).

Let $D_v f(x)=f(x+v)+f(x)$ over $\mathbb F_2$. In (1) **every** mixed difference with two directions in $U$ and two in $V$ is identically zero, since each term has degree at most one on at least one side. This is also sufficient, by taking coordinate directions in the squarefree expansion. We will find one such fourth difference with inverse-polynomial support in every eligible basis.

### Pivot and boundary proof

Let $H=\lfloor\log_2(2s+1)\rfloor$ be the heap height. Project the two direction spaces to active coordinates, losing at most one dimension. In each take a row echelon basis with largest heap index as pivot, so a pivot vector is 1 there and zero on all its strict descendants. Pick two distinct pivots from each basis. They can be chosen pairwise distinct, incomparable in the tree and with no sibling pair whenever both projected dimensions exceed $12(H+1)+1$.

Indeed choose uniformly without replacement within each basis. For any two chosen pivots, the probability the first is an ancestor of the second, equal to it, or its sibling is at most $(H+1)/(\min(\dim U',\dim V')-1)$, since a nonroot vertex has at most $H-1$ nonroot ancestors. Union bound over 12 ordered pairs. Lift the selected vectors to the original direction spaces. Write $S$ for the four pivot vertices. Let $P$ consist of the children of their strict ancestors which are neither selected nor strict ancestors of selected vertices. These are the sibling subtrees off the paths. There are at most $4H$ of them. Every strict ancestor has a boundary vertex below it, since a deepest strict ancestor in its subtree has at least one unselected child by the no-siblings condition.

Fix all $Y$ except $Y_P$. For the simultaneous translation $v=\sum_{i=1}^4 t_i v_i$, put $\Delta_j=Y_j(x+v)+Y_j(x)$. At leaves $\Delta_j=v_j$ (the coordinate of $v$). At a nonroot internal vertex with children $l,r$,
$$
 \Delta_j=v_j+Y_l\Delta_r+Y_r\Delta_l+\Delta_l\Delta_r.
$$
Use the same expansion at the root with offset zero for $f(x+v)+f(x)$. The coefficient of $\prod_{p\in P}Y_p$ in this expansion is
$$
 \prod_{j\in S}(\Delta_j+\epsilon_j Y_j), \tag{2}
$$
where $\epsilon_j=1$ if the sibling of $j$ is a strict ancestor of a selection, and zero otherwise.

To see this, a boundary child forces its explicit $Y$ factor, since its own difference uses only descendants. The other child must supply its difference. If both children are strict ancestors, each has boundary variables to supply, forcing the product of differences. If a selected child faces a strict ancestor, the ancestor's difference is required and it is multiplied by the **translated** selected value $Y_j+\Delta_j$. Two selected siblings were excluded. These cases prove (2) recursively. Selected subtrees contain no boundary variables.

Order selected pivot indices decreasingly. At the $i$th pivot, later vectors vanish there and on the entire subtree below it. Its own vector vanishes on the strict descendants. Consequently the corresponding factor in (2) equals $t_i$ plus a function of earlier $t$'s and the fixed $Y$'s. The four factors together permute the sixteen $t$ values. Their product has odd sum. Summing the root expansion over $t$ cancels the untranslated root and gives the mixed fourth difference. Its full boundary coefficient is **one for every setting of the other $Y$'s**. Since the $Y$ map is bijective, the difference is one on at least $2^{-|P|}\ge 2^{-4H}$ of inputs.

A Hamming change on fraction $\rho$ can affect at most $16\rho$ of this difference's inputs. Thus distance to (1) is at least $2^{-4H}/16$ uniformly over useful affine splits. This also excludes absorbing all discrepancies into a superpolynomially small fraction of exceptional rows. The same proof with **three** pivots in one large direction space rules out a quadratic output on every coset of that space, with distance at least $2^{-3H}/8$ from any such piecewise quadratic. The proof does not assert that each individual coset is hard. For a unit-shift instance use $C(x,t)=t f(x)$ with one extra product. The live derivative is $f$ itself. At odd live length $n$ this even fits $\lfloor(n+1)/2\rfloor$ products on the augmented cube.

This argument rules out one exact normal form and a particular Hamming approximation to it. A signed mean could agree even if many bits differ. The example's known mean, the rank algorithm and the parity guesses of 16F explain why extending this to a lower bound against *all* grouped algorithms would be invalid.

## 4 · Dimension counts, adaptive peeling and what the probes measure

Write $p=n-k\ge k$. A raw input mask is one-sided exactly when it lies in one of the complementary dual spaces of dimensions $p,k$. At the first layer, if $L$ vanishes on $V$ in its homogeneous part, then $LR$ is a sum of a term on $U$ and a bilinear term, up to affine terms. It need not be purely bilinear. On a later gate that conclusion for raw masks says nothing about the predecessor contributions.

**Guaranteed choices.** Any $\min(p,h)$ chosen left masks span a space of dimension at most $p$, so at least that many of $h$ gates can be made free of the specified “both factors touch both blocks” property. If $t\le n$ masks from distinct gates are independent, put up to $p$ in one dual basis, the rest in the other. This removes the property from all $t$. One cannot always assume independence. For example six masks of rank five with just one relation involving all six, each repeated as its own right mask, cannot all lie in two complementary three-spaces. The relation would split, or all six would have to fit in one three-space. Raw one-sidedness does not imply any real gate saving in that example.

**Sharp leading term for random dense masks.** Choose independent uniform raw masks. A given $p$-space contains at least one mask from a given gate with probability at most $2^{1-k}$. There are at most $4\cdot 2^{pk}$ such spaces, by the binary basis count in Track 88. The probability any such space covers $p+t$ distinct gates is at most
$$
 4\,2^{pk}\binom{h}{p+t}2^{(1-k)(p+t)}
 \le 4\,2^{h+p-(k-1)t}.
$$
Interchange $k,p$ for the other side. Thus the number covered by both spaces combined is at most $n+O_c(n/k)$ with high probability for $h=cn$, $k\to\infty$, simultaneously over splits (choose the constants with exponential slack). The same leading bound allows $L+R$ as a third choice by using $3\cdot 2^{-k}$ in place of $2^{1-k}$. For $h\ge n$ the first $n-\lceil\log_2^2 n\rceil$ left masks are independent with probability $1-o(1)$ by successive exposure. Hence the minimum number of raw both-mixed gates is $(c-1)n+o(n)$ at these ratios. At $k=0.05n$ or $0.01n$ even the upper error on coverage is bounded by a constant depending on $c,k/n$. All masks may also be required to have weights between $n/3$ and $2n/3$ by binomial concentration. This is a simultaneous existence argument. Even if *all* these products were input-only, their XOR would be quadratic and easy.

**Peeling.** A nonterminal gate whose two factors are affine on the current leaf can be killed by branching on one factor. Substitute the remaining affine expression on each branch. Stop with a quadratic when the remaining products have affine factors, and evaluate by the binary Gauss sum (eliminating $ab+aU+bV+D$ gives $2(-1)^{D+UV}$ in sign notation). For $h$ helpers this costs $O^*(2^{\min(h,n)})$. Only linearly independent input restrictions cost branches. A depth or fan-out heuristic alone does not guarantee extra free eliminations.

For the more demanding step of linearizing the *whole* helper transcript, [15B §2B and Track 88's random union bound](../alien_hunter_15b/STRUCTURED_TSEITIN_PROOFS_15B.md) give
$$
 \Pr[\text{some affine }d\text{-flat linearizes all }h]
 \le 4\,2^{(n-d)(d+1)}\left((3\cdot2^d-2)/4^d\right)^h.
$$
After any successful prefix the new restricted homogeneous pair is uniform, since the raw masks are fresh and the older products give fixed offsets. The product is affine iff one restriction is zero or the two are equal. The bound counts all possible affine leaves before the algorithm chooses its branches. A final product multiplying the helper XOR by an input forces helper status and costs one product. Taking $h=\lfloor cn\rfloor-1$ instead of $cn$ does not affect the displayed asymptotics.

| $c$ | Typical minimum raw both-mixed gates up to $o(n)$ | A sufficient forbidden flat dimension $d$ for large $n$ | Lower bound on leaves in this method |
|---|---:|---:|---:|
| 1 | 0 | $\lceil2\sqrt n\rceil$ | $2^{n-O(\sqrt n)}$ |
| 1.5 | $0.5n$ | 7 | $2^{n-6}$ |
| 2 | $n$ | 5 | $2^{n-4}$ |
| 3 | $2n$ | 3 | $2^{n-2}$ |
| 6 | $5n$ | 2 | $2^{n-1}$ |

For $c>1$ it suffices that $(c-1)d>1+c\log_2 3$. The row $c=6$ uses the exact dependence probability $5/8$ at $d=2$, since $2^3(5/8)^6<1$. Leaves of dimension at most $d-1$ cover at most $2^{d-1}$ points each. At $c=1$ this rules out a fixed exponent gain by this method and leaves room on the Williams clock. At $c>1$ it rules out even that clock for explicit transcript-linearizing leaves. It does not require large fan-out and does not cover cancellations at the output, branching on nonlinear regions, or pruning based on certified signed sums.

**Asymmetric CAPP and modular tops.** Conditioning $n-k$ coordinates gives a saving if the $2^{n-k}$ residual calls together beat enumeration. A quadratic on every coset would work, but §3 rules out this universal fixed-cut premise. A supplied fixed multiplicative depth gives bounded degree and the bounded-degree CAPP algorithm of [15B §2C](../alien_hunter_15b/STRUCTURED_TSEITIN_PROOFS_15B.md). A supplied $\mathrm{MOD}_3$ of $M$ quadratic bits on each residual cube costs $O^*(2^{n-k+(1-2^{-84})M})$ at inverse-polynomial error by §1E there. This needs $k-(1-2^{-84})M=\omega(\log n)$ and a way to build those representations. The modular truncation uses the special root phase. It does not turn an arbitrary truth table on helper bits into that phase. Exposing $h$ uniform helper variables and testing the graph instead loses a factor $2^h$ in additive precision.

### Small exhaustive split audit

At $n=6$ the probe enumerates all binary subspaces by echelon bases. In dimensions 2 and 3 there are 651 and 1,395 respectively. Raw results minimize over **every complementary pair**. Two further columns use actual free affine predecessor masks, the common helper XOR times $x_0$ as an extra terminal, and all cosets. One deterministic draw per row, seed $170210+h$, is diagnostic only.

| $h$ helpers | Min raw both-mixed $3+3$ | Min raw both-mixed $4+2$ | Largest single affine helper flat | Largest direction with quadratic output on every coset |
|---:|---:|---:|---:|---:|
| 6 | 0 | 0 | 3 | 2 |
| 9 | 0 | 0 | 3 | 3 |
| 12 | 0 | 0 | 2 | 3 |
| 18 | 2 | 1 | 2 | 3 |
| 36 | 8 | 6 | 1 | 3 |

## 5 · Audit of the proposed hardness thresholds

Use $N$ **live input bits** and $B=3N$ or $6N$ as a pool of products. In the actual pair model the latter pool comes as two projections of the same at-most-$3N$ circuit, with XOR output. An arbitrary $6N$ circuit need not have this organization. All counts below refer to explicit constructions unless a lower bound is supplied.

### Clauses, parity tests and the density 4.26

| Computation on $m$ clauses | Products | Capacity at $3N$ | Capacity at $6N$ |
|---|---:|---:|---:|
| Exact width $k$, separate clause chains plus conjunction | $km-1$ | $\lfloor(3N+1)/k\rfloor$ | $\lfloor(6N+1)/k\rfloor$ |
| Exact width 3, same compiler | $3m-1$ | $N$ | $2N$ |
| Parity of all selected width-3 violations, separate chains | $2m$ | $\lfloor3N/2\rfloor$ | $3N$ |
| Exact width 3 sharing $p$ first pairs | $p+2m-1$ | $\lfloor(3N+1-p)/2\rfloor$ | $\lfloor(6N+1-p)/2\rfloor$ |
| XOR-SAT after consistent elimination to independent rank $r$ | $\max(0,r-1)$ | all densities | all densities |

The last construction ANDs $r\le N$ affine satisfaction bits. For $r\ge1$ its degree is $r$ in independent coordinates, certifying the minimum by degree $\le s+1$ for $s$ products. An inconsistent system is constant zero. More generally disjoint width-$k$ clauses attain degree $km$ and exact minimum $km-1$ when $km\le N$. Repetitions can reduce the minimum to $k-1$, contradictions to zero. There is no single minimum MC indexed only by $(m,N)$.

At $m=3N$ the separate exact construction costs $9N-1$. At $m=4.26N$ it costs $12.78N-1$, and separate parity costs $8.52N$. For $N=100$ these last two figures are 1,277 and 852. Even the shared-first-pair exact construction needs at least $2m$ for $p\ge1$. In the independent uniform distinct-variable triple model with independent fair signs, any two triples share at least two variables with probability $O(N^{-2})$. Thus the expected number of such clause pairs is $O(1)$ for fixed linear density. Only $o(N)$ first pairs can be saved with high probability in that compiler, even if signs are ignored. This gives no matching lower bound on unrestricted MC. For a random formula the expected satisfying fraction is $(7/8)^m$ by independence, so the zero estimator already has inverse-polynomial accuracy with high probability by Markov's inequality. Neither observation makes 4.26 an exact threshold.

### A stronger embedding for the actual additive task

There is a **worst-case** additive reduction at density 4.26 to polynomially many single-copy tests each under $3N$. The following accounting uses no assumption about random clauses.

First consider a selected parity of $t$ cubic violations. Ignore tautologies, and handle lower widths with at most one product per selected clause. Choose a set of variables hitting every selected three-variable clause. If its size is $g$, assign each cubic one head $i$ from the set and compute its other two false bits' product $q_j$ once. Over $\mathbb F_2$ the contribution at head $i$ is
$$
 x_i\sum_{j:\,\mathrm{head}(j)=i}q_j+
 \sum_{j:\,\mathrm{head}(j)=i} c_j q_j
$$
for head false bit $x_i+c_j$. Hence $t+g$ products suffice, including mixed signs. Put each variable outside a trial hitting set independently with probability $p$. Add one variable from each uncovered triple. Conditional expectation of the initial set size plus uncovered count constructs a cover of size at most $(1-p)N+tp^3$ in polynomial time.

Let $v(x)$ be the vector of all violations. The [15B §1A powering masks](../alien_hunter_15b/STRUCTURED_TSEITIN_PROOFS_15B.md) on $m$ bits give an explicit polynomial list of $\epsilon$-biased masks for any inverse-polynomial $\epsilon$. The mean of $(-1)^{a\cdot v(x)}$ equals one on satisfying inputs and has magnitude at most $\epsilon$ elsewhere. We can omit heavy masks by replacing their sign contribution by zero, without renormalizing. In fact for any fixed $\lambda>0$, with $Z_i=(-1)^{a_i}$,
$$
 \Pr[|a|>(1/2+\lambda)m]\le
 \frac{\mathbb E(\sum Z_i)^{2j}}{(2\lambda m)^{2j}}
 \le \frac{(2j-1)!!\,m^j+\epsilon m^{2j}}{(2\lambda m)^{2j}}.
$$
Only lists of indices with all even multiplicities survive uniform averaging. Pairing them gives the displayed overcount. Every other term costs at most $\epsilon$. For $m=\Theta(N)$, choose constant $j$ larger than the requested error exponent, then sufficiently small inverse-polynomial $\epsilon$. Bias, discarded fraction and numerical errors each get at most one third of the tolerance for large $N$. Finite exceptions can be evaluated directly.

At $\lambda=.02$, $p=3/8$ and density 4.26 the product bill per retained test divided by $N$ is at most
$$
 .52\,(4.26)(1+(3/8)^3)+5/8=2.9570171875.
$$
Taking $\lambda$ arbitrarily small and optimizing at $p=1/\sqrt{3D/2}$ gives the limiting sufficient ratio $D/2+1-2/(3\sqrt{3D/2})$ at density $D\ge 2/3$. Use rational parameters with fixed slack. The roots at ratios 3 and 6 are respectively $4.5124895\ldots$ and $10.3385810\ldots$. These are thresholds for this upper-bound calculation only. A single parity can miss an even nonzero violation pattern. Each test here has degree at most three, so even the supplied bounded-degree CAPP method applies. This reduction preserves additive acceptance fraction and does not preserve exact satisfiability.

### Why the SETH inference fails independently

An inverse-polynomial additive estimate cannot distinguish probability zero from $2^{-N}$. Even exact counting at one fixed width would not establish a uniform exponent improvement across widths. Elementary branching on a remaining clause with $j\le k$ free bits gives at most $2^j-1$ calls deleting $j$ variables, hence $O^*(\max_{1\le j\le k}(2^j-1)^{N/j})$ time for any fixed $k\ge2$. A reduction with $2^{\beta n+o(n)}$ calls on $\rho n+o(n)$ variables to a fixed-gap exact solver would need $\beta+\rho(1-\delta)$ uniformly below one as width increases. A Williams saving of $\omega(\log n)$ in the exponent need not even be a fixed gap.

Separately, the [October 2026 fixed-width counting preprint, main theorem](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex) states deterministic $2^{o(N)}$ exact counting at each fixed width, which taken as stated already refutes classical ETH and SETH. The logical distinctions above are independent of that result. There is no $c_{\rm SETH}$ supplied by these comparisons.

### Goldreich, MQ and block-cipher arithmetic

For vector outputs the dimension of their span **modulo affine functions** lower-bounds the number of products, even with reuse and arbitrary depth, since each output belongs to the span of the product wires and the affine functions.

* [Goldreich $P_5$ convention](https://dial.uclouvain.be/pr/boreal/object/boreal%3A210996/datastream/PDF_01/view#page=9) is $x_1+x_2+x_3+x_4x_5$. A vector with $d$ distinct unordered nonlinear pairs of distinct variables has **exact** MC $d$ by independence of those monomials modulo affine functions. Capacity in distinct pairs is $\min(B,\binom N2)$, hence up to $3N$ or $6N$ different pairs for large $N$. The number of output coordinates with repeated pairs has no such cap. Testing all $m$ output bits for equality to a target by a separate tree costs $d+m-1$, so $m\le\lfloor(B+1)/2\rfloor$ suffices if all pairs differ. A parity of outputs is just a quadratic. Target equality is an MQ system, already subject to the polynomial additive algorithm of 15B §1A.
* The guaranteed capacity for arbitrary dense quadratic equations in a separate normal-form schedule is $\lfloor(B+1)/(\lfloor N/2\rfloor+1)\rfloor$, charging $\lfloor N/2\rfloor$ products per bit plus conjunction. This gives 5 or 11 equations for large $N$, since the extra conjunction gates put 6 or 12 full-price equations over budget. Shared pairs, low polar rank or special equations change this bill. There is no same-variable linear-size compiler for every linear-equation-count MQ indicator, by the quadratic graph description count in 15B §2D. A graph with roughly half the bits outputs has $\Theta(N^3)$ independent coefficients, against $O(N^2)$ description bits at linear MC. Yet the powering-mask proof gives polynomial additive CAPP for arbitrary such systems. This illustrates why sparse solution sets are a poor additive hardness surrogate.

Fix a state width $N$ with affine or precomputed round keys, and count all state bits before selecting an output. These counts are syntactic schedules. A single extracted bit, a fixed plaintext with variable key, or simultaneous variable state and key can change the relevant numerator or denominator. Equality to one specified $N$-bit output in the separate comparator schedule adds $N-1$ products.

The [Picnic parameters](https://github.com/Microsoft/Picnic/blob/master/picnic.c) and [substitution equations](https://github.com/microsoft/Picnic/blob/master/picnic_impl.c) give $3m$ products per LowMC layer with $m$ three-bit S-boxes. For a free state this layer cost is **minimal**, by the $3m$ independent pair monomials modulo affine outputs. Round matrices and the LowMC key expansion are linear. The straightforward vector bill is $3mr$, so the round capacity is $\lfloor B/(3m)\rfloor$.

| State bits | Boxes | Prescribed rounds | All state products | Plus equality | Rounds fitting $3N$ | Rounds fitting $6N$ |
|---:|---:|---:|---:|---:|---:|---:|
| 128 | 10 | 20 | 600 | 727 | 12 | 25 |
| 192 | 10 | 30 | 900 | 1,091 | 19 | 38 |
| 256 | 10 | 38 | 1,140 | 1,395 | 25 | 51 |
| 129 | 43 | 4 | 516 | 644 | 3 | 6 |
| 192 | 64 | 4 | 768 | 959 | 3 | 6 |
| 255 | 85 | 4 | 1,020 | 1,274 | 3 | 6 |

All six full schedules with comparator fit the **pooled** $6N$ budget. None of the six vector schedules fits $3N$ as written. This computation gives no minimum across rounds. In particular it cannot be used to assert that two projected copies of a $3N$ witness simulate a $4N$-gate sequential computation.

| Example, with $N$ as stated | Products per unit | Units fitting $3N,6N$ | Standard schedule using this implementation |
|---|---:|---:|---|
| [AES-128](https://csrc.nist.gov/pubs/fips/197/final), $N=128$ | $16\cdot32=512$ per round using the [NIST-listed 32-AND S-box](https://csrc.nist.gov/projects/circuit-complexity) | 0, 1 rounds, or 12, 24 S-boxes | 5,120 for 10 rounds, plus 1,280 if computing the 40 key-expansion substitutions |
| [SIMON128/128](https://nsacyber.github.io/simon-speck/implementations/ImplementationGuide1.1.pdf#page=9), $N=128$ | 64 bit products per round | 6, 12 | $68\cdot64=4,352$ with affine key schedule |
| [SPECK128/128](https://nsacyber.github.io/simon-speck/implementations/ImplementationGuide1.1.pdf#page=14), $N=128$ | 63 per round | 6, 12 | $32\cdot63=2,016$ plus $31\cdot63$ with the variable-key schedule |
| [ChaCha20 permutation](https://datatracker.ietf.org/doc/html/rfc8439#section-2.1), $N=512$ free state | $4\cdot31=124$ per quarter round | 12, 24 quarter rounds, or 3, 6 rounds | $80\cdot124=9,920$ plus $16\cdot31$ for block feed-forward |
| [Keccak-$f$](https://keccak.team/keccak_specs_summary.html), $N=1600$ | $N$ per $\chi$ layer | 3, 6 | $24N=38,400$ |
| [Binary MiMC](https://backend.orbit.dtu.dk/ws/portalfiles/portal/128048431/492.pdf), $N=127$ | $\binom{127}2=8,001$ in a shared all-pairs expansion of one field cube | 0, 0 in this expansion | $8,001r$ for $r$ rounds, including $648,081$ at $r=81$ |

The word-addition schedule uses $c_{i+1}=c_i+(a_i+c_i)(b_i+c_i)$ with $c_0=0$ and discards the final carry. A $w$-bit truncated addition takes $w-1$ products, optimal on two free words by degree $w$ of the high sum bit. A free $\chi$ layer has $N$ distinct quadratic monomials in its outputs, also giving an exact minimum for one layer. In binary MiMC, squaring is linear and $x^3=x\,x^2$ is vector-quadratic. The table expands all squarefree pairs once. One field multiplication is not one binary AND. For odd $N>1$, the polarized cube $u^2v+uv^2$ takes every field value by setting $v=tu$, $t\notin\{0,1\}$ and varying $u$, since cubing permutes the field. Thus at least $N$ products are necessary for that one free-state vector map. The gap to the all-pairs implementation is left open here.

**No PRG obstruction from these bills.** A fixed-key permutation on a uniform full state has balanced output coordinates and target probability exactly $2^{-N}$. For general maps the requested accuracy need not resolve a single preimage. An estimator is supplied a circuit description and computes an average. A conventional PRG test sees samples, and one-wayness concerns producing a preimage with specified success. No conversion between those tasks is supplied by a gate count. Furthermore a $2^{(1-\epsilon)N}$ algorithm is still exponential. Standard polynomial-time security does not preclude it. Fixed parameter lists by themselves give no asymptotic hardness family.

## 6 · Reproduction, verdict and exit ledger

Run [the probe](probe_seam17b.py) in this directory on Linux.

~~~sh
nice -n 10 taskset -c 5 python3 -W error -B probe_seam17b.py
~~~

The standard-library probe caps virtual address space at 768 MiB. The full run exited 0 with no warnings, 15,444 KiB peak RSS and 10.33 seconds of user CPU. It checks the 16 penalty rows, six LowMC bills, 48 short-mask compilers on 1,152 sampled assignments, the exhaustive six-bit split sweep, and 95 eligible pivot selections on heaps up to 254 inputs. For the latter it sums over **all** boundary settings for one fixed exterior assignment per selection, making 301,824 forward evaluations. A selection without suitable pivots below the dimension guarantee is skipped. The algebraic proof supplies the remaining quantifiers.

Eight arbitrary-table examples and 25 affine slice/shift tests compare the modular bucket identity to direct counts, totaling 628 bucket calls. The same affine cases also check 524 matched rectangle tiles and the correction for 17 sparse flips. The finite implementation uses ordinary integer loops for matrix products. The rectangular time bound uses the cited theorem. All 512 signed maps on three bits are compiled. One actual clause uses a cyclic permutation, a repeated source, constants and complements, 20 route steps including the endpoint copies, 1,178 conditioned influence calls and 3,412 visited bit positions. All 256 honest base proof tables, 200 arbitrary corrupt tables and the 3,412 one-bit changes to the final honest table pass the claimed equalities or inequalities. These checks concern finite identities, without a formalization or priority claim.

**KILL** the universal direct two-block phase premise and the proposed SETH or PRG gate threshold. **MUTATE** the counting target to one-bit influence, preserving the distinction between one description and one evaluation. **ESCALATE** the unit-shift reduction and the shared affine-slice rank criterion. There is no general $3N$ influence algorithm or coverage theorem for these representations here.

| Ledger item | Exit audit |
|---|---|
| 1. Upstream | Same hierarchy and projected PCP inputs, one common tagged word, still $N=m+O(\log m)$ and $3N$ products under the containment hypothesis. Only signed projections of this word are used for influence. The rank alternative guesses a word directly, with its own explicit sufficient hypothesis. |
| 2. Acceptance | Unchanged original-seed zero versus $1/2$ gap, threshold $1/4$. Extra consistency weights and reference tests are paid by $B$, bit accuracy $1/(8B)$. No independent intermediate distribution, uncharged auxiliary truth claim or trace rescaling. |
| 3. Clock | Polynomial compiler, calls and precision. The supplied slice representation including sparse exceptions fits $2^{N-\omega(\log N)}$. Unrestricted MC still lacks this bill. The known binary count handles arbitrary $F,G$ after construction. |
| 4. Adversary | Permutations, copies, erasures and wrong tables are covered pointwise. Every useful linear split fails the direct phase test on the heap, which is itself easy by other methods. The random bound concerns transcript-linearizing leaves. Neither is a lower bound on general CAPP. |
