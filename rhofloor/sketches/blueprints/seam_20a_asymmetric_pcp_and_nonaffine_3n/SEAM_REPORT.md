# Seam 20A · Honest proofs, quadratic indices and signed means

## 0 · Verdicts

* **ESCALATE for independent checking.** For every fixed $\eta>0$ I get a sampler for functions with at most $(3/2+\eta)n$ ANDs such that **the derivative in every nonzero direction has degree greater than one on every $C_\eta\log n$ flat**. The flat need not contain the direction. The leading constant $3/2$ is sharp for this stronger property. The new ingredient relative to [19A §§1,4–5](/home/futurepaul/dev/bitcoinmath-wt-seam19a/rhofloor/sketches/blueprints/seam_19a_adaptive_period_3n_influence/SEAM_REPORT.md) is to compress the quadratic layer to a short random list, then protect the raw inputs together with that list by a distance code. This moves the changed-mask argument to **all** anchors and directions at once.
* **KILL** universal exact nonadaptive quadratic lookup compression at ratios $2,3$, indeed at every fixed $c>3/2$. On **each** affine slice of dimension $d$, even with an added arbitrary quadratic, the lookup needs $k>d-C_\eta\log n$ bits. Even arbitrary disjoint affine pieces with independently chosen lists have total dense table cost $2^{n-O(\log n)}$. **MUTATE** the threshold question. The global exact lookup infimum lies in $[1/2,3/2]$, the affine partition with explicit tables in $[1,3/2]$ for a fixed exponent saving. Those brackets do not identify the exact thresholds. Two ANDs on five live bits already refute the proposed trivial two-index global rule. Section 3.9 extends the obstruction to an adaptive prefix with bounded quadratic rank per path. Unrestricted adaptive quadratic trees are different.
* **ESCALATE** a separation between that obstruction and the numerical task. The same examples, including the new ones, have degree $O_\eta(\log n)$ and admit deterministic quasipolynomial-time additive influence by a recent low-degree PRG, taken as stated. In §5 I give a one-word simulation with large independent coefficient lists per affine slice, and a second version allowing a common nonlinear change of coordinates. The latter can have linear Boolean degree. Both permit unsupported guesses to be rejected.
* **MUTATE** the asymmetric door to a witness lower bound on the **actual weighted endpoint distribution**. A sound short certificate for the aggregate suffices. No equivalence with unrestricted CAPP follows. **KILL** an inference of the required syntax from the cited easy-witness bounds, from unused tags, or from ordinary cryptographic security. Sections 1–2 state the precise reductions and their limits. Section 6 gives conditional sharp cryptographic constants with the security parameter and stretch specified.

These are paper arguments, with finite checks in [probe_seam20a.py](/home/futurepaul/dev/bitcoinmath-wt-seam20a/rhofloor/sketches/blueprints/seam_20a_asymmetric_pcp_and_nonaffine_3n/probe_seam20a.py). The $3N$ influence algorithm, unrestricted $3N$ exclusion for $\mathrm E^{\mathrm{NP}}$, superlinear MC and P versus NP remain open here. No priority claim. The two reference reports are 19A above and [17B, under 6n_codesign](/home/futurepaul/dev/bitcoinmath-wt-seam17b/rhofloor/sketches/blueprints/seam_17b_williams_6n_codesign/SEAM_REPORT.md).

## 1 · Exactly what an honest certificate must deliver

Use free affine combinations over $\mathbb F_2$ of all inputs and earlier binary products, with an affine output. Logs are binary. Width $n$ below counts live variables of a numerical problem. Width $N$ counts bits of a stored address. In particular $t f(y)$ costs one extra product on $N=n+1$ bits. Its designated derivative is $f$. Padding by unused variables in an algorithm does not buy a saving.

### 1.1 · The contract and the quantifiers

Use [Žák's unary hierarchy as in Williams, Theorems 2.1–2.2](https://people.csail.mit.edu/rrw/improved-algs-lbs2.pdf#page=7) and [Ben-Sasson–Viola, Theorem 1.1](https://khoury.northeastern.edu/home/viola/papers/AC0PCP.pdf#page=3) as in 17B. Take a unary $H$ in nondeterministic time $2^m$ outside time $2^{m-\lceil\log m\rceil}$. At length $m$ the short PCP uses $m+O(\log m)$ proof address bits and seed bits, polynomially many projected queries and a fixed polynomial-size 3-CNF on the responses. Use perfect completeness and rejection probability at least $1/2$ on NO lengths. Fix computable, strictly increasing padded $N=N(m)=m+O(\log m)$.

The following is the part of the compiler needed here. For initial false-literal bits $u,v,w$ and an auxiliary $z$, charge
\[
 E=uv-2uz-2vz+3z+zw\ge uvw
\]
as an integer, with equality at $z=uv$. Expand each product by $2ab=a+b-(a\oplus b)$. Route each projection by copying one coordinate at a time using scratch space, carrying mismatches on the original seed. Fix the changed old and new bits by conditioning on at most two original source bits per transition. Each pair then has the same affine linear part. 17B §§1a–1c subdivide into paths with an interaction edge, charging absolute coefficient times mismatch elsewhere. Decode a table bit by XOR with its reference copy. On interactions charge the signed term on the main layer and absolute weight times mismatch on the reference layer. Each repair dominates the old term by the triangle inequality. Honest references are zero. This needs one common word, including auxiliaries, intermediate tags and copies.

Consequently the uniform polynomial list of tests has the form
\[
 S_m(C)=\sum_e a_e\mathbb E_{X\sim A_e}
   [b_e\oplus C(X)\oplus C(X+\delta_e)],\quad
 B=3L+2J(3L+K)\ge\sum_e |a_e| .
\]
Here $A_e$ is the affine image with its actual uniform mass after conditioning, $a_e$ includes branch probability, $L$ counts clauses, $K$ route steps and $J$ bounds path length. All preimages of a point in the image have the same size. Each $\delta_e$ can be a unit vector. Honest score is zero. On NO lengths **every** word has score at least $1/2$. In particular the constraint concerns guesses having no intended semantics at all.

Let $D_m$ choose $e$ with probability proportional to $|a_e|$ and then one of its two endpoints equiprobably. Drop zero terms. For **any** two words
\[
 |S_m(C)-S_m(C')|\le 2\Big(\sum_e|a_e|\Big)\Pr_{D_m}[C\ne C'] .\tag{1}
\]
This is the union bound for changed XORs. Distance $<1/(16B)$ to any perfect word suffices for true score $<1/8$. Global Hamming distance alone fails when a projected image has small mass in the full cube. A word corrupted on a codimension-$d$ image may be wrong on an entire query while changing only $2^{-d}$ globally.

Fix a uniform deterministic verifier for a guessed string $w$, which may be much longer than polynomial. Include parsing, reading, checking and aggregation in $2^{N-\omega(\log N)}$ time, and impose the cap also on malformed guesses. Require, for example,

1. each supported guess defines one word $C_w$ and gives an upper bound $U_w\ge S_m(C_w)$,
2. on YES there exists a supported guess with $U_w<1/4$.

Exact edge access is unnecessary. With two-sided estimates of the score within $1/8$ use threshold $1/4$ on the **estimate** and true completeness $<1/8$, or use the estimate plus $1/8$ as an upper bound with threshold $3/8$. Bit tolerance $1/(8B)$ or sign tolerance $1/(4B)$ suffices, including rounding. More generally only existence of an accepting string on YES and absence on NO matter. One may check a sound derivation that all seeds satisfy the PCP directly. One may guess a new word without proving equality to any proposed MC circuit.

**Consequence.** For each such fixed sound procedure there are infinitely many YES lengths with no successful certificate. Otherwise guess and verify, hardwiring finite exceptions. Polynomial overhead including nondeterministic RAM simulation gives $o(2^m/m)$, contradicting the choice of $H$. This is a witness noncoverage statement even if the verifier has no circuit interpretation. If the verifier estimates every supported word to the stated tolerance, at those lengths **every** supported word has score $\ge1/8$ and by (1) is far from **every** perfect filling.

The canonical word $W$ uses the first all-seeds proof, honest suffix tables and copies, and zeros for unused addresses, references, NO and other lengths. Write out the constraints and ask NP prefix-extension questions to recover the proof. There are $2^{O(m)}$ questions on inputs of that scale. This defines a single $\mathrm E^{\mathrm{NP}}$ language. If $\mathcal R_N$ is a family with the scores estimable on a checked representation, then $W$ fails even the approximation above by $\mathcal R_N$ infinitely often. In particular this excludes $\mathrm E^{\mathrm{NP}}$ containment in $\mathcal R$, or in $\mathrm{MC}(3N)\cap\mathcal R$. The class here is semantic existence of a representation, with an actual uniform checking algorithm.

To conclude the unrestricted exclusion one needs, under the **whole** containment hypothesis, an implication of the form
\[
 \forall\text{ sufficiently large YES }m\quad
 \exists w\quad \mathrm{supported}(w)\ \land\ S_m(C_w)<1/8
 \tag{2}
\]
for that algorithm, or its direct-acceptance variant. Containment supplies a $3N$ circuit for $W_N$ but includes no predicate about the checker. Universal conversion is sufficient and much stronger than (2). Proving that **no** consequence such as (2) can be derived from containment would be unwarranted, especially since containment itself could be false. Syntax of one obfuscated DAG cannot refute an existential statement about the same function.

### 1.2 · Witness lemmas, advice and interaction

| Input or proposal | Actual consequence and cost |
|---|---|
| $\mathrm E^{\mathrm{NP}}\subseteq\mathrm{MC}(3N)$ | One can even compute the lexicographically first *description* of size at most $3N$ for $W_N$, if any, by NP prefix questions with the whole truth table as input. Equality is checked by explicit evaluation in polynomial time in the table length. This also puts any uniformly specified polynomial-size collection of intermediate bits indexed by tags in $\mathrm E^{\mathrm{NP}}$. A new circuit on $N+O(\log N)$ inputs may compute the collection by containment. Its wires need not match the original circuit. Using this oracle in the fast simulator would break the contract. |
| [IKW as stated in Williams, Theorem 5.2](https://people.csail.mit.edu/rrw/acc-lbs.pdf#page=18), [Williams 2016, Theorem 3.1](https://people.csail.mit.edu/rrw/natural-journal.pdf#page=12) | Under NEXP containment in P/poly, polynomial witness circuits for the all-seeds verifier. The typical-class theorem works at polynomial size with its closure conditions. Neither gives depth, small layer counts, formula size or an exact $3N$-gate bound by universal evaluation. Hardwiring a polynomial-length code in an evaluator of arity $N+p(N)$ only gives $3(N+p(N))$ by that argument. |
| [Murray–Williams, Lemma 4.1 and main theorems](https://people.csail.mit.edu/rrw/easy-witness-nqp.pdf#page=13) | Composed size blowups. In the polynomial regime the witness exponent can be $O(k^3)$ under an $n^k$ size hypothesis. With a time-$m^a$ verifier its proof addresses can have length only $O(\log m)$. Even polynomial-in-$m$ size can then be exponential in address bits. The NP version of the hypothesis does not put the oracle-defined unary canonical word in NP. |
| [Chen's account of easy witnesses and derandomization, §§2–3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol251-itcs2023/LIPIcs.ITCS.2023.34/LIPIcs.ITCS.2023.34.pdf), [Chen–Tell on targeted derandomization](https://eccc.weizmann.ac.il/report/2021/080/) | The polynomial-size typical-class transfer and derandomization from suitable hardness hypotheses supply no conversion from fixed-ratio MC to a structured subclass here. A small NC$^1$ or formula witness would itself need a suitable signed-pair solver with its actual parameters. Bounding products in a layer while allowing $3N$ layers admits a gate-by-gate chain and imposes no depth bound. |
| MA sampling, PCP testing, self-correction or sum-check | With a fixed polynomial-size guess, testing random original seeds already has perfect completeness and constant soundness. A nondeterministic machine may pick favorable public coins on NO. The same issue occurs at a false polynomial identity on a lucky challenge. Exhausting an adaptive interaction takes all random strings and consistent replies. It suffices if the whole transcript tree can be guessed and checked inside the clock. No such bound follows from a polynomial message length alone. |
| NP/poly and symmetric guessing | For polynomial descriptions, a union bound gives polynomially many simultaneous samples as advice. Even $O(N^2)$ seeds suffice at a constant rejection gap for $2^{O(N^2)}$ circuits. The advice is unverified. A unary language already has one bit of arbitrary advice per length. A universal counterplayer in $\mathrm S_2^{\mathrm E}$ is absent in the hierarchy simulation. [Chen–Hirahara–Li–Ren](https://hanlin-ren.github.io/files/pdf/CHLR_S2E_journal.pdf) obtain far stronger ordinary circuit bounds for the symmetric class by a different route. |

For a polynomial-size guess the all-seeds property is in coNP. A short, uniformly checkable refutation of the existence of a failing seed for just one honest guess would suffice. For example a sound propositional proof system with such refutations for those particular tautologies would give the one-sided transfer, with all proof-checking time charged. No general proof length bound is implicit. On NO one can also use a certified lower bound on penalty to stop early.

At this **fixed linear MC** scale, $\mathrm{NEXP}\not\subseteq\mathrm{MC}(3N)$ by itself is immediate even in EXP. There are $2^{O(N^2)}$ descriptions. In $2^{O(N^2)}$ time find a missing prefix of $O(N^2)$ truth bits by enumeration and pad it by zeros. This also excludes every subclass of the stated MC cap. If starting with NEXP containment, even the witness arity problem can be bypassed for *existence* by enumerating ordinary polynomial-size IKW witness circuits in EXP, checking all seeds and selecting the first valid one, then applying the assumed containment to that EXP language at address width $N$. This supplies no certified syntax and already starts from a contradicted premise. The interesting target here is the narrower $\mathrm E^{\mathrm{NP}}$ clock, or lower. An exclusion at one MC ratio does not separate P from NP.


## 2 · Canonical filling, tags and rigid encodings

### 2.1 · Three different adversaries

**Normalization alone.** For any $g$ of cost $s$ on $n$ live bits the word $C(y,t)=t g(y)$ has identically zero reference, no extraneous data, and a main-to-reference edge of mean $\Pr[g=1]$. With $h$ further fixed tag bits, multiply by their match indicator, for $s+1+h$ gates in total. Every other address can be zero. This preserves the $3N$ bill even for $s=3n$. Thus a method estimating *every* such normalized edge gives ordinary CAPP on unrestricted inputs, with $O(\log n)$ tag overhead allowed. It says nothing about which of these functions is perfect for a specified hierarchy PCP.

Conversely let the projected verifier require the only queried table to be identically zero, by the repeated literal clause $\neg P(y)$ on every seed. Its unique perfect, lexicographically first, normalized proof is zero. For a proposed description $t g(y)$, membership in this canonical set is exactly UNSAT of $g$. Checking perfection **for all descriptions** with a promise of zero versus density $\ge1/2$ solves that gap problem at a one-gate overhead. Even the exact canonical zero has descriptions containing arbitrary $g$ via $tg+(1+t)g+g$, with sharing, two extra products, and no nonzero unused position. This obfuscation is easy to simplify. The zero description itself is a complete certificate. This example establishes the logical difference between recognizing arbitrary proposed proofs and finding support for one.

**Public comparator.** In a more permissive verifier taking $g$ as public circuit data, require $P(y)=g(y)$ on every seed. The unique normalized honest table now contains the full arbitrary function for the same one-gate bill. The integer score $P+g-2Pg$ vanishes identically there, although a mandatory separate estimate of the first term solves CAPP for $g$. The comparison could instead be certified just by copying the public description. This is an exact reduction for *individual* statistics of those canonical words. It uses a general public computation on the seed. It is **not** the fixed projected 3-CNF of 17B.

**Strict decoder.** One can force the same arbitrary *checked subtable* with projections and a fixed 3-CNF on answers for each public $g$. Introduce address tags for the inputs and all wires of a fan-in-two XOR/AND compilation. A common bit tag on addresses 0 and 1 is forced by two unit clauses. Query it with one seed bit in the last coordinate and all others fixed to get that bit. Query the wire tags at $y$ and impose the truth relation for every gate by forbidding its at most four wrong triples. Every all-seeds proof has the unique transcript at every queried address. Unqueried entries are zero in the lex-first proof. The output tag contains $g$. This uses polynomially many tags and queries and $O(\log n)$ extra address bits for linear MC. It works as an all-YES constraint family, with a contradictory unit clause giving a trivial NO option. It is parameterized by the description, not a claim of a uniform hard unary PCP.

Here it would be an error to charge just $s$ for the **whole** addressable transcript, even before routing and auxiliary tags. A safe implementation computes all wires with $s$ products then selects among $p$ tags with a binary mux tree of $<2p$ products after padding. Here $p$ can be quadratic. The output tag alone still has cost $s$. A uniform circuit family $g_n$ would make this construction uniform at the corresponding construction cost. An arbitrary instance of the sampler in §3 does not supply that uniformity. A universal argument about *every* checked subtable based only on its own MC and normalization must confront this example. A proof-specific argument about the full canonical $3N$ word can evade it.

These distinctions also explain why deleting unused tags is a legitimate simplification. No obstruction below relies on their carrying information. The conditional adversaries do not imply that enforcing normalization of a supplied circuit is free, that a chosen score must be evaluated term by term, or that the particular unary language admits arbitrary canonical fillings.

### 2.2 · How much algebraic rigidity actually helps

Over $\mathbb F_2$, the vector space of degree-$D$ words on $r$ address bits has dimension $M(r,D)=\sum_{j\le D}\binom rj$. If $r=m+O(\log m)$ and such a code must losslessly encode **all** $2^m$-bit messages, then $M(r,D)\ge 2^m$. The binomial tail gives $D\ge r/2-O(\sqrt{r\log r})$. Indeed $2^{-r}M(r,r/2-t)\le \exp(-2t^2/r)$. Even an arbitrary nonlinear choice of codeword per message is subject to this counting argument. It does not apply to only one canonical message per length. For total degree $D$ in $b$ variables over $\mathbb F_{2^a}$ the analogous upper count on message bits is $a\binom{D+b}b$, and it is at most $a(D'+1)^b$ for individual degree $D'$. A symbol polynomial of total degree $D$ in binary-linearly addressed field coordinates gives binary coordinate degree at most $D$ by bilinearity of multiplication. Individual degrees, arbitrary curve addressing, table selection, routing and decoder auxiliaries must be charged separately.

A multilinear extension on a Boolean grid retains **every** original message as its corner values. Low individual degree there gives no binary degree cap below $r$. A self-corrector with fresh coins and a promise of proximity is not a deterministic certificate of proximity. For the **opposite** direction, if the original proof itself is close in the verifier's query distribution to a polynomial of sufficiently small binary degree, §5.1 guesses its coefficients and bypasses all routing. Thus for this hierarchy PCP such low degree on every YES is actually impossible, even without an MC restriction. One cannot conclude the same merely from short lexicographic recursion. Prefix extension has access to an oracle on an exponentially long constraint instance.

## 3 · A sharp cost for the directional obstruction

### 3.1 · What a list of quadratics forces

Write $D_v f(x)=f(x)+f(x+v)$. Work inside an affine $d$-flat $A$ using its own coordinates. Suppose
\[
 f(x)=q_0(x)+T(Q(x)),\qquad Q=(q_1,\ldots,q_k),\quad\deg q_i\le2.
\]
The Boolean table $T$ is arbitrary. If $k<d$ there is a collision at some $v\ne0$. For that fixed $v$ the set
\[
 A_v=\{x\in A:D_v Q(x)=0\}
\]
is an affine flat of dimension at least $d-k$, since these are $k$ affine equations. It is invariant under $v$. Throughout it $D_v f=D_v q_0$ is affine. This uses one and the same list across $A$. For a pair of lists concatenate them, or apply the argument to the first value alone if it is required. For a table of the XOR itself use $F(y,t)=t f(y)$.

Call property $(*)_r$ the condition that for every $v\ne0$ the derivative $D_v f$ is nonaffine on **every** affine $r$-flat in the input cube. A word with this property must have $k>d-r$ on each slice. Thus affine pieces of sizes $2^{d_i}$ covering even a fixed positive fraction require $\sum_i 2^{k_i}=\Omega(2^{n-r})$ when listing dense tables separately. Overlaps cannot reduce this charge. The same obstruction applies to an outer adaptive parity decision tree that switches to one such list on each leaf. Evaluation by Walsh inversion need not assume a uniform distribution of the list values. For each $a$ compute the sign sum of $a\cdot Q$, then invert, giving exact multiplicities. Add $q_0$ in the exponent to recover signed multiplicities. The identity $\sum_{u,v}(-1)^{uv+uL+vM+D}=2(-1)^{LM+D}$ eliminates quadratic pairs, with $L,M$ affine in the remaining variables. The cost with a supplied table is $O^*(2^k)$.

### 3.2 · Matching lower price for $(*)_r$

[Braulov et al., Lemmas 3.3–3.4 and Theorem 1.1](https://arxiv.org/pdf/2612.22834#page=5) give the needed lower price already for the weaker nonconstant condition when $v$ lies in the flat direction. Here is the argument. If $s\le n-r$, pin an operand of each successive product to make the word affine on an $r$-flat. Otherwise cut after $n-r$ products. The remaining $b=s-(n-r)$ products use a vector $T$ of at most $2b$ prefix combinations, and the final output can add one separate prefix combination $c$. If $2b<n$, two different points agree on $T$. Preserve these points while making the whole prefix affine. At the next product one of its now affine operands or their sum has the same value at the two points. Pin that form, costing at most one dimension, and the product becomes affine. After the prefix, $T$ is constant along the difference of those points throughout the resulting flat. The suffix cancels there and the derivative of $c$ is constant. Hence $(*)_r$ needs $s\ge n-r+\lceil n/2\rceil$.

The converse inference would be invalid. This argument finds **one pair and a flat**. A lookup requires one compatible quadratic map producing *all* its collisions. It is not a compilation to a quadratic lookup for $s<3n/2-r$.

### 3.3 · Construction and parameter order

For each fixed rational $0<\eta<1/4$, take $\lambda=\eta/10$. We show that a polynomial-time randomized sampler outputs a word with $(*)_r$ with probability $1-o(1)$ for $r=\lceil C\log n\rceil$. All constants can be fixed before $n$. Use these independent random choices, with fresh masks meaning independent uniform coefficients on the specified list including a constant when desired.

1. Take $p=\lceil(1+\lambda)n\rceil$ independent products of two random input affine forms, list $P$. Let $E_1$ be the span of $P$, the inputs and one.
2. Compress $P$ to $h=\lfloor\lambda n\rfloor$ random linear combinations $Z$ for free. Use $b=\lceil(1/2+2\lambda)n\rceil$ more products. Their $2b$ operands are independent random linear forms on $(x,Z)$ plus fresh constants. Call their outputs $R$ and let $H=(1,x,Z,R)$. Its degree is at most four.
3. Grow $E_1$ to $E_J$ with at most $\lambda n$ more products as below. The growth uses no $R$ wires. Finally XOR $\lfloor\lambda n\rfloor$ independent triple products of fresh masks on the joint list of $H$ and the generators of $E_J$. This costs at most $2\lambda n$ ANDs. The total is at most $(3/2+6\lambda)n+2$.

Fix a sufficiently small $\kappa$ for the first step, and growth constants as in §3.5. Choose a large constant $K'$ for the last readout, then $T_0>2K'+4$ for the differences. In particular $T_0$ is fixed while $r$ tends to infinity. We give the estimates to check how the new bank interacts with 19A's proof. Redundant generators never change uniformity in a span.

### 3.4 · Quadratic pivots survive compression and every shift is active

Work on a parametrized affine $r$-flat in variables $z_1,\ldots,z_r$, using squarefree monomials ordered by degree then lexicographically, greatest first. Pivots of a subspace are the possible leading monomials of nonzero elements. They persist under inclusion. If leading sets are disjoint their product leads on the union, since repetitions lower degree and lexicographic order respects disjoint products of equal degrees.

For a subspace $U$ of dimension $\le\kappa r^2$ in the pair coordinates, the wedge of uniform independent slopes satisfies
\[
 \Pr[a\wedge b\in U]\le 2^{-r+O(\sqrt\kappa r)+O(1)} .
\]
Indeed take $t=\lceil 3\sqrt\kappa r\rceil+2$. If $t$ independent $a$ each had intersection dimension at least $t$ between $a\wedge\mathbb F_2^r$ and $U$, their contributions would span at least $t^2-\binom t2$ dimensions by taking them as basis vectors first. This exceeds the budget. Thus the exceptional vectors span dimension $<t$, and otherwise the nonzero slope map has kernel dimension one. The wedge is precisely the quadratic part of a product. Union over $2^{n(r+1)}$ parametrizations and at most $2^{O(r^4)}$ candidate spaces. The $p$ independent trials give at least $\kappa r^2$ quadratic pivots on every such flat with high probability, choosing $\kappa$ small compared with $\lambda^2$.

Conditional on this event, the quadratic parts of the $h$ compressed masks are independent and uniform in the local quadratic image. Failure to span that image on a fixed flat has probability $\le 2^{\binom r2-h}$, which **alone would not pay the union bound**. Instead require only half the pivots in number. Union over possible deficient subspaces, each containing a draw with probability $\le2^{-\kappa r^2/2}$ up to rounding. Failure probability $\le 2^{O(r^4)-\Omega(\lambda n\kappa r^2)}$ pays for all flats. Hence the compressed span has at least $\kappa r^2/2$ quadratic pivots everywhere.

Now the $2b$ operand rows for $R$ are a random binary code on $n+h$ bits. With high probability **every** nonzero vector changes at least $\rho n$ operand pairs for a sufficiently small fixed $\rho>0$. For each such vector the image is uniform. A union bound is
\[
 2^{n+h-2b}\sum_{j\le \rho n}\binom bj 3^j=o(1)
\]
by $2b-n-h\ge3\lambda n$ and the binomial bound. For $v\ne0$ apply this to $(v,D_vZ(x))$ at any anchor $x$. This is where compression matters. Coding all $p$ quadratic wires along with the raw inputs would have increased the leading cost. In subsequent probability calculations we bound joint failures with many active pairs **without conditioning on the code being good**.


### 3.5 · Growth on every flat, including selectors

This is the growth calculation of 19A §1.2, included because the final derivative needs its **selector** version. The $E_j$ below denote restrictions of lists built globally. Put
\[
 J=\lfloor\delta r\rfloor,\qquad C=0.4/(\delta\log(1/\delta)),
 \qquad s_0=\lfloor\lambda n/J\rfloor.
\]
For $1\le j<J$ adjoin $s_0$ independent products, one mask from $E_j$ and the other from $E_1$, to make $E_{j+1}$. For sufficiently small fixed $\delta$, the degree cap $2J$ has space dimension $\sum_{i\le 2J}\binom ri\le n^{0.85}$ by the entropy bound, and $4J<0.05\log n$. The desired conclusion is
\[
 \dim\langle AB:A,B\in E_J\rangle\big|_{\{S=1\}}\ge n^{1.4}
 \quad\text{for every nonzero $S$ of degree at most 8 on the flat.} \tag{3}
\]

At a stage let $P_j$ be the degree-$2j$ pivots, $Q$ the quadratic pivots of $E_1$, and $U$ the evolving span. Take $t=\lceil K rJ/\lambda\rceil$ with $K$ a sufficiently large constant, say 20, then shrink $\delta$. Call a pivot $p\in P_j$ deficient if at least $2t$ members $q\in Q$ disjoint from $p$ have $p\cup q$ missing from the pivots of $U$. If there are at least $2t$ deficient pivots, take their $2t$ echelon rows. Every nonzero linear combination $A$ of these rows gives rank at least $2t$ for $B\mapsto AB\bmod U$ on $E_1$, by the distinct missing pivots for its leading set. In each coset of their span at most one element can give rank below $t$, by subtraction. The probability of no dimension increment is therefore at most $2^{-2t}+2^{-t}$.

Deficiencies can only disappear. Ending the stage with at least $2t$ deficient pivots requires at least $s_0-n^{0.85}$ failures while the conditional bound applied. Union over choices of failure times gives
\[
 2^{s_0}(2^{-2t}+2^{-t})^{s_0-n^{0.85}}\le 2^{-(K-o(1))nr}.
\]
This pays for all stages and parametrizations. Choose $\delta$ small enough that $2t\le\kappa r^2/8$ and $(4J+8)r\le\kappa r^2/8$ eventually.

For any forbidden set of at most $2J+8$ variables, write $M_j$ for the number of degree-$2j$ pivots avoiding it. Initially $M_1\ge\kappa r^2/2$. While this bound holds, at least half those pivots are nondeficient, each with at least $\kappa r^2/2$ extensions avoiding the forbidden set and itself. Each resulting union is counted at most $\binom{2j+2}2$ times, so
\[
 M_{j+1}\ge M_j\kappa r^2/(4\binom{2j+2}2)
 \ge M_j\kappa/(8\delta^2).
\]
The last base exceeds one and its log times $J-1$ approaches $0.8\log n$ in leading coefficient as $\delta$ decreases. Take it large enough for $M_J\ge n^{0.74}$. The same events suffice for every forbidden set. For (3) first avoid the leading set of $S$, then also the first chosen pivot. Products $SAB$ have at least $n^{1.48}/2^{4J}$ different leading sets, since at most $2^{4J}$ ordered splits give the same union. Multiplication by $S$ is restriction with zero extension. This proves (3).

### 3.6 · Differences on all pairs of parallel flats

Fix $x+Az$ with $A$ of rank $r$, and $v\ne0$. For each wire write subscripts $0,1$ for its two tables at $x+Az$ and $x+v+Az$. Let $\mathcal D$ span the differences of $H$. With high probability
\[
 \dim\mathcal D>T_0 r \tag{4}
\]
simultaneously on all these pairs, including when they are the same flat with translated parameters.

To see this, expose the $R$ products in order. At operands $L,M$ condition on the two full differences $l=L_0+L_1$ and $u=M_0+M_1$. The masks are independently uniform on affine solution spaces. Each operand can still vary on side zero over a space with at least $\kappa r^2/2-(r+1)$ quadratic pivots because its difference is affine, imposing at most $r+1$ equations. A changed pair at the anchor has, say, $l(0)=1$. Hold $L$ fixed. In
\[
 D_v(LM)=l M_0+u L_0+lu
\]
the variation of $M_0$ multiplied by $l$ has at least $\kappa r^2/2-O(r)$ independent pivots, by avoiding the at most one leading variable of $l$. Interchange operands if needed. While the difference span has dimension at most $T_0r$, the probability of an active pair failing to increase it is bounded by $2^{-\kappa r^2/2+O((1+T_0)r)}$. This bound also holds for the joint event of activity and failure given the past.

If (4) fails despite the code distance, at least $\rho n-T_0r$ active failures occurred. Union over their locations costs at most $2^b$, and flats and shifts cost at most $2^{n(r+2)}$. The resulting probability is $2^{-\Omega(nr^2)}$. We add the earlier code failure probability separately. This avoids a dependence problem between an activity event for the whole bank and a local rank estimate.

### 3.7 · Last readout and uniformity

Condition on the preceding successful lists. Let $m_0=O_\eta(n)$ be their joint coefficient width. For one triple of masks $U,V,W$ and a dual table $\xi$ on the parameter cube define
\[
 B_{\xi,U}(V,W)=\sum_z \xi_z(U_0V_0W_0+U_1V_1W_1)(z).
\]
Its matrix acts on mask coefficients. Conditional on $U$ the character bias is $2^{-\operatorname{rank} B_{\xi,U}}$, by averaging $W$ and counting the left kernel. Put $t=\lceil K'r\rceil$, with $\lambda K'>10$. If the bias averaged over $U$ exceeds $2^{1-t}$, a fraction $>2^{-t}$ of masks have rank $<t$. By (4) choose a fixed $(t+1)$-space of coefficient vectors on $H$ on which taking differences is injective. Two low-rank masks share a coset of this space. Their sum $L$ is one of fewer than $2^{t+1}$ nonzero candidates there, with $L_0\ne L_1$ and matrix rank $<2t$.

One selector $L_0(1+L_1)$ or $L_1(1+L_0)$ is nonzero and has degree at most eight. On its support only one endpoint contributes. Already varying $\xi$ on that support and testing against $V,W$ from $E_J$ gives image dimension at least $n^{1.4}$ for $\xi\mapsto B_{\xi,L}$ by (3) and transposition of the evaluation matrix. Fewer than or equal to $2^{4m_0t}$ square matrices have rank below $2t$, by factoring. Thus the exceptional fraction of dual tables is at most $2^{t+1+4m_0t-n^{1.4}}$.

Fourier inversion for the XOR of the independent triples now bounds the probability of **any specified derivative table** by
\[
 2^{t+1+4m_0t-n^{1.4}} + 2^{(1-t)\lfloor\lambda n\rfloor}.
\]
This is a normalized average over the dual. Multiply only by $2^{n(r+2)}$ choices of geometry and $2^{r+1}$ affine targets. The result tends to zero. This proves $(*)_r$ and the gate accounting of §3.3. Global degree is at most $3\max(4,2J)=O_\eta(\log n)$. The proof is insensitive to arbitrary alternative DAGs for the same output.

For a deterministic family search all gate descriptions of the indicated layered syntax and test the property by all parametrizations and shifts. Choose the first passing one, with zero at finite failures. This is $2^{O_\eta(n^2)}$ time, **not** an E-time or polynomial-time explicit construction. The randomized sampler needs no search to have high success probability. Fixing $\eta$ arbitrarily small gives the infimum $3/2$ for the directional property at logarithmic dimensions, without asserting equality at the rounded budget. In particular at $c=1$ and any fixed $1<c<3/2$ this strong strategy cannot work.

### 3.8 · Errors and adaptivity

For a specific quadratic list on $A$, each nonempty $A_v$ of dimension at least $r$ tiles into $r$-flats. An alleged summary must disagree in the derivative on at least fraction $2^{-r}$ there. For $M_y=|\{x\in A:Q(x)=y\}|$ and $e_y$ the number of erroneous word positions with that index, summing over ordered collisions gives
\[
 2\sum_y e_y(M_y-1)\ \ge\ 2^{-r}\sum_y M_y(M_y-1)\qquad(k\le d-r). \tag{5}
\]
Each mismatch must hit one of the two endpoints. In particular for $\max_y M_y\le D\,2^{d-k}$ the error fraction is at least $2^{-r-2}/D$ when $d-k\ge1$. For polynomial $D$ this survives the sparse edit rate of 19A on a constant mass of pieces. Without a multiplicity bound (5) is weighted. A huge preimage can dominate it. I do not infer unrestricted Hamming robustness or a lower bound on approximating the mean.

For an adaptive quadratic tree one must keep the particular path answers in addition to equality of the queries. The former are quadratic conditions. For instance, query $ab$, then query $c$ only on answer one, returning zero on answer zero. The function is $abc$. For shift in $c$, the two paths coincide precisely on $ab=0$, a six-point set on three bits. A fixed list would give an affine collision set. The common-list proof therefore breaks even at depth two. The mean on an arbitrary path with $h$ nonlinear equations and any affine tests is computable in $O^*(2^h)$ by character expansion after affine elimination. Summing over paths can cost $4^h$ at depth $h$ in this implementation. A fixed list shares its transform. These upper charges are not lower bounds on adaptive counting.

One further rigorous restriction follows from degree. A depth-$h$ quadratic tree with quadratic leaves has degree $\le2h+2$ by summing leaf indicators times outputs over $\mathbb F_2$. Even a conjunction of all $n$ inputs costs $n-1$ ANDs and needs $h\ge\lceil(n-2)/2\rceil$ in that model. It has a cheap short-circuit count. Thus a worst-case full-depth charge $4^h$ cannot by itself prove a saving at $c=1$. A selective or shared computation, or unbounded adaptive depth on small mass, remains possible.

### 3.9 · A partial adaptive obstruction even with a wide final lookup

Consider an arbitrary adaptive prefix of affine and quadratic tests, followed at each leaf by an independent nonadaptive list of $k$ quadratics, an arbitrary lookup and a free added quadratic. Allow unbounded prefix length but assume each path's queried quadratic parts span dimension at most $q$ modulo affine functions. Charge $2^k$ per terminal table, even when $k=0$. For a word with $(*)_r$ the total charge is at least
\[
 2^{\,n-q-(q+1)r}. \tag{6}
\]
In particular **bounded** $q$ still precludes the Williams clock. Even $q=o(n/\log n)$ precludes a fixed fractional exponent saving. The lists can vary completely between leaves.

To prove this, fix a reachable path. Its answers are equivalent to affine equations defining a $d$-flat $B$, together with $q'\le q$ quadratic equations on $B$. Indeed keep a basis of the quadratic parts and subtract those equations from the rest. Satisfying these answers guarantees taking that path. Call its cell $S$. If the terminal list is injective on $S$, then $2^k\ge |S|$. Otherwise fix a colliding pair $x,x+v$ in $S$. In $B$ the zero-difference equations for the $q'$ prefix quadratics and the $k$ terminal ones define an affine flat $B'$ through $x$ of dimension $D\ge d-q'-k$. On $B'\cap S$ both endpoints visit the same leaf and give identical terminal indices. Here $D_v f$ is affine.

Inside $B'$ the $q'$ prefix equations admit an $r$-flat through $x$ if $D\ge(q'+1)r$. The key is to save one dimension using $v$. The direction space of $B'$ contains $v$, since the zero-difference equations are invariant under that translation. On $B'$ all prefix equations are themselves invariant under $v$. Work first in a complement of $\langle v\rangle$ of dimension $D-1$, anchored at $x$. We need only an $(r-1)$-flat there.

Start with the zero direction space. Given a $j$-space on which the anchored equations hold, impose orthogonality to its basis under all $q'$ polar forms, at most $q'j$ homogeneous conditions. The solution space contains the old $j$-space, since the quadratics are constant on its translate. Take a complement to the old space within the solution space. Its dimension is at least $D-1-(q'+1)j$, which for $j\le r-2$ is at least $2q'+1$. In that complement the product of the prefix equation indicators at $x+u$ has degree at most $2q'$ and hence even weight by summing monomials. Zero is already a solution, so some nonzero $u$ is a solution as well. Polar orthogonality extends the entire $j$-flat to dimension $j+1$. Finally append $v$, giving the required $r$-flat.

Property $(*)_r$ thus implies $d<k+q'+(q'+1)r$ in the collision case. Since $|S|\le2^d$, each terminal table costs at least $|S|2^{-q-(q+1)r}$, also in the injective case. Sum over cells to get (6). The argument counts separate terminal tables. It gives no lower bound for a shared computation across them.

## 4 · The threshold question is model dependent

Let global cost mean the number of fixed quadratic indices for a single exact unrestricted lookup. For the partition cost minimize $\log_2\sum_i2^{k_i}$ over affine partitions and one list per piece. Zero indices and a local quadratic are allowed in the latter. Infima here refer to failure of any fixed fractional saving for worst-case families under the given product cap. Here is the ledger.

| Regime | Fixed global lookup | Explicit affine partition with quadratic lookups |
|---|---|---|
| $c<1/2$ | $2s+1$ raw affine indices suffice | Same or use pinning |
| $1/2\le c<1$ | General fixed saving unresolved here | Pinning gives exponent at most $c$ |
| $1$, $1<c\le1.5$ | Unresolved | Unresolved for this richer leaf language |
| $c>1.5$, in particular 2 and 3 | $n-O_c(\log n)$ necessary | $2^{n-O_c(\log n)}$ total entries necessary |

The first row uses all raw operand masks and the affine output. For the second column of costs, pin one currently affine operand per gate to keep every processed product affine. For two translates with constant operand changes $\alpha,\beta$, pin $\beta L+\alpha M$ if they change, otherwise an operand. In the former case one operand or their sum becomes constant, and the product difference is constant. This proves the common-tree bound of 19A §6.1 and the infimum lower endpoint 1 for that partition cost. For the upper endpoint use §3 with slack. There is also a quantitative lower bound for either cost in bits, $\min(2c/3,1)n-o(n)$ in the leading liminf sense, by using the construction on $\min(n,\lfloor cn/(3/2+\eta)\rfloor)$ active bits and restricting the dummy bits afterwards, then letting $\eta$ decrease. Any extra product for $t f$ can be reserved in advance.

**Why the alleged trivial global bound fails.** With five live inputs let
\[
 f=t+d(ab+c).
\]
Two products suffice and three quadratic indices $t,d,ab+c$ suffice. Every nonaffine Boolean function on two indices is a product of two possibly complemented indices plus a constant. Thus for one of the two colors both factors would have to equal one everywhere on that color. A quadratic vanishing on the graph $t=d(ab+c)+e$ is $tL(a,b,c,d)+Q(a,b,c,d)$ with $L$ affine and $Q=(d(ab+c)+e)L$. In the latter polynomial the degree-four coefficient forces $L_c=0$. The $acd,bcd$ coefficients force $L_a=L_b=0$, then $abd$ forces $L_0=L_d$. Hence $L$ is a multiple of $1+d$. Every such vanishing quadratic vanishes on **all** of $d=1$. Apply this to the complements of the two factors. Their product cannot separate both colors at $d=1$. An affine lookup itself would have degree at most two. This proves the exact minimum three without an added quadratic. With an added quadratic the term $t$ can be peeled off and the example no longer works. There is no inference about the asymptotic threshold from this small gap. A single AND layer has a quadratic **output** and is a poor proxy for a general triangular list.


## 5 · Direct deterministic signed means

### 5.1 · A stronger solver for the counterexamples themselves

Use [Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola, Theorem 4.3](https://arxiv.org/pdf/2609.28839#page=18) as an external preprint input. For Boolean degree-$D$ polynomials over $\mathbb F_2$ use its explicit PRG with seed $\widetilde O(D^2\log^2 n\log(1/\epsilon))$ at error $\epsilon$. [Cohen, Theorems 1.1–1.2](https://eccc.weizmann.ac.il/report/2026/243/download/) gives related tradeoffs. Only the former bound is needed. We charge uniform generation and evaluation, use inverse-polynomial or inverse-quasipolynomial errors, and may pad the PRG input by dummy coordinates for very small restricted widths. A bit error $\epsilon$ incurs sign error $2\epsilon$.

The generator is fed to the **original evaluation algorithm**. If the phase bit has degree at most $D$ the coefficient list need not be known. Affine substitutions preserve the cap, XOR preserves it, and a first difference even lowers positive degree by one. Thus the entire construction in §3, and the 19A §1 construction, have deterministic $2^{\operatorname{polylog} n}$ additive estimators for either statistic at any inverse-polynomial tolerance. The same holds for the bounded-block history plus growth and constant-size readouts of 19A §§2–5. A promised property of a supplied circuit suffices for this algorithm. A simulator cannot trust a claimed degree of an arbitrary DAG. A conservative syntactic degree upper bound can be checked by maxima at sums and addition at products. In the alternative representations below *all* parsed words qualify.

The following elementary lifting will be useful. If for each point a random polynomial of degree at most $D$ disagrees with a bit $f$ with probability at most $\xi$, then a PRG fooling that degree to bit tolerance $\epsilon$ fools $f$ to $\epsilon+2\xi$. Average over the polynomials before and after replacing the input measure. The approximation distribution need not be sampled. In particular an AND of any number of prescribed polynomial zero tests of degree $d$ has pointwise error $2^{-j}$ at degree $jd$. Take $j$ independent uniform parities of all violations and multiply their zero indicators. On a nonzero violation vector each parity is fair. An XOR of $S$ such systems has error at most $S2^{-j}$ by a union bound. This covers XORs of high-degree products of dense affine forms, even under dense changes of basis. A small Hamming error under uniform inputs alone would not justify running this PRG on the original circuit.

**Before tagging.** For a fixed $\gamma>0$, guess arbitrary binary polynomial coefficients of degree at most $r^{1/2-\gamma}$ for the original $r$-bit proof. This takes $2^{o(r)}$ bits. Each clause violation is a product of at most three projected bits with complements, of degree at most three times the cap. Estimate all violation probabilities to $1/(8L)$ from the PRG and sum. Time $2^{o(r)}$ includes evaluating the coefficient lists, and the NO gap is unchanged. If the original proof is approximated, give each of the $3L$ occurrence positions equal weight and then sample its actual seed. Error $<1/(24L)$ gives true total violation $<1/8$ by a union bound. In particular pointwise probabilistic degree at that error would suffice by fixing coins under this distribution. The hierarchy therefore forces infinitely many YES lengths where **no** perfect untagged proof has this approximation. The same proof works for a guessed XOR of systems if the size and degree caps below hold and one divides the pointwise approximation error among the three copies. It needs no syntactic completeness extraction from MC.

**Independent subexponential check for §3.** Even without the recent PRG bound, the constants in §3 give $D=3\max(4,2J)<0.08\log n$ eventually. Here is the older small-bias argument, following [15B §2C](../alien_hunter_15b/STRUCTURED_TSEITIN_PROOFS_15B.md). For a sign $g$ of binary degree-$D$ phase, take independent $X$ with nontrivial character biases $\le\beta$ and $Y$ fooling degree-$(D-1)$ signs within $e$. Put $\mu=\mathbb E_U g$, $\nu=\mathbb E_{Y,X}g(Y+X)$ with $U$ uniform. Jensen over $Y$, followed by replacement of $Y$ by $U$ in the translated pair, gives
\[
 \nu^2\le e+\sum_a\widehat g(a)^2(\mathbb E\chi_a(X))^2
 \le e+\mu^2+\beta^2 .
\]
The pair uses two independent $X$ draws. For fixed draws the product of signs has phase a difference and hence degree at most $D-1$. With the second draw instead uniform, the same replacement gives $|\mu\nu-\mu^2|\le e$. Thus $(\nu-\mu)^2\le\beta^2+3e$. From degree one, XORing $D$ independent small-bias samples gives error at most $4\beta^{1/2^{D-1}}$ by induction. To make one sample take $a,b$ uniform in a field of size $2^\ell\ge n/\beta$, and output a fixed nonzero binary linear functional applied to each $ba^i$, $0\le i<n$. A nontrivial parity averages to zero over $b$ unless $a$ is a root of the corresponding nonzero polynomial, proving the bias bound. Brute-force irreducible polynomial construction costs $2^{O(\ell)}$. For requested sign error $\tau$ use $\beta=(\tau/4)^{2^{D-1}}$. The overall exponent is $O(D(\log n+2^D\log(4/\tau)))=o(n)$ for inverse-polynomial error on these examples. This argument uses **several** independent small-bias draws and a degree bound. It does not conflict with §5.4.

### 5.2 · An explicit supported family with large lists and full degree

Here is a deterministic additive algorithm on a supplied representation, yielding an unconditional noncoverage result relative to the named hierarchy, PCP and PRG inputs. Choose an invertible affine basis $(c,y)$ on the whole stored word, $h=|y|$, $N^{1/2}\le h\le N$. In each slice $c$ independently give an XOR of at most $S$ systems of degree-$d$ zero tests in $y$. The bit for a system is one iff all its equations hold. Permit up to $S$ equations per system and list the coefficients explicitly. Take integers $S,d\ge1$ with
\[
 d(\lceil\log(S+1)\rceil+\lceil\log(N+1)\rceil)\le h^{1/2-\gamma}
 \quad(0<\gamma<1/2\text{ fixed}).
\]
All bits needed per slice are $2^{o(h)}$, by the monomial count. Arbitrary functions of $c$ are allowed through the independent lists. Even the conjunction of all $N$ bits fits. No decision procedure for conversion of general circuits to this syntax is being assumed.

For an edge and fixed $c$, intersect its affine image with that slice in the chosen basis. Skip empty intersections. Parameterize the rest uniformly by at most $h$ free bits by elimination. The second endpoint has fixed label $c+\delta_c$ and coordinate $y+\delta_y$. The XOR of the two lists is a union of at most $2S$ summands. For bit tolerance $\tau=1/(8B)$ use $j=\lceil\log(16S/\tau)\rceil$ in §5.1, giving pointwise error at most $\tau/8$. Use PRG bit tolerance $\tau/2$ at degree $jd=O(h^{1/2-\gamma})$. Padding up to $h$ PRG coordinates if needed, the seed length is $o(h)$. Keep the exact weight of each intersection, its size divided by the original image size. The errors form a convex combination **within an edge**, so the exponentially many slices do not amplify error. Use exact dyadic arithmetic or the spare tolerance for rounding.

Total time and guessed length including all labels, coefficients and calls are at most $2^{N-h+o(h)}$. Tables with partner labels can be paired by sorting, or use the RAM simulation of §1.1. Uniformity of the $o(h)$ follows from $h\ge\sqrt N$ and fixed $\gamma$. This gives the witness lower bound in §1.1 with no MC restriction. In particular guessing $3N$ ANDs plus a claim that this structure exists gives no extra power over guessing the structure itself. If the syntax is used for an ordinary input circuit as a promise without a supplied expansion, the cost of finding the basis and lists still matters.

### 5.3 · A nonlinear change of variables with checked translations

A second family tolerates nonlinear input charts and illustrates the precision cost for small affine images. Use a common affine basis and slice width $h$ as above. On each slice specify a triangular bijection $y=\Phi_c(z)$ with coordinates $y_i=z_i+p_{c,i}(z_{<i})$ and a polynomial $P_c(z)$ giving the stored bit there. All degrees are at most $w=\lceil\log^2(N+2)\rceil$, in explicit squarefree form. Inversion is sequential. The resulting bit as a function of $y$ need not have the listed degree bound. For example $y_1=z_1$, $y_i=z_i+z_{i-1}u_i$ with the $u_i$ on earlier unchanged coordinates gives a linear-degree inverse coordinate by back substitution. Cheap conjugates must be checked separately. With independent labels even $P_c$ constant in $z$ can give linear degree in the full input and passes the checks with identity charts.

In a slice of a given edge reduce the affine equations on $y$ to independent rank $b$, $Hy=a$. If $b>\lceil\log^4(N+2)\rceil$, enumerate the $2^{h-b}$ points and invert both charts. The $2^{O(\log^3 N)}$ per-point evaluation and all overhead fit. Otherwise require coefficient lists of degree $\le w$ for a map $\tau$ in the slice satisfying
\[
 \Phi_{c+\delta_c}(\tau(z))=\Phi_c(z)+\delta_y \quad\text{for every }z .
\]
Verify by full expansion modulo $z_i^2=z_i$. Each substituted monomial costs at most $(2^{O(w\log N)})^w$ terms, still quasipolynomial. Bijection forces uniqueness. One example is a shared shear $\Phi(u,v)=(u,v+Q(u))$ with $Q$ quadratic. Its conjugates are affine since the second block updates by $\delta_v+D_{\delta_u}Q$. More generally only the demanded pairs require identities. Verifying on the full slice is a deliberate sufficient restriction.

The **conditional** sign mean is
\[
 2^b\,\mathbb E_z\!\left[{\bf1}_{H\Phi_c(z)=a}\,
 (-1)^{P_c(z)+P_{c+\delta_c}(\tau(z))}\right] .
\]
where the expectation includes both factors. There are $b$ polynomial zero tests. Their indicator times the phase sign is the difference of two bit indicators for the constraint plus phase 0 or 1. Each bit has degree $\le bw+w^2$. Apply §5.1 with bit error $2^{-b}/(16B)$ to each. Even after the factor $2^b$ the sign error is $\le 1/(8B)$. The seed is polylogarithmic. Here small codimension is essential. There is no guessed independence of index bits. Including all checks and high-codimension calls gives $2^{N-\omega(\log N)}$. Again use the actual mass of each slice. The probe separately checks the shear case by exact Gauss sums. These charts illustrate an admissible certificate and do not supply (2) for unrestricted MC.

### 5.4 · Specific failures of shortcuts

* **Fourier levels and ordinary small bias.** On even $n$, $q=\sum_i x_{2i-1}x_{2i}$ has all sign coefficients of magnitude $2^{-n/2}$ by a product of two-bit transforms. A list of $k$ frequencies captures precisely $k2^{-n}$ squared mass, even after an invertible linear change. Uniform on $q=0$ has nontrivial character biases of magnitude $1/(2^{n/2}+1)$ by expanding the indicator, yet its sign mean is one versus $2^{-n/2}$. This defeats a guarantee based solely on that bias parameter even at $n/2$ products. The zero-frequency coefficient itself is easy by elimination. In general a support of $M$ equally weighted samples has maximum nontrivial bias at least $\sqrt{(2^n/M-1)/(2^n-1)}$ by Parseval. For this flat spectrum the crude $\epsilon\|\widehat f\|_1$ route would demand essentially full support. None of this excludes tailored samplers.
* **No universal high $U^3$.** For $f=(-1)^{xyz}$ the third derivative of the exponent is the determinant of three directions. Its sign average is $1-2(7\cdot6\cdot4)/8^3=11/32$. Disjoint XOR of $m$ triples gives $\|f\|_{U^3}^8=(11/32)^m$ with $2m$ products on $3m$ bits. Conversely a quadratic phase has $U^3=1$ even when nearly balanced. The constant correlation is bounded by $U^3$ by repeated Cauchy–Schwarz, so a certified small norm helps. A large norm alone does not specify the mean. Enumerating the entire four-input cube average is too expensive.
* **Degree, depth and branching programs.** Small MC bounds degree by $s+1$ by eliminating a last product using idempotence. It can reach $n$ by $n-1$ products. An example with high exact degree can still be approximable as in §5.1. Constant AND depth gives bounded degree and fixed-depth $\mathrm{AC}^0[2]$ is covered by [the PRG preprint, Theorem 4.5](https://arxiv.org/pdf/2609.28839#page=19). See [Hatami–Hoza's survey](https://williamhoza.com/research/papers/HH/fnt-tcs.pdf) for the distinction between small bias, bounded degree, constant depth and space-bounded generators. A supplied read-once ordered bit program permits exact propagation for uniform independent bits. For two translates with the same order one can propagate the pair of states. A dense affine substitution may introduce repeated dependencies. A simple one-pass obstruction in a prescribed order is inner product with the two halves read consecutively. All $2^{n/2}$ first-half assignments induce distinct residual parities, despite $n/2$ products. Interleaving the halves solves this example. No order-independent bound follows.
* **Modular tops.** A root of unity for $\mathrm{MOD}_3$ of prescribed quadratics has special coefficients, as in [15B §1E](../alien_hunter_15b/STRUCTURED_TSEITIN_PROOFS_15B.md). It does not impose such a top on arbitrary hidden gate values. On $m$ bits even $i^{|y|}$ has flat complex Walsh magnitudes $2^{-m/2}$ by tensoring the one-bit transform. Parseval precludes uniform approximation of this phase to error $\epsilon<1$ with fewer than $(1-\epsilon^2)2^{m}$ frequencies. Lifting a general circuit to $p$ independent guessed trace bits reduces graph mass by $2^{-p}$, since each input has exactly one valid trace. Inverse-polynomial accuracy on that graph gives no useful original estimate for large $p$.
* **What randomness buys.** A union bound over all $2^{O(n^2)}$ descriptions gives a simultaneous sampler of $O(n^2/\epsilon^2)$ points by Hoeffding, also for designated derivatives. For simultaneous tests against polynomially many signed projections include them in the count. Uniform construction in the clock, or a sound certificate for the required aggregate, is the missing step. Enumerating those descriptions to verify an arbitrary list runs over the budget. A failed heuristic cannot be counted as a small penalty.


## 6 · Cryptographic constants depend on what is charged

Use polynomial-time security at parameter $n$, negligible advantage, and fixed keys hardwired in the evaluated function. Below, nonuniform security permits polynomial-size distinguishers with advice. A different convention such as exponential security in the full live width, one common circuit taking the secret key as a variable, fixed stretch, or requiring every seed bit to be essential to the nonlinear part changes the problem. None of the conditional constructions is a security assertion about a named cipher.

### 6.1 · Fixed-key PRFs and minimal stretch

Assume an ordinary efficiently evaluable secure one-bit PRF on $\ell$-bit inputs with circuit size $O(\ell^a)$ for fixed $a\ge1$. Choose $\ell=\lfloor n^{1/(2a)}\rfloor$ and include a random binary $\ell$ by $n$ matrix $A$ in the secret key. Return $F_K(Ax)$. The hash costs zero products at fixed key, the core costs $O(\sqrt n)$. Security reduces first to the underlying PRF at $\ell$ since $n$ is polynomial in $\ell$. With a random function as core, couple with a random function on $n$ bits until two distinct queries collide. The adaptive query sequence in the ideal oracle is independent of $A$ and the collision probability is at most $\binom q2 2^{-\ell}$ for $q$ queries. This is negligible. For security against nonuniform algorithms the change of parameter is immediate, and under a uniform convention one must arrange the length schedule for the reduction.

One may require $A$ surjective by rejection sampling, at negligible statistical cost by the union bound on nonzero row relations. The mean then equals that of the core. One can even force **exact balance** by returning $F_K(Ax)+b\cdot x$ with $b$ outside the row span. The coupling is unchanged and averaging along a vector in $\ker A$ on which $b$ is one gives zero sign mean. In general the syntactic $o(n)$ product count already gives a subexponential deterministic **exact** influence algorithm by pinning. The affine hash reduction is consistent with [Fan–Li–Yang's small ordinary-circuit PRF results](https://epubs.siam.org/doi/abs/10.1137/22M1537515), with a different wiring charge.

Thus the infimum $c_{\rm PRF}$ is **zero conditional on polynomial-size PRFs** in this convention, also for weak PRFs. A zero-product function is affine. Four queries on a parallelogram identify the affine constraint with constant distinguishing advantage, or polynomially many independent labeled examples suffice by linear consistency. Zero is not attained by an affine secure family. The construction does not retain exponential security in $n$.

For a PRG of stretch one, take a secure polynomial-size minimal-stretch generator on $\ell$ seed bits and concatenate the remaining $n-\ell$ independent seed bits unchanged. A distinguisher transfers by supplying those bits independently. The cost ratio again has infimum zero conditional on such PRGs. Similarly extend an ordinary one-way function by an identity block. Any successful inverse of the extended output gives a preimage for the small core using fresh independent padding. These examples coexist with the exact low-MC algorithm. They exploit polynomially related security parameters.

### 6.2 · Linear stretch, Goldreich and a sparse-code assumption

Let a public generator have $n$ seed bits, $n+\Delta$ output bits and $s$ ANDs. Its output is affine in the $n+s$ seed and product coordinates. Deficient row rank gives a deterministic linear relation. With full row rank, a target determines an affine space of dimension $s-\Delta$ in these extended coordinates. Enumerate it and test the gate equations. This is exact image recognition in $O^*(2^{s-\Delta})$ time. The true image has uniform mass at most $2^{-\Delta}$. Hence nonuniform polynomial security requires $s-\Delta=\omega(\log n)$ eventually, including for nonuniformly minimal implementations since the distinguisher can hardwire them. For $\Delta=\lceil\alpha n\rceil$ the leading infimum is at least $\alpha$. This is a linear-algebra bound on the generator, independent of any CAPP claim.

For [Goldreich's $P_5$ convention](https://dial.uclouvain.be/pr/boreal/object/boreal%3A210996/datastream/PDF_01/view#page=2) each bit is $x_i+x_j+x_k+x_l x_m$ on distinct slots. If there are $d$ distinct unordered nonlinear pairs, vector MC is **exactly** $d$. Distinct squarefree pairs are independent modulo affine functions, and the product wires span all outputs modulo affine functions. One product per pair attains it. A parity is only quadratic. All-target equality can be computed in $d+n+\Delta-1$ products by a separate final conjunction and has polynomial additive CAPP by the zero-system argument. No security follows from the bill.

Here is a precise conditional matching upper bound for **fixed** $\alpha$. Assume a polynomially secure public $P_5$ generator on $\ell$ bits with at least $\ell^{1+\beta}$ outputs for some fixed $\beta>0$, with the security convention above. This is an explicit *hypothesis*, not inferred from linear tests. Choose $\ell=\lceil((\alpha+2)n)^{1/(1+\beta)}\rceil=o(n)$. Keep $\ell+\Delta$ outputs and append $n-\ell$ fresh seed bits unchanged. Truncation and padding preserve security by direct simulation. The bill is at most $\ell+\Delta$. Thus under that hypothesis $c_{\rm PRG}(\alpha)=\alpha$ as an infimum, including doubling at 1. For any $\alpha<3$ this eventually fits $3n$, whereas at $\alpha=3$ the lower bound forbids the exact cap. Without such a hypothesis there is no unconditional existence claim.

A separate conditional example uses [Applebaum–Ishai–Kushilevitz, Assumption 5.1, Proposition 5.4 and Construction 5.9](https://www.wisdom.weizmann.ac.il/~bennyap/pubs/LPRG-full.pdf#page=14). Their construction outputs $(Mx+E(y),g(r)+y)$, with $m$ disjoint $t$-fold products in $E$, at cost $(t-1)m+\mathrm{MC}(g)$ as an upper bound. Locality alone does not assign the constant for $g$.

**Variant using free dense linear maps.** Use their pseudorandom noisy-code conclusion at $m$ divisible by four, $|x|=m/2$, independent noise rate $1/256$, $|y|=8m$, $E$ made of $m$ disjoint eightfold products. Output
\[
 (Mx+E(y),\,Ay),\qquad A:\mathbb F_2^{8m}\to\mathbb F_2^{31m/4}.
\]
For a suitable fixed $A$ this has $17m/2$ input bits, $35m/4$ outputs and at most $7m$ products, ratio $14/17$. To prove it, except with probability $\exp(-\Omega(m))$ the noise has weight at most $m/128$ by Chernoff. Conditional on each such noise pattern the possible $y$ are uniform on at least $255^{127m/128}>2^{7.9m}$ strings. For a random matrix, distinct strings have equal images with probability $2^{-31m/4}$. The expected squared $\ell_2$ distance from uniform of a conditional image is therefore at most $2^{-7.9m}$. Cauchy–Schwarz gives expected statistical distance at most $\tfrac12 2^{(31/4-7.9)m/2}$. Average over the noise, adding the tail, and fix a matrix. This replaces $Ay$ by independent uniform bits at negligible cost even jointly with $E(y)$, hence with $Mx+E(y)$. The remaining security assumption applies to just the noisy codeword. This is nonuniform, gives stretch $m/4$, and makes no claim about the exact optimal cost of AIK's local generator. Even exact formulae for all its output bits would not turn an acceptance-mean algorithm into a PRG test.

### 6.3 · Further implementation checks

| Construction | What fits at $3n$ |
|---|---|
| [LowMC parameters](https://github.com/microsoft/Picnic/blob/master/picnic.c) and [substitution](https://github.com/microsoft/Picnic/blob/master/picnic_impl.c) | With affine keys, a free state layer of $b$ disjoint three-bit boxes costs exactly $3b$ by independent pair monomials. The $r$-round schedule costs $3br$. For $(n,b,r)=(128,10,20),(192,10,30),(256,10,38)$ this is $600,900,1140$. Full layers at $n=129,192,255$ for four rounds cost $4n$. None of these **schedules** fits. No arbitrary-depth minimality is asserted. |
| [Binary MiMC](https://pure.royalholloway.ac.uk/files/26913721/mimc.pdf#page=4) | A field cube is quadratic since squaring is linear. The all-pairs implementation spends $\binom n2$ per round, over budget for $n>7$. At odd $n>1$ the free-state cube needs at least $n$ products. The polar $u^2v+uv^2$ ranges over the field by setting $v=tu$ with $t\notin\{0,1\}$ and using invertibility of cubing. The bound is for one layer. |
| [Shifted Legendre symbol](https://opencryptology.org/2021/645/versions/20210705T030731Z.pdf#page=4) | A prime-field algorithm is not a binary gate count. A direct long-multiplication square of a variable $n$-bit residue already forms $\binom n2$ distinct cross products before carries and reduction. This rules out that schedule for $n>7$. The field mean of the three-valued symbol is zero by the equal counts of residues and nonresidues. The binary encoding, exceptional zero and sampling law matter. No minimal MC bound follows. |
| Balanced Feistel | On $n=2h$ bits, $(L,R)\mapsto(R,L+G_i(R))$ costs the bill of $G_i$. Six layers each using $h$ binary products fit exactly in this schedule. With quadratic rounds the degree is at most $2^6$, so each output bit has the additive estimator of §5.1. Fixed-degree bits fail a chosen-query PRF test by summing on a flat of dimension one greater than the cap, a constant number of queries asymptotically. This test is not a weak-PRF argument. Every fixed-key permutation is uniform on a uniform free state, irrespective of the degree. |

### 6.4 · The actual barrier for additive estimation

A keyed oracle or samples of a generator are not a description of a circuit whose acceptance gap reveals the hidden bit. Even transforming an output challenge $y$ into $[G(x)=y]$ leaves the average mass $2^{-(n+\Delta)}$ on uniform $y$. For a generated challenge the expected mass is its collision probability, itself negligible for a secure generator by the efficient comparison with a fresh sample. Markov makes inverse-polynomial spikes rare in either experiment. A pseudorandom bit with rare exceptional bias can also be tested directly by sampling when its bias gap is inverse-polynomial.

More generally a polynomial-time reduction that supplies polynomially many explicit polynomial-time circuits and tolerates **every** additive answer within inverse-polynomial error is simulable by randomized sampling. Choose failure probability below the intended inverse-polynomial advantage divided by twice the number of calls. Hoeffding and a conditional union bound work even for adaptive queries. Consequently such a reduction against ordinary randomized polynomial security cannot rely merely on the existence of a deterministic accurate estimator. A putative barrier would need a model sensitive to deterministic uniform construction, a stronger resource distinction, or a different reduction. A Williams-time estimator is itself exponential and supplies no polynomial-time algorithm by size accounting. Conversely an explicit short-seed distribution fooling all the required phase bits, with total enumeration cost in the clock, would suffice. This is the reverse direction of the cryptographic generator-in-the-class question.

## 7 · Reproduction and exit ledger

Run from this directory on Linux.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B probe_seam20a.py)
~~~

The script checks the affinity, nice value, virtual memory cap, warnings mode and assertions. It uses deterministic seeds and no input files. A complete run on Core 6 exited zero without warnings, with 16,036 KiB peak RSS and 5.028 seconds of user CPU. The finite identities below leave the asymptotic probability bounds and the external PRG results to the paper arguments.

* 64 joint laws including dependent indices, 4,080 Gauss sums and exact Walsh inversions. All 65,536 quadratics in the two-gate counterexample were tested.
* On four bits modulo constants, all 174,251 two-dimensional spaces of quadratic indices were enumerated. Over the 15 nonzero shifts the largest collision flat had size 4, 8 or 16 in respectively 14,336, 150,640 and 9,275 cases. Every nonempty collision set was checked against enumerated affine spaces.
* The compressed bank toy checks 120 distinct point pairs, minimum changed operand bits two, and 14,592 conditional variations. There were 282 selector-image rank tests and 1,536 triple-difference dual checks. Pair-preserving pinning was tested on 16,384 anchored shifts of small circuits. The adaptive flat extension was checked on 192 cells at the dimension threshold in §3.9.
* Five bent spectra and conditioned distributions, all cubic third differences, a $P_5$ example with seven independent products, 256 extended linear targets and 47 true targets. The comparator test visits 65,536 pairs of three-bit truth tables and obtains 256 unique perfect fillings. There are 6,912 sign checks for a nonlinear shear, translated arguments and pulled-back equations.

| Door | Result | Remaining step |
|---|---|---|
| Honest proof | **MUTATE** to (2), or direct aggregate proof. **KILL** unsupported extraction by the listed theorems. | Show support for one near-perfect word using the contradiction hypothesis, with no oracle in the simulation. |
| Fixed quadratic lookup | **ESCALATE** the sharp $3/2$ directional construction. **KILL** exact universal dense lookup at $2,3$ per live bit even on arbitrary affine pieces. | Determine the compatibility of collision flats below that price, or handle truly adaptive quadratic regions. |
| Direct mean | **ESCALATE** §5 for the stated families. **KILL** small bias alone, obligatory high uniformity norm, and a cryptographic cost obstruction. | No deterministic estimator or one-sided certificate covering general $3N$ descriptions has been obtained. |
| Transfer | Single common word, projected edges with exact weights, bit tolerance $1/(8B)$, threshold $1/4$, total $2^{N-\omega(\log N)}$ when supported. | Even success for the full fixed ratio would still require further amplification or another argument for superlinear MC or a P versus NP conclusion. |
