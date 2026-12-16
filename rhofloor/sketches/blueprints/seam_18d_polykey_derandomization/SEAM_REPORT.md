# Seam 18D · Selecting a matching and testing the global charts

## Findings for review

* **A canonical key in symmetric alternation.** For every fixed polynomial budget $s\ge N$ (polynomial-time computable), a subfamily of **the actual 17A keys** admits a reduction to one polynomial-size range avoidance instance. All slots swap. For every sufficiently large length, one input-oblivious minimum selects a key. Each output bit is in $\mathrm{OMIN}=\mathrm{OL}_2^P\subseteq S_2^p\subseteq\mathrm{ZPP}^{\mathrm{NP}}$. The permutation is an even involution. It gives $T_{\rm clean}\ge N+s+k$, $k=N-1-\lceil\log_2(32A)\rceil$, and MC above $s$ for **every** nonzero output mask, even on **every** affine $d$-flat, $d=N-1-k$. The two-end separation also tolerates error proportional to the smaller level set. The new step is a polynomial-time decoder covering all failing matching keys by shorter descriptions.
* **Cost of making this deterministic.** For the strengthened selector, an $\mathrm{FP}^{\mathrm{NP}}$ algorithm is equivalent to $\mathrm{Avoid}\in\mathrm{FP}^{\mathrm{NP}}$. A P selector for this strengthening would imply exponential circuit hardness in E and $\mathrm P=\mathrm{BPP}$. For the original global guarantee alone I obtain a weaker implication. No cryptographic impossibility of selecting a good key follows from natural proofs.
* **Balanced labels in P.** Constant Boolean degree suffices with an exponential bias bound, even against arbitrary affine offsets. This improves the global chart sampler to $(3-2\rho_0)N-O(\log N)$ with just two random field coefficients per label and deterministic rank repair. I give an asymptotic counterexample to combining independent balance and unlabelled covering hypotheses. A precise *joint* covering problem remains.
* **No deterministic P proof above $2.5N$ here.** The existing 17D result already clears $7N/3$. Any common baseline cancelled uniformly by linear interpolation tests still incurs the stricter entropy ceiling, even if its degree proof is discarded. Subfield indicators defeat several inversion, shear and guarded compositions. This does not decide the case of arbitrary nonlinear mixing or actual clean cost.

These are paper arguments and finite checks. The selector and chart results are separate. In particular, there is no claim that the selected matching passes the cubic moment test.

## 1. Contract and four-part compatibility ledger

Read-only inputs were [17A §§1,6–8](/home/futurepaul/dev/bitcoinmath-wt-seam17a/rhofloor/sketches/blueprints/seam_17a_blind_perm_3n/SEAM_REPORT.md), its [probe](/home/futurepaul/dev/bitcoinmath-wt-seam17a/rhofloor/sketches/blueprints/seam_17a_blind_perm_3n/probe_seam17a.py) at `7ee0409`, the [17A referee return, JSON summary §§8.1–8.2](/home/futurepaul/.t3/userdata/providers/antigravity/ac0a3dfd6dddb20962cecff6ee5fe65e19d3923be20e52c5ab52ff877f7e4c32/antigravity-acp/brain/9e9f407d-f229-4ca0-8f79-3715af90ddcf/.system_generated/steps/14593/output.txt) and [17D §1.3](/home/futurepaul/dev/bitcoinmath-wt-seam17d/rhofloor/sketches/blueprints/seam_17d_cross_track_locksmith/SEAM_REPORT.md) at `3417d87`. Logs are binary. All descriptions and time bounds use unary width $1^N$. The constants in the polynomial time bounds can depend on the chosen budget exponent.

| Route | 1 · Family and model | 2 · Downstream acceptance | 3 · Total cost | 4 · Adversary and disposition |
|---|---|---|---|---|
| Exact and screened search | Full 17A sampler, arbitrary restored scratch | Exclude all common nonconstant signals | $\Sigma_2^p$ exact badness, NP sufficient rejection screen, expected constant trials | A rare level set defeats fixed uniform samples. Sample two certified flats instead |
| Matching compression | 17A shears with all pairs toggled | Opposite output flats resist prediction, plus local hardness on each input flat | One uniform stretch-one Avoid circuit, polynomial decoding and evaluation, $T\ge N+s+k$ | Repeated controls, double partners, reordering and incomplete interpolation are charged separately |
| Natural proofs | Scalar tables or specified distributions on maps | Large test excluding low MC on its domain | Time, density and evaluator exponent must all match | A generic polynomial PRF bound does not fix the exponent. Involution promises change the reference law |
| Graph charts | Even cycle construction with both directions efficient | Label-matched hits on all $(r+1)$-flats, degree-$r$ interpolation | Constant-degree labels, $O(N^3)$ coefficient bits, $3N-2r-4$ | Balanced labels can miss **all** the required ball hits on one flat |
| Outside cancellation | Inversion, triangular maps, guarded directional toggles | No cheap transported scalar for the two-end method | Actual MC versus moment-test upper limits kept separate | Subfield, unused guard and transport witnesses survive particular compositions |

Let $\mathcal A_t$ denote binary AND programs with free affine operands and affine readout, with arbitrary reuse. With padding there are at most $2^{b_N(t)}$ descriptions, where
$$
 b_N(t)=t(2N+t+1)+N+t+1,\qquad
 A=b_N(s)+b_N(N)+1,\quad d=\lceil\log_2(32A)\rceil,\quad k=N-1-d .
$$
Thus $A=\Theta(s^2)$ and $d=O(\log N)$. All theorems are eventual. Use the identity at finitely many small widths.

The two-end criterion excludes $g=h\circ P$ with $g\in\mathcal A_s$, $h\in\mathcal A_k$ nonconstant. Indeed the historical affine span of a clean computation is generated by the input coordinates, the constant one and at most $T$ toggling products, and equally from the outputs by reversal. Each independent new product extends the prefix dimension by one. Dependent products can be omitted by affine substitution. Prefixes of dimensions $N+1+s,N+1+k$ truncated to the historical dimension intersect only in constants. Neither can saturate since the other includes a full endpoint. Hence $N+1+T\ge 2N+1+s+k$. This uses no restriction on the number of clean ancillas.

For a scalar program with $t$ products, partition the domain by successively fixing one now-affine operand, then the final affine output. Every nonempty leaf is a monochromatic affine flat of dimension at least $N-t-1$. Through any prescribed point its leaf can be computed by substitution and Gaussian elimination. Also $\deg h\le t+1$ by idempotent expansion backwards, replacing each distinct last product by two previous factors.

## 2. The quantifiers before derandomization

For the full polynomial key, define the bad event
$$
 \exists g,h,z_0,z_1\quad
 h(z_0)=0,\ h(z_1)=1,\quad
 \forall x\in\mathbb F_2^N\quad g(x)=h(P_K(x)).
$$
The two values of $h$ and all syntax and budget checks belong in the polynomial matrix. Thus exact badness is in $\Sigma_2^p$ and exact goodness in $\Pi_2^p$. This is an upper bound. The affine-mask-only variant has the same upper bound with nonzero mask checked directly. A parity over the whole cube, such as the cubic test, is **not** this first-order witness.

* Rejection sampling with a $\Sigma_2^p$ oracle is zero-error expected polynomial search, by the $2^{-\Omega(A)}$ failure probability of 17A §8 alone. Joint cubic and superlinear success there only has the stated $2^{-\Omega(N^2)}$ guarantee.
* A prefix extension of a good key has the form $\exists K\,\forall(g,h,z_0,z_1)\,\exists x$. Searching for the first exact good key is in $\mathrm{FP}^{\Sigma_3^p}$, hence bit evaluation in $\Delta_4^p$. On the input-length scale $2^{O(N)}$ one can exhaust $x$ in a single NP verifier on an exponentially padded instance to check badness. Prefix extension then still has an existential choice followed by a coNP check. This yields $\mathrm E^{\Sigma_2^p}$ evaluation by this route. These arguments do not give deterministic $\mathrm E^{\mathrm{NP}}$.
* Drawing a new key on every call does not define one function of $x$. The distinction matters even for zero-error search. Sections 3–4 give a common key at the second symmetric level.

### 2.1 A dense coNP subset of good keys, already for the original sampler

For guessed $g,h,z_0,z_1$ as above, take **both** monochromatic leaves through the two points. In canonical coordinates take $32A$ distinct points of each. Reject the key if equality holds on the two lists for **some** such guess. This rejection is in NP and contains every exact failure.

For a fixed guess use the list on the smaller side of $h$ for the probability analysis. The algorithm need not identify this side. Inspect partners until the marks are exhausted. Under a uniform matching, a crossing has conditional probability at least $.49$ and consumes one mark. Two marks disappear together with probability at most $.001$ eventually. With $J$ crossing pairs the induction for $\mathbb E2^{-J}$ costs at most $.8^{32A}$ since $(1-.49/2)/.8+.001/.8^2<1$. Equality **at the marked endpoint** alone prescribes the orientation on a crossing. The adaptive matching transfer of 17A §7.1 costs $2^{-10A}$, and the small-bias indicator expansion of §7.2 costs another $2^{-10A}$ since the inspected slots are a proper subset. No independence of complete parities is assumed.

The union bound is
$$
 2^{A-1+2N}\left(.8^{32A}+2\cdot2^{-10A}\right)=2^{-\Omega(A)} .
$$
Hence $\mathrm{FZPP}^{\mathrm{NP}}$ suffices for variable-output search, and $\mathrm{FP}^{\Sigma_2^p}$ suffices to pick the lexicographically first key passing this screen. Efficient rejection of a **particular** guess is not a deterministic polynomial-time test for passing every guess.

## 3. One Avoid circuit for the actual matching family

**Theorem.** There is a deterministic polynomial-time construction of a circuit $C_N$ with $L-1$ input bits and $L$ output bits. Every word off its range specifies a key of 17A §8.1 with the following simultaneous guarantees.

1. For each two disjoint affine embeddings $a_0,a_1$ of $\mathbb F_2^d$ into $\mathbb F_2^N$ and $g\in\mathcal A_s$, on the two lists $a_i(t)$ for $0\le t<8A$, there are **more than** $\lfloor A/4\rfloor$ exceptions to $g(P(a_i(t)))=i$.
2. For each affine embedding $a$ of $\mathbb F_2^d$, each $\lambda\ne0$ and $g\in\mathcal A_s$, there are more than $\lfloor A/4\rfloor$ exceptions to $\lambda\cdot P(a(t))=g(a(t))$ on $0\le t<16A$.

Embeddings are injective, and integers stand for their $d$ binary bits. In particular the second assertion excludes any $s$-AND program on the $d$ input bits, since an affine left inverse of $a$ extends it to an $N$-input program of equal cost. The first assertion is the one used for two-end separation.

### 3.1 Fixed orientations and free key coordinates

Choose $z=1$ and a fixed $v$ with the orientation functional equal to one on $v$. The first $2^{N-1}-1$ bits are one and so is the last. On the right half let $e$ be its low bit. Then
$$
 P=R^{-1}\tau R,\qquad \tau(L_0,R_0)=(L_0,R_0+e),\qquad R=Q^{-1}.
$$
This is a fixed-point-free even involution. Use the following shears in evaluation order for $R$.

* A prefix $W$ of $2A+1$ alternating updates, starting and ending by updating the left half.
* An update $G$ into the right and an update $F$ into the left.

In 17A each triple, and each inverse triple, is left-right-left with fresh coefficients. Zero unwanted shears and take one desired shear per triple in $Q^{-1}$. There are $2B=20A$ triples. No modification to the original evaluator is required.

Each free shear uses an independent degree-below-$l$ field polynomial as in 17A, $l=\max(128A,4096N^2)$. The binary width of the field is $O(N)$ and the output is projected onto the updated half. Let $L$ be the number of free coefficient bits, $O(A^2 N)$. The remaining original key bits are fixed. In particular the distribution here is supported on a restricted set of original keys.

For at most $l$ distinct controls of a shear, the projected values are a surjective linear function of its key, by Vandermonde interpolation. This has a **lossless decoding** consequence. Independent linear equations on these values can be completed by free coefficient bits to a full coordinate system. Use binary Gaussian elimination with fixed pivot choices. The decoder needs the equations, their right sides and exactly the unpivoted bits. Equations can depend on keys already decoded. This argument also works for unequal half lengths and unused field bits.

### 3.2 Keeping distinct controls or compressing collisions

An alleged failure gives $16A$ distinct marks. Include in the header the failure type, the program, the embedding(s) and any mask. With padding this costs at most
$$
 b_N(s)+2N(d+1)+N+2 < 2A
$$
eventually. Only the first $16A$ marks of the indicated form are needed. Write $H_0=\lceil16A/N\rceil$.

During $W$, until the first update producing **all** distinct updated halves, keep every mark. At each unsuccessful update record one colliding pair. Their controls differ, since the full words are distinct. This is one vector equation on a fresh key. At the first successful update begin maintaining a subset whose last updated halves are distinct. At every further update retain the first mark in each class of equal new halves and record each dropped mark against that representative. The current controls were distinct. These equations are independent since each dropped value occurs in its own equation against a kept value. If no update ever succeeds there are at least $H_0$ records.

Write $I$ for the survivors of $W$, with images $(a_i,t_i)$, so all $a_i$ in $I$ are distinct. Now form
$$
 r_i=t_i+G(a_i).
$$
Keep the first member of each class modulo $\langle e\rangle$, calling the resulting set $J$. Each drop prescribes a difference $r_i+r_j\in\{0,e\}$, recorded with one bit. For $i\in J$, the $2|J|$ controls $r_i,r_i+e$ are pairwise distinct. On undoing the left update after $\tau$, the new left half is
$$
 u_i=a_i+F(r_i)+F(r_i+e).
$$
Discard any $u_i$ in $\{a_j:j\in I\}$ and all but the first occurrence of every other $u_i$. Call the survivors $D$. Each drop gives either $u_i=a_j$ or $u_i=u_j$ against a retained representative. Indicate the case by a bit. These too are independent equations on $F$, using a fresh difference of two values for each victim. Avoiding *all* of $I$ is important when later recovering $G$.

If at least $H_0$ records were made, transmit the first $H_0$ records and the free bits. A record needs only the layer, two mark indices and a bit. To decode, advance layer by layer, deriving the equations from the already recovered images of the marks. The layer number disambiguates the exceptional cases at $G$ and $F$. If the cutoff falls in a layer, the transmitted subset of independent equations still works. There is no need to infer unknown keys by testing for a collision. Net savings before the header are at least
$$
 H_0\big(\lfloor N/2\rfloor-O(\log A)\big)=(8-o(1))A.
$$
This pays for the header with room to spare. The initial failed updates are allowed to involve large repeated-control groups. Charging every collision in those groups independently would be incorrect.

### 3.3 Few collisions give an explicit decoding advantage

Otherwise $W$ has succeeded, and fewer than $H_0$ marks have been lost. The rest of the permutation on a surviving mark is
$$
 v_i=r_i+e+G(u_i),\qquad P(x_i)=W^{-1}(u_i,v_i).
$$
Here is the coding order, including the information needed to avoid circularity.

1. Send $W$ literally. Recompute $I$. Send $G(a_i)$ for $i\in I$, compute $J$, then send $F(r_i)$ for $i\in J$. Indicate $J\setminus D$ by a count and a list of fewer than $H_0$ indices. This costs $o(A)$ additional bits. The decoder now knows all indices used below.
2. First imagine sending a raw $N$-bit pair $(u_i,v_i)$ per survivor. It specifies exactly two further values, $F(r_i+e)=a_i+F(r_i)+u_i$ and $G(u_i)=r_i+e+v_i$. None of the controls repeats within the respective shear. With at most $32A$ evaluations per shear, send the remaining unpivoted bits of $G,F$ in those completed coordinate systems. Their lengths depend only on the counts. The value bits in steps 1 and 2 plus these remainders cost exactly the original key length, excluding headers and index lists. $G$ is completed only **after** learning the $u_i$.
3. Send the error positions among the $16A$ tests. There are at most $\sum_{i\le A/4}\binom{16A}i\le 2^{16A h_2(1/64)}<2^{2A}$ possibilities. For example, the bound $(64e)^{A/4}<2^{2A}$ follows by the binomial bound with natural base $e$. Rank by size then lexicographically by binomial counts. The decoding uses polynomial-bit integers.
4. For claim 1, pair corresponding positions in the two lists. If either member is lost or erroneous, send every survivor there raw. Otherwise send the **unordered** pair of its two distinct $N$-bit images under $W P$. For integer encodings $x<y$, the rank is $\binom y2+x<2^{2N-1}$. Decode by integer binary search. The decoder computes $g(W^{-1}(\cdot))$ on the two words, putting the zero first. This saves one bit on each of at least $8A-H_0-A/4>7A$ pairs. There is no multiplicative loss from trying orders and no rejection sampling of preimages of $g$.
5. For claim 2, send the raw image for errors. For other survivors send $P(x_i)$ with one bit of a fixed nonzero coordinate of $\lambda$ deleted. Recover it from $g(x_i)$ and the other bits, then apply $W$. This saves at least $16A-H_0-A/4$ bits.

Steps 4 and 5 are alternatives replacing the raw data of step 2, with the remainders at the end. Savings exceed the header, the error list and all additional indices by $\Omega(A)$. Branch bits and rounding are harmless. The decoder checks sizes, distinctness, ranks and any syntactic promises it needs, returning a fixed word on malformed descriptions. Only covering all failures is required. Pad to $L-1$ bits and ignore the unused suffix. The decoding time, including all shear evaluations, rank operations, index arithmetic and execution of $g$, is polynomial in $N,s$. Unrolling gives the promised uniform circuit. The same accounting would allow stretch $\Omega(A)$, and bounds the failure fraction in this restricted sampler by $2^{-\Omega(A)}$.

**Why this works.** A count alone would allow an exponential-time enumeration decoder. Here the equations recover the actual original bits. In particular, compressing a predetermined one-sided list by the unknown rank of a point in a level set of $g$ would have required an unjustified counting algorithm. Opposite labels eliminate that issue.

### 3.4 Distance and clean consequence

For nonconstant $h\in\mathcal A_k$, partition its two sides into $d$-flats using §1 and subdivision. On any one flat from each side, translate the two lists uniformly within the flats. If their error fractions under $g\circ P$ versus $h$ are $\epsilon_0,\epsilon_1$, the expected number of mistakes is $8A(\epsilon_0+\epsilon_1)>A/4$. Averaging the fractions over the partition on each side gives
$$
 |\{x:g(x)\ne h(Px)\}|
 >\frac1{32}\min(|h^{-1}(0)|,|h^{-1}(1)|).
$$
We used $P^{-1}=P$ to change variables. Consequently
$$
 T_{\rm clean}(P)\ge N+s+k=s+2N-1-d .
$$
For $s=N$ this is $3N-O(\log N)$, and $s=3N$ gives $5N-O(\log N)$. At $s=N^a$ it works for every fixed integer $a\ge2$. A direct MC program for the vector would give every scalar mask at no additional AND cost. In fact killing the last $N-1$ products in a nonzero mask gives $\mathrm{MC}(P)\ge s+N$ by integer rounding. If there are fewer than $N-1$ products, a mask kills all of them.

## 4. Canonical selection and the exact strength of a stronger P target

### 4.1 One minimum for every input of a given length

[Li, Theorem 1.1](https://arxiv.org/pdf/2310.17762#page=2) gives single-valued $\mathrm{FS}_2^p$ avoidance for stretch one at all lengths, improving the infinitely-often result with advice of Chen–Hirahara–Ren. It applies to $C_N$ directly. For the sharper input-oblivious form use [Korten–Pitassi's linear order theorem as stated in Lemma 3.1, and Theorems 3.3–3.4](https://eccc.weizmann.ac.il/report/2026/250/revision/2/download/#page=17). The displayed lemma assumes **doubling**. Here is the conversion so the difference in stretch causes no promise gap.

Put $u=L-1$. On $u$ bits iterate $C_N$ on the first $u$ bits, retaining previously emitted suffix bits, for $u$ steps. Apply the theorem to this $u$-to-$2u$ circuit. Its polynomial-time order comparator and minimum decoder supply a word $y$ outside the iterated image. Extend the order lexicographically, giving the original order first priority. For each candidate minimum string $m$, compute its decoded candidate $y_m$ and order a second field of witnesses for **backwards chains** from $y_m$. Put syntactically valid chains first, then prefer greater length, then break ties lexicographically with fixed padding. Each step replaces the first $u+1$ bits by some $C_N$-preimage, preserving the suffix. Checking such a chain is polynomial. The empty chain is valid. At the true minimum a longest chain has length below $u$. Its last word must start with a nonimage of $C_N$ or it extends. This gives one genuine total order with a polynomial comparator, independent of the permutation input, and a polynomial decoder.

From the minimum one obtains the *same* full key, then evaluates $P$ or $P^{-1}$ on any input. For a decision version use $2N$ bits $(x,\lambda)$ and return $\lambda\cdot P(x)$, handling odd lengths separately. A fixed coordinate alone needs $N$ bits. Comparing two proposed minima and evaluating on the smaller explicitly gives the symmetric verifier. Either side supplying the true minimum forces the right bit for every opposing string. Thus the bit languages are in $\mathrm{OMIN}=\mathrm{OL}_2^P\subseteq S_2^p$, in particular in $\Sigma_2^p\cap\Pi_2^p$. [Cai's containment as used in Li §1.1.3](https://arxiv.org/pdf/2310.17762#page=3) puts the bits in $\mathrm{ZPP}^{\mathrm{NP}}$. Apply this also to the bits of the minimum, with length-based padding, and use polynomially many zero-error calls to output the canonical key. The looser classes using a $\Sigma_2^p$ oracle or four alternations are unnecessary. No deterministic $\mathrm P^{\mathrm{NP}}$ upper bound is inferred.

This matches the second-level quantifier budget of Kannan and uses a more restrictive known class. [The historical summary in §1 and the almost-everywhere scalar construction of Theorem 3.3](https://eccc.weizmann.ac.il/report/2026/250/revision/2/download/) explain why this is not a new fixed-polynomial scalar class separation. The additional feature is the *same prescribed matching family*, local hardness of every parity, and separation from arbitrary nonlinear signals at the opposite end. Merely embedding a known hard truth table in a controlled toggle also gives a clean lower bound via MC, but its untouched coordinates are cheap common signals. No Miltersen–Vinodchandran–Watanabe simulation or unproved hierarchy collapse is needed.

### 4.2 What follows from each kind of selector

Here $\mathrm{Avoid}$ takes a circuit on $u$ bits with $u+1$ outputs and asks for a word outside the range. See [Korten](https://arxiv.org/abs/2106.00875), [Li §1.2](https://arxiv.org/pdf/2310.17762#page=3) and [the low-depth and general equivalences in ITCS 2026 §1.1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/LIPIcs.ITCS.2026.79/LIPIcs.ITCS.2026.79.pdf#page=5).

**Original global requirement.** A polynomial-time selector makes the first bit a P language requiring $>s$ ANDs eventually. Every charged binary Boolean gate has an affine part plus at most one product, so this also rules out charged size $\le s$. To exclude $O(N^a)$ use, for example, the selector at $N^{a+1}$. The resulting languages may differ with $a$. This does not separate P from P/poly. It gives a truth table outside the range of the padded program-to-table map, computable in $2^N\operatorname{poly}(N)$ time, polynomial in the table size, with polynomial-time random access. Equivalently the full labelled table supplies a disagreement for each small program. Its length is exponential in the selector's input. A small universal list of disagreements, a hard restriction to $O(\log N)$ inputs, and a solver for arbitrary Avoid in P do not follow from this reasoning.

**Strengthened requirement.** Fix even one $s=N^a$, $a\ge1$. An algorithm for §3 produces, by taking the first $d$ variable bits and padding by zeros, a table on $d=2a\log N+O(1)$ inputs of MC $>s$. Generation including all $2^d$ evaluations is polynomial in $N$. The same conclusion holds for a key passing §2.1 with canonically chosen first-coordinate leaves, using $h(x)=x_N$ and two adjacent $d$-flats in its opposite halves. Their union embeds in $d+1$ variables. For that screen choose the canonical free-coordinate order to vary the first $d$ bits first.

* A P algorithm would put a language of eventual circuit complexity $2^{\Omega(m)}$ in $\mathrm E$. For input length $m$ take $N=2^{\lfloor m/(3a)\rfloor}$, evaluate the restricted bit on at most $m$ variables, and ignore the rest. A small circuit on the padded length restricts back. The [Impagliazzo–Wigderson theorem](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/IW97/proc.pdf) then gives $\mathrm P=\mathrm{BPP}$.
* **Equivalence for $\mathrm{FP}^{\mathrm{NP}}$.** One direction is §3. Conversely, given an arbitrary Avoid circuit of description length $M$, first expand stretch one to doubling as above. For $N$ a sufficiently large fixed power of $M$ obtain the hard restricted table by the hypothesized selector. Build a complete binary expansion tree with the doubling circuit at each node, to height $d'$, the number of input bits of that table. A root of $u$ bits gives $2^{d'}$ leaves each of $u$ bits. Prescribe their first bits by the table and all other bits zero. If a root generated the prescribed leaves, hardwire it and follow just one address path using $O(d'(M^2+M))$ charged gates including multiplexing, strictly fewer than $s$ for a suitable power. This contradicts the table lower bound. From the leaves upwards use NP prefix queries to find any preimage for each pair of children. At the first failure the pair is a nonimage of the doubling circuit. Resolve it back through the stretch-one chain by the same NP search until failure. The tree and the number of queries are polynomial in $M$. Finitely many small instances can be handled exhaustively.
* Thus even an $\mathrm{FP}^{\mathrm{NP}}$ algorithm meeting the **local** target solves general Avoid in that class. This reduction needs only short-table hardness for one mask. In the forward direction §3 supplies the stronger result for all masks and simultaneously the two-end bound. I do not transfer this equivalence to the bare global selector.

## 5. The natural-proofs boundary

### 5.1 Scalar tables and the exponent audit

Let a test on $2^N$ truth bits take at most $2^{cN}$ time and accept a fraction at least $2^{-bN}$ under the uniform table law. Suppose it rejects every function of MC $\le s$. A keyed function distribution supported inside that budget gives acceptance zero. Querying the whole table distinguishes it with advantage at least $2^{-bN}$ in $2^{O_c(N)}$ time including address generation. The contradiction requires security at **that time and advantage**. This is the direct [Razborov–Rudich test](https://mit6875.github.io/PAPERS/natural_proofs.pdf). The same proof works for vector-valued random functions under the corresponding hypothesis. A property of a scalar tested only on the promise of being balanced calls for a comparable balanced law.

Write $\kappa$ for the security parameter. For example, suppose hardness up to time $2^{\kappa^\epsilon}$ with advantage at most $2^{-\kappa^\epsilon}$ and evaluator MC $O(\kappa^c)$ on padded inputs. Set $\kappa=\lceil N^\alpha\rceil$ with $\alpha\epsilon>1$. This covers the test but implies an $N^a$ contradiction only when the evaluator fits, for example $\alpha c<a$. For a doubling generator with cost $O(\kappa^c)$ per step, the GGM tree on $N$ bits costs $O(N\kappa^c)$, including branch selection for $c\ge1$, giving the familiar sufficient threshold $a>1+c/\epsilon$ after choosing $\alpha$ near $1/\epsilon$. Hybrid losses exponential in $O(N)$ fit the strict slack. Compare [the quantitative formulation in §1.1.1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol392-approx-random2026/html/LIPIcs.APPROX-RANDOM.2026.60/LIPIcs.APPROX-RANDOM.2026.60.html).

Polynomial-size, even $\mathrm{NC}^1$, by itself does **not** assert MC $\le N^2$ after this rescaling. Nor does ordinary PPT security suffice. [Naor–Reingold](https://weizmann.esploro.exlibrisgroup.com/esploro/outputs/journalArticle/Number-theoretic-constructions-of-efficient-pseudo-random-functions/993263043203596) has polynomial-size evaluation with key preprocessing. [GGM](https://www.wisdom.weizmann.ac.il/~oded/X/ggm.pdf) has polynomial cost with a polynomial generator. [AES](https://csrc.nist.gov/pubs/fips/197/final) is a fixed 128-bit block permutation, not an asymptotic PRF premise. In [LowMC's three-bit substitution model](https://csrc.nist.gov/CSRC/media/Events/third-pqc-standardization-conference/documents/accepted-papers/takahashi-side-channel-protections-pqc2021.pdf), $m$ boxes for each of $R$ rounds give at most $3mR$ products for a fixed key, with affine layers free. Polynomially scaled parameters give polynomial MC. None of these cost statements establishes the required security hypothesis.

### 5.2 On permutations and involutions

A property restricted to permutations has vanishing density under uniform random maps. With $U=2^N$ that fraction is $U!/U^U=\exp(-\Theta(U))$. Even a large property under uniform permutations need not be large on a given involution class. A small PRF in place of a random *permutation* would use the wrong reference law. There is, however, a quantitative conditional barrier for these promises too.

Use [Morris, reverse Thorp shuffle, Theorem 8](https://arxiv.org/pdf/0912.2759#page=4). Each step is $(L,R)\mapsto(R+Z(L),L)$ with $R$ one bit and a fresh independent random Boolean table $Z$. After $O(N^3)$ steps the entire labelled permutation is within $1/4$ in total variation of uniform. Iterating $O_b(N)$ such blocks gives distance below $2^{-bN-2}$ by the pairwise contraction bound $1/2$ per block. Equivalently Morris's entropy estimate lets one enlarge the constant in $O_b(N^3)$ directly. Use $t=O_b(N^4)$ for the elementary bound.

Replace these tables one at a time by independent keyed bits. The evaluator and inverse each cost at most $t$ times the per-bit MC $c_N$, since rotations and XOR are free. To sample a uniform fixed-point-free involution from uniform $Q$, take $Q\tau Q^{-1}$. For exactly $j$ transpositions use the standard adjacent swap on the first $2j$ words only, costing an extra $O(N)$ products by binary comparison. Conjugation distributes uniformly on that class. This covers every even $j$, and mixtures by conditioning on a class of at least the average density. For a nonuniform reduction the chosen $j$ can be fixed per length. For a balanced scalar use the first bit of a uniform permutation. For an even permutation law one can instead run the unconditional permutation test accepting only even inputs, losing a factor of two in density and adjusting the mixing error.

For a test dense at $2^{-bN}$ on the specified class and excluding every implementation in budget, the real PRF endpoint has acceptance zero if $2t c_N+O(N)\le s$ for the conjugate. At the ideal endpoint acceptance is at least $3\cdot 2^{-bN}/4$. A hybrid distinguishes one table with advantage at least this gap divided by $t$. Other tables can be sampled and stored, or fixed nonuniformly, in $2^{O(N)}$ resources. For a clean-cost test one may implement a step by computing its control bit into scratch, toggling and uncomputing, with at most $2c_N$ Toffolis. Apply the same budget check with that factor. This is a sufficient conditional obstruction on the matching promise, with an explicit overhead. No claim of tightness of the exponent is needed.

### 5.3 Which proofs escape it

The $\mathrm{MC}>s$ property itself is large by counting. Enumerating all descriptions costs $2^{\Theta(s^2)}$ for the budgets here, outside polynomial time in table length. This is a statement about that algorithm, not a lower bound on all recognition algorithms. A Fourier norm, rank or moment test is covered exactly when its domain, time, density, soundness and the scaled cryptographic assumption all match. Enumerating all flats with both dimension and codimension proportional to $N$ already takes $2^{\Theta(N^2)}$ operations. A coordinate of a permutation is balanced, whereas the uniform scalar test law does not enforce that.

The polynomial keys describe at most $2^{\mathrm{poly}(N)}$ involutions, negligible even within perfect matchings since their number is $U!/(2^{U/2}(U/2)!)$. Being dense over these keys implies no largeness over tables. The compression test $K\notin\operatorname{Im}(C_N)$ is coNP in the key, with a canonical minimum witness whose minimality is also universally checked. Neither provides a P test of exact goodness. Even a deterministic selector would single out one object at each length. RR does not prohibit this. No automatic RR consequence follows for the linear-budget chart target.

## 6. Explicit balanced labels at constant Boolean degree

**Proposition.** Set $b=\lceil\log_2(64N^2)\rceil$, $q=2^b$, $M=N-b$. There is a deterministic polynomial-time $f$ from $M$ to $b$ bits, of coordinate degree at most $D=65536$, such that for every affine $F$ of dimension at least $.21N$ and each label $\lambda$,
$$
 \Pr_{(u,y)\in F}[y+f(u)=\lambda]=q^{-1}\pm 2^{-\Omega(N)} .
$$
The constant is deliberately large. No practical crossover is asserted.

The entropy guarantees in [Li's polylogarithmic-entropy construction](https://eccc.weizmann.ac.il/report/2015/121/) or [Li–Zhong's small-entropy result](https://arxiv.org/abs/2404.17013) alone do not certify low degree. Instead use the block polynomial structure of [Ben-Sasson–Kopparty §7](https://www.math.toronto.edu/swastik/affine-disperser.pdf#page=32) with a mixed differencing argument and [Bourgain's multilinear bound, Theorem B](https://www.ias.edu/sites/default/files/math/avi/Bourgain_expon2.pdf#page=1). The disperser conclusion alone would be insufficient for counting a polynomial number of colors. Here are the parameters and proof.

### 6.1 Construction

Use $R=1024$ blocks, $t=64$, and a prime $p$ between $\lceil M/R\rceil$ and $2\lceil M/R\rceil$ by Bertrand, found by trial division. Pad with zeros to $Rp$ bits. Work in $E=\mathbb F_{2^p}$ in a fixed polynomial basis, constructed uniformly by [Shoup's deterministic algorithm for fixed characteristic](https://www.shoup.net/papers/detirred.pdf). Write $x_1,\ldots,x_R$ for the block elements and $D_i=R+1-i$. Project onto the first $b$ bits of
$$
 B(x)=\sum_{|J|=t}\prod_{j\in J} x_j^{2^{D_j}-1}.
$$
Use the elementary symmetric polynomial recurrence to evaluate $B$. Frobenius powers are binary-linear, so each powered block has degree at most $D_j$. Each output bit has degree at most $tR$. Every nonzero projected character is $(-1)^{\operatorname{Tr}(\mu B)}$ for some $\mu\ne0$ by nondegeneracy of the trace pairing.

A uniform point of $F$ projects onto a uniform affine $u$-space of dimension at least $.21N-b$. Given $u$, the $y$-fiber is an affine-linear section plus a fixed linear kernel. A nontrivial character of the label either vanishes in expectation on the kernel or contributes an additional affine phase in $u$. It thus suffices to bound the bias with **any affine phase added**.

### 6.2 Isolating one term without a bias loss depending on $N$

Parametrize the projected affine space in its padded coordinates as
$$
 x_i=c_i+z_i+\sum_{j<i}L_{ij}(z_j)
$$
with independent uniform $z_i$ on binary linear subspaces $Y_i\le E$. This follows by successively splitting the kernels of earlier block projections. Their dimensions sum to at least $.21N-b$. There are at least $t$ indices with $\dim Y_i\ge .04p$. Otherwise the sum is at most $(63+.04R)p$, eventually less than $.21N-b$ because $p\le2M/R+2$. Select $t$ of them as $I$.

Difference $D_i$ times along independent uniform directions of $Y_i$ for each $i\in I$ in these **parameter** coordinates. With $m=\sum_{i\in I} D_i$, repeated Cauchy–Schwarz bounds the original absolute bias raised to $2^m$ by the average sign of the mixed difference. At each step, average over the cosets of the current direction space, square, and express the two copies by their difference. Already chosen increments can be included in the outer average. The affine phase disappears.

For clarity, weight a demanded difference in coordinate $i$ by $1/D_i$. In the summand $J$, block $j$ supplies $D_j$ affine factors. Each can absorb at most one difference, and only for $i\le j$, hence of weight at most $1/D_j$. One way to see the assignment is to introduce a separate binary inclusion variable for each increment. Summing over inclusion vectors extracts the coefficient containing all those variables. A surviving monomial must pay total weight $t$. The available weight is at most $|J|=t$. Equality requires every factor to pay in its own coordinate, with none wasted, since the $D_i$ strictly decrease. Thus $J=I$ uniquely. This gives a short alternative to the power-sum isolation in the cited §7.

The mixed difference is exactly
$$
 \operatorname{Tr}\left(\mu\prod_{i\in I}
 \det\left(h_{i,j}^{2^\ell}\right)_{1\le j\le D_i,\ 0\le\ell<D_i}\right).
$$
Indeed the sum over all assignments within each block is the permanent, equal to the determinant in characteristic two. Each determinant is over a disjoint set of uniform increments.

### 6.3 Quantitative bias

Condition on the first $D_i-1$ increments for each $i$. Except with probability at most $\sum_i 2^{D_i-\dim Y_i}=2^{-\Omega(p)}$, each list is binary independent. Then the determinant as a function of the last increment is binary-linear with exactly their span as kernel. For instance the square Moore matrix on an independent list is nonsingular since a nonzero linearized polynomial of degree at most $2^{D_i-1}$ cannot vanish on $2^{D_i}$ distinct elements. Thus the determinants are independent uniforms on sets of size at least $2^{.04p-R}>|E|^{.039}$ eventually.

Absorb $\mu$ into the first set. In Bourgain's Theorem B take $\delta=.03,\delta_2=.01$. The only proper subfield has two elements, so each required affine subfield intersection has size at most two. The product of the first two set sizes and the square roots of the remaining sizes exceeds $|E|^{.039(2+31)}>|E|^{1+.03}$. Hence the conditional sign average is $2^{-\Omega(p)}$ in absolute value. Add the exceptional probability and take the constant $2^m$-th root. This is still $2^{-\Omega(N)}$. Binary character inversion proves the proposition. It works for all sufficiently large widths despite padding. Multiplying the $b$ single-bit label tests costs at most $bD=O(\log N)$ in degree.

## 7. The exact chart problem and a separation of hypotheses

### 7.1 A sampler needing only bases

Set $B_M(w)=\sum_{j\le w}\binom Mj$. Take the least $w$ with $B_M(w)\ge2^{N-w}$, $r=w+bD$, and chart output budget $k_c=N-r-2$. With $h_2(\rho_0)=1-\rho_0$ on $(0,1/2)$, the binomial bounds
$$
 2^{M h_2(w/M)}/(M+1)\le B_M(w)\le 2^{M h_2(w/M)}
$$
on the increasing half and monotonicity give $w=\rho_0 N+O(\log N)$. In particular $r+1>.21N$ eventually. Label groups $H,S,E_0$ have sizes $q/4,q/2,q/4$. Keep exactly those words with label $\ell$ satisfying $\operatorname{wt}(A_\ell u)\le w$. Write $H,S,E_0$ also for their retained groups, and $X=S\cup E_0$.

The matrices can be linear with no translation. For a fixed $(r+1)$-flat and label let $Z$ be its projected labelled points. They are distinct because each label is a graph. By §6, $|Z|\ge 2^r/q$. Under a uniform $A\in\mathrm{GL}_M(2)$, zero hits automatically, and any two distinct nonzero points go to a uniformly ordered distinct pair of nonzero points. Thus in the absence of zero the mean number of hits is at least
$$
 \frac{2^r}{q}\frac{B_M(w)-1}{2^M-1}\ \ge\ 2^{bD-1}
$$
eventually. The indicators have nonpositive pair covariance, so the probability of no hits is at most the reciprocal mean. Sampling a uniform binary square matrix and replacing singular matrices by identity succeeds with probability at least $1/5$ eventually, since the invertible fraction exceeds $1/4$. The independent charts of either required group all fail with probability at most $(4/5)^{16N^2}<2^{-5N^2}$. Union over the two roles and at most $2^{N(N+1)}$ flats. Higher-dimensional flats contain one of the tested dimension.

Every label contributes exactly $B_M(w)$ points. Rank by label and rank of the support of $A_\ell u$ by weight then lexicographically, using binomial counts. Invert the matrix and set $y=\ell+f(u)$ to unrank. The degree-$\le w$ evaluation matrix on a Hamming ball is the subset incidence matrix in inclusion order, triangular with ones on the diagonal. Multiply each ball interpolant by its label indicator. Thus every retained point is isolated at degree $\le r$ on the union.

To recall the clean implication, enumerate $H=(y_0,\ldots,y_{m-1})$, assign $m-1$ distinct centers $x_i\in S$ to $y_i$ for $i>0$ and list the remaining $X$ as $B'$. Cycle $B',y_0,x_1,y_1,\ldots,x_{m-1},y_{m-1}$. For even length split off the last pair as a separate cycle, making the permutation even. Outside the list use identity. Both directions are computed by rank and unrank, paying polynomial time including all matrix generation or advice access.

For $g=h\circ P$ with budgets $N-r-2,k_c$, all degree-$\le r$ moments of both $g$ and $h$ vanish by degree. Subtract, and use the interpolants on $X$ vanishing on $H$. Every outgoing $X$ edge preserves $h$. The unassigned list and $y_0$ have one value, including all $E_0$. The constant flat through any assigned center hits $E_0$, so that center and its $H$ successor also have this value. Hitting by $H$ propagates to every point. Section 1 yields
$$
 T_{\rm clean}\ge 3N-2r-4=(3-2\rho_0)N-O(\log N).
$$
This first sampler uses $O(N^4)$ bits of advice for the matrices. The eventual rate is about $2.5458156$. Deterministic P evaluation with the key is distinct from deterministic P generation of all the bases.

### 7.1.1 Two field coefficients per label suffice, with deterministic rank repair

There is a more structured target with $O(N^3)$ advice bits. Use a fixed polynomial basis of $\mathbb F_{2^M}$ and sample just $\alpha,\beta$ uniformly and independently per label. Start with the binary-linear map
$$
 L_{\alpha,\beta}(u)=\alpha u+\beta u^2.
$$
Two distinct nonzero inputs $u,v$ give independent uniform images since the determinant is $uv(u+v)\ne0$. Except for $(0,0)$ the kernel has dimension at most one by the quadratic root bound. For a one-dimensional kernel spanned by $a$, choose the first input coordinate $i$ with $a_i=1$ and the first unit vector $e_j$ outside the image. Replace $L(u)$ by $L(u)+u_i e_j$. A zero of this new map has $u_i=0$ by projection modulo the image, hence $u=0$. This gives an invertible linear chart changing at most **one output bit** on every word. Keep invertible maps unchanged. Use identity for $(0,0)$.

Apply the second moment test to the raw map at radius $w-1$. For $w/M\to\rho_0$ the smaller ball has at least a fixed positive fraction of the larger ball, by the ratio of consecutive layers. Thus the mean on $Z$ without zero is $\Omega(2^{bD})$ and the chance of missing after repair is at most the reciprocal raw mean plus $2^{-2M}$. Zero still hits automatically. The union proof and the interpolation radius $w$ are unchanged. Fixing a deterministic list of these coefficient pairs that solves (J) is therefore a sufficient target. The raw radius-$w-1$ version with nonzero coefficient pairs would also suffice. This reduction keeps the actual charts in $\mathrm{GL}_M(2)$.

### 7.2 A necessary and sufficient joint covering condition for this construction

For either required group $G$, for **every** full-row-rank binary matrix $[C\ D']$ with $N-r-1$ rows require
$$
 \bigcup_{\ell\in G}
 \{C A_\ell^{-1} z + D'(\ell+f(A_\ell^{-1}z)):\ \operatorname{wt}(z)\le w\}
 =\mathbb F_2^{N-r-1}. \tag{J}
$$
Here $C$ has $M$ columns. The condition follows exactly by writing a flat as a syndrome equation, so solving (J) for the explicit §6 labels would finish this stronger global hitting contract. Taking $D'=0$ leaves the unlabelled coding problem with a common syndrome and a choice of bases. Taking general $D'$ forces the same chart to supply the correct graph label. Ordinary seeded rank extraction permits the full seed domain in the source coordinates, whereas (J) has the weight constraint and a nonlinear offset. A union of subspaces of dimension $>w$ cannot sit inside a single radius-$w$ ball, since a subspace projects onto all words on an information set. I have no deterministic P construction solving (J).

The predicate for given matrices has a $\forall(C,D',\text{syndrome},G)\exists(\ell,z)$ polynomial verifier. Thus exact checking is in $\Pi_2^p$. The elementary bounded-key selection bounds of §2 before the screen apply, with no known counterpart here of the matching compression proof.

### 7.3 A counterexample even at the limiting rate

Separate balance and unlabelled covering do not suffice. This holds even when the labels have degree $O(\log N)$ and both chart groups cover every projected flat. The following example adjusts the logarithmic slack in the radius. It is a counterexample to the separate hypotheses at the same leading rate, not a counterexample to §6's particular polynomial at §7.1's radius.

Keep $b,q,M$, put $m=N^8$, $d_0=\lceil\log_2 m\rceil$ and choose the smallest $w$ with
$$
 B_M(w)\ge 2^{N-r+8},\qquad r=w+bd_0.
$$
Again $r=\rho_0 N+O(\log^2 N)$, and the minimality and successive binomial ratio give $B_M(w)=O(2^{N-r})$. For any projected flat of dimension at least $r+1-b$ the expected hits under a uniform invertible matrix, unless zero already hits, are at least $2^8$ eventually. Pair covariance and the union bound as above give simultaneous unlabelled hitting in both groups with probability tending to one.

Fix a linear $(r+1)$-space $U$ of $u$-words and $F_*=U\times\{0\}$. The expected size of
$$
 Z_*=U\cap\bigcup_\ell A_\ell^{-1}B_M(w)
$$
is at most $1+q(2^{r+1}-1)(B_M(w)-1)/(2^M-1)=O(q^2)$, writing the ball itself by the same notation. By Markov we can fix matrices attaining the unlabelled coverage with $|Z_*|=O(N^4)$.

Use a random degree-below-$m$ field polynomial at injected points, projected to $b$ bits as in the referee report. Its Boolean degree is at most $d_0$ by binary expansion of exponents. Condition on $f(u)=\ell_*$ for all $u\in Z_*$ with a fixed $S$ label $\ell_*$. Vandermonde independence leaves $m-|Z_*|$-wise independence elsewhere. For any large flat and label the remaining membership indicators are independent up to that order, with expected sum $\mu=|F|/q\pm O(N^4)$. The discarded points contribute at most $|Z_*|$ for a given label. For even $h=2N^2$ the centered $h$-th moment is at most $h^h\max(1,\mu)^{h/2}$ up to a factor $h$ by grouping equal indices. A singleton has mean zero and every remaining distinct Bernoulli index contributes at most its mean in absolute moment. Thus a deviation of $\mu/4$ costs $2^{-\Omega(N^3)}$ for dimension at least $.21N$. A union bound fixes a balanced graph family on **all** such flats. Yet on $F_*$ every possible ball hit has the forbidden label $\ell_*$. Both required groups fail (J).

### 7.4 Asymptotic rejection tests for structured bases

For any direction space $V$ and chart, the fraction of translates of $V$ hit is exactly
$$
 \frac{|B_M(w)+A_\ell V|}{2^M}.
$$
This follows by uniform translation, and also works with affine offsets. If the sum of these fractions over a group is below one, a common translate misses every chart even before assigning labels. More generally, if every $A_\ell V$ has a subspace of codimension $\le t$ supported on $\le a$ coordinates, each fraction is at most
$$
 2^t B_{M-a}(w)/2^{M-a}.
$$
Split into cosets of the supported subspace and project away those coordinates. At $w/M\to\rho_0$, $a/M<1-2\rho_0$ by a fixed margin and $t=o(M)$, polynomially many such charts fail. Take $\dim V=r+1$ and append $y=0$.

This rejects arbitrary coordinate permutations, Frobenius in a common normal basis, and even sublinear-rank perturbations of those families (intersect $V$ with each perturbation kernel). It also rejects a consecutive window of multiplication-by-$X$ shifts in a polynomial basis of span at most $M-r-1$ in exponent difference. Pre-shift $V$ so the first image uses the lowest $r+1$ powers. Every later image in that window still uses $r+1$ coordinate positions before modular reduction. A full multiplicative orbit, with exponentially many charts, trivially maps each nonzero word to weight one. The intermediate polynomial-length orbits, general dense Cauchy maps and general bases are not settled by this test.

The referee's §8.1 prefix obstruction is a separate one. For prefix fraction $1-p$ and grade allowance $\alpha$, the logarithm of the number of admissible words per bit is bounded by the maximum of
$$
 (1-p)h_2(x/(1-p))+p h_2((\rho-x)/p)
$$
over allowed splits $x\le\alpha$ on the increasing branches (cap either entropy at one past its midpoint). The prefix count follows from independent evaluation rows and tensor multiplication. The random flat through a center contains another specified word with probability $2^{-pN+o(N)}$. Subexponentially many prefix choices cannot pay a fixed entropy deficit. At $h_2(\rho)=p$ strict concavity forces the proportional split $x=(1-p)\rho$ in the limit. Global bases do not force a cheap prefix, which is why they evade precisely that obstruction.

## 8. Escaping the identity term

### 8.1 A dimension bound for arbitrary universally cancelled baselines

Write $D_a=\sum_{i\le a}\binom Ni$ with the natural truncations. Suppose a fixed reference permutation $B$ is subtracted, and each test $f$ annihilates every $s_0=N-r-2$ forward signal and every $h\circ B$ for $h\in\mathcal A_{k_c}$. The tests may be selected by arbitrary algebraic means. Their span lies in
$$
 \mathrm{RM}(r,N)\cap\{v\circ B:v\in\mathrm{RM}(N-k_c-2,N)\}.
$$
Indeed the span of $\mathcal A_t$ is $\mathrm{RM}(t+1,N)$ by monomials and degree. Its binary pairing annihilator is $\mathrm{RM}(N-t-2,N)$ by degree and complementary dimensions. Changing variables by $B$ gives the other factor.

In particular even if one cancels the baseline only **after** taking linear combinations of tests, the subspace of rows that actually cancels both sides has dimension at most $\min(D_r,D_{N-k_c-2})$. Suppose it must interpolate $X$ independently with $|X|\ge |H|-1$, and $H$ must hit every codimension-$(k_c+1)$ flat. Coordinate fibers give
$$
 2^{k_c+1}-1\le |X|\le \min(D_r,D_{N-k_c-2}).
$$
For limiting $p=k_c/N$, $\rho=r/N$, this requires $p\le h_2(\min(\rho,1-p,1/2))$. In particular $p\le1-\rho_0$. For fixed $p$ the best $\rho$ is at least $h_2^{-1}(p)$ on the lower branch. The gain $p-h_2^{-1}(p)$ increases up to this permitted endpoint because $h_2'(\rho_0)>1$. The certificate is bounded by $(3-2\rho_0+o(1))N$. Thus even a nonlinear baseline chosen to cancel by some other common linear identity cannot attain the relaxed $2+\log_2(3/2)$ optimum here.

This argument specifically needs uniform cancellation and independent interpolation. With $r+k_c+1\ge N$, the identity summand really can be one. Take complementary monomials of degrees $r,N-r$, the latter costing $N-r-1\le k_c$. Their product sums to one. The whole-matching calculation of 17A §7 retains that summand as a shift of a character. It has no such interpolation obligation.

### 8.2 A transport obstruction for inversion, Gold powers and guarded layers

For any permutation carrying an affine $m$-flat onto another affine $m$-flat, the two indicators are common at costs $N-m-1$ on both ends. The input indicator annihilates every row of degree less than $m$ by summing on the flat. This obstructs more than attempts to prove a derivative bound by character sums.

**Subfield-line test.** Let $m\mid N$, $0<m<N$, $K=\mathbb F_{2^m}\subset L=\mathbb F_{2^N}$. Every power permutation $M(x)=x^e$ fixing zero carries $aK$ onto $a^eK$ for $a\ne0$. This includes inversion (with zero fixed) and cubing at odd $N$. Cubing there is APN since the derivative in direction $a\ne0$ has linear part $ax^2+a^2x$ with kernel $\{0,a\}$. Thus APN behavior is compatible with this failure. Invertible affine input and output wrappers preserve the flat pair. Inversion alone is odd for $N\ge2$ since it has $2^{N-1}-1$ transpositions. Removing one transposition outside $K$ repairs parity and preserves this obstruction.

More strongly, let $D$ be a permutation fixing pointwise a binary linear space $V$ of codimension $c$ in arbitrary coordinates. If $cm<N$, then $V$ contains some full $aK$. For a basis $\beta_j$ of $K$, imposing $a\beta_j\in V$ costs at most $cm$ binary homogeneous equations on $a$. Choose a nonzero solution. It follows that $M^{-1} D M$ fixes the entire $m$-flat $M^{-1}(aK)$ pointwise. In particular this conjugate is an even involution whenever $D$ is. Likewise for $D M$ or $M D$ we get a transported flat. An affine fixed flat works upon centering the power map's output origin inside it. The same argument handles extra linear mixing by taking the inverse linear image of $V$.

For the actual tripled headers in [17D §1.3](/home/futurepaul/dev/bitcoinmath-wt-seam17d/rhofloor/sketches/blueprints/seam_17d_cross_track_locksmith/SEAM_REPORT.md), impose unequal first and second bits in **two distinct triples**. This codimension-two affine flat is outside every radius-one guard, independently of the directional function. Translate the layer so the origin lies on this flat. On lengths $N=3m$, **any** such centered layer conjugated by inversion, or by a permutation power with an arbitrary binary basis, has a common indicator of cost $2m-1$ in both directions. For odd multiples of three this includes Gold cubing. It defeats the cubic budget and also the interpolation budgets with both sides near $.773N$. The centering assumption matters and the statement does not cover every choice of origin. For an arbitrary nonlinear conjugator there is no reason for the preimage of $aK$ to be affine.

A Feistel shear $(a,b)\mapsto(a+\phi(b),b)$ with $\phi(0)=0$ preserves the subspace $b=0$. Align that subspace with $K$ when $N=2m$. Inversion, these shears and a guarded layer avoiding that subspace all preserve $K$ under composition. Even if the shear predicate has very large MC, the common indicator costs $m-1$. More generally a shear preserving the two header parity checks used above and fixing their common kernel pointwise may be included in the centered layer. An unrelated sequence of dense shears is outside this test.

### 8.3 Why the two directional charges do not simply add

[Braulov et al., Theorem 1.1](https://arxiv.org/abs/2612.22834) and [Li–Zhong](https://arxiv.org/abs/2404.17013) supply the scalar $1.5m-O(\log m)$ bound used in 17D. In the prefix proof, linearize $m-k_D$ products through two points. Each step fixes an unchanged operand or the XOR of the changing operands. The contributions of this prefix to the two operands of each of $u$ remaining products form $2u$ bits. If $2u<m$, choose two colliding points before linearizing. On the resulting flat all these contributions are invariant along the joining direction. Induction makes the suffix products invariant and the final affine contribution has constant derivative. The contradiction uses the directional disperser threshold $k_D$.

Once $2u\ge m$, the interface can include the full input. The counting argument gives no further forced collision. The last $N-1$ products can be removed in one output mask, giving the 17D rate from $m=N-O(\log N)$. The unused-header indicator there already breaks positive two-end budgets of order $N$ even while **every** mask is expensive. A directional proof for the inverse is a second lower bound on the same history. It cannot be summed without a disjointness argument. The line test explains why several natural attempts to remove that invariant fail as well. I do not have a P construction past $2.5N$, an unconditional upper bound on the true cost of those examples, or a universal obstruction to the $3N$ target.

## 9. Finite audit and exit ledger

Run [the probe](probe_seam18d.py) from this directory.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -W error -B probe_seam18d.py)
~~~

The tests are exact. SHAKE produces reproducible small coefficient strings, with no statistical inference. Tiny parameters exercise the decoding identities without claiming positive total compression at those sizes.

* All 105 perfect matchings on eight points and 196 ordered nonconstant affine program pairs give 798 true equalities. In 126 further cases both sample tests accept equality on their lists only. Thus rejecting every sample equality can discard keys that pass the corresponding exact comparison.
* For all 4,096 two-to-three-bit generators the doubling test checks 52,480 nonimages. The longest backwards chains have length zero in 38,416 cases and one in 14,064.
* At 1,400 polynomial keys on eight and nine bits the decoder recovers all coefficient strings, including every cutoff of the collision list. Three cases never obtain a perfect preliminary update. The last stage has 929 collisions against old left halves and 215 against other new halves. There are 187 unordered-pair savings and 1,567 single-bit recoveries. All unordered pairs through width nine round-trip. The independent budget checks use 65 widths/exponents.
* All 256 raw two-coefficient charts over $\mathbb F_{16}$ have the pairwise uniformity required in §7.1.1. The 225 rank-three maps all repair to permutations with one coordinate change at most. There are 30 full rank maps and one zero map.
* The degree-isolation test checks 66,178 pairs of index sets and 192 triangular mixed derivatives. A four-label six-data-bit example has degree-six evaluation rank 88 on 88 retained words. Exact integer inequalities bracket $\rho_0$ between $.22709$ and $.22710$.
* For even repaired inversion at widths 6, 8 and 10, the invariant has degree 3, 4 and 5 respectively. All 16 toy guard predicates survive the inversion and cubic shear test with the same protected subfield. Among all 43,435 codimension-two linear spaces in nine bits, 42,924 contain one $\mathbb F_8$ line and 511 contain nine. Both cubing and inversion permute the 73 lines.

For the unlabelled chart probe the domain is the six-cube, testing all 10,416 affine planes. Required radius is the worst over planes of the best weight over words and charts. The field polynomial is $X^6+X+1$, with $X$ primitive. Cauchy and BCH use $\mathbb F_8$ modulo $X^3+X+1$.

| Family | Charts | Misses at radius 2 | Required radius |
|---|---:|---:|---:|
| Cyclic coordinate permutations | 6 | 1855 | 4 |
| Frobenius in the stated polynomial basis | 6 | 2 | 3 |
| Consecutive LFSR powers | 6 | 259 | 3 |
| Consecutive LFSR powers | 36 | 0 | 2 |
| Full LFSR orbit | 63 | 0 | 1 |
| All six-dimensional power bases | 54 | 0 | 1 |
| Rotated binary subset zeta transform | 6 | 15 | 3 |
| Punctured BCH columns $(x,x^3)$ | 7 | 33 | 3 |
| Two-symbol Cauchy maps | 15 | 0 | 2 |

The first two Cauchy maps meet the plane $(1,5,17,21)$ at 21 and 17 respectively. The low bit of $x^3$ gives labels $(1,0,0,1)$, so neither map hits its own label. Finite successes at large orbit fractions do not imply the asymptotic chart property.

| Ledger item | Exit finding |
|---|---|
| Upstream | The selected $Q$ and orientation are legal 17A coefficients. The two directions use a single minimum. The graph sampler uses a different even permutation |
| Downstream | The matching has robust separation and local mask hardness. The chart proof requires exactly (J) for its two full hitting groups. The conclusions are independent |
| Composed budget | $s+2N-1-d$ clean in the canonical class, $(3-2\rho_0)N-O(\log N)$ with random bases, existing $2.5N-O(\log N)$ in P from 17D |
| Adversaries | Collision records, wrong labels, reference-law mismatch, and transported lines are accounted for. Deterministic P selection, explicit joint chart coverage and unrestricted nonlinear composition remain unresolved |
