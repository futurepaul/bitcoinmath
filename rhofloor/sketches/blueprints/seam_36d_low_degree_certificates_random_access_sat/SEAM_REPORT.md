# Seam 36D · Transition certificates for random-access SAT

Stage 1, base `8e930a5776e0155a9e57bab58bb0bee205bf45de`. The starting result is Seam 35D, *Oracle storage, polynomial constraints and input access in SAT*, §§1.2, 2.2 and 5, read in its sibling checkout. The [standalone probe](probe_seam36d.py) checks finite cases. All logarithms are binary unless indicated. No priority claim.

## Answer

**A universal sublinear exact extraction fails, even on dense transitions.** A three-state permutation stream gives the sharp order of the obstruction for both exact support and probabilistic degree, on every bit restriction with many live bits. A total one-bit deterministic stream admits a substantially better extraction. This distinction persists when the controller can choose the address separately at every vertex. A universal extraction for arbitrary transitions and a theorem specific to computations deciding SAT have different quantifiers. The latter remains open here.

| Result | Scope |
|---|---|
| Every nonempty UNSAT support on the original packed family has degree at least $(1/4-o(1))D$. Yet even the **whole** fixed-history predicate has one-sided probabilistic degree at most $kn\lfloor M^{1/8}\rfloor$ at error $2^{-k}$. | §§1–2. A uniform linear approximate analogue of 35D (15) fails on the actual target. |
| $(q+e(S+g+r+1))2^a+b=\Omega(T)$ for exact verification | §3, original family with $q$ history bits. Adaptive tests for membership in codimension-$a$ affine spaces, at most $r$ hits per epoch, $g$ local description bits, total terminal degree $b$. Includes last-reset scans with no log-length factor. |
| On $m$ live bits a single residue modulo three costs at least $\lceil m/2\rceil$ for every nonempty exact support and $\Theta(\min(m,\sqrt{mk}))$ for error $2^{-k}$, $k\ge2$, asymptotically in $m$. | §§4–5. An elementary relative-error rank bound also applies to sparse, incomplete certificates. |
| $e((S+g+1)d^2+bd)=\Omega(T)$ | §6. Each fixed transition is a union of $2^g$ terms. Each term can require arbitrarily many equations of degree $d\ge1$ and a terminal support of degree $b$ **per epoch** on the direct residue test. Arbitrary overlap and local nondeterminism. The modulo-six version admits a choice of prime per record from a fixed finite set. |
| $e(S+g+1)=\Omega(T/4^d)$ for bounded-error decisions with disjoint records and degree-$d$ equations | §7. A signed expansion version allows cancellation. §8 gives separate matrix bounds with no disjointness, including nondeterministic two-state updates. |
| At width two, exact nondeterministic SAT and UNSAT have length $2^{\Theta(T)}$. Randomized nondeterministic length is $2^{\Omega(\sqrt T)}$ at bounded error. | §8. Arbitrary vertex addresses, unrestricted local choices, no epoch restriction at this width. A distribution over total deterministic width-two BPs has at most exponentially small worst-case advantage at any length. See §8 for the terminal convention. |

Section 9 gives a solver transformation. Adding a linear-time prefix leaves all answers unchanged but forces degree at least $D/2$ for certificates fixing actual endpoints on **every** subdivision with epochs of length at most $T$. The obstruction disappears if equivalent states may first be merged.

Here $T$ counts all encoded bits, $t$ counts bit probes, $S$ counts persistent bits at a cut, and $e=\lceil t/L\rceil$ for fixed epochs of length at most $L$. Local memory also fits the machine space bound. With $L=T$, $S=O(T^{9/10})$, $g=O(S)$, zero terminal cost and constant equation degree, §§6–7 give $\Omega(T^{11/10})$ in their respective models. All bounds allow arbitrary input addresses. **These polynomial exponents require transition structure.** They do not give a new unrestricted RAM or branching program time bound at space $T^\delta$.

We work with nonuniform leveled Boolean branching programs. The randomized nondeterministic model first samples a BP independently of the input, then takes the existential path answer in that BP. A bounded-error claim requires that answer to be correct at every input with probability at least $2/3$. This quantifier order does not allow coins to depend on guesses. Polynomial supports and probabilistic degree use $\mathbb F_2$ unless a different field is specified. A degree bound on a random polynomial holds for each sample, and its error bound holds at each input separately. A bounded-word RAM simulation must count the probes needed to read the selected bits, include its full persistent configuration, and meet the same transition conditions. No conversion of an unrestricted word operation to an affine test is presumed.

## 1. Loop I · pay for supports, then try to compress the matrix

### The SAT input and a stronger exact constant

Recall the ingredients from 35D. Let $n$ be even, $M=2^n$, $D=Mn$, $G=2^{\lfloor n/1024\rfloor}$. The raw input $X$ consists of $M$ independent $n$-bit words. Word $i$ supplies $A(i)$ by strict majority. A public dictionary of forced variables has one value per possible name. Two implications equate each data wire to the variable **named** by its word. For CircuitSAT use constant gates and a projection from the named gate. Each encoded bit is constant or a copy of one raw bit. Binary gates can be enforced by excluding the four wrong triples in clauses of length at most three. Short clauses can repeat their last literal. Use fixed-width names of $n+O(1)$ bits, fixed record locations and ignored padding. The largest even $n$ with $C Mn\le T$ for a sufficiently large constant $C$ gives $D=\Theta(T)$ at every large length.

The public violation circuit uses $O(M)$ records by the batched existential lookup construction of 35D §2.2. We use these specific properties of that construction.

* Seeds of $h=O(G(n+1)^2)$ bits include the mixed circuits of at most $G$ gates with Boolean gates and calls to $A$ of arity at most $n$, shorter slices zero. A seed gives its first $H=2h$ row outputs. Set $h$ large enough for the gate lists. A history $u$ specifies a missing $H$-bit word $y_u$ and the information checking the canonical first failure. There are at most $2^q$ histories for $q=O(h^2)=o(D)$. Every $X$ has a valid history.
* More explicitly, pair consecutive labels in the left-first tree of 35D §1.2, with successive $2h$-bit integers as bottom pairs. At an internal node use the least preimage of its child pair, stopping on failure. More bottom pairs than seeds force a stop. Store its path of length $O(h)$, child pair and completed left sibling roots. One path down an earlier completed tree checks a wrong leaf or a smaller seed. Any seed for the failed pair is also a violation. Expanding stored roots recovers the earlier subtrees, so absence of violations implies that $y_u$ is missing. Syntax errors count as violations.
* Write $V_u(X)=1$ for validity, equivalently UNSAT of the violation circuit. A violation has a semantic witness using at most $J_0=\lfloor M^{1/8}\rfloor$ slice reads. Indeed at most $O(h)$ expansions each evaluate $H$ rows with $G$ slots plus a constant number of alternate evaluations per expansion. This is $O(hHG)=o(J_0)$. The lookup circuit checks guessed answers including repetitions. The small read count concerns the witness **before** compiling its checks into ordinary SAT.

For any nonzero multilinear polynomial $P$ supported on $V_u$, let $J$ index one top monomial. With the other bits fixed arbitrarily, the XOR over the $J$-cube is one. This follows by cancellation of terms missing a bit of $J$. Thus every prescription outside $J$ extends. A word with fewer than $n/2$ coordinates in $J$ can force either majority by such a prescription.

Suppose $\deg P\le(1/4-\eta)D$ for fixed $0<\eta<1/4$. At most $(1/2-2\eta)M$ words fail the preceding test. Write $\ell=\lceil\log H\rceil$. Independently choose an odd $p=O_\eta(n)$ uniform banks of $2^\ell$ words with replacement and an independent uniform XOR translation of each suffix. For each row the $p$ indicators of failure are independent, of mean at most $1/2-2\eta$. The probability that any row has at least half failures is at most $H\exp(-8\eta^2 p)$ by the bounded independent sum inequality. The collision probability for bank names is at most $\binom p2 2^\ell/M$. Choose the constant in $p$ large enough. Both costs sum to less than one eventually.

Use distinct successful banks. Set the undamaged words for each of the first $H$ rows to force its bit of $y_u$. Extend to $P=1$. The translated majority decoder, masked to zero past the prefix, uses $O_\eta(n)$ gates by shared literals and balanced binary addition. It is among the seeds, a contradiction. Taking every fixed $\eta$ proves
\[
                       \deg P\ \ge\ (1/4-o(1))D.                         \tag{1}
\]
Conversely at any valid point, fixing at most $n/2+1$ matching literals per word freezes the entire semantic slice, giving degree at most $(1/2+1/n)D$. The leading constant in (1) is not claimed optimal. The same support proof works over any field. Replace the fiber XOR by the alternating subset sum extracting the coefficient of the chosen top monomial.

### Attempt at a general extraction

Use a leveled BP of width at most $2^S$ with a free level clock. A vertex can choose any encoded bit. For fixed endpoints the transition predicate means that **some** local computation joins them. Include every persistent choice at cuts and pad halts. If one accepting run admits supporting polynomials through its point for all the transitions, their product has degree at most the sum, contains the point and suffices by concatenation. Equation (1) charges even this single product. For deterministic SAT swap the output. For nondeterministic UNSAT use soundness directly.

Matrix multiplication does allow cancellation. Over the Boolean ring a single step has entries of degree at most one, but products can attain the sum. With states dead and live, the live-to-live entry after $m$ tests for one is $\prod_i X_i$. Every nonempty support in this transition has degree $m$. Any partition into consecutive epochs has the same total price along the all-one input. An invertible change of state basis over constants cannot make every entry cheap since the original entry is a constant linear combination of them. In a nondeterministic diamond even two true paths can cancel modulo two. We return to this problem in §8.

## 2. Loop II · try probabilistic and real approximations on the very same test

For equations $Q_j=0$ with $\deg Q_j\le d$, take $k$ independent uniform binary linear combinations of the left sides, complement each result and multiply. This has degree $\le kd$, is identically one on the common zeros, and is one with probability $2^{-k}$ at each other input. The number of equations is immaterial. This is the Razborov–Smolensky random parity test.

It handles the streaming AND. It **also handles the original target**. Fix any semantic violation witness, including a proposed transcript of the adaptive reads. Check the transcript offline with its guessed answers. Discard impossible transcripts. Each remaining witness requires a conjunction of at most $J_0$ specified majority outputs. Its indicator has raw degree at most $nJ_0$ by interpolation on the words. Every real violation is represented and every matching transcript replays. Apply the preceding test to vanishing of **all** witness indicators. Consequently
\[
  \operatorname{pdeg}_{2^{-k}}(V_u)\le\min(D,knJ_0).
                                                                    \tag{2}
\]
This even gives perfect completeness and simultaneous substitution of any bit fixing. There is no size bound on these polynomials. At $k=o(M^{7/8})$ the degree is sublinear. In fact the explicit $O(hHG)$ count in §1 gives $O(knhHG)$, sublinear even for $k=O(T^\delta)$ at any fixed $\delta<1-3/1024$. If one changes the seed cap to $G=n^2$, the proof of (1) still works and this last upper bound is $k\,\mathrm{polylog}(T)$, sublinear at every fixed $\delta<1$. This last variation changes the interpreter. The same reasoning gives an exact description of $V_u$ by one conjunction of many low-degree equations. A claim excluding such conjunctions on the original family would be false.

For the opposite error direction, if random supports are never positive on an invalid input and have any positive completeness, one sample already contradicts (1) at low degree. There are only finitely many inputs. More quantitatively, if a degree-$b$ binary polynomial intersects even one violation term, the product has nonempty support of density at least $2^{-b-nJ_0}$ by the top monomial argument. Thus a nonzero candidate below (1) must leak at least this much uniform mass. Averaging a pointwise approximate polynomial does not provide an exact support.

Real approximation changes the counterexample. On $m$ bits the parity sign is a two-state stream. Its expectation against every real polynomial of degree $<m$ is zero, by averaging a missing variable in each monomial. Uniform error below one for the sign is impossible. More strongly any nonzero real multilinear polynomial supported on one parity class has degree at least $m/2$. In sign coordinates multiplication by full parity complements Fourier subsets and preserves that polynomial up to sign. Thus a Chebyshev improvement for AND cannot give a universal real extraction. In §5 the binary-field example survives even adversarial bit fixing.

## 3. Loop III · retain exactness by charging only independent constraints

The isolated AND transition need not be used on a typical input. A cover of **all** inputs by valid histories lets us select a run with small exact degree. The selection must pay for both the history and the choice of computation.

### A counting lemma for adaptive affine tests

For each fixed record allow an adaptive tree. At each node test membership in an affine subspace of codimension at most $a\ge1$ on the raw cube. The default outcome is nonmembership. The tree sees the membership answer. Along a successful path at most $R$ tests give membership. At the end it may require a further polynomial support of degree $\le b$ chosen by the path. The record is sound for its specified history. No size or depth bound beyond finiteness is needed. A union of tests can be implemented by trying them successively and stopping at the first hit.

Resolve each test on the current affine space. If impossible or forced, use its answer. Otherwise ask independent affine equations one by one until a mismatch or a hit, dropping implications. Under uniform input each fresh answer is fair conditional on the past. Code a match as one. The analyst can see the intermediate answers and track the resulting affine space even when the tree only sees the outcome. Each successful leaf with $j$ fresh queries yields an exact support of degree at most $j+b$ by multiplying the corresponding affine literals and terminal factor. Ignore empty leaves.

In any block of $4\cdot2^a$ fresh bits, a run of $a$ ones forces at least one hit in that block, even if the run starts midway through a test. Indeed at most $a$ fresh matches finish the current test. Pad the fair bits independently after stopping, and apply this observation only to complete blocks before stopping. A run occurs with probability at least $1/2$. In an unbounded fair stream the mean waiting time until the first run is $2^{a+1}-2$, obtained from the recurrence $E_i=1+(E_{i+1}+E_0)/2$ for $i<a$, $E_a=0$, with $i$ trailing matches. Apply Markov's inequality. For $m$ complete blocks and $Z$ blocks containing a run, independence gives $\mathbb E 2^{-Z}\le(3/4)^m$. Thus the mass of successful paths needing at least $j$ fresh answers is at most
\[
                     2^R(3/4)^{\lfloor j/(4\cdot2^a)\rfloor}.           \tag{3}
\]
This argument permits choices of the next affine tests depending arbitrarily on previous test outcomes.

If $2^K$ records cover the cube, one successful path therefore has an exact certificate of degree $b+O(2^a(K+R+1))$. For $K$ including the history bits this gives the direct 35D contradiction when the degree is small. To state the model without hiding a parameter, put $K=q+e(S+g)$ for a fixed clock, one end state per epoch and at most $g$ bits specifying a local alternative per epoch. The entry state is fixed by the previous epoch. Use $R=er$. We obtain
\[
                 b+2^a\big(q+e(S+g+r+1)\big)=\Omega(T).                \tag{4}
\]
Whenever $2^aq=o(T)$, including constant $a$, the history term drops out. For general $a$ the same bound without $q$ holds on the direct residue test of §4, using a cover of constant mass and its exact support lower bound. The history restriction on $a$ matters for the original family. A true nondeterministic choice inside a record must be resolved by the tree, by the stated description, or by the terminal polynomial. An unchecked guess does not qualify.

The exponential dependence on $a$ in the density-to-degree lemma is necessary. On $m$ disjoint blocks of $a$ independent bits require every block to be nonzero. Use zero hits. Density is $(1-2^{-a})^m$. Every monomial of a supported polynomial must touch every block by setting that block to zero. The minimum degree $m$ is attained by one matching literal per block. Its ratio to log inverse density is $\Theta(2^a)$.

### Unrestricted addresses inside a one-bit stream

Fix a start bit. A total deterministic two-state step sends the old bit $z$ to
\[
               f_0(X)+(f_0(X)+f_1(X))z ,
\]
where $f_0,f_1$ are constants or signed input literals at possibly different addresses. Even arbitrary affine functions work. Scan the steps in **reverse** looking for $f_0+f_1=0$. This affine hit resets the bit to $f_0$. Every later step adds its own $f_0$. If no hit occurs use the initial bit. At most one hit and one affine output check suffice. Arbitrarily many earlier resets cost nothing. One can also guess the final reset position, but that loses a log-length factor in the record count.

For example allow $O(S)$ such streams per epoch, interleaved or sequential, with arbitrary new programs selected by incoming state, level, local description and already resolved stream outputs. Charge an extra affine test for each output. The two possible bit addresses at every step are unrestricted. Other persistent information must be accounted for at the cuts. With $g=O(S+1)$, $b=0$ and $L=T$, (4) gives $t=\Omega(T^2/(S+1))$ for $S=o(T)$. This includes exact nondeterministic UNSAT and deterministic SAT. A full epoch of ANDs fits even if its rare transition has degree $T$. A data-dependent address outside the two fixed vertex choices needs its own justification.

**Attack on the extension to more states.** A three-cycle conditional on one literal has no reset. Even under the uniform distribution its output has three dense fibers. The next two sections show that selecting a favorable fiber, changing field coordinates, approximating the entry or leaving a carefully chosen subcube cannot yield the analogous general compression.

## 4. Loop IV · strengthen the target and measure leakage relative to support

### Two ordinary SAT tests

Keep the same raw $X$. Add two aligned public dictionaries returning the low and high bits of the Hamming weight of a word modulo three. Hardwire the high prefixes of names and repeat the same low name bits. Combine the two-bit residues by a fixed binary addition table modulo three, using $O(M)$ gates. Thus all raw pins remain projections, $D=\Theta(T)$, and the encoding is ordinary 3-CNF or CircuitSAT. Both of the following tests have a fixed public part once the indicated parameters are fixed.

1. In the **augmented history** test the public part names $u$ and $j\in\{0,1,2\}$. Add a violation if $|X|\ne j\bmod3$. UNSAT now means $V_u(X)=1$ and $|X|=j\bmod3$. Every $X$ has a valid augmented history. For fixed $j$, the union over the original histories is the whole residue class. Each nonempty support still pays (1).
2. In the **direct** test simply enforce that the total residue is $j$, or enforce its negation. Use the polarity giving the desired positive class for SAT or UNSAT. No guess about a history is needed. This is useful for randomized algorithms, since separate errors on exponentially many histories cannot just be ignored.

The new public checks are intentional. They give ordinary SAT tests on the full packed bit count. They do not disprove (2). The direct test by itself is particularly easy for an unrestricted solver on this promise.

### Relative-error rank lemma

Let $C_j=\{x\in\{0,1\}^m: |x|\equiv j\bmod3\}$. For any polynomial $P$ of degree at most $b$ over a characteristic-two field let $A=\{P\ne0\}$, $E=A\setminus C_j$ and $B_m(r)=\sum_{i=0}^r\binom mi$ (zero for $r<0$). Then
\[
             |E|\ \ge\ \operatorname{rank}(\mathrm{ev}_{A,\le r})
                  \ \ge\ |A|\,2^{-m} B_m(r),
       \qquad r=\lfloor(m-1)/2\rfloor-b.                              \tag{5}
\]
Here $\mathrm{ev}$ evaluates multilinear polynomials of the indicated degree. The statement allows arbitrary false negatives, including concentration of all true hits in one tiny part of a fiber.

Extend scalars to include $\omega$ satisfying $\omega^2+\omega+1=0$. Set $z_i=\omega^{x_i}$ and $Z=\prod_i z_i$. Both $z_i$ and $z_i^{-1}$ are invertible affine changes of the single Boolean coordinate as polynomial bases. In the $z$ basis, a polynomial $F$ of degree $s<m/2$ uses only subsets of size at most $s$. Expand it instead in inverse coordinates and multiply by $Z$. This produces only subsets of size at least $m-s$, by complementation. Thus $ZF=\omega^j F$ implies $F=0$. Multilinear reduction on the cube suffices throughout. In particular every nonempty exact support in a residue class costs at least $\lceil m/2\rceil$.

If $Q$ of degree at most $r$ vanishes on $E$, then $PQ$ is supported on $C_j$ and has degree $<m/2$, hence is zero. Consequently $Q$ vanishes on $A$. Evaluations on $E$ already determine evaluations on $A$, proving the first inequality. For the second, the weight-$\le r$ ball is an independent set of evaluation rows by triangular subset inclusion. Every XOR translate is independent too, since complementing variables preserves degree. Some translate meets $A$ in at least the average number of points. This proves (5), including for fields of rational functions. It is the support-sensitive form of the low and high monomial separation used in Smolensky's method.

In probability notation, throughout $0\le b\le m/4$,
\[
     \Pr[P\ne0,\ x\notin C_j]\ \ge\
            \Pr[P\ne0]\ 2^{-C_0(1+b^2/m)}                             \tag{6}
\]
for an absolute $C_0$, under uniform $x$. Indeed the largest fair binomial atom is $\Omega(1/\sqrt m)$ since a window of radius $\sqrt m$ around the center contains at least $3/4$ of the mass by variance. The atom $s$ steps below the lower central index has ratio to the central one
\[
   \prod_{i=1}^s \frac{\lfloor m/2\rfloor-i+1}{\lceil m/2\rceil+i}.
\]
For $s\le m/3$ its log is at least $-O((s^2+s)/m)$ by bounding each log reciprocal by $O(i/m)$. Sum the last $\lfloor\sqrt m\rfloor$ atoms through $r$ for large $m$. Enlarge the constant for smaller $m$ where $r\ge0$. We use (6) for $m\ge2$. The same bound holds after averaging over random $P$ of bounded degree.

## 5. Loop V · stress the bound on streams, restrictions and pointers

A width-three oblivious permutation BP starts at zero and adds each raw bit modulo three. Fixing **any** coordinates leaves a shifted residue on the live bits. The three densities are $1/3+O(2^{-m})$, by the complex cube-root filter and $|1+\exp(2\pi i/3)|=1$. Every nonempty exact support in every endpoint fiber costs $\ge\lceil m/2\rceil$. For an even number of bits the complementary-pair constraints $x_{2i-1}+x_{2i}=1$ attain $m/2$ on the corresponding residue. For odd length fix the remaining bit too. For any other residue, fixing at most four bits and pairing the rest gives $m/2+O(1)$ for large $m$. No sparse exceptional transition is needed. Partition the stream of distinct bits into arbitrary consecutive pieces. Product certificates for the separate specified endpoints pay at least half the total live length in summed degrees. Even the final output alone has the same obstruction.

As a pointer version, the current vertex $s\in\{0,1,2\}$ addresses cell $(i,s)$ and goes to $s+X_{i,s}$ modulo three. Identify all three bits in each row. Any entry approximator with pointwise error restricts to the same approximation for the counter, without degree increase. An exact cover restricts through each diagonal positive point. A second version uses just two conditional transpositions per row, first $(0\,1)$ then $(1\,2)$, each controlled by one bit. Identifying those two bits gives a conditional three-cycle. These identifications differ from arbitrary bit fixing. The uniform mass bound on the full cube of the pointer version does not follow from diagonal restriction.

### Sharp dependence on error

For error $2^{-k}$, $k\ge2$, a random polynomial computing the residue indicator has mean support density bounded below by a constant and false-positive density $\le2^{-k}$. Equation (6) implies degree $\Omega(\sqrt{mk})$ until saturation at $\Omega(m)$ for large $k$. In detail for $b\le m/4$ it gives $k\le C_0(1+b^2/m)+O(1)$. For bounded $k$ first take a sufficiently large constant number of independent samples and compute their majority exactly by multilinear interpolation. This costs a constant factor in degree and makes the error an arbitrarily small constant. For $b>m/4$ the saturated lower bound is automatic.

The matching upper bound is a case of Theorem 1.2 of Alman and Williams, *Probabilistic Polynomials and Hamming Nearest Neighbors* (FOCS 2015, arXiv 1507.05106). Here is an independent construction for this residue, also specifying the rounding test in the probe. Pad to a power of four $N<4m$ with zeros. Produce three output indicators jointly. At length $N$ and budget $k$, let $p$ be the least power of two with $p^2\ge8N(k+2)$. If $N\le p$, interpolate the exact answer. Otherwise do the following.

* Sample $N/4$ coordinates independently with replacement. Write $w$ for the full weight and $v$ for the sampled weight. Recurse for $v\bmod3$ at budget $k+1$.
* Compute $\Delta$, the centered representative in $[-p/2,p/2)$ of $w-4v\bmod p$. Each bit $i$ of a weight modulo $p$ is its elementary symmetric polynomial of order $2^i$ over the binary field. This follows by factoring $(1+t)^w$ according to the set bits of $w$. Interpolating **any** joint predicate of these two residues modulo $p$ costs at most $2(p-1)$ by summing the bit degrees. In particular compute each class of $\Delta\bmod3$.
* Combine the two triples according to $4v+\Delta\bmod3$, adding at most $2(p-1)$ to the recursive degree. The sampled-count inequality gives
\[
    \Pr[|w-4v|\ge p/2]\le2\exp(-p^2/(8N))\le 2^{-k-1}.
\]
Together with the conditional recursive error this is at most $2^{-k}$. The independent sum bound here and in §1 follows by applying the exponential moment inequality to each centered Bernoulli variable, whose log moment has second derivative at most $1/4$, and optimizing.

The degree sum is $O(\sum_{i\ge0}\sqrt{N(k+i+2)}/2^i)=O(\sqrt{mk})$. The exact degree never exceeds $m$. Thus
\[
           \operatorname{pdeg}_{2^{-k}}(1_{C_j})
                   =\Theta(\min\{m,\sqrt{mk}\}).                       \tag{7}
\]
For comparison every deterministic width-two entry in §3 has probabilistic degree $O(k+\log(L+1))$. Split by the last reset or no reset. Each of the at most $L+1$ cases is an affine conjunction, and they are disjoint. Hash each to error $2^{-k}/(L+1)$ and XOR. This proves a width-two versus width-three separation even for adaptive address choices at width two.

**What restrictions buy.** After fixing all but $m$ bits, exact degree still costs order $m$ and (7) still applies for each shifted output, uniformly in the pinned values. Fixing so many coordinates that this becomes cheap also reduces the residual degree target for the direct test. Pinning a whole word to a known majority can even erase its contribution to the original test. Equation (1) alone gives no lower bound on every restricted cube. A small-space theorem can still exploit special restrictions of computations deciding SAT.

### Attack by changing the field

One can compute a modulo-three count with a linear form over $\mathbb F_3$. Even its equality test costs only two there. But a **single six-state counter** survives any choice of field. Count the live bits modulo six, with an arbitrary starting residue left by the pins. Each specified endpoint forces both a parity and a residue modulo three. In characteristic two use (5) for the enclosing modulo-three class. In every other characteristic take $z_i=(-1)^{x_i}$ instead. These coordinates are invertible affine functions on the bit cube and are their own inverses. Multiplication by full parity complements subsets, giving the same exact separation and (5) for the enclosing parity class. Replacing the enclosing class by its subset only increases the error set in (5). Every modulo-six residue has density bounded below by a constant for large $m$, by the six-term complex roots-of-unity filter, since the five nonconstant factors have modulus $<1$ after normalization.

Thus a single stream forces the same linear exact lower bound over every field, even if the field is chosen after the restriction and endpoint. Pairing all but a constant number of bits again suffices for an exact support. The probabilistic lower bound of (7) also holds over each field with the usual requirement that outputs equal the Boolean bit with high probability. For bounded-error amplification over larger fields one must allow arbitrary outputs on a failed sample. Here is a direct way around that issue. For a constant number $s$ of samples, require that some strict majority subset have all values nonzero. Use a product on each such subset and sum the products with distinct formal indeterminates over a rational function extension. The result is nonzero precisely on a strict majority of nonzero samples. On the event that a majority are correct this tests the bit. Its degree is at most $s$ times the original degree, and (5) applies over the extension. The matching upper bound for this symmetric function follows from the all-fields theorem of Alman and Williams cited above.

For real **uniform** approximation the same stream costs $\Omega(m)$. Symmetrize a putative polynomial over coordinate permutations. A degree-$r$ monomial averages to $\binom wr/\binom mr$ on weight $w$, so this gives a real univariate polynomial of no higher degree. Error below $1/2$ forces its difference from $1/2$ to change sign across $\Omega(m)$ disjoint successive intervals. This also handles every fixed shift of the endpoint.

## 6. Loop VI · from approximate supports to a record bound

### One conjunction with a terminal support

Consider a record
\[
       A=\{P\ne0\}\cap\bigcap_\nu\{Q_\nu=0\}\subseteq C_j,\qquad
              \deg P\le b,\quad\deg Q_\nu\le d,\quad d\ge1
\]
on $D$ bits, with binary polynomials. The equations may be dependent, arbitrarily numerous and highly overlapping. Multiply $P$ by the random parity test of §2. The result has degree at most $b+kd$, is always nonzero on $A$, and has mean false-positive mass at most $2^{-k}$. From (5), writing $\mu$ for uniform measure,
\[
 \mu(A)\, 2^{-D} B_D\big(\lfloor(D-1)/2\rfloor-b-kd\big)\ \le\ 2^{-k}.
                                                                         \tag{8}
\]
In particular there are absolute constants $c,c'>0$ such that if $b\le cD/d$ and $D/d^2$ is sufficiently large, then
\[
                           \mu(A)\le 2^{-c'D/d^2}.                       \tag{9}
\]
Take $k=\lfloor cD/d^2\rfloor$ with $2c<1/4$ and $4 C_0 c^2<c/4$. Then the log inverse binomial fraction in (8) is at most $C_0+4C_0 c^2 D/d^2$. Taking $D/d^2$ large absorbs constants. The key is to choose the error **after** observing the scale of the degree. Using constant error in (8) would lose the exponential conclusion. At $d=1$ the complementary pairs in §5 show that an exponential loss in $D$ is possible. No optimal dependence on growing $d$ is asserted for (9).

### Consequence for unrestricted-address epochs

A union of at most $2^K$ sound records covering a constant fraction of the cube must satisfy
\[
                       bd+(K+1)d^2=\Omega(D).                           \tag{10}
\]
If $b$ is large this holds directly. Otherwise use (9) and sum over the records, or use the $+1$ term when $D/d^2$ is bounded. No ambiguity bound is required. A fractional version follows by summing (8) with nonnegative weights and replacing $2^K$ by total weight when weighted coverage has constant mean.

Allow each transition between fixed endpoints to be a union of at most $2^g$ terms of this form, of terminal degree $\le b_0$ and equation degree $\le d$. On a fixed sequence of endpoints and local indices, multiply the terminal factors and concatenate **all** equations. This pays $eb_0$ in degree and at most $e(S+g)$ record bits. On the direct test, soundness for each record follows from local replay. Thus for exact nondeterministic SAT or UNSAT, and deterministic decisions,
\[
                  e\big(b_0 d+(S+g+1)d^2\big)=\Omega(T).                \tag{11}
\]
For the augmented histories with fixed residue add $qd^2$ to the left, by ranging over the histories. This retains (11) for $qd^2=o(T)$. If the hypothesis is imposed only on one fixed history, (8) still applies to each record but completeness on a constant fraction cannot be assumed. Perfect soundness with constant completeness over coins works by averaging the sound covers. Exponentially small leakage can also be allowed. If one record leaks mass $\lambda$ outside $C_j$, replace $2^{-k}$ by $2^{-k}+\lambda$ in (8).

The terms can require a length-$T$ AND of quadratic checks, parity of products, or a test that **no** bad adaptive subcomputation with a short path exists. For the last example, enumerate possible bad transcripts of at most $d$ raw queries. Each gives a forbidden product of literals after checking its guessed addresses. The number of transcripts is free. These are semantic sufficient conditions. The BP still pays for performing its computation. In particular failure of the degree-$o(T)$ exact extraction for a single conjunction of literals poses no obstacle to (11).

With $L=T$, $S+g+1=O(T^\delta)$, $d=O(T^\alpha)$ and $b_0=O(T^\beta)$, put $\theta=\max(\delta+2\alpha,\beta+\alpha)$. For $\theta<1$ the time is $\Omega(T^{2-\theta})$, since $t>(e-1)L$ for positive time. Examples at $\delta=9/10$ with $b_0=0$ give exponents $11/10$ at constant $d$ and $27/25$ at $\alpha=1/100$. These gains include long conjunctions whose literal product has full degree. Conversely the single width-three residue transition on $L$ fresh bits itself requires $b_0d+(g+1)d^2=\Omega(L)$ by (10), irrespective of how its term menu is found.

### Recovering counters over other fields, even with a choice per record

Use the direct test with a weight residue modulo six. Three dictionary bits per word suffice, with a constant-size addition table. For any fixed prime $p$ the proof of (8) works for $\mathbb F_p$ equations by using $1-R^{p-1}$ for a uniform linear combination $R$ of the equations, independently $k$ times. A false conjunction survives with probability $p^{-k}$ and the cost is $k(p-1)d$. Use the preceding two-characteristic version of (5). Thus (10) and (11) hold with constants depending on $p$. They even hold if **each complete record** chooses a different prime from a fixed finite set, since (9) bounds the mass of the records separately. This requires a common field for the constraints within one record. No compatibility of different prime fields under multiplication has been assumed.

For instance a transition may impose arbitrarily many equalities of modulo-three counts of arbitrary input literals, or of sums of pairwise products, for free in the number of equations. A fixed three-state counting stream is included at degree one for its endpoint equation. The polynomial-exponent conclusion of (11) then applies with the same degree parameters using $p=3$. The six-state obstruction prevents this repair from extending to arbitrary constant-width streams. The signed-sum argument below is specifically binary.

## 7. Loop VII · randomized decisions, signed sums and overlap

Approximation of the union of records by independently accepting every plausible record creates false positives. Instead use complex correlation on the direct test when the acceptance **indicator** has a controlled signed expansion.

Let $\zeta=\exp(2\pi i/3)$ and $\chi(X)=\zeta^{|X|}$. The following is the Gowers norm argument of Viola and Wigderson, *Norms, XOR Lemmas, and Lower Bounds for Polynomials and Protocols*, Theory of Computing 4 (2008), article 7. For every binary polynomial $Q$ of degree at most $d$, put $k=d+1$. Then
\[
 \left|\mathbb E\chi(-1)^Q\right|
       \le (1-3/2^{k+1})^{D/2^k}
       \le \exp(-3D/(8\cdot4^d)).                                      \tag{12}
\]
For $f=\chi(-1)^Q$ the squared absolute mean equals the mean over a uniform shift of $\mathbb E_x f(x)\overline{f(x+h)}$. Repeat with independent shifts, squaring and using Cauchy–Schwarz to move the square inside the previous shift averages. After $k$ shifts the $2^k$-th power is bounded by the average of the alternating conjugate product on the cube. The degree-$d$ phase vanishes by finite differences. In one coordinate, any zero shift cancels the contribution to the exponent. If all $k$ shifts are one, the alternating exponent is $\pm 2^{k-1}$ according to the initial bit, giving mean $-1/2$. Independence of coordinates proves (12).

The indicator of **any** conjunction of degree-$d$ equations is an average of signs of degree-$d$ polynomials. Average over all linear combinations of their left sides. More generally suppose for each fixed coin choice the accepting indicator on the packed input is a real signed sum of these signs with total absolute coefficient weight $\le W$. On the direct test with accept class $C_j$, worst-case advantage $\epsilon$ implies
\[
           2\epsilon/3-O(2^{-D})\le W\exp(-3D/(8\cdot4^d)).              \tag{13}
\]
Indeed take the real part of the correlation with $\zeta^{-j}\chi$. Correct acceptances contribute one, false acceptances contribute $-1/2$, and the class density is $1/3+O(2^{-D})$. Average over coins. One may instead require the weight bound in expectation.

For deterministic programs after fixing coins, the actual sequence of endpoints is unique. If local alternatives for an endpoint are disjoint or give a disjoint full record partition, $W\le2^{e(S+g)}$. Terminal supports of degree $\le d$ are just additional equations. Thus at constant advantage
\[
                         e(S+g+1)=\Omega(T/4^d).                         \tag{14}
\]
For $S+g+1=O(T^\delta)$, $L=T$ and $d\le\alpha\log T$ this gives $\Omega(T^{2-\delta-2\alpha})$ when $\delta+2\alpha<1$. Disjoint records are sufficient. For instance, more generally expand each **exact** endpoint indicator into signs with weight $\le2^g$. The product along a fixed state sequence has weight at most $2^{eg}$ since sign multiplication adds phases without increasing their maximum degree. Sum over endpoint sequences provided the result equals the acceptance indicator. If the sum counts accepting paths with multiplicity at most $A$, one can also recover its nonzero indicator by $1-\prod_{i=1}^A(1-z/i)$ applied to the count $z$. The resulting weight is at most $1+(1+2^{e(S+g)})^A$. The raw count alone would give an invalid signed argument on ambiguous programs.

A concrete adaptive application for (11) and (14) is an epoch performing at most $L$ successive degree-$d$ tests with arbitrary new code after each answer. If the number of nondefault outcomes on the paths being represented is at most $r$, their locations specify at most $\sum_{i\le r}\binom Li$ alternatives. Replay gives conjunctions. Private descriptions cost extra bits. A deterministic replay with uniquely determined alternatives satisfies disjointness. Section 3 avoids this location cost for its exact affine search model.

### Keeping the affine search bound under randomization

On the direct family, take disjoint accepting records as in §3 for every fixing of the coins. Use $K=e(S+g)$, $R=er$ and terminal degree $\le d$ for the entire record, with $d\ge1$. In the **analyst's** affine tree stop after $j$ independent answers. There are at most $2^j$ finished leaves using fewer than $j$ answers, as forced queries add no branches. Each such accepting leaf is an affine conjunction with a terminal equation. Apply (12) to it. The remaining acceptance mass per record is bounded by (3). Disjointness and (13)'s lower estimate on correlation now give
\[
 \frac{2\epsilon}3-O(2^{-D})\le
  2^{K+j}\exp(-3D/(8\cdot4^d))+
  2^{K+R}(3/4)^{\lfloor j/(4\cdot2^a)\rfloor}.
\]
Taking $j=\lfloor D/(8\cdot4^d)\rfloor$ proves
$2^a4^d(K+R+1)=\Omega(T)$ at constant advantage. This recovers the order of (4) for constant terminal degree on the direct test. In particular any deterministic width-two stream with an arbitrary terminal acceptance set has one such tree with a constant number of hits and $a=d=1$, regardless of length. Even a distribution over these streams has at most exponentially small worst-case advantage. This conclusion applies to a single stream, not to an arbitrary randomized collection with a controller.

## 8. Loop VIII · composing approximate matrices without guessing whole paths

### Formal edge variables

We now require only approximate **entries**, with no term menu. This allows, for example, a local transition whose failure itself has a union of many conjunction witnesses. At each layer of the epoch graph, each start/end pair has a random polynomial of raw degree at most $B_i(k)$ giving the true Boolean reachability bit with pointwise error at most $2^{-k}$. This requirement is after fixing local endpoints and any outer coins. It concerns the full relation, so an uncharged local existential choice must already be accounted for. Entries may use shared randomness.

Use one indeterminate $Y_{i,u,v}$ per layer and edge. Weight the approximate matrix entries by these variables. Multiply the matrices, select the initial row and sum over accepting columns. The resulting polynomial in $X$ over $\mathbb F_2(Y)$ has degree at most $B=\sum_i B_i(k)$. If every entry is correct at $X$, its value is nonzero precisely on acceptance. Distinct epoch paths have different monomials in the $Y$'s. This is a formal certificate argument with no efficient field evaluation assumption. There are at most $e2^{2S}$ entries, so the pointwise failure probability is at most $2^{u-k}$, where $u=2S+\lceil\log(e+1)\rceil$. For a deterministic trajectory one can replace $2S$ by $S$ by protecting every outgoing entry only on the true sequence of rows. If the whole true row is approximated simultaneously, use just $\lceil\log(e+1)\rceil$. These last two savings require single-valued transitions. A failure on an unused row cannot create an initial divergence.

Apply (5) to the direct test. For exact reachability, including exact nondeterministic decisions, and $k-u$ larger than an absolute constant, the mean support density is at least a constant while the false-positive mass is at most $2^{u-k}$. Therefore
\[
           \sum_i B_i(k)=\Omega\!\left(\min\{D,\sqrt{D(k-u)}\}\right).   \tag{15}
\]
The same holds for perfect soundness and constant completeness over outer coins with adjusted constants. For a randomized solver of two-sided error $\rho$, the false-positive mass is at most $\rho+2^{u-k}$ and completeness at least $1-\rho-2^{u-k}$. Use the log inverse of that error sum in place of $k-u$ when sufficiently large. At error $1/3$ use a large constant number of independent runs and take majority of their nonzero tests. In detail, a conjunction multiplies their polynomials. A union of conjunctions sums their products times fresh distinct formal variables. For a constant number of copies this costs only a constant factor. At $k\ge u+c$ for a sufficiently large absolute constant $c$ this yields $\sum_i B_i(k)=\Omega(\sqrt D)$. One cannot keep the $\sqrt{k-u}$ gain with constant outer error by this argument.

As an example, take $L=T$, $S\le T^\delta$, $0<\delta<1$, polynomial time horizon and $k=\lceil 8T^\delta\rceil$. If $B_i(k)=O(T^\alpha k^\lambda)$, exact time is
\[
                    \Omega\big(T^{3/2-\alpha-(\lambda-1/2)\delta}\big)
\]
in the superlinear regime. A sublinear **total** degree is not sufficient by itself in this approximate setting. The comparison is to (15). For a three-state counter on a length-$T$ epoch, (7) attains the comparison scale up to constants when $k\gg u$. Thus even arbitrarily optimizing the small error in (15) cannot exclude that stream.

### Nondeterministic two-state channels

A channel of length $l$ has two vertices per layer. Each vertex reads its own arbitrary bit and allows any subset of the next two vertices according to that answer. Endpoints are fixed. We prove pointwise degree $O(k(k+\log(l+2)))$ for the endpoint relation. The deterministic last-reset proof would lose possible paths through branching vertices.

Each layer is a binary $2$ by $2$ relation $R_i$. Its type depends on at most two raw bits. Choose the identity matching if present, else the swap matching if present. A layer without either matching is a **cut**. Its relation is a rectangle $A_i\times B_i$, including possibly empty. Indeed if it has two edges they must share one endpoint, and three edges always contain a matching. Use the two projections for the sides, both empty in the empty case. Put synthetic cuts at both ends, giving the initial singleton as the first right side and the target singleton as the last left side.

Between consecutive cuts start with the preceding right side and aim for the following left side. These conditions for all gaps are jointly sufficient because a rectangular cut allows all combinations of its two sides. They are also necessary. Within a gap record the prefix parity of swap matchings, taken as zero at the start. Normalize the two vertex names by XOR with that parity at their layer. Every step now has both self-loops. For any proposed pair of endpoint names, equal normalized names suffice. Different ones are connected exactly if some step permits the directed edge from the normalized start to its opposite. Take that edge once, using self-loops elsewhere.

A failed gap thus has a witness consisting of its two cut indices, their types and the total swap parity. Require the indicated cuts and no interior cut. Require the guessed total parity. For each allowed pair of names on the two sides, discard the witness if they already agree after normalization. Otherwise require absence of the needed cross edge at every interior step. With an empty side the last conditions are vacuous. For each position the matching bit, defaulted to zero at cuts, and every local type predicate have degree $\le2$. Prefix parity still has degree $\le2$. The cross-edge predicate is a function of that prefix bit and the two local raw bits, hence degree at most four after substitution. Thus failure is a union of $O((l+2)^2)$ conjunctions of degree-at-most-four equations. This argument uses no disjointness of the failed-gap witnesses.

For a tuple of at most $S+1$ such channels with independent local path choices given the endpoints, join all their failure lists. Shared raw input is allowed. Channel schedules and vertex labels may depend on incoming state, time and specified endpoint conditions. They must actually realize the claimed conjunction of local reachabilities. Write $H_0=O((S+1)(L+2)^2)$ for an upper bound on the list length, at least one. Approximate each witness by §2 with $k+1+\lceil\log H_0\rceil$ hashes. With error at most $2^{-k-1}$ they are all correct. On this event test that all witness indicators vanish using $k+1$ independent hashes. Conditional error is at most $2^{-k-1}$. This proves
\[
                   B_i(k)\le 4(k+1)(k+1+\lceil\log H_0\rceil).          \tag{16}
\]
This example allows arbitrary bit addresses at each of the two vertices and nondeterministic branching on every step. The channels do not share unrecorded evolving control.

Combining (15)–(16) gives $t=\Omega(T^{3/2-3\delta/2})$ for exact nondeterministic decisions, $L=T$, $S=O(T^\delta)$ and $0<\delta<1/3$. The constant-error bound from §8 is $\Omega(T^{3/2-2\delta})$ for a distribution over such decisions with $0<\delta<1/4$. One can assume a polynomial clock in deriving the logarithms, since a larger time already meets these lower bounds. The local architecture is a meaningful hypothesis even at logarithmic space. One additional local state permits the conditional cycle of §5.

### A tight endpoint at width two without epoch hypotheses

Consider a whole nondeterministic width-two BP, with no transition restrictions, on a direct test whose **rejection** set is $C_j$. Use the initial set and the accepting set as the two synthetic sides in the gap argument. Empty sets are allowed. Equivalently one may add constant edges from accepting vertices to a unique accepting vertex. A rejecting branch can terminate without any outgoing edge. Time is the number of transitions between levels. We count both Boolean states at every level and take acceptance by reachability of a designated terminal set. There is no additional persistent absorbing success state outside this width.

The entire rejection set is a union of $O((t+2)^2)$ failed-gap witnesses. Each is a conjunction of equations of degree at most four. Apply (10) with $b=0$, $d=4$ and $K\le2\log(t+2)+O(1)$. This proves
\[
                  t=2^{\Omega(T)}
\]
for exact nondeterministic SAT and for exact nondeterministic UNSAT with the corresponding polarity. Conversely **any** language on $T$ bits has a CNF with at most $2^T$ clauses of width $T$, one forbidding each negative input. In one clause use state zero for no satisfied literal yet and state one for a hit. Continue from one to zero at the clause boundary and give zero no successor. Only paths satisfying all clauses reach the accepting terminal. This is a width-two partial BP of length $O((T+1)2^T)$, giving the matching exponential order. Allowing a missing edge is important for this upper bound.

For a distribution over width-two nondeterministic programs, approximate the whole relation by (16) with one channel and a sufficiently large constant $k$. Combining the distribution with this approximation gives a random binary polynomial of degree $O(\log(t+2))$ and error at most $1/3+2^{-k}<1/2$ on the chosen residue test. Constant amplification and (7) give $t=2^{\Omega(\sqrt T)}$. For a distribution over deterministic **total** width-two programs, §7 already rules out bounded error at any length. The distinction is essential. A deterministic partial program can discard a path permanently, effectively adding an implicit dead state. The arbitrary-length impossibility and last-reset arguments use total binary updates. The relational upper and lower bounds allow missing edges.

## 9. What survived and what failed

### A quantifier check on actual SAT solvers

There is a stronger objection to a **literal checkpoint** theorem than a standalone example computing a different function. Take any correct leveled solver at length $T$. In front of it put a deterministic modulo-six scan of one fixed occurrence of each of the $D$ raw bits of the original encoding. These positions are public and independent of the history. On other strings just read the same positions. Then hold the residue, unchanged, for $T$ levels, clear it and run the original algorithm from its start. The answer on every input, including arbitrary strings outside the family, and every outer-coin success probability are preserved. Cost is $O(T)$ extra time and $O(1)$ extra state bits with a free clock. Idle levels can probe and ignore any bit.

For **every** subdivision into epochs of length at most $T$, including subdivisions chosen after the run, each interval meeting the scan ends before clearing the counter. Its fixed-endpoint relation on the encoding is exactly a shifted modulo-six condition on its $m_i$ scanned bits. Padded idle probes add no dependence. Every supporting polynomial through the tested point costs at least $\lceil m_i/2\rceil$, by fixing all other coordinates at that point. This holds even choosing fields separately. Summing costs gives at least $D/2$ on every run. Over a common field even a single nonzero polynomial enforcing the whole tuple of scan endpoints costs at least $D/2$, since those residues determine the sum modulo six. Multiplying and cancelling high monomials therefore cannot evade the bound. For probabilistic approximation of those full entries, each sufficiently long piece incurs (7) with $m_i$ in place of $m$. The same construction works for the binary-field obstruction alone with three states.

This is a transformation **conditional** on having a solver of the proposed speed. It preserves any $O(T^{1+\varepsilon})$ time ceiling and any $O(T^\delta)$ space bound for $\delta>0$. It refutes an inference from speed and correctness alone to cheap literal endpoint certificates for every implementation, unless that speed class is empty. It does not obstruct preprocessing the program, quotienting equivalent states, certifying a union of endpoints, or extracting only from useful computation. Erasing the entire prefix is an explicit escape. The modular obstruction in §§4–5 is also available as a meaningful output on the direct SAT promise where this erasure would lose the answer.

### Scope

On the original family, (1) and (4) combine the universal history cover with exact extraction. The one-bit AND is a counterexample to per-entry low degree, yet cheap after this selection. The original fixed-history verifier itself defeats the proposed general probabilistic strengthening at the error scales of (2). For the augmented and direct families, (5) measures leakage even on sparse supports. It gives a single-record obstruction and a matrix obstruction with different error costs. They should not be interchanged.

The modular stream can use exactly one occurrence of each raw identifier bit. It meets the lower degree scale before it has used any substantial storage. Appending more copies of an input bit in the SAT encoding, bounding total state entropy, or changing the matrix basis does not address this obstruction. The stream solves the direct residue promise in linear probes with a public schedule. It is **not** a solver for general SAT and gives no counterexample to a solver-specific extraction. The open step is to exploit correctness across SAT instances so as to force favorable transition structure or combine information other than entry degree. The time bound for general random-access computation at space $T^\delta$ remains open here.

## 10. Reproduction

Run at the checkout root.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B rhofloor/sketches/blueprints/seam_36d_low_degree_certificates_random_access_sat/probe_seam36d.py)
~~~

The specified command exited 0 with empty stderr. The optimized-mode negative control stopped at the assertion guard. The probe checks affinity, niceness and the virtual memory ceiling. Its arithmetic is integer and rational, including the field of four elements, squared absolute complex correlations and exact sampling probabilities. These are finite checks of identities and adversarial examples. They do not enumerate universal interpreters, search for SAT solvers or verify asymptotic claims by extrapolation.

| Check | Finite observation |
|---|---|
| Packed tests | Two toy histories, 128 transcript/hash cases, 22 residue-zero positives across histories, 65,535 nonempty supports in the smaller history fiber with minimum degree four. Also 4,160 dictionary cases and 516 pool completions. |
| Replay | 93,312 deterministic stream/start pairs. All 262,144 endpoint cases over four successive arbitrary binary relations agreed with direct replay. Of these, 180,288 had no connecting path. The matching width-two CNF scan was evaluated on 2,120 truth-table/input pairs. The affine test covered 32,308 leaves and nine run lengths. |
| Relative rank | 72,973 polynomial tables, including every nonzero table at up to four bits. There were 21,639 nonvacuous error-rank comparisons, four with the error count equal to rank. The complementary-coordinate identity passed 21,844 checks. Over the ternary field there were 13,122 residue bounds and 729 hash evaluations. |
| Stream | 16,384 evaluations over all 2,187 seven-bit restrictions and their completions, 1,022 conditional transposition runs and 192 adaptive pointer evaluations. Two formal path labels survive a diamond whose unweighted sum vanishes. All 10,473 bounded subdivisions preserved the scan charge. The 63 subdivisions spanning a scan bit and the clear step all exceeded the cap. |
| Approximation | 1,290 non-base recursive sampling laws, 1,278 with nonzero error. The exceptional rounding probability and propagated error are bounded separately. The conjunction check made 92,416 evaluations with 3,977 cases of partial overlap. |
| Signed bounds | 2,082 phase correlations, 28 single-coordinate derivative evaluations. |
