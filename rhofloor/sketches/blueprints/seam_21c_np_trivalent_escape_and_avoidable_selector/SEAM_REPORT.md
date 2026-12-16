# Seam 21C · Witness isolation, exact volume and three-local covers

## Decisions

| Attack | Verdict | Result and limit |
|---|---|---|
| 1 · Replace parity by existence | **KILL** | One polynomial-volume signed integer network per length works exactly for every NP language, hence over both requested fields. This extends to all fixed levels of PH. The unsound step would have been to equate existence with one count. |
| 2 · Replace the matching decoder | **ESCALATE** for review | A quadratic truth-table cover and a three-local, degree-two cover of linearly decoded keys, at stretch one, for fixed-depth circuits with parity and sizes up to $2^{m^{\Omega(1)}}$ in the stated regime. A deterministic hole is exhibited. Every syndrome is paid for. Locality three and degree two are minimal for these keys. This recovers a restricted lower bound by a different generator. |
| 3 · Combine the three methods | **MUTATE** | A precise sufficient target for a power lower bound in $\mathrm E^{\mathrm{NP}}$ is a short explicit list hitting the complement of one small MCSP instance family, with NP used only to screen list elements. The existing volume, signing and selection estimates do not supply the list. |

These are paper arguments and [finite checks](probe_seam21c.py). No claim of priority, new unrestricted separation, or deterministic selection for the 17A family. In particular the hole in §4 has a polynomial-size ordinary circuit. The construction makes it possible to study a restricted class where the cover really is local, even with no solver for arbitrary local maps.

Starting points on the supplied revision are [20B §§1,5–7](../seam_20b_compressor_wall_and_qp_clock/SEAM_REPORT.md), [19B §§1–3](../seam_19b_global_dag_avoid_and_joint_charts/SEAM_REPORT.md), [18D §§2–5](../seam_18d_polykey_derandomization/SEAM_REPORT.md) and [17C §§1–5](../seam_17c_avoid_chasm/SEAM_REPORT.md). Logs are binary. MC charges binary products over $\mathbb F_2$ with affine wiring free. Charged size counts all binary Boolean gates. Distinguish the number of address bits, the number of table bits and the possibly much larger number of bits in an ordinary AVOID instance.

## 1. An exact polynomial volume ceiling for existence

### 1.1 What the unrolling computes

Charge trivalent tables of arity at most three, and all bit wires including named exterior legs. A copy of a bit with many uses is an equality tree. A Boolean gate is its ternary consistency table, with value one on allowed assignments and zero elsewhere. Pin the output to acceptance. Give unused exterior bits unary all-ones tables. A binary circuit with $S$ gates on $n$ bits thus has volume $O(S+n)$ and **one** accepting assignment to the internal wires on yes inputs. This holds over every unital ring and over the Boolean semiring. So a superpolynomial volume lower bound over either field for one NP language would imply $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ and $\mathrm P\ne\mathrm{NP}$. The antecedent is false in this model.

Let the verifier be $V(x,w)$, $|x|=n$, $|w|=m$, with a size-$S$ Boolean unrolling. Sum over the witness wires exactly once. Unused nondeterministic bits must be pinned canonically for a path count. Fixed-length assignments can simply be counted as such.

| Scalars | Meaning of the contraction | Exact existence tensor |
|---|---|---|
| Boolean OR/AND | Some accepted assignment | Already correct in $O(S+n+m)$ |
| Min-plus | Minimum cost, permitted entries $0$, forbidden $+\infty$ | Already correct, yes $0$, no $+\infty$. A unit-cost dummy accepting alternative gives yes $0$, no $1$ |
| $\mathbb F_2$ | Parity of accepted assignments | Generally wrong. Two successes give zero |
| $\mathbb Z$ or $\mathbb C$ | Number of accepted assignments | Generally wrong. Two successes give two |
| Nonnegative reals | Same count for this construction | Support is correct. The signed proof below does not give exact nonnegative entries |

This explains both the parity machine in 20B and the integer upper bound for a #P function itself. For SAT use the formula evaluator and variable assignments. For 3-colorability guess a canonical binary encoding per color and reject code 3. Even an edge has six colorings. For the existential version of 20B's forest, guess the entire shared assignment once and test all node relations together. The bounded parser and the polynomial timeouts stay in the verifier. These are polynomial upper bounds on minimum volume, with the trivial lower bound of $n$ exterior wires. No exact minimum for SAT is asserted.

### 1.2 A list of isolating tests and one integer identity

**Theorem.** For all length-$n$ inputs simultaneously, the characteristic function of $\exists w\,V(x,w)$ has an exact trivalent network of volume
\[
 O\big((n+1)(m+1)(S+n+(m+1)^2)\big)
\]
with entries in $\{0,1,-1\}$. Its reduction works in every unital commutative ring. Only the list of binary affine tests needs advice if the verifier is uniform.

Use the [Valiant–Vazirani isolation idea](https://ics.uci.edu/~vazirani/ValVaz.pdf). Here are all the needed estimates. For each $k=1,\ldots,m+1$ take $8(n+1)$ independent uniform maps $h(w)=Aw+b$ to $k$ bits. A distinct pair of arguments has independent uniform images, by the independent offset and the nonzero difference. For a nonempty set of $s$ accepting witnesses, take $k=1+\lceil\log s\rceil$. The chance of exactly one mapping to zero is at least
\[
 \frac{s}{2^k}\left(1-\frac{s-1}{2^k}\right)\ge1/8.
\]
Condition on the distinguished witness and use a union bound on all others, then add the disjoint singleton events. The probability of missing any input is at most $2^n(7/8)^{8(n+1)}<1$. Fix a simultaneous list. No efficient algorithm for finding or validating the fixed list is used.

Write $c_j(x)$ for the **integer** number passing both the verifier and test $j$. Then
\[
 \boxed{\quad [\exists w\, V(x,w)]=1-\prod_j(1-c_j(x)).\quad} \tag{1}
\]
On no inputs all counts vanish. On yes inputs at least one factor is zero. Even large multiplicities at other tests are harmless. Finding which test succeeded and deciding uniqueness are unnecessary.

Here is a wiring proof that also works when $V$ is already a signed network returning bits. Make a free bit $r$ and a free bit $b_j$ per test. Put sign $(-1)^r\prod_j(-1)^{b_j}$ on their unary tables. Forbid $b_j=1$ unless $r=1$. For $b_j=1$ use a fresh contraction for $c_j$. For $b_j=0$ contribute **exactly one**, pinning every private variable including all witness bits to zero and disabling all the factors. Share only $x$ and the control bits. For ordinary circuits one can always run the deterministic traces and gate just their acceptance. For arbitrary networks regard each original wire as a variable, gate each local factor by the control, and enforce the private pins separately. A controlled ternary factor has four inputs. Split it at constant cost, for example by a constant-size Boolean lookup circuit for validity and sign followed by a unary sign table. Copy variables by equality trees. Every lookup has unique trace. Inactive external legs may take either externally supplied value.

The $r=0$ term contributes one. The $r=1$ term is minus the product in (1). Each affine test costs $O((m+1)^2)$ charged bit operations and each gated copy has linear overhead, giving the bound. This is also a signed gap-count construction with advice. Reduction modulo two gives polynomial parity volume even if uniform NP versus parity remains unresolved. Independent replication gives the same polynomial per copy for any batch.

**Closure.** At any fixed number of alternating polynomial quantifiers, start at the polynomial-time matrix and work from inside out. Use (1) for an existential and complement before and after it for a universal. Each step applies to a bit-valued function for *all* assignments of the longer exterior input. Gating and complementation preserve the signed alphabet at constant overhead per local factor. The advice lists can be fixed for those entire lengths. Constant iteration is polynomial. This includes the coNP nonimage relation, a polynomial comparator's minimum test, and the languages defined by decoding a unique minimum in 18D. Conversely a polynomial-volume binary $\mathbb F_2$ family is evaluable in $\oplus\mathrm P/\mathrm{poly}$ by guessing all internal bits and checking the factors. The reverse conversion is unrolling with advice. Thus the ceiling concerns exactly this nonuniform parity model. Arbitrary complex constants need no analogous classification for the upper bound.

### 1.3 Why the apparent degree and rank obstacles coexist with (1)

* A polynomial over characteristic zero taking $0$ to $0$ and $1,\ldots,2^m$ to $1$ has degree at least $2^m$, by subtracting one. Over $\mathbb F_2$ the single residue forgets even positive counts. Formula (1) uses a **vector** of counts on the restricted family of witness sets.
* For a truly arbitrary $M$-cell table, exact OR has multilinear degree $M$ over every field by $1-\prod_i(1-z_i)$. Even weighted, signed sums of adaptive decision trees of path length $<M$ fail by expanding leaf indicators. A trivalent network with at most $q$ occurrences of single-cell factors has degree at most $q$ in those cells, since every assignment contributes one product. More sharply, a list of masks isolating every nonempty subset needs at least $M$ masks. Apply it to the full set, delete the one point singled out and repeat. The used mask is empty thereafter. Singletons attain equality. Even a parity-only list hitting every nonzero truth vector needs rank $M$. There is no contradiction when the permitted family has only $2^n$ members and $M=2^m$. This also explains the difference from the oracle tests of 20B §4.4.
* For $u,v\in\{0,1\}^k$, let the witness name one simultaneous one. The count matrix $u\cdot v$ has rank $k$ over $\mathbb C$ and after reduction over $\mathbb F_2$, by factorization and the unit vectors. The support matrix has rank $2^k-1$ over **both** fields. The disjointness matrix is the $k$-fold tensor power of the invertible matrix with rows $(1,1),(1,0)$. Subtract it from the all-ones matrix and use the zero row. Boolean rectangle rank of the support is exactly $k$ by the $k$ rectangles and the identity minor. The $0,+\infty$ min-plus factor rank is also $k$ by the same finite supports. Yet a deterministic OR of $k$ products costs $O(k)$ volume everywhere. An ordinary flattening of $n$ exterior bits yields at most $n/2$ bits of log rank. A large support rank by itself cannot give the desired volume growth.
* The entropy-to-distance argument of 20B §6.1 with $D$ copies, $r=O(Dtn)$ terminals, and polynomial $D,t$ tests at most $r\sqrt{\log r}$ before division by $D$. No choice of isolating hashes breaks that numerical bound. More broadly **any** price valid on unrestricted networks must respect (1), independent of ports, Euclidean prices, or cancellation estimates. Requiring nonnegative tensors or uniform wiring changes the problem. A uniform lower bound alone loses the 19B nonuniform circuit implication.

**Exit.** Existence fails as a superpolynomial-volume strategy even over characteristic zero, with tiny coefficients. It remains meaningful to seek particular polynomial exponents or to restrict the contractions in a way that still includes deterministic traces.


## 2. What any cover has to pay

An ordinary cover of $B\subseteq\mathbb F_2^M$ is a total $G:\mathbb F_2^{M-r}\to\mathbb F_2^M$, $r\ge1$, with $B\subseteq\operatorname{im}G$. Extras are allowed. A key contract will have an explicit surjective linear map $\pi:\mathbb F_2^M\to\mathbb F_2^L$, including the case $\pi=I$. Its bad set contains $\pi^{-1}(B_0)$ for the relevant family of easy tables $B_0$. For the upper construction we use exactly this preimage. Free changes to a general nonlinear key interpretation could hide the hard function in the decoder as in 17C §5.

### 2.1 Three independent measurements suffice to rule out locality two

Say a set realizes every prescription on up to $k$ independent linear forms if its image under every rank-$j$ map to $j\le k$ bits is full. This holds for the Hamming ball through $k$ by choosing pivot columns. It passes to full preimages under surjective linear $\pi$. Indeed, modulo the image of $\ker\pi$ under the measurements, all remaining independent equations descend to independent equations on the table. Complete a lift by adding a kernel vector.

**Theorem.** A two-local bit map whose range realizes all prescriptions on up to three independent forms must be onto. In particular no positive-stretch two-local cover exists for such a set, even after an invertible linear scramble of its output.

**Proof.** Split outputs into affine and genuinely nonlinear. All affine linear parts are independent together, since a dependency gives a constant measurement. Represent each affine row by an edge between two input bits or between an input bit and a fixed zero vertex, ignoring offsets. The graph is a forest by independence. Fixing the affine outputs leaves one freedom per ungrounded component, including isolated vertices.

Every nonlinear row on two bits has a rare value with a unique realizing pair. Each incidence prescribes a specific bit when this value is forced.

1. A prescribed vertex in the grounded component, or both endpoints of a row in one component, is impossible. Take its rare value and contradict the required bit or parity using the XOR along the nonempty forest path. The two output measurements are independent.
2. Two distinct rows touching the same component must use the very same vertex and prescribe the same bit there. Distinct vertices allow a contradictory path parity in addition to the two rare settings. Incompatible prescriptions at one vertex already contradict the pair. All these tests have rank at most three.
3. On the remaining component variables, normalize each used vertex to equal one at its prescribed value. Each rare event is now an AND on its two components. Parallel edges would force identical events. No edge can have both endpoints of degree at least two. Otherwise forcing one other edge at each endpoint to be rare forces this edge rare too, contradicting a triple prescription, also on a triangle.

Thus the remaining graph is a star forest. For any fixed affine outputs, set each star center to one and select its leaves independently. All nonlinear outputs can be prescribed. This proves surjectivity. The proof uses arbitrary path measurements, so coordinate-wise three-wise coverage alone has not been substituted for the hypothesis.

The number of measurements in the surjectivity theorem is sharp for arbitrary input and output lengths. The two-local path $(ab,bc,cd)$ takes every triple except $(1,0,1)$. Any two independent measurements have two preimages per prescription in the ambient three-cube, so both measurements are always realizable together. This example has no positive stretch.

Three-local maps can already defeat the three-measurement test. Emit $a,b,c+a\odot b,\bigoplus_i c_i$ on three three-bit strings. The image is the graph of $a\cdot b$ plus a linear form. Each nontrivial character has absolute mean at most $1/8$ by factoring the two-bit sums or averaging a free linear bit. Fourier inversion gives every three-bit atom mass at least $(1-7/8)/8$. This example alone need not cover the desired tables. Sections 3–4 attain locality three for actual bad sets.

Every affine map at positive stretch is constant on some nonzero output measurement. Thus degree at least two is necessary. The locality theorem applies already to all circuits able to list three points by equality tests and OR, using $O(\ell)$ gates on $\ell$ address bits. For MC the three indicators cost at most $3(\ell-1)$ products and are disjoint. The same lower bounds apply to classes of constant-depth circuits with unbounded AND and OR containing those three-point tables.

### 2.2 A generator MC obstruction that survives linear decoding

**Lemma.** Write $u=M-r$. For a generator computed by $p$ ANDs, let $h$ be the rank of the raw-input parts of the $2p$ operands when previous products are treated as formal variables. There is a nonzero multilinear annihilator of its image of degree at most
\[
 d_*(h,r)=\min\left\{j:\sum_{i=0}^j\binom{h+r}{i}>2^h\right\}\le p+1. \tag{2}
\]
This bound is existential. It need not give a polynomial-time elimination algorithm at growing $p$.

On the common kernel $U$ of dimension $u-h$, input translations leave all products unchanged by induction. In $G(x)=Ax+Bz(x)+c$ they affect only the linear part. Project the target by $h+r$ independent forms killing $AU$, possible since $\dim AU\le u-h$. The projected image has at most $2^h$ points. Dimension counting gives (2) on that image. The pulled-back function is still nonzero by surjectivity, and degree cannot rise. For $r=1$, $h\le 2p$ and symmetry of binomial coefficients give the stated inequality, which only improves with $r$.

A nonzero binary polynomial of degree $\le k$ is nonzero somewhere on the radius-$k$ ball by subset inversion. More generally it cannot vanish on the full inverse image of such a ball under $\pi$. Complete $\pi$ to linear coordinates and fix the remaining coordinates so the polynomial is still nonzero. Thus covering that inverse image forces
\[
                  d_*(h,r)>k,\qquad p\ge k.
\]
There is no global rank assumption on the circuit. For unrestricted small-circuit truth tables this applies with $k=\lfloor s/(\ell-1)\rfloor$ for $\ell\ge 2$ and MC at budget $s$, or $k=\lfloor s/(2\ell)\rfloor$ for charged binary gates allowing complements. For short tables, it is linear in the budget up to a logarithm. For the robust tube in §3 it gives **linear** MC in the raw table length. A complementary unconditional bound is $r\le M-\lceil\log |B|\rceil$.

This argument also limits the 19B affine-reveal strategy. If a cover contains every prescription on $k$ forms, no path using at most $k$ independent target equations can have an empty seed fiber. If $j\le k$ equations have reduced the seed to dimension $d$ with $M-j>d$, any $d+1$ further independent measurements can be made inconsistent in some prescription by counting. Thus $j+d+1>k$. This does not preclude a long adaptive path.

## 3. A constant-alphabet cover with exact correction of sparse errors

### 3.1 Interface and parameters

Here and below all lengths may be taken sufficiently large. For $j\ge1$ take
\[
 R=8\cdot16^{j+1},\quad T=256R=2^m,\quad m=4j+15,\quad
 L=8T=2^\ell,\quad \ell=m+3,\quad \rho=R/32=T/8192 .
\]
Identify an $L$-bit table with $T$ rows of eight bits, or symbols in $F=\mathbb F_{256}$. Rows $x=(i,\lambda)$ have $R$ possibilities for $i$ and all eight-bit linear functionals $\lambda$, including zero. Let $A$ be any binary linear subspace given by $b\le L/32$ basis vectors. Let
\[
 B_\rho(A)=\{P+E:P\in A,\ |\{x:E(x)\ne0\}|\le\rho\}.
\]
Row distance is stronger than merely counting the number of wrong addresses in one column. In particular the tube contains the binary radius-$\rho$ ball.

**Cover theorem.**

* There is a uniform quadratic cover of this tube on raw table bits with at most $b+8(5R/16+29T/32)$ seed bits.
* There is a uniform **three-local** degree-two generator and a linear decoding $\pi(e,y)=y+\tau(e)$ covering $\pi^{-1}B_\rho(A)$ with the same additive stretch. Here $e$ consists of all its extra outputs. Every extra output costs a seed bit. The construction, including $\tau$, is polynomial in $L$. Both generators can be padded to stretch one.
* If one can supply a table at row distance $>21T/32$ from $A$, it avoids the raw generator. Prefixing zero checks avoids the local one. Section 4 finds such a table for a specific large space. Finding this distant table for arbitrary $A$ is a separate task.
* The degree and decoded-key locality are minimal by §2. The direct raw generator has MC $\Theta(L)$ for the tube, since one product per bit suffices and (2) applies. The additive savings are also $\Theta(L)$. No optimal constant is claimed.

The second assertion is a reduction from finding a point beyond radius $\rho$ of an arbitrary low-rate linear space to a structured local avoidance instance. The stronger **sufficient** radius for our own deterministic hole is different. A pure image count or correctness only at $e=0$ would not prove the reduction.

### 3.2 Two evaluation spaces

Use the second Garcia–Stichtenoth tower and the deterministic basis algorithm of [Shum et al.](https://ieeexplore.ieee.org/document/945244). For the exact parameters see [Wang–Wang–Wu, Appendix A, (A.2)–(A.6) and the evaluation algorithm](https://arxiv.org/pdf/2612.17397#page=11). These algebraic-geometry code facts are external inputs. At level $j$ over $F$ there are $240\cdot16^j$ designated evaluation places away from $P_\infty$ and genus $g\le16^{j+1}$. Keep $R=128\cdot16^j$ places. At level $j+2$ keep $T$ places. For either length $U$ the genus is at most $U/8$.

Write $C_U(a)$ for evaluation of $\mathcal L(aP_\infty)$. At $2g-1\le a<U$ it is injective of dimension $a+1-g$, and each nonzero word has at most $a$ zero symbols. Projection onto **any** $t$ positions is onto if $a-t\ge2g-1$. Indeed the kernel is the Riemann–Roch space for the divisor with those places subtracted. The dimension formula in both spaces gives codimension $t$. Puncturing the unused places costs no interpolating positions. Only generator matrices at the indicated orders and ordinary linear algebra are needed.

Set
\[
 D=5R/16,\quad H=21T/32,\quad J=29T/32-1.
\]
Use independent coefficient vectors for
\[
 C\in v+C_R(D-1),\qquad V\in C_T(J),
\]
where $v\in C_R(D)\setminus C_R(D-1)$ is found by elimination. The two spaces differ in dimension by one. Thus $C$ has at most $D$ zeros, and any $R/32+1$ of its symbols may be prescribed, even after any fixed translation. Indeed $D-1-(R/32+1)\ge 2g-1$. For $V$, $J-H=T/4-1\ge2g-1$, so any $H$ symbols may be prescribed, also after translation. Use fixed binary coordinates. All symbol evaluations are affine in the seeds. There is no Gaussian inversion in the evaluated map.

### 3.3 One product per table bit

Use the row mask and output
\[
 M_{i,\lambda}=1+\lambda(C_i),\qquad
 Y(i,\lambda)=P(i,\lambda)+M_{i,\lambda} V(i,\lambda),\qquad P\in A. \tag{3}
\]
For $C_i\ne0$, exactly 128 masks in its block are active. A zero symbol activates all 256. Thus the number active is at most $128(R+D)=H$. This proves the sufficient hole test.

Given at most $\rho$ bad rows, prescribe $C_i=0$ at all their block indices. Every required row is active. Interpolate $V$ on **the entire active set**, prescribing the desired errors and zeros elsewhere there. The inactive payload is irrelevant. Thus (3) covers the tube exactly in the required one-sided sense. Its range may extend well outside that tube.

The seed ratio is at most
\[
 b/L+5/4096+29/32\le 3845/4096<1.
\]
The cost in MC is at most $L$, while dense affine forms can be expensive in charged size. The construction uses the algebraic codes for surjectivity onto small coordinate sets and for a zero bound. No codeword decoding algorithm, cryptographic assumption or high-dimensional spectral input is involved.

### 3.4 Make every gate local without losing a single required fiber

Build binary affine circuits producing the coordinates of $C_i$, $V_x$, $P_x$ separately. For each intermediate gate create one fresh seed bit $z$ and emit its check $z+g(a,b)$, at most three-local. For singletons and fixed bits use unary checks or direct wires. Given the checks $e$, all guessed wires are forced in topological order from the old seed by adding the indicated check bit. Consequently the three blocks reach
\[
 C'=C+\delta_C(e),\qquad V'=V+\delta_V(e),\qquad P'=P+\delta_P(e)
\]
for fixed binary linear shifts. All uses of one coordinate must share the same wire.

**Placement matters.** In each bit of the masked payload compute
\[
 V'_{x,k}+\sum_{a:\lambda_a=1} C'_{i,a} V'_{x,k}.
\]
Use products of these **same** operands, followed by XOR, with the same fresh-bit check rule for every operation. In an implementation one can use $V'_{x,k}V'_{x,k}$ for the first term. XOR in $P'$ and read out the resulting bit. Every product check has the signed product-XOR-pin form of 17C and every binary affine check is signed ternary parity. All post-product check offsets and $\delta_P$ add to a known linear $\tau(e)$. The final word satisfies exactly
\[
 y+\tau(e)=P+(1+\lambda(C'_i)) V'_x \tag{4}
\]
row by row. A payload translation belongs **inside** the mask. Adding it again outside would be wrong. Nor may one materialize a separately faulty mask for each $\lambda$ before multiplying. Its arbitrary check pattern could make simultaneous activation within a required block inconsistent.

For any prescribed $e$, force $C'_i=0$ on the $a\le R/32$ required blocks. In the uniform affine solution space each remaining symbol is uniform by the extra interpolating position. Its expected active count is $128+128/256=257/2$. Therefore some choice has total count at most
\[
 256a+(R-a)257/2 \le 256R/32+(31R/32)257/2 < H .
\]
Pairwise independence of the remaining symbols is unnecessary. This argument works even if the shifts remove the good coset's minimum distance completely. A deterministic encoder, if desired given $P,E$, can fix seed bits by conditional expectation, computing each symbol's distribution by ranks on eight bits. Interpolate $V'$ on the resulting active set. Replaying the faulty gates now realizes the **specified** $(e,y)$ whenever $\pi(e,y)$ belongs to the tube.

At $e=0$ no shifts remain and the maximum active count bound applies to every seed. Thus the advertised hole works. With $p_0$ checks, the lengths before ignored padding are $p_0+u$ and $p_0+L$, where $u$ is the raw seed count. Naive independent XOR trees give $p_0=O(L^2)$, and one may use less via sharing. There is no claim of a fixed multiplicative stretch after compilation. The lower bounds in §2 survive the decoding because $\pi$ is linear and surjective. This is a direct positive-stretch construction in the mixed library at ratios where the signed scalar bound in 17C offers no guarantee.

**A raw locality corollary.** With these same checks and single-use post-product XOR trees, even the *raw* image contains the whole binary radius-$\rho$ ball in $p_0+L$ coordinates if there are no shared baseline faults. Take $A=0$. Each bit of $\tau$ comes from checks in just its own post-product computation, so $\mathrm{wt}(\tau(e))\le\mathrm{wt}(e)$. Pre-product shifts need no such bound. Apply (4). Thus the minimum locality for covering this particular enlarged sparse-table ball is exactly three. Padding the output to the next power of two by independent passed-through bits preserves the statement. This does not identify the minimum locality for covering general small circuits on those raw addresses.


## 4. A white-box hole for depth-bounded circuits, and its limit

### 4.1 The key family

Let $d=\lfloor m^{1/3}\rfloor$. Use as $A$ all eight independent columns of degree-$\le d$ binary polynomials in the $m$ row bits. Its dimension $8\sum_{h\le d}\binom mh=2^{o(m)}$ fits §3. A raw key is a truth table. A local key $K=(e,y)$ defines the scalar
\[
 F_K(x,k)=(y+\tau(e))_{x,k},\qquad |x|=m,\quad |k|=3.
\]
The table can be materialized in polynomial time in $L$. This is a deliberately different family from 17A. For a version on $N$ bits, fix $a\ge1$ and take the largest available $\ell\le 3a\log N$, ignoring all remaining bits. Then $L=\Theta(N^{3a})$ and even the full key is polynomial in $N$. The evaluator needs no code membership test. An involution is $(x,k,z)\mapsto(x,k,z+F_K(x,k))$ with any unused coordinates unchanged. One spare bit makes the permutation even. The scalar bound transfers by setting $z=0$ and the spare coordinates to zero. There is no hardness for every mask or two-end separation in that variant.

Consider Boolean circuits of size $s$ with unbounded XOR, NOT, AND and OR, with at most $h$ AND/OR levels on any path. For an integer
\[
             a_0=\lceil\log(65536\max(1,s))\rceil,\qquad a_0^h\le d, \tag{5}
\]
**all** their tables lie in $B_\rho(A)$. For $\ell=O(\log N)$ (5) **fails** for the padded budget $s=N^a$ at fixed $h\ge1$. The meaningful power and exponential bounds below use $\ell$ as input length.

For completeness, approximate an OR on bits $z$ by one minus the product of the zero indicators of $a_0$ independently chosen uniform parities of $z$. At zero this is exact. Else error is $2^{-a_0}$. Complement for AND and leave affine gates exact. On any fixed input, the probability of a first erroneous gate is bounded by the union bound on the tests of the *true* predecessor words. The formal degree is at most $a_0^h$. Thus some fixing of the coins makes at most $L/65536=\rho$ mistakes over the whole table. Restricting the column bits gives the eight polynomials. A row with an error accounts for at least one mistake. This is the elementary [Razborov–Smolensky approximation](https://theoryofcomputing.net/articles/v022a007/v022a007.pdf) used also in [20A §5](../seam_20a_asymmetric_pcp_and_nonaffine_3n/SEAM_REPORT.md).

Consequently at every fixed $h\ge1$ we cover any fixed polynomial budget in $\ell$, even $s=2^{\lfloor c m^{1/(3h)}\rfloor}$ for any fixed $0<c<1$ eventually. One may take any fixed exponent below $1/(2h)$ by changing the degree cutoff while keeping $d=o(\sqrt m)$. No improvement of the known depth lower bounds is claimed. Any circuit model having approximants in this same tube is covered. The class may include arbitrary bit changes in the stated error budget. A constant loss of address bits to reach a length $4j+18$ is harmless. For a cover at all intermediate raw lengths, use the construction on one full subcube of that length and pass all other bits through, using one independent seed per extra bit. Pinning address bits preserves the circuit hypothesis. Use the corresponding identity factors for translated keys.

### 4.2 The joint distance test

Take two disjoint blocks of the row bits of the same odd size $b_0=m/2+O(1)$, rounding down. Put their strict majorities $f_1,f_2$ in the first two columns of $Y_*$ and zero elsewhere. Each of $f_1,f_2,f_1+f_2$ disagrees with **every** degree-$d$ polynomial on at least $1/2-o(1)$ of the rows. For the sum, fix the other block and all other bits before applying the same majority bound. The additive constant is immaterial.

Here is the numerical form of [Smolensky's argument as presented by Filmus, §§2–4](https://www.cs.toronto.edu/tss/files/papers/Smolensky.pdf). With $b_0$ bits put $k=\lfloor(b_0-d-1)/2\rfloor$. For a set $S$, let $r_k(S)$ be the rank of restrictions of degree-$\le k$ polynomials to $S$. On the support of a degree-$d$ polynomial, this space is self-orthogonal. The sum over the cube of the product of two representatives times that polynomial vanishes by degree. Hence $2r_k(S)-|S|\le0$. On the lower half by weight, $r_k=\sum_{i\le k}\binom{b_0}i$ by triangularity on the weight ball. The excess changes by at most one per edited row. Comparing the lower half with the support of the complemented approximator therefore gives at least
\[
 2\sum_{i\le k}\binom{b_0}i-2^{b_0-1}
 = 2^{b_0}\big(1/2-O((d+1)/\sqrt{b_0})\big)
\]
mistakes, using the central binomial estimate.

For an alleged approximation write $r=f_1+P_1$, $s'=f_2+P_2$. The integer identity
\[
           2[r\lor s']=[r]+[s']+[r+s']
\]
forces row distance at least $(3/4-o(1))T>21T/32$. This two-column device matters because a scalar guarantee near one half would lose to the allowed mask density. It proves $Y_*\notin\operatorname{im}G$ for (3), and $(0,Y_*)$ is outside the local image by (4).

The white-box algorithm needs the indicated row and column organization, or a supplied invertible change of output coordinates which it simply undoes in the appropriate direction. It writes that word and, if used, zeros for the pass-through extension. It even tolerates arbitrary payload logic at zero syndrome as long as the mask support and baseline constraints remain valid. It does not recognize an arbitrary circuit as equivalent to this presentation. In particular the result is **not** a polynomial algorithm for all three-local or quadratic AVOID.

### 4.3 A concrete reason the transfer stops

The two majorities have ordinary Boolean circuits of size $O(m)$. To compute each one, repeatedly replace triples of equally weighted summands by carry and sum bits until two binary numbers remain, add and compare. Each full adder reduces the total number of bits by one. Select a column with constant extra gates. Thus the exhibited hole itself must be **covered** for unrestricted superlinear charged or MC budgets. Padding only makes that obstruction easier. Changing the interpolation decoder without changing the zero-syndrome hole cannot work.

What was avoided is a common key for a depth-restricted class. In particular choosing $N$ polynomially related to $L$ did not put a $>N^a$ general lower bound on a logarithmic subcube. The locality and degree obstruction in §2 is exactly attained in the decoded restricted problem, and gives necessary bounds for unrestricted covers. It is no dual characterization of unrestricted circuit hardness. For example a family with a fixed hard bit in its interpretation could make the bad set empty, invalidating even the one-measurement argument. For the original matching keys the easily listed sparse tables need not have preimages at all.

## 5. Architectural audit

### 5.1 The three interfaces have different clocks

| Input from the other tracks | Legitimate composition | Residual obligation |
|---|---|---|
| [18A §§1–2](../seam_18a_ports_clockgap_and_matrices/SEAM_REPORT.md), 20B §§5–6 and 19B §1 | Fix a common program and turn the specialized charged cone into one unique-trace network. A hard full table beats any such cone below the volume estimate. | Only a positive log power in P or a square root of a log at the stated QP clock after joining the two cases. The no-ports Fourier graph has linear MC. |
| [17B §1](../seam_17b_williams_6n_codesign/SEAM_REPORT.md), [19A §§5–7](../seam_19a_adaptive_period_3n_influence/SEAM_REPORT.md) and 20A §§1–5 | A sound fast upper estimate of a signed score on **one** guessed word can contradict the unary nondeterministic hierarchy if every sufficiently large yes length has a successful guess. | The score is evaluated on the actual edge distributions. The existence of a short unrestricted circuit does not give a supported representation or a fast estimator. |
| 18D §§3–5 and 19B §3 | The same polynomially described key must serve all rows. A local hard table from one mask suffices in the Korten reduction with NP inversion. | The order minimum has a universal comparison. Polynomial evaluation given the minimum does not select it deterministically. |
| §§1–4 here | Polynomial networks for the selector predicates, and an avoidable local generator in the depth-restricted case | The former count over hidden bits. The latter misses a linear-size ordinary function. Neither implements the unrestricted selector. |

The audit uses the consequences stated in the cited reports as inputs. In particular the [November list-distinctness application, Theorem 2.2 as used in 19B](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/obstruction.tex#L40-L55) and the subsequent local clock adaptations are upstream results, independent of §§1–4. This is an audit of the three proposed implications across the portfolio, without independent re-refereeing of every track.

**Volume into selection.** In 19B the public width is $\ell$ and the time is polynomial in $2^\ell$. The table for the distinctness predicate can itself be computed by a circuit of $O(\ell^2)$ gates by pairwise comparisons. The P endpoint in 20B has some fixed polynomial charged upper bound too. At $d'=O(\log N)$, any fixed polynomial in $d'$ is $o(N^a)$. Even QP time at $d'$ gives $2^{(\log\log N)^{O(1)}}=N^{o(1)}$ circuit size. The small-width processor of 18A running in $2^{O(\sqrt{d'})}$ also fits. None can literally be the omitted $N^a$-hard table. At width $N$ the unconditional lower bound $N(\log N)^{O(1)}$ does not reach $N^{1+\epsilon}$. The conditional ports argument for a power uses large batches to pay for arbitrary linear maps. Dropping that case assumption or applying the bound to MC via uncharged affine gates loses the proof. Querying a symmetric oracle for the existing hard table does not increase its minimum circuit size.

**Selection into volume.** The minimum of a total polynomial-time order has the polynomial witness-plus-universal description in 18D. By (1) even this entire fixed-level predicate has polynomial trivalent volume. In the input-oblivious case one can simply hardwire the one key for that length and run the polynomial evaluator. The construction's budget exponent varies with the lower bound. This completely accommodates lower bounds against each fixed polynomial in a larger uniform class. Neither a common polynomial upper exponent for all those evaluators nor a single NP language outside all polynomials follows.

**Selection into the Williams simulation.** At address width $N=m_0+O(\log m_0)$ in 20A, let $B$ bound the absolute coefficient mass. The yes score is zero and the no score at least $1/2$ for every word. An edge-bit error $1/(8B)$ suffices. Changing a word on a set of mass $\delta$ under the weighted endpoint law changes score by at most $2B\delta$. Membership in the radius-$\rho$ tube on uniform addresses need not control this quantity. A bit supported on one codimension-$c$ subcube vanishes on a $1-2^{-c}$ fraction of inputs and is identically one on that query image. The score verification clock is $2^{N-\omega(\log N)}$ including every guess and all consistency checks. Merely reading a dense length-$2^N$ table already fails. An order minimum whose comparison needs a counterplayer cannot be guessed without sound verification. Summing over hidden variables of a polynomial trivalent network is likewise no deterministic time bound. Sampling tuples or checking one successful path in (1) does not verify its signed sum.

For a power target one could instead assume $\mathrm E^{\mathrm{NP}}\subseteq\mathrm{SIZE}(N^{1+\epsilon})$ and use the canonical word of 20A. One needs a sound fast certificate for a yes word under that *whole* assumption. Testing $3N$ products would not even cover the resulting budget by direct conversion. Conversely a $3N$ MC exclusion need not yield a power. The lookup counterexamples of 19A and 20A obstruct specific exact representations. Their own small probabilistic degree permits other estimators. No general hardness of estimation is inferred.

### 5.2 Avoidance, local data structures and natural tests

* For exact ordinary circuit truth tables one can use the universal description-to-table generator. Testing a specified preimage-existence instance is the MCSP question at the stipulated basis and budget. Asking for a nonimage is a search problem. [Korten](https://arxiv.org/abs/2106.00875) gives completeness via polynomial-time reductions with NP. A local cover is precisely a nonadaptive bit-probe representation of the row answers on the covered family, allowing an arbitrary encoding into the seed. The generator may output extra tables. See [Korten–Pitassi–Impagliazzo](https://eccc.weizmann.ac.il/report/2025/030/) for the broader connection. Our locality-three upper bound uses decoded keys and separate check coordinates. It does not give a three-probe data structure for an arbitrary raw AC$^0[2]$ truth table.
* In [Ren–Santhanam–Wang](https://eccc.weizmann.ac.il/report/2022/048/) the class, stretch, and oracle calls of an avoidance reduction are part of the guarantee. See also the small-stretch considerations in [ITCS 2026, §1 and Table 1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.79/LIPIcs.ITCS.2026.79.html). General reductions of low-depth avoidance and the earlier local rigidity reductions are relevant precedents. [Chen–Li](https://eccc.weizmann.ac.il/report/2023/206/) give conditional hardness for restricted avoidance. It would be incorrect to turn that into an unconditional lower bound on one fixed family. In particular locality four by itself at stretch one is **not** a license to invoke a large-stretch algorithm.
* The 17C signing threshold for pure signed product pins is $\lceil951301u/256909\rceil$ outputs on $u$ input bits. The mixed sufficient count adds $u$. The $18/5$ floor has the narrower scalar-pricing hypotheses of 17C. At stretch one both tests miss. The 19B adaptive affine tests need reachable measurements, and a degree-two map on $u$ inputs with $u+1$ outputs fails the fixed-degree dimension comparison against $2j$ seed degree at output degree $j$. The avoidance proof here uses the global organization of the checks and the maximum mask support on one chosen syndrome.
* The 19B matching reduction has $A_0=b_N(s)+b_N(N)+1=\Theta(s^2)$, $b_N(s)=s(2N+s+1)+N+s+1$, $L'=\Theta(A_0 N)$ and $d'=\lceil\log(32A_0)\rceil$. Even the original $\Theta(A_0)$ savings for the stronger local lists give a vanishing relative gain at the shortened scale. The short decoder actually certifies a minimum additive saving of order at least $N\log A_0$. For $s=N^a$ and one hard restriction, $N=2^{\lfloor m/(3a)\rfloor}$ gives $d'\le m$ eventually and $s=2^{m/3-O(a)}$. A deterministic polynomial-in-$N$ selector with this restriction would give exponential charged hardness in E by padding. A global-only key has no such implication without a short restriction. The reverse Korten tree in 19B uses NP prefix inversion for child pairs and for the stretch-one chain. We have not removed these queries.
* [Li](https://arxiv.org/abs/2310.17762) supplies single-valued symmetric avoidance. For the input-oblivious order form see [Hirsch–Volkovich–Williams](https://eccc.weizmann.ac.il/report/2026/250/) and the stretch conversion in 18D §4.1. These bounds cannot be silently read as deterministic $\mathrm{FP}^{\mathrm{NP}}$. A table test rejecting all small circuits and accepting a $2^{-O(\ell)}$ fraction in $2^{O(\ell)}$ time would distinguish a sufficiently secure PRF at those exact parameters, as in [Razborov–Rudich](https://mit6875.github.io/PAPERS/natural_proofs.pdf) and 18D §5. The nonimage property is coNP on the supplied key, and a particular deterministically chosen word has density $2^{-L}$ among $L$-bit tables. Neither gives such a natural test by itself.


### 5.3 A stronger quantitative obstruction for unrestricted MC tables

Even for extremely short addresses, the preimage has to include many actual easy truth tables. Here is an elementary improvement on charging a full conjunction per point. For any support of $t\ge1$ points on $\ell$ address bits,
\[
 \mathrm{MC}(\mathbf1_S)=O\!\left(\sqrt{t(\ell+1)}+\ell\log(2t)\right). \tag{6}
\]
On a current set of size $w$, choose a binary linear hash into $p=\lceil\log(2w)\rceil$ bits. The expected number of colliding pairs is $\binom w2/2^p<w/4$. At least half the points can therefore be stored as singleton buckets in some hash. Store one flag and the entire address in a bucket. Verify the flag and equality on a query to exclude false positives. Recurse on the omitted points and XOR these disjoint memberships. The hash choices and tables are nonuniform for this circuit upper bound.

For a table of $Q=2^p$ addresses and $b=\ell+1$ outputs one can use $O(\sqrt{Qb})$ products. If $Q\le b$ compute all indicators by a prefix tree in $O(Q)$ products and read out affinely. Otherwise split the address into blocks with $u$ and $v$ possible values, $u$ a power of two within a factor two of $\sqrt{Qb}$ and $uv=Q$. Compute both sets of indicators. Each output combines $v$ arbitrary affine combinations of the $u$ indicators with the corresponding $v$ selector bits by $v$ products. The bill is $O(u+v+bv)$. Sum the geometric series and the $O(\ell)$ verification overhead per level. This proves (6).

In particular, for $s/(\ell\log(2s))\to\infty$ with $s^2/\ell\le 2^\ell$, every positive-stretch cover of all MC-$s$ tables, even with a surjective linear key decoder, needs $\Omega(s^2/\ell)$ ANDs by (2). At $\ell=2\log s+O(1)$ with enough table positions this is $\Omega(s^2/\log s)$. This rules out a cheap affine perturbation in that range. It does not force large locality, high degree or expensive avoidance. The linear-in-$L$ upper cost in §3 was for a different target class. Neither the matching sampler nor the clean history is assumed to map onto all these tables.

### 5.4 First target for the next milestone

**My choice is a list hitting hard *charged* tables, with deterministic NP screening.** The target is a power lower bound for $\mathrm E^{\mathrm{NP}}$. It allows a search subexponential in the truth-table length and only requires infinitely many successful lengths. It requires no simultaneous inversion algorithm for unrelated AVOID instances, no proper PRG and no proof that every hole is recognizable in P.

For specificity let $N$ be the final input width, $s=\lceil N^{11/10}\rceil$ and $N$ large. Use a dense binary-gate description of length
\[
 b_N=(2s+1)\lceil\log(s+N+2)\rceil+4s,\qquad
 d_N=\lceil\log(2 b_N)\rceil,\quad M_N=2^{d_N}.
\]
The bound allows two indices and a four-bit truth table per gate and one output index. Use $d_N$ public inputs, padded constants and dummy gates. Invalid descriptions give zero. Thus the table map $U_N$ has $b_N$ seed bits, $M_N=\Theta(s\log s)$ outputs, and image exactly the corresponding small tables. Here $d_N<N$ eventually. Constants in the exponent are inessential.

> **Open object.** A uniform deterministic $2^{O(N)}$-time procedure on $1^N$ lists $M_N$-bit strings, at least one outside $\operatorname{im}U_N$ for infinitely many $N$. An equivalent presentation uses an $O(N)$-bit index and $2^{O(N)}$ time per candidate.

**Transfer.** In order, query NP to check whether a candidate has a preimage. A witness for image membership is a gate description, checked explicitly on all rows. On the first no answer use that table, else zero. The selected bit on the first $d_N$ inputs defines a single language in $\mathrm E^{\mathrm{NP}}$. Pinning the remaining inputs proves charged size $>s$ at every successful length. This excludes $O(N^{1+\epsilon})$ for any $0<\epsilon<1/10$ in the eventual sense. It gives no almost-everywhere bound without a stronger list. Allowing NP in the list generation step would still suffice at this clock. No MCSP hardness assumption is used.

**Three numerical tests.**

1. $2^{b_N-M_N}$ bounds failure of a uniform table. The deterministic target may spend $2^{O(N)}=2^{O((M_N/\log M_N)^{10/11})}$ trials, but listing descriptions costs $2^{\Theta(M_N)}$. A proportion bound alone does not locate a good trial. A count of $2^{O(N)}$ candidates is too small to win by cardinality.
2. Projecting $U_N$ to $O(N)$ independent linear bits and seeking a missed syndrome **cannot** work. For fixed $c$, any $cN$ such bits are realized by a table of weight at most $\lfloor cN\rfloor$ costing $O(N\log N)<s$. Even the adaptive certificate version of §2.2 needs more than this many measurements. Listing settings of a short index which each produce a *full table* has a different quantifier order.
3. A candidate algorithm where every fixed-index bit function has charged size $\le s$ on $d_N$ inputs necessarily fails. This rejects the direct QP, P, and small-width list-distinctness substitutions above and also the explicit majority pair. One should test this obstruction before studying the quality of the list. In particular a fast indexed generator in the original address width could be too easy. The time allowance here is in the much larger parameter $N$.

**Why this target.** At $s=N^{11/10}$ the unstructured universal evaluator has description order $N^{11/10}\log N$ for charged size, versus $\Theta(N^{11/5})$ for the matching MC budget and $\Theta(N^{16/5})$ free bits for its shortened generator. One can afford a list, a membership oracle and failure on infinitely many lengths. The full P matching selector would already give exponentially hard tables in E. The strong NP volume target is impossible in the stated model. The quantitative Williams alternative needs an estimator or a sound short certificate for the actual canonical proof at a superlinear budget. This ordering is a research judgment, not an equivalence of these problems. I do not know a list meeting the displayed target. A solution of the list problem alone would still be far from $\mathrm{NP}\not\subseteq\mathrm{P/poly}$.


## 6. Reproduction and limits

Run [the probe](probe_seam21c.py) from this directory with assertions enabled.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B probe_seam21c.py)
~~~

It uses the standard library, a fixed seed and integer or rational arithmetic for the finite inequalities. It checks its CPU affinity.

| Check | Observed result |
|---|---|
| Internal sums | All 16 exterior assignments for two coordinates. Constructed volumes 16 for direct counting and 58 for signed support, including equality trees. These are realized sizes, with no minimality claim. |
| Rank and OR | Widths 1 through 5, final count rank 5, support rank 31 over both fields, Boolean and finite-support min-plus rank 5. Full degree and the mask lower bound through five cells. |
| Isolation | All 256 predicates on three witness bits and all affine maps at the selected widths, grouped by zero fiber. Minimum singleton probability $15765/65536$. A 23-filter simultaneous list, then all 65,536 binary four-by-four relations under two alternating quantifiers. |
| Locality | 3,060 normalized four-output sets on three seeds, including 2,676 of full affine rank, none surjective on all triples. Single missing point on the path. Maximum nontrivial Walsh sum 64 of 512 for the three-local example. |
| MC | 84 generated quotient tests with varied stretch, raw kernels, dimensions and small-weight omissions. 11,680 exact membership queries after linear hashing and split lookups. |
| Mask translation | 256 actual linear masks, first tower transition with 240 source points and 16 children each. All 1,024 shifts with one required block in the small four-symbol model. |
| Compiled cover | 4,096 monic selector polynomials, maximum 48 active rows of 64. All supports of at most three blocks with two sampled error patterns each, 186 complete reconstructions with arbitrary sampled check strings. Another 20 low-weight raw checks and payloads. The local implementation has 56,104 checks and saves 78 bits. |
| Distance | All 16,384 pairs of affine predictions on two triples give minimum joint distance 28 of 64. Exact central binomial sums at three larger widths, the depth/error ledger, six pairs of tower sizes and the mask count inequalities. |
| Transfers | Padded one-gate table screening, 4,340 rank-three systems on five coordinates, 4,096 signed-score comparisons, 16 spare-bit permutations, 12 matching budgets and 10 charged list budgets. |

For the compiled test the selector is a monic quartic over $\mathbb F_8$, with the three-bit linear functionals as row labels. Its payload is Reed–Solomon on 64 points over $\mathbb F_{64}$ with 48 coefficients. Six independent baseline bits give a constant row. The toy target uses 64 different symbols, so the inactive rows alone refute it. The implementation emits each guessed binary gate's check and reads back the full word. The test for low-weight raw outputs takes the baseline zero. It also checks that post-product offsets do not spread. A development version mistakenly included a pre-product payload shift in the exterior translation. Reconstructing a prescribed output caught it. The current probe represents the direct payload term by a repeated-input product, so disabling product values computes the intended translation.

The finite code examples use genus zero. They do not compute Riemann–Roch bases of the infinite tower. The large-width checks test the inequalities and the first field transition. The majority tests exercise the distance argument separately from the compiled cover. They do not claim the asymptotic distance at six bits. No finite experiment verifies the upstream spectral theorems, the hierarchy theorem or any open separation.

**Final disposition.** **KILL** superpolynomial unrestricted field volume for NP. **ESCALATE** the three-local construction, all-syndrome proof and lower bound for the decoded restricted class. **MUTATE** general selection to the concrete list problem in §5.4. The polynomial-time selector for unrestricted small-circuit tables, the original matching selector, the power lower bound in $\mathrm E^{\mathrm{NP}}$ and P versus NP remain unresolved here.
