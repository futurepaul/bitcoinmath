# Seam 17D · What survives composition?

## Executive result

There are two complete routes to a **charged** superlinear lower bound here. Neither requires a gate-by-gate linearization of a Boolean circuit. Both import external theorems. §3 can be read and used independently of §4. All new arguments below are paper arguments, including the modification of the clock argument in §4. No formal verification or priority claim is intended.

* **§3 is the short route.** One scalar bit testing the odd coefficients in the *upward product of Track 82* costs $\Omega(M(\log M)^\eta)$ unrestricted binary gates for some $\eta>0$. It is in P. The bound survives $t$ jointly computed copies, with a factor $t$, for $1\le t\le w^2 2^w$, $M=2w\,2^w$, including $t=M$. One parity contraction converts its entire circuit to the many-list tensor. There is also a direct tagged-permutation restriction of a packed sparse Fourier test over the exact group and field of 16A.
* **§4 is the higher-risk route to review first.** Either the full Boolean Fourier graph has trivalent volume $\Omega(N\sqrt{\log N})$, or a fixed predicate evaluated by independent short parity counts has volume $\Omega(n^{1+\epsilon})$. Joining the modes gives a single language in $\mathrm{DTIME}(2^{O(\sqrt n)})\subseteq\mathrm E$ with $\Omega(n\sqrt{\log n})$ full-basis size at **all sufficiently large lengths**, also with a batch statement. This uses the no-ports uniform-destinations lemma and the **proof** of the port clock gap. The new step is to change which private jobs the processor accepts and show that the diagonal still uses only those jobs. The unrestricted clocked GapP tensor by itself would not give this running time.
* **§1 gives a simultaneous result.** There is a polynomial-time even involution with $\mathrm{MC}\ge 5N/2-O(\log N)$. Every nonzero linear output parity has $\mathrm{MC}\ge 3N/2-O(\log N)$ and superlinear charged size. The MC ingredient is the December 14 directional-disperser result, also noted in 15B. The construction here extends the output argument to an invertible matching. It does **not** establish $3N$ MC.
* **§2 leaves the literal polynomial-radius question open.** A linear full-domain circuit would supply a maximal-order product coding gap and trigger the second branch of §4. At $r=N^\delta$, $0<\delta<1$, the sparse promise prevents this inference. A packed input of length $\Theta(r\log N)$ and a dense array of length $2N$ have different budgets.

An $n\sqrt{\log n}$ lower bound does not exclude polynomial size. No separation of P and NP follows. The external literature already includes [a superlinear many-list bound](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/obstruction.tex#L40-L55) and [an infinitely-often $\mathrm E^{\mathrm{NP}}$ circuit result](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex). The point of the reductions is to identify the exact problem, resource, quantifiers and clock that carry through.

## Common conventions and audit standard

Each ledger records **(1)** upstream family and model, **(2)** downstream acceptance, **(3)** total cost including conversion, and **(4)** adversary or failure test. Subcases with different contracts have their own rows. MC counts binary products with arbitrary free affine combinations and unrestricted reuse. A charged $B_2$ gate is any binary Boolean function. XOR and AND with constants simulate it within a fixed factor. A clean Toffoli circuit on restored zero auxiliaries with free affine operations gives an MC program of at most its Toffoli count by recording the toggles. The converse inequality is unavailable.

In the trivalent model over a specified field, vertices have at most three incident **bits**, and unpinned paired bits are summed over. Local entries multiply. Volume counts vertices plus wires including exterior legs. Charge both gate tables and binary copy trees. Thus a Boolean predicate circuit of size $S$ on $m$ inputs pinned to accept has volume $O(m+S)$ with one consistent trace per accepting word. A $t$-output circuit pinned at every output costs $O(m+S+t)$. An ignored input has a free-value unary table. This is the [BitTensorGauge](../../../RhoFloor/BitTensorGauge.lean) construction and [the local scalar bridge](../../../RhoFloor/Cat0TrivalentTransfers.lean#L507-L553). The latter takes a many-list **hypothesis**. Below it is supplied externally. A parity sum over free guesses is a tensor contraction, never a claim that a Boolean circuit can do exponential summation for free.

## 1. Inside-out deletion, directional flats and an invertible matching

### 1.1 Four-part ledger

| Test | 1 · Family and model | 2 · Required acceptance | 3 · Payment | 4 · Adversary and verdict |
|---|---|---|---|---|
| 1a | 16A §C, independent total $F^{\times b}$, MC | All tuples, one common history | $t\ge(b-l)c+l(\rho+1)$, $l\le\min(\mu,b-1)$ | A large mixed span is legal. Track 82 supplies an upper bound at an exponential batch. Kill superlinearity from multiplying a linear floor. |
| 1b | One coupled map, including MM, shift, inversion and the 16E permutation | After substitution the task is exactly $TF$ on the free coordinates | Equation (1) below tracks all lost dimensions. One extra kernel vector per deletion plus lost outputs gives at most $N+\rho$. | Coupled outputs merge or become new products. Test a flat on which 16E is the identity. Kill the unqualified recurrence. |
| 1c | Guarded involution on $N$ bits, MC and separately charged $B_2$ | Every input and every nonzero output mask, with efficient inverse | $N-1$ products removed once, then the directional bound. In charged size add $O(N)$ gates per output test. | Even the address bits must be hard. Cheap nonlinear common signals still exist. Escalate the permutation construction, retire the $3N$ claim. |

### 1.2 What a nonlinear deletion actually pays

Use [16A §C](/home/futurepaul/dev/bitcoinmath-wt-leap16a/rhofloor/sketches/blueprints/leap_16a_return_fare/LEAP_REPORT.md#L111) with $A$ the affines, $W$ their span with all products ever formed, $J$ the sums of block-local functions, $d(W)=\dim W-\dim A$ and $\mu=\dim((W+J)/J)$. The first product outside $J$ has operands formed after a local prefix. For a varying operand $f_j+u$, choose words with $f_j(p_e)=e$ and put $X_j=p_u$. Replay the prefix of the retained blocks first. The discarded block and its local prefix signals are affine in the now available bit $u$. This justifies the timing even if $u$ is nonlinear. It gives a linear substitution on **signal spaces**, respecting products. For separate outputs the lost local inputs and output directions minus their images, together with the killed mixed product, are independent kernel vectors. This is why 16A gives its bound, including $5b,6b,4b$ on the [Track 84 examples](../../frontier_tracks/track84_alien13b_reversibility_2x_bijection_and_nonsharing/PROOF_DRAFT.md).

For a coupled target let $U=A+\langle F_i\rangle$, $\rho=\dim U-\dim A$ and use primes for the retained variables. Set $U'=A'+\langle TF_i\rangle$ and $\rho'=\dim U'-\dim A'$. Put
\[
 e=\dim(TU/U'),\qquad
 \kappa=\dim\ker(T|_W)-\dim\ker(T|_U).
\]
Here $U'\subseteq TU$ and $e\le1$ since every removed input is affine in $u$. Subtracting the two rank-nullity equalities gives
\[
 \boxed{d(W)=d(TW)+\rho-\rho'-e+\kappa.} \tag{1}
\]
In particular a killed product buys an extra vector only if it is outside $U$. For a nonlinear $u$ one must also account for $e$. Stripping dependent replayed products computes the restricted map for at most $d(TW)$ products. The residual problem need not retain the old decomposition. If one can prove only $\kappa-e\ge1$ per step, the certified contribution telescopes to $\rho_0-\rho_{\rm final}+\#\text{steps}$. With terminal output rank alone it is at most $\rho_0+N$, or $N+1$ for a scalar. Larger kernels would require additional information about the history.

* **Paid negative control.** Take inputs $a,b,c,d$ in blocks $(a)$ and $(b,c,d)$. Form $bc$, then $q=(a+bc)d$, then $ad$ as output. Under $a=bc$, the history excess drops from three to two, and $ad$ becomes $bcd$. The two-dimensional charge for “one output plus the killed product” fails. Here $\rho=\rho'=1$, $e=1$, $\kappa=2$. Even without slack, $F=(ac,bc)$ can be computed by $(a+b)c$ and $bc$. Setting $a=b$ kills the first product, which was already in the output span.
* **Matrix multiplication.** On $2n^2$ input bits, partition into rows of $A$ and the shared $B$. Freezing all but one row gives a vector of functions of that row **and the same $B$**. Replacing a row by $p_u$ turns its output into $p_0B+u(p_0+p_1)B$. If $u$ is nonlinear in $B$, the latter terms need not even be quadratic. Deleting a row with one varying entry $u=B_{11}$ and all other entries zero gives $B_{11}B_{1j}$, independent modulo affine for $j\ne1$. One cannot book $n$ lost outputs. Repartitioning by inner index makes each output an XOR of $n$ block-local products. Those individual products are not prescribed outputs. A lower bound for a degree-capped program also cannot be applied to an unrestricted history.
* **Shift.** For a fixed address the data map is a permutation of wires. With the address block substituted by two words the result is $S_0x+u(S_0+S_1)x$. Each new product can use the same $u$. [Track 82](../../frontier_tracks/track82_alien12c_subcubic_bls_and_tripled_toffoli/BRIEF.md) already supplies a one-hot plus convolution upper bound in MC conditional on the multiplier price. It gives no charged linear-size claim.
* **Inversion.** Setting high bits to zero along a fixed subfield preserves a smaller inversion there. The adversarial first operand need not select a subfield. For a literal failure take $K=\mathbb F_{16}$ and retain $H=\mathbb F_4$, inside $K=H\oplus\theta H$. Put the second coordinate equal to the bit $u(x)\in\{0,1\}$ on $H$, where $u$ is one exactly at a fixed nonzero word of $H$ (two-bit product of literals). The restricted inverse differs from $x\mapsto x^2$ at exactly that word and has a nonzero component outside $H$ there. It is non-affine, whereas inversion on $H$ is affine. A local product realizing $u$ and a mixed factor testing the removed coordinate realize this choice. Even the rank of the smaller target can change.
* **Local predicates.** For fixed locality $d$, Shannon expansion uses $O(2^d)$ ANDs per output of a Goldreich-style map, with arbitrary overlap. Constantly many rounds of $O(N)$ such gates with intervening affine diffusion still have linear MC. Growing the number of rounds does not give separate prescribed intermediate outputs.
* **16E itself.** [Its construction §§2–3](/home/futurepaul/dev/bitcoinmath-wt-leap16e/rhofloor/sketches/blueprints/leap_16e_blind_permutation/LEAP_REPORT.md#L42) moves only $H\cup X$, contained in the union of cost $\le .60201N$ and weight $\le .34085N$. In each complete local block of length $L$, there exist at least two words of weight $\ge .6L$ and cost $>.8L$ for large $L$. The layer at $\lceil .6L\rceil$ has $2^{(H_2(.6)+o(1))L}$ elements, while the local size test bounds low cost by $2^{.8L+o(L)}$. Freeze about $.8N$ bits in whole blocks to either of two such strings. Every completion has cost at least $(.64-o(1))N$ and weight at least $(.48-o(1))N$. Pick a differing bit as $f_j$ and order the pair accordingly. For every $u$, even a nonlinear one, the permutation on the substituted graph is identity on physical words. This is a legal escape from an argument universal in the first mixed operand. It does not imply that an optimal program has such an operand. The full clean two-end proof uses reversibility and both actual endpoint spaces. Its $2.2611N-3$ cannot simply be substituted for $c=\mathrm{MC}$.

[Tracks 72](../../frontier_tracks/track72_alien7c_strassen_uhlig_collapse/PROOF_DRAFT.md) and [82 §1](../../frontier_tracks/track82_alien12c_subcubic_bls_and_tripled_toffoli/PROOF_DRAFT.md) use $b=2^n$. The proposed $b=n$ is outside this invocation. For output width $\le n+1$ the explicit per-copy price is at most $(3n+5/2-8/2^n)\mu_{\rm mult}(n+1)$, with $\mu_{\rm mult}$ the field multiplier cost. The $O(n^2 4^{\log^* n})$ amortized bound is an upper bound. There is no $\Omega(n^2)$ premise. Even tabulating a very hard small block of growing width leaves the allowed case $l=b-1$, with a guaranteed cost of only $c+(b-1)(\rho+1)$. A lower bound on $\mu$ from a hypothesized saving does not exclude the saving.

### 1.3 A working substitute for repeated deletion

Use [Braulov et al., Theorem 1.1 and Lemmas 3.3–3.4](https://arxiv.org/pdf/2612.22834#page=5), with the explicit function from [Li–Zhong, affine non-malleability](https://arxiv.org/abs/2404.17013). A bit $D_m$ is a $k$-directional affine disperser if every nonzero direction in each affine flat of dimension at least $k$ has nonconstant derivative there. One can take $k=O(\log m)$ in P. For clarity, near-uniformity of one output bit even given its translated value with error $<1/2$ precludes either constant derivative. The translation by a nonzero vector is fixed-point-free.

Here is the scalar argument, to locate the extra half. Through **two** prescribed points one can linearize each successive prefix gate for one affine constraint. If both operands change, fix their XOR. Otherwise fix one unchanged operand. On this flat the product becomes affine. A program for $D_m$ needs more than $m-k$ gates. Cut after $m-k$. Write the remaining $s$ products using $2s$ prefix-affine contributions $T(x)$ and earlier suffix products, and write the answer as $c(x)+H(T(x))$ with $c$ prefix-affine. If $2s<m$, two inputs collide on $T$. Linearize the prefix through those points. Along their difference $T$ is now invariant and $c$ has constant derivative, a contradiction. Thus
\[
 \mathrm{MC}(D_m)\ge L_m=m-k+\lceil m/2\rceil .
\]
This accounts for the prefix once. After the interface has $m$ bits it may contain $x$ itself. Reapplying pigeonhole at another boundary is unjustified.

**An even permutation on exactly $N$ bits.** For all large $N$ reserve $r=3\lceil\log_2 N\rceil$ header bits. Assign each coordinate $i$, including each header coordinate, the tripled binary codeword $c_i$ for its zero-based index. For data positions take the guard “header equals $c_i$”. For a header position take “header equals $c_i$ off $i$”. These disjoint cylinders lie in disjoint radius-one Hamming balls. Each is invariant under its own toggle. In each cylinder take the first $N-r-1$ data bits other than the target in natural order. Designate one mode bit $b$, one unused bit, and $m=N-r-3$ bits $z$. Toggle coordinate $i$ by
\[
 g(b,z)=
 \begin{cases}
 D_m(z)&b=0,\\
 \operatorname{EvenList}_w(z_{[M]})&b=1,
 \end{cases}
 \qquad M=2w\,2^w\le m
\]
with $w$ maximal. EvenList means that every record value occurs an even number of times. Fix everything outside the cylinders. This is a uniform polynomial-time involution $P$, since neither guard nor predicate sees the target. Each transposition has a distinct mate from flipping the unused bit, so the permutation is even.

For **every** nonzero output mask $\lambda$, choose $i$ with $\lambda_i=1$ and fix its guard, the target, the mode and any unused bits. Then $\lambda\cdot P(x)+\lambda\cdot x$ is exactly the chosen predicate. The first slice gives MC at least $L_m$ for the mask. The second gives charged size $\Omega(N(\log N)^\eta)$ by §3.1, since $M=\Theta(N)$ and a parity costs $O(N)$ charged gates. Both claims also hold for the inverse.

In particular $\rho=N$. In an MC program for $P$, solve the $N-1$ homogeneous equations killing the coefficients of the **last** $N-1$ products in a mask, as in [Braulov et al., Corollary 1.2](https://arxiv.org/pdf/2612.22834#page=7). A nonzero solution exists and its remaining products form a prefix. Thus
\[
 T_{\rm clean}(P)\ \ge\ \mathrm{MC}(P)\ \ge\ N-1+L_m
 =\tfrac52 N-O(\log N).
\]
The construction uses a different matching from 16E. It deliberately leaves cheap common nonlinear signals, for example the indicator of a fixed unused header word outside all guards. Its strength is separation for **every linear mask**. Even a balanced output parity of this uniform even permutation beats $N$ MC.

Now apply 16A literally. For $b$ copies and historical mixed dimension $\mu$,
\[
 t_{\rm AND}\ge b(N+1)+\bigl(b-\min(\mu,b-1)\bigr)(L_m-2).
\]
Separately, §3.1 gives $\Omega(bN(\log N)^\eta)$ **charged gates** for $b\le w^2 2^w$ even when the copies are fully mixed. Restrict independently in every block and undo the affine part at linear total cost. The first estimate cannot borrow the second estimate's logarithm. In the suggested packing of $N$ copies of an $N$-bit block, $N>2^w$ but $N=O(w2^w)\le w^2 2^w$ eventually. The strengthened batch check in §3.1 therefore gives a **permutation on $D=N^2$ bits** with $\Omega(D(\log D)^\eta)$ charged gates despite arbitrary mixing. Even one prescribed nonzero output parity per block suffices, using possibly different masks in the different blocks. This last claim concerns the vector of those $N$ bits. On a mask the two-bit interface method alone is capped near $1.5N$, hence near $2.5N$ after output elimination.

## 2. What a cheap Fourier circuit would actually manufacture

### 2.1 Four-part ledger

| Test | 1 · Family and model | 2 · Required acceptance | 3 · Payment | 4 · Adversary and verdict |
|---|---|---|---|---|
| 2a | [16A §A](/home/futurepaul/dev/bitcoinmath-wt-leap16a/rhofloor/sketches/blueprints/leap_16a_return_fare/LEAP_REPORT.md#L57), $2N$-bit XOR/AND DAG | One circuit on the ordinary bit ball $B_r$ | One packing, distribution and $N/M$ suffix calls | All distinct suffixes, also adaptive linear projections. Kill immediate self-recursion. |
| 2b | [Track 76 §Fourier](../../frontier_tracks/track76_alien9b9a10a_highgirth_subwraparound_matus_vgrn/PROOF_DRAFT.md#L72) glued as **Boolean** DAGs | Full data words for every translation, independent messages in parallel | $2S+O(N)$ gates, $O(S+N)$ edges, $N$ slots per edge | Nonlinear internals allowed. Escalate the gap and §4 dichotomy. No use of a universal routing conjecture as a theorem. |
| 2c | Same algorithm promised only on $B_r$ | Every call must be legal, also after contraction | Subgroup width $\Theta(r)$, or a cut carrying at most $O(r\log(N/r))$ bits for polynomially sparse inputs | A unit input already leaves the promise on the second call. Mutate to two forward checks. |
| 2d | [16B](/home/futurepaul/dev/bitcoinmath-wt-leap16b/rhofloor/sketches/blueprints/leap_16b_clock_with_a_seam/LEAP_REPORT.md#L151) and [16C](/home/futurepaul/dev/bitcoinmath-wt-leap16c/rhofloor/sketches/blueprints/leap_16c_echo_atlas/LEAP_REPORT.md#L214) | Same board, slots, alphabet and all-message history | Fixed-clock scalar delivery and finite-board rates are separate budgets | Unknown expander-like DAG, nonlinear local encoders. Kill direct substitution of those constants. |

### 2.2 Try to build it first

Use $G=\mathbb F_3^{2h}$, $N=9^h$, $K=\mathbb F_4$, $\omega^2+\omega+1=0$ and $(Lx)_f=\sum_u\omega^{f\cdot u}x_u$. Bit weight is in the basis $(1,\omega)$. With $s$ active symbols 16A supplies, for $1\le s\le N^{1/16}$,
\[
 C(N,s)\ \le\ O(N)+(N/M)C_{\rm full}(M),\qquad s^8\le M<3s^8 .
\]
Here the input guarantee is at most $s$ nonzero symbols, sufficient for $B_s$. For radix three this is $O(N\log(s+1))$. On importing [the finite Fourier upper bound](https://github.com/openai/math/blob/main/lean/docs/379.md) it is $O_\epsilon(N(1+\log s)^{1/2+\epsilon})$ **with charged bit gates**, as every fixed-field operation costs $O(1)$. Above the $1/16$ cutoff use that upper bound at full length. Thus even at $r=N^{1/4}$ or $N^{1/2}$ the $N\log N$ cost of that particular radix schedule is avoidable. Neither improvement reaches linear size for fixed positive $\delta$.

After packing $(a_i,b_i,v_i)$, a prefix frequency $f$ needs the transform of
\[
 z_f(b)=\sum_{i:b_i=b}v_i\omega^{f\cdot a_i}.
\]
Distinct suffixes keep **all** $s$ terms for every $f$. Running the same construction at $M$ requires $s\le M^{1/16}$, already false for growing $s$ at $M\asymp s^8$. Ignoring that prerequisite would choose essentially the same $M$ again. Reducing the exponent of the packing polynomial merely changes this stopping scale.

**Even adaptive linear changes of basis need not thin the list.** Fix $0<\delta<1$ and $\epsilon>0$, $s=\lfloor N^\delta\rfloor<N$ growing polynomially. Whenever the range is nonempty there are $s$ distinct positions with at least $s-o(s)$ singleton fibers for **every** full-rank linear suffix projection of range size $M\ge s^{1+\epsilon}$. Sample positions without replacement. At each exposure the conditional probability of a previously seen projection is at most $2s/M$ for large $N$ and $\delta<1$. For $u=\lceil s/\log s\rceil$, the probability of at least $u$ repeats is at most
\[
 {s\choose u}(2s/M)^u\le (2e\,s^2/(uM))^u=\exp(-\Omega_\epsilon(s)).
\]
Union bound over $\exp(O((\log N)^2))$ ternary matrices of all eligible widths. Fewer than $u$ repeats leave over $s-2u$ singletons. Their values never vanish, including after frequency-dependent phases. This argument addresses the first suffix step, with no independence assertion about the resulting family of transforms. Nonlinear hashing may pack efficiently, but arbitrary relabeling destroys the tensor-product character equation used for distribution. The dual-basis routine recovers a list and then still invokes a sparse transform. A small sample set solves identification without supplying the $N$ output symbols for free.

### 2.3 Full-domain consequence with no internal linearity hypothesis

Let $D_a$ multiply frequency $f$ by $\omega^{f\cdot a}$, and let $S_a x(u)=x(u-a)$. Orthogonality gives $LS_a=D_a L$, $L^{-1}=JL$ with $J$ index negation, since $N=1$ in $K$. Two uses of the alleged Boolean circuit give
\[
 x\ \longmapsto\ J L D_a Lx=S_a x.
\]
Only the **computed function** is used in this identity. A fixed topology uses a constant-size local bit circuit per multiplier with constants set by $a$. Even when $a$ is supplied at runtime, all its phases can be grown together by appending digits along a ternary tree of $O(N)$ vertices. These translations have order at most three. The entire group still acts regularly, which is the property the routing argument needs.

Use one binary data plane, set the other to zero, and read one plane. Split high fan-out by copy trees, give each input and output its own leaf, and use a separate constant or local table wherever needed. Total uses of operands are linear in the number of binary gates plus outputs. Hence the bounded-degree DAG has $E_0=O(S+N)$ edges and degree at most four even after forgetting orientations. In lane $a\in G$ put the independent message $m_{i,i+a}$ at input $i$. At output $j$ take lane $j-i$ to recover $m_{ij}$. All lanes execute in one topological order. This implements the [Track 77 product protocol](../../frontier_tracks/track77_alien10c10b_oct2026_ceilings_and_productlili/PROOF_DRAFT.md#L78) with $N$ bits broadcast per vertex and one bit per pair. A copy tree is paid for once in the topology and carries the full vector in a run.

For $4\cdot 3^d\le N$ the clipped sum of terminal distances is at least $N^2(d+1)/2$. A flow at pair rate $1/(\alpha N)$ therefore requires
\[
 N(d+1)\le 2\alpha E_0 .
\]
The familiar $8\alpha S$ uses the specific Track 71 edge budget $4S$. Here use the **composed** graph price. If $S=O(N)$ along an infinite sequence, no $\alpha=o(\log N)$ can cover these graphs. This is a working counterexample to that proposed routing inequality. It is internally consistent with 11C's smaller gap. Track 77 bounds the exponent by $1/2$ under a specified binary self-tensoring size law. The alleged circuit family need not obey that size law.

The [11C audit](/home/futurepaul/dev/bitcoinmath-wt-alien11c/rhofloor/sketches/blueprints/alien_hunter_11c/ALIEN_HUNT_11C.md) correctly warns against extracting a linear circuit from the degree-one ANF. The singleton coefficient of an AND includes the pointwise product of both singleton tables. At radius one 16A's planted computation is already linear-size. A truly bit-linear DAG would give a field-linear circuit by running the binary matrix on $K$-inputs in the first plane, extending XOR linearly to $K$, and combining the two outputs with weights $1,\omega$. Agreement on unit bits would suffice in that restricted case. The construction above keeps the nonlinear gates, so it cannot invoke the linear lower bound. Euclidean pair distances average cuts. The stronger **no-ports** alternative in §4 uses an entire class of spectral spaces.

The 16B twist saves deliveries on fixed hardware, $21$ against $25$, with both $25$ under the storage tariff. There is no window deadline here. The 16C Heawood and Tutte–Coxeter bounds $9942840/36900499$ and $108/883$ concern their specific pairs and capacities. No capacity-preserving projection from this DAG to either board was provided. The $5/6$ test is a repeated-demand DAG requiring one linear field, with nonlinear supremum one. Writing the *answers* as elements of $K$ does not impose linearity on the encoders. The glued Boolean history already satisfies simultaneous replay and common decoding. Any stronger inequality must exclude that whole history at the proposed cost.

### 2.4 Sparse graph gluing and the exact loss

$L e_0$ has bit weight $N$. Thus the second invocation on the dense spectrum fails the promise even for $a=0$. There is a legal repair for **graph checking**. For a proposed translated word $z$ also inside the ball, compare $Lz=D_aLx$ with two forward calls. On legal inputs this comparison is exact by invertibility. It does not directly generate $z$ in a causal circuit.

In particular take $H\le G$ of size $q=3^{\lfloor\log_3 r\rfloor}$ for $1\le r<N$. Allow arbitrary binary data on $H$, zeros elsewhere, and $a\in H$. Both words stay legal. One can also recover the full transform on a subgroup of size $\Theta(r)$ by allowing both planes on a subgroup of size $\le r/2$, pinning outside to zero and reading a complete set of dual representatives. The latter method supports a genuine shift **circuit** there. Under no ports the graph test forces $S+O(N)\gtrsim q\sqrt{\log q}$, with the $O(N)$ charge for tests or pins. This already gives a superlinear floor for $r=N/(\log N)^\beta$, $0\le\beta<1/2$, in that branch. At polynomially sparse radius it loses to the ambient cost.

More generally, a separator consisting entirely of $p$ legal ball words has at most $|B_r|^p$ states. A transfer of $k$ independent bits across it requires $k\le p\log_2|B_r|\le pr\log_2(2eN/r)$. The same restriction holds for tensor rank across a cut factored through these states. For $k=\Theta(N)$ this needs $\Omega(N^{1-\delta}/\log N)$ such words. This kills constant-call full-rate routing **through that separator**. It permits architectures with substantial bypasses, and permits a lower bound of a different kind on the sparse task.

## 3. Wildcard · A single output bit from Track 82 carries a many-list lower bound

### 3.1 Four-part ledger and the exact reduction

| Test | 1 · Family and model | 2 · Required acceptance | 3 · Payment | 4 · Adversary and verdict |
|---|---|---|---|---|
| 3a | Track 49 matching parity, Track 82 product, BitTensorGauge and external many-list | One bit on every list. For $t$ lists require all $t$ answers, or their AND | $O(S+tM)$ trivalent volume over $\mathbb F_2$, one use of the joint circuit | Zero records, arbitrary repetitions, complete sharing between lists. Escalate. |
| 3b | Same lists and field, moving evaluation points or coefficient vector | All odd power sums zero, or all values of a supplied polynomial zero | Output checks and free coefficient legs cost $O(tM)$ | A fixed polynomial does not give variable coefficient legs. Escalate only the stated targets. |
| 3c | 16A packed locations, same fixed alphabet and Fourier kernel, external Tagged.Hard | Test equality of two profiles, including repeated and missing tags | $O(2^w w)$ bits and linear overhead. The ambient grid has $\Theta(4^w)$ sites. | A dense-grid circuit gets a much larger budget. Escalate the packed version only. |

Let $s=2^w$, $M=2ws$. Work on $s$ words of $2w$ bits. The imported [many-list theorem, Theorem 2.2](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/obstruction.tex#L40-L55) gives some $\eta>0$, for every sufficiently large $w$ and every $1\le t\le 2^w$, such that a trivalent bit network over $\mathbb F_2$ computing the **product** of $t$ independent distinctness indicators has volume $>tM w^\eta$. See also the external [BatchDescent.hard and manyList declarations](https://github.com/openai/math/blob/main/lean/OAI/LinearAlgebra/MatrixExponent/BatchDescent/Hard.lean). The headline batch range alone misses the suggested square packing by a logarithmic factor.

**Check the additional factor.** We will use $1\le t\le w^2 2^w$. It is contained eventually in the range $t\le 2^{w^{1+\eta}}$ of [the external manyList_full declaration](https://github.com/openai/math/blob/main/lean/OAI/LinearAlgebra/MatrixExponent/BatchDescent/Hard.lean#L18-L22). There is also a direct parameter check in [the paper proof](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/list.tex#L106-L187), so the model here can be taken verbatim from the paper. In the no-ports case the uniform-destinations step already works for arbitrary $t$. In the port case put $h=w-1$, $Q=2^h$. The descent starts with $j=Q^2$ processors of width $\ell=\lceil h^b\rceil$ and never decreases $j$. Choose $b>\max(5,2/\xi)$ where $\xi$ is the processor batch exponent. As in the proof choose the target exponent $\eta<\min(a/4,b\delta/4,1/4)$ for descent saving $a$ and processor hardness exponent $\delta$. The sole upper-bound use of $t$ is the partially filled last batch of tagged tests. Its normalized charge with replication $d\ge1$ is now
\[
 \frac{tQh^{1+\eta}}{dj\ell}=O(h^{3+\eta-b})=o(1).
\]
Thus the same iteration for size per exterior bit $x$ gives $x'\le h^{-a/2}x+h^{2\eta}$. Initially $x$ is polynomial in $h$. After a sufficiently large fixed number of steps, $x=O(h^{2\eta})=o(\ell^\delta)$ and $j=Q^{2+o(1)}\le 2^{\ell^\xi}$. All intermediate sizes remain between $Q$ and $Q^4$ after normalization. This is the same contradiction. We may shrink $\eta$ to a common positive exponent throughout.

Let $E_w(x)$ be one iff every multiplicity in the list is even. Over $K_w=\mathbb F_{2^{2w}}$ take the upward product from [Track 82, §1](../../frontier_tracks/track82_alien12c_subcubic_bls_and_tripled_toffoli/PROOF_DRAFT.md#L11),
\[
 A_x(T)=\prod_{i=1}^s(1+x_iT).
\]
Then
\[
 E_w(x)=[A_x'(T)=0]=[\text{all odd coefficients of }A_x\text{ vanish}].
\]
A polynomial with zero derivative in this perfect field is a square. Each nonzero record labels a distinct linear factor. The zero record contributes a unit, but its multiplicity is then even too since $s$ is even. This predicate is explicit in P even without field arithmetic, by counting equalities per position. A fixed field representation if needed is uniformly constructible by exhaustive search in time polynomial in $M$ since $2^{2w}=s^2$.

The [Track 49 matching proof](../../frontier_tracks/track49_neon_sortforge_mc_tagged_hard/PROOF_DRAFT.md#L29) cancels non-involutions and retains partial matchings. Group its terms by the set $I$ of covered positions. A block of $d>0$ identical selected words admits zero perfect matchings for odd $d$, and $(d-1)!!$ perfect matchings for even $d$, an odd number. Empty blocks cost one. Thus the residual summand is exactly the even-multiplicity indicator for the selected sublist. Padding to $s$ inputs yields the identity
\[
 \boxed{\operatorname{Distinct}_w(x)=
 \sum_{z\in\{0,1\}^s}
 [\bigoplus_i z_i=0]\ E_w(z_1x_1,\ldots,z_sx_s)
 \quad\text{in }\mathbb F_2.} \tag{2}
\]
Indeed even selection leaves an even number of zero pads. Equivalently, the surviving selectors form the kernel of the matrix of one-hot columns for the values $x_i$. Its size is $2^{s-\#\mathrm{distinct}(x)}$, odd precisely in the injective case. The parity pin is essential if the input contains zero.

Given a size-$S$ circuit for $t$ independent tests, form a **single** network as follows.

1. Introduce $ts$ local selector bits. For each of $tM$ record bits mask it by its selector with a binary AND. Use equality trees to feed masks and the parity constraints. Pin all $t$ selector parities to zero.
2. Use the entire joint circuit once, including any cross-list gates, and pin its outputs to one. Alternatively use one output computing the conjunction. All masks, parities and internal values are forced for each exterior word and each selection. Selectors are independent summed indices.
3. The contraction is the product of (2) because the **output truth function** factors. No decomposition of the circuit was used. The volume is $O(S+tM)$, whence
\[
 \boxed{S=\Omega(tM w^\eta)=\Omega(tM(\log M)^\eta).} \tag{3}
\]

The free sum is on the lower-bound side, where the external theorem explicitly covers it. This is also why using a small approximate mean instead of exact parity, as in some verifier variants, would not work. No non-sharing premise was needed. A run outputting all coefficients, or just the odd ones, also obeys (3) since one zero test per bit costs $O(tM)$. Padding by ignoring trailing input bits gives scalar families on all large lengths, since consecutive $M$ have bounded ratio.

### 3.2 Two further consequences at the same budget

**Power sums.** For $1\le j<s$ put $p_j=\sum_i x_i^j$. All even multiplicities give zero. Conversely, if the odd-indexed sums vanish then $p_{2j}=p_j^2$ gives the rest, and $p_0=s=0$ by characteristic two (constant monomial). Grouping by the $d$ distinct record values gives a Vandermonde matrix on rows $0,\ldots,d-1$ applied to the vector of multiplicity parities. Its determinant is a product of nonzero differences, so this vector vanishes. Thus (3) already holds for zero testing the $s/2$ odd sums, or for outputting them. It is also the logarithmic derivative identity $A'_x/A_x=\sum_{j\ge1}p_jT^{j-1}$. No new paid field multiplication is required of the reduction.

**Multipoint evaluation.** As a second direct proof, give a circuit the $s$ moving points $x_i$ and the $s$ coefficients of $P$ of degree $<s$ over $K_w$. Require only the bit $[\forall i,\ P(x_i)=0]$. Sum over the $M$ coefficient bits as internal wires. With $d$ distinct points the evaluation map has rank $d$, by interpolation, so the sum counts $|K_w|^{s-d}$ polynomials modulo two. This is again Distinct. The $2M$-input scalar problem and full multipoint output obey (3). These are genuine charged lower bounds for natural operations of the tree. Track 82's final interpolant for a **fixed truth table** does not vary as an input. The same argument cannot sum over hardwired coefficients or charge a dense free-XOR matrix as one trivalent gate. In [16D §Shared-gate truth tables](/home/futurepaul/dev/bitcoinmath-wt-leap16d/rhofloor/sketches/blueprints/leap_16d_sabotage_compass/LEAP_REPORT.md#L177) the public row is fixed at wiring time. Giving that row a runtime address changes the task.

### 3.3 A genuinely sparse ternary Fourier version

Use the external [Tagged.Hard definition](https://github.com/openai/math/blob/main/lean/OAI/LinearAlgebra/MatrixExponent/Tagged/Hard.lean) and [theorem](https://github.com/openai/math/blob/main/lean/OAI/LinearAlgebra/MatrixExponent/BatchDescent/Hard.lean#L15-L16). Its inputs are $s=2^w$ payloads $y_j$ and $s$ records $(a_i,b_i)$, all fields $w$ bits. It tests whether $i\mapsto a_i$ is a permutation and $b_i=y_{a_i}$. Its trivalent size is $\Omega(sw^{1+\sigma})$ for some $\sigma>0$.

Take $h=\lceil\log_3 s\rceil$, $Q=3^h$, $N=Q^2$. Interpret a binary word as the **integer rank** of its address in $\mathbb F_3^h$ by reading its integer in base three. Write $\iota$ for this injection. The packed problem's input convention is binary ranks. A circuit that accepts only unpacked trits would require a separate conversion budget.

For a list $R$ of $s$ locations $(a,b)$, each contributing the symbol one with repeats added in $K=\mathbb F_4$, read just
\[
 Z_R(f,j)=\sum_{(a,b)\in R}\omega^{f\cdot\iota(a)+\iota(b)_j},
 \quad f\in\mathbb F_3^h,\quad 1\le j\le h.
\]
These are exactly the samples $(f,e_j)$ of the original transform. There are $Qh=O(sw)$ of them. Equality of two such profiles implies equality after an inverse transform in $f$ in the mathematical argument. At address $\iota(a)$ the recovered entries are the sums of $\omega^{\iota(b)_j}$ for records carrying that address.

Compare $R=((a_i,b_i))_i$ with the canonical-order list $R_0=((j,y_j))_j$. Every required bucket on the latter side has a nonzero entry. Hence every one of $s$ addresses is used at least once by $s$ records on the former side. There is exactly one per address. The $h$ phases distinguish all payloads. The converse is immediate. **No inverse transform is implemented by the reduction.**

Thus a single bit testing whether the samples vanish on the concatenated list $R\Vert R_0$ has charged lower bound $\Omega(sw^{1+\sigma})$, by wiring the canonical tags to constants. A circuit computing the profiles on $s$ records can also be used twice, plus $O(sw)$ equality gates. With two unrestricted lists the test is still in P. Its grid has at most $2s=O(\sqrt N)$ active bits. For an exact cap $\lfloor\sqrt N\rfloor$ on the concatenation, take $h=\lceil\log_3(2s)\rceil$ instead. Adding unused trits lets the same scalar test use a larger ambient grid at smaller polynomial radius. The lower bound is **superlinear in packed length**, only $\Omega(\sqrt N(\log N)^{1+\sigma})$ at the square-root scale. It cannot defeat an $O(N)$ dense-budget solver. In particular converting variable locations to a dense array and calling a dense transform is not a linear reduction in packed length.

## 4. The working counterexample · Fourier graph or independent short parity counts

This section is a proposed proof-level specialization of two external November arguments. It does not follow by citing a lower bound for the unrestricted processor. Its crucial point is a bound on **fresh guesses per independent job**, uniform over inputs sent by the diagonal. The finite probe does not verify this part.

### 4.1 Four-part ledger

| Test | 1 · Family and model | 2 · Required acceptance | 3 · Payment | 4 · Adversary and verdict |
|---|---|---|---|---|
| 4a | Full 16A graph, Track 76 glue, exact trivalent networks over $\mathbb F_2$ | Product of graph indicators on all words in every copy | Two copies of the network plus $O(tN)$ local tables | Cyclic, nonlinear, cancellation and arbitrary cross-copy sharing allowed. If characteristic two has no ports, get $\Omega(tN\sqrt{\log N})$. |
| 4b | Port compressor and the 16F principle of keeping independent sums grouped | A fixed total predicate on $n$ bits, product of the answers on $t$ independent inputs | $2^{O(\sqrt n)}$ deterministic evaluation, proposed $\Omega(tn^{1+\delta})$ trivalent volume for $t\le2^{n^\sigma}$ | The public assignments may be correlated. Condition on them first. Cap every private job even on malformed words. Escalate for proof review. |
| 4c | One mode bit and one $n$-bit body, charged full binary basis | Every body, all lengths, one circuit even for the conjunction of $t$ answers | $O(S+tn)$ compilation, linear loss from padding | Never decide port admission in the evaluator. Either fixed branch supplies the lower bound. |
| 4d | Alternative via characteristic zero, Track 74 and 15B/16F verification | Exact counts on the original seeds, arbitrary **charged** witness circuits | $O(n^{1+\gamma})$ volume, exponent $(1+\gamma)(1-\eta)<1$ | Arbitrary dense free masks would invalidate the volume. Separate $\mathrm E^{\mathrm{NP}}$ implication only. |

### 4.2 First branch

Use [the source definition of ports](https://github.com/openai/math/blob/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/prices.tex#L116-L135). In a characteristic admitting ports, some fixed positive degree and some uniform constant suffice for regular multigraphs of unbounded orders to satisfy a squared-distance Poincaré inequality in **all** the corresponding Hadamard spectral spaces. In normalized notation the mean squared distance between independent vertices is at most the constant times the mean along a random edge.

The external [uniform-destinations lemma](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/list.tex#L49-L115) says that without ports, a fixed trivalent topology realizing permutations of $r$ independent bits by changing local tables needs size $\Omega(r\sqrt{\log q})$ if each bit is sent uniformly to a set of $q$ possible destinations. The destinations may be correlated. Its proof uses a simultaneous spectral placement and a graph entropy theorem, beyond Hilbert pairwise pricing.

Take the predicate $A(x,y)=[y=Lx]$ on $4N$ bits. Let a trivalent network of volume $V$ compute $A^{\otimes t}$, i.e. the product of the answers. Contract two copies, with middle registers joined by the graphs of the pointwise maps $D_{a_i}$, one parameter per list. For one list the result at the exposed $x,z$ is
\[
 \sum_{y,y'} [y=Lx]\,[y'=D_a y]\,[y'=Lz]=[z=S_a x].
\]
The solution when present is unique. Computational symbols are in $\mathbb F_4$, but the graph entries and contraction are in $\mathbb F_2$. A fixed topology suffices for all choices of the diagonal at $O(tN)$ additional volume. The two copies may each be arbitrary internally shared networks. Taking uniform shifts, each of $2tN$ bits has $N$ equiprobable destinations in its own plane and list. Thus without ports
\[
 2V+O(tN)\ge\Omega(tN\sqrt{\log N}).
\]
This proves the graph bound and also the full-domain charged transform bound by appending equality checks. A full-domain $O(N)$ Boolean implementation at unbounded lengths would therefore **force** port admission in characteristic two. The argument with zero-one gates also works over the rationals. It uses no global conversion of nonlinear gates to linear gates.

### 4.3 Second branch · Change the processor, retain the diagonal

**External dependency.** Assume characteristic two admits ports. Use the [exact compressor estimates](https://github.com/openai/math/blob/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/compress.tex#L11-L67), [clock-gap construction](https://github.com/openai/math/blob/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/gap.tex) and [batch contradiction](https://github.com/openai/math/blob/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/batch.tex). The source [universal signed processor](https://github.com/openai/math/blob/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/model.tex#L17-L32) can guess $n^{100}$ bits. Enumerating those paths would miss E by a large margin. Nor does the short **input length** of a job imply a short guess tape.

**Replacement predicate $V_n$.** Fix a self-delimiting universal multitape machine convention with finite alphabet and one binary choice per guess. Use a constant number of mode bits, a length-delimited program of length at most $\lfloor n/8\rfloor$, and a data area of $\lfloor n/8\rfloor$ bits, ignoring spare bits. Small exceptional formats return zero. Allow the simulated program to know $n$. Modes are as follows.

1. Constant one for filler processors.
2. Run a deterministic program on the data for at most $n^{100}$ steps and return its acceptance bit. This is for packed checks of bounded-degree vertex tables.
3. Parse the area as a list of private jobs with end or padding marker, length fields of $\lceil\log_2(n+1)\rceil$ bits, each job at most $\lfloor\sqrt n\rfloor$ bits. On each job start **the same program from scratch**, with only that job and $n$ as data. Take the parity of its accepting paths using at most $n^{20}$ steps and $\lfloor\sqrt n\rfloor$ fresh guesses on any path. Timeout, excess guessing, malformed records or invalid programs contribute zero. Multiply the job parities, with empty product one.

The precisions here are intentionally loose. Lengths, markers and the deterministic mode's table encoding can use separate formats. Enumerate a job by padding each shorter path with **forced zeros**, counting it exactly once. There are at most $n$ jobs. The deterministic cost on every string is $n^{O(1)}2^{\lfloor\sqrt n\rfloor}$. Because tapes restart, this is a **sum of enumeration costs** even though the required count is a product. Nothing is assumed about efficient parity counting on general circuits.

**Why the replacement implements the required wires.** We need only the following restricted version of the source clock gap. Write $n^\rho\le\log_2 R\le3n^\rho$, $w_0=\lceil20\log_2(nR)\rceil$ and $T_\pm=R n^{1\pm b}$ with the source rounding, $0<\rho<b<1/20$ sufficiently small.

* The [small-clock wiring](https://github.com/openai/math/blob/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/gap.tex#L118-L165) uses a uniquely extended public trace, including the stream of private jobs. Its deterministic vertex checks fit mode 2. A collection of $\Theta(n)$ bits of local truth tables, literal pins and incident bits is checked in polynomial time, easily within the clock by scanning constant-size records. Reducing the fixed packing fraction for headers or delimiters changes only a constant. Use the source stream in chunks of $\lfloor n/8\rfloor$ bits, with no split job. The per-job length field costs $O(\log n)$ and can be generated in the stream. The clock construction already allows a factor $\operatorname{poly}(w_0)$ for this. There are $O(1+T_-\operatorname{poly}(w_0)/n)<R$ processors after decreasing $\rho$. The pins and pairs still cost $O(Rn\operatorname{poly}(w_0))$ public work to list. On a fixed valid public trace all job inputs, boundaries and padding are forced. The parity of all private completions in one chunk is exactly mode 3. Invalid public traces are killed by the deterministic checks. This proves the wiring claim **modulo two** for machines respecting the new cap. We do not require it for arbitrary private machines.
* The [large-clock simulation](https://github.com/openai/math/blob/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/gap.tex#L166-L292) respects the new cap. Set $a=1/20$, bucket size $B=2^{\lfloor a\log_2 n\rfloor}$, maximum arc width $D=O(B\operatorname{poly}(w_0))$, number of compression blocks $l=\lceil z\log_2 n\rceil$ and $C^l\le B^{1/4}$. Histories, arc bits and exponent claims are chosen **publicly**. Each final position receives a job of length $<n^{1/4}$. There are at most $C^l$ occurrences, each field of at most $C^l(D+1)$ bits. Guess each hidden field once. For each moved initial bucket guess its local row assignment, at most $O(B\operatorname{poly}(w_0))$ bits per occurrence, since its trivalent trace has that size. Relays only check ties. On fixed bits the map-entry tests and exponent scans are deterministic. All nondeterminism within a job is therefore bounded by
\[
 O\big((C^l)^2(D+1)+C^l B\operatorname{poly}(w_0)\big)
 \le n^{3a/2+O(\rho)}<\lfloor\sqrt n\rfloor .
\]
  This estimate counts the actual choices separately from the machine clock. The source gives the private time bound $n^{20}$. For the public clock, put $U=T_+$ and let $P_0=O((U/B)\operatorname{poly}(w_0))$ count initial positions. The three costs are $O((C^l P_0+R+Un^{-z})\operatorname{poly}(w_0))$ for layouts, description literals and surviving arc bits respectively. Choose $2b<\min\{a/2,z\}/2$ and then $\rho$ small after the fixed polynomial exponents. The sum is $o(T_-)$ because $T_-/U=\Theta(n^{-2b})$. The public machine rejects nonadmitted layouts **before** issuing their jobs. For admitted layouts even failed local assignments obey the same bounds. One may reject malformed lengths early. The estimates are uniform over the trace values. In particular one never runs an arbitrary simulated $T_+$ machine inside a private job. Only local **trace checks** are performed.
* Conditional on a public history, boundary bits and exponent claims, the hidden sums are independent. Products of their parities therefore give exactly the source contribution modulo two. The scalar monomial weight is evaluated by the public program over the prime field, keeping the branch for weight one. The outer sum over shared choices remains in the tensor contraction. We do not compute that outer sum in the deterministic evaluator for $V_n$. This distinction is the reason the clock change is possible.

**Close the loop.** For completeness, take $0<\delta<b/2$ and $0<\sigma<\rho$ small as in the batch proof. Suppose for some large $n$ and $1\le t\le2^{n^\sigma}$ a trivalent $\mathbb F_2$ network $\mathcal B$ of volume $\le t n^{1+\delta}$ gives $V_n^{\otimes t}$. Put $R=t2^{\lceil n^\rho\rceil}$. Its indexed description costs $O(t n^{1+\delta})$ words, well below $R/10$ together with fixed code and sizes. It is advice in a **public description**, never advice to the language $V_n$.

Use the restricted wiring above on a stored public program. Call the parity of its successes $Z(D_0)$ for description $D_0$. Replace each consecutive batch of $t$ processors by $\mathcal B$. This preserves the closed scalar even when a wire joins two processors in a batch, since the equality applies to the entire exterior tensor. An evaluator reads the description, generates the literal pins and links, guesses each internal bit once, and checks the product of local entries. Its accepting parity is $Z(D_0)$. Its time is $O(R n^{1+\delta}\operatorname{poly}(w_0))<T_+$ for small enough $\rho$. It has no private jobs.

Choose the public program to accept once on one branch and run the compressed simulation of this evaluator on the actual description on the other. This fits $T_-$, including copying the data. The evaluator just generates wiring from the stored words. It does not recursively execute the code printed there. Thus the genuine public parity is $1+Z(D_0)$, impossible in $\mathbb F_2$. This yields the proposed bound
\[
 \operatorname{vol}_{\mathbb F_2}(V_n^{\otimes t})>t n^{1+\delta}.
\]

The job cap and the use of the compressor's *particular* layout and deterministic entry tests are the lines to audit. Replacing that construction by a black-box promise of $n^{20}$ nondeterministic time would leave a gap. The argument is in the exact bit-network model, independent of any claimed arithmetic border lower bound.

### 4.4 One fixed language and one clock

For length $n+1$ let the first bit choose either $V_n$ or the Fourier graph $A$ at the largest $N=9^h$ with $4N\le n$, ignoring unused bits. At small lengths choose any fixed rule. The graph can be tested by direct summation in polynomial time. The overall deterministic time is $2^{O(\sqrt n)}$ on **every** input. The program makes no choice based on a spectral conjecture.

Pin the mode identically in each of $t$ copies. If characteristic two lacks ports, §4.2 applies since $N=\Theta(n)$. If it admits ports, §4.3 applies. Pinning and compiling a charged circuit into a trivalent network costs $O(tn+S)$ in either case. Consequently, taking the indicated external results and constructions as given, for some $\sigma>0$ at every sufficiently large $n$ and $1\le t\le2^{n^\sigma}$,
\[
 \boxed{S_{B_2}(\text{AND of the }t\text{ answers})=\Omega(t n\sqrt{\log n}).}
\]
Outputting the $t$ separate answers suffices too. At $t=1$ this is an almost-everywhere scalar result in deterministic subexponential time. It **does not** give the same exponent for the polynomial-time Fourier graph unconditionally. If full Fourier has a linear-size family on an unbounded sequence, the second branch gives a power lower bound for $V_n$ itself.

### 4.5 Independent fallback via the charged verifier

There is a shorter, weaker implication if the processor modification is set aside. Apply §4.2 over characteristic zero. A linear full Fourier family forces ports there. The external [enumerable-contraction theorem](https://github.com/openai/math/blob/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/compress.tex#L69-L83) then gives deterministic exact integer contraction of closed trivalent zero-one networks of volume $v$ in $2^{O(v^{1-\eta})}$ bit time for some $\eta>0$. The bounded degree condition holds eventually. Sum all input bits of the Boolean graph of a predicate and pin acceptance. Trace uniqueness gives its actual count.

Use [Track 74's interface](../../frontier_tracks/track74_alien6b_williams_mc_capp_avoid_forcing/PROOF_DRAFT.md#L43) with [15B §3B](../alien_hunter_15b/STRUCTURED_TSEITIN_PROOFS_15B.md#L215) and the [16F contract](/home/futurepaul/dev/bitcoinmath-wt-leap16f/rhofloor/sketches/blueprints/leap_16f_verifier_that_forgets/LEAP_REPORT.md#L5). Guess one **charged** size-$O(n^{1+\gamma})$ witness circuit. Two signed projections and their XOR cost $O(n^{1+\gamma})$ including the seed wiring. Choose a positive rational $\gamma$ with $(1+\gamma)(1-\eta)<1$. Each exact mean costs $2^{o(n)}$. The integer penalty $uv-2uz-2vz+3z+zw$ dominates $uvw$ for every auxiliary answer and attains it at $z=uv$. Its eight single or pair means therefore meet the common-proof soundness gap. Exact counts also allow direct triple tests. Polynomially many calls and $n=m+O(\log m)$ address padding fit $o(2^m/m)$. Using [the unary hierarchy as stated by Williams](https://people.csail.mit.edu/rrw/improved-algs-lbs2.pdf) and [Ben-Sasson–Viola, Theorem 1.1](https://www.ccs.neu.edu/home/viola/papers/AC0PCP.pdf#page=3) as in 15B gives $\mathrm E^{\mathrm{NP}}\not\subseteq\mathrm{SIZE}(n^{1+\gamma})$ in this branch. The local interface does not prove those machine hypotheses by itself. Dense free-XOR descriptions with $6n$ products may need quadratic wiring, which defeats this exponent calculation. The inequality above does not give an arbitrary-MC counting solver.

## 5. What would actually unlock superlinear MC?

The best next test from these welds is an **upper bound for repeated fixed binary matrices**. It can be stated without referring to minimum circuits for a hard predicate. Here are the contracts for this and a separate algorithmic route.

| Test | 1 · Family and model | 2 · Required acceptance | 3 · Payment | 4 · Adversary and verdict |
|---|---|---|---|---|
| 5a | All free affine masks of one MC history as a single matrix | Exact graph tensor with independent exterior bits, over $\mathbb F_2$ | One repeated matrix plus $O(t(n+s))$ trivalent volume for $t$ histories of $s$ products | Arbitrary affine density, feedback and tensor cancellations. Escalate the tradeoff below. The proposed upper bound is open. |
| 5b | 15B/16F, one MC witness of size $n\lceil\log_2 n\rceil$, two projected calls | Sign means on the original seed for every legal query, including singles | Construction and verification plus all transforms in $2^{n-\omega(\log n)}$ | Dense arbitrary masks and all projection overlaps. Grouped evaluation works on the planted case. The general compiler is missing. |

### 5.1 A necessary dichotomy for each actual history

Given a program for $f(x)$ with $n$ inputs and $s$ products, name **all** product values $p$. There is one affine matrix map
\[
 B(x,p)=(L_1,R_1,\ldots,L_s,R_s,\mathrm{answer})
\]
where $L_i,R_i$ use only $x,p_{<i}$. Let $v_t(B)$ be minimum trivalent volume over $\mathbb F_2$ for the product of $t$ graphs $[y=B(x,p)]$. The input and output bits of these graphs are separate exterior legs. They need not be computed causally. Attach the $s$ ternary factors $[p_i=L_i R_i]$ and pin the answer. For each $x$ there is exactly one valid product vector by triangularity. Contraction within or across the copies is therefore legal, giving
\[
 \operatorname{vol}(f^{\otimes t})\le v_t(B)+O(t(n+s)).
\]
Offsets can be handled by flipping output indices. This construction does **not** separately pay for linear maps at every multiplicative depth. Even an implementation of the *constraint system* $y+B(x,p)=0$ after invertible row operations on its equations suffices, with the wiring to the named exterior bits charged.

Apply (2) to this network when $f=E_w$ and $n=M$. There are absolute positive constants $c,C$ such that **every** history and **every** $1\le t\le w^2 2^w$ satisfy
\[
 \boxed{v_t(B)/t+C(n+s)\ge c n w^\eta.} \tag{4}
\]
For example, $O(n)$ products imply that the program's own fixed binary matrix needs amortized trivalent volume $\Omega(n(\log n)^\eta)$ throughout that range. This includes joint implementations using nonlinear internal tables. It rules out all such histories whose entire affine system factors into wiring and sparse matrices of total weight and interface size $o(n(\log n)^\eta)$. One can multiply those factors by ordinary XOR and copy trees. It places no bound on the cost of arbitrary free affine combinations in MC.

### 5.2 Missing object A · A fixed-matrix estimate at a feasible rate

A tempting guess for (4) is a universal $o(q(\log q)^\eta)$ per-copy bound for all binary matrices with both dimensions at most $q$. There is a direct reason for caution. Under no ports the full Fourier map **itself** is a binary matrix whose graph requires $\Omega(tq\sqrt{\log q})$ at every batch by §4.2 (up to padding). Take $\eta<1/2$ without loss. A universal upper bound that strong would first have to imply ports. Small batches also fail by counting. Networks of volume $v$ on $O(v)$ named legs have at most $2^{O(v\log v)}$ descriptions over $\mathbb F_2$. Different matrices have different graph powers. Even allowing an adaptively chosen $t$, if $t\le T$ and $Tq(\log q)^\eta\log(Tq)=o(q^2)$, counting excludes such an upper bound for all matrices.

Instead exploit the **power** gap in §4.3. Consider the following single estimate, only in the port case.

> For every fixed $\epsilon,\xi>0$ and all large $q$, for every fixed binary $q$-by-$q$ matrix $B$, there exists $1\le t\le 2^{q^\xi}$ with $v_t(B)\le t q^{1+\epsilon}$. The same $B$ is used on all columns. Exterior bits are independent. Size includes all local tables and wires. Nonuniform existence suffices.

This is a precise sufficient lemma, **unproved here**. Under ports take the $\delta,\sigma$ of §4.3. If $V_n$ had MC at most $n^{1+\lambda}$, its matrix fits a square of side $q=\lceil 4n^{1+\lambda}\rceil$ by padding. Choose fixed positive $\lambda,\epsilon,\xi$ with $(1+\lambda)(1+\epsilon)<1+\delta$ and $(1+\lambda)\xi<\sigma$. The postulated batch falls within the clock theorem. Closing the product constraints costs $O(tq)$. The result contradicts §4.3. Thus in that case $V_n$ has $\mathrm{MC}>n^{1+\lambda}$ eventually. In particular, granting this one estimate and the clock adaptation, **either** the full Fourier graph has the charged bound of §4.2 **or** a scalar in E has a power MC lower bound. No claim that the first alternative gives an MC bound is intended.

Conversely, in the port branch, a small history would supply one fixed affine graph expensive at **every** admissible batch, including superpolynomial batches. An algorithm for multiplying two variable matrices pays for a stronger task. A table for all $2^q$ inputs exceeds the allowed range for $\xi<1$. Track 82's amortization is in another model and another batch range. Neither settles this fixed-matrix estimate.

### 5.3 Missing object B · One compiler that would bypass the port split

Here is a separate **sufficient** lemma for $\mathrm E^{\mathrm{NP}}$ against superlinear MC budgets. It makes the [16F §5](/home/futurepaul/dev/bitcoinmath-wt-leap16f/rhofloor/sketches/blueprints/leap_16f_verifier_that_forgets/LEAP_REPORT.md#L255) target precise.

* Input is one syntactic $n$-bit MC witness with $\le n\lceil\log_2 n\rceil$ products and a query sign $\chi$ for a single answer or the XOR of two answers under arbitrary signed projections on the same $n$ seeds. Allow one dummy bit for odd $n$. Write $2m$ for the padded width.
* Produce a signed sum of terms using possibly different invertible affine splits $(a,b)$ of the uniform seed into halves. Each term is
\[
 c\,\alpha(a)\beta(b)(-1)^{F(a)\cdot b+a\cdot G(b)}
\]
with polynomial-bit dyadics of polynomial fractional precision, $m$-bit vector maps, and polynomial-time access per table entry. For each term partition all rows $a$ into exceptional singletons and groups labelled by a matrix $H$ and vector $v$ such that $F(a)+Ha=v$ throughout the group. Let $g_j$ count groups plus exceptional rows in term $j$. Give group membership lists or an equally fast enumeration.
* Require exact equality on the seed, or a certified absolute **mean** error at most $1/(24L)$ for $L$ verifier clauses. Include construction and certification in $T_{\rm build}$. For each fixed polynomial clause bound require
\[
 T_{\rm build}+2^m\sum_j (1+g_j)\operatorname{poly}(n)
 \le 2^{n-\omega(\log n)} .
\]
  The compiler may be deterministic or use certificates with sound verification on **every** accepted certificate and completeness for all queries. There is no free search for a good split.

The group sum is obtained by transforming $\alpha$ zeroed off the group, reading its unnormalized Walsh transform at $G(b)+H^\mathsf{T}b$, then summing against $\beta(b)(-1)^{v\cdot b}$. Exceptional rows use direct enumeration. All denominators can be cleared by one polynomial-bit power of two, and summing exponentially many terms adds only $O(n)$ magnitude bits beyond the individual bounds. Normalize by $2^{2m}$ for each term. The sign error gives bit error $1/(48L)$. The penalty of §4.5 has coefficient mass six after writing products as half the sum minus half the XOR. Total clause error is at most $1/8$ against a zero versus at least $1/2$ gap. All eight queries per clause reuse the **same** guessed description. Using [15B's padded hierarchy argument](../alien_hunter_15b/STRUCTURED_TSEITIN_PROOFS_15B.md#L215) gives a language in $\mathrm E^{\mathrm{NP}}$ requiring more than $n\lceil\log_2 n\rceil$ products at infinitely many lengths. This directly excludes eventual linear MC. The weaker $3n$ witness version needs only the $6n$-product query budget and gives an infinitely-often $>3n$ scalar bound. Neither version follows from an algorithm on one planted pair.

**Why this is a real obstacle.** Grouping by $F(a)$ can give $2^m$ groups. Even choosing corrections freely does not solve the general table problem. For a uniform independent random function $F$ on $m$ bits, a fixed affine prediction agrees on $\ge k$ rows with probability at most $\binom{2^m}k 2^{-mk}\le(e/k)^k$. Union bound over $2^{m^2+m}$ predictions at $k=m^2$ gives, for large $m$, a table for which every group has size $<m^2$. One term alone then costs $2^{2m}/\operatorname{poly}(m)$ under this tariff. This example concerns unrestricted tables in a fixed representation. It says nothing about the existence of such a table in a small witness or an alternative split. 16F exploits special support relations that defeat this example on its structured input.

## 6. Verification and verdict

The [finite probe](probe_seam17d.py) uses only the Python standard library. From this directory run

```sh
(ulimit -v 524288 && nice -n 10 taskset -c 7 python3 -W error -B probe_seam17d.py)
```

* The coupled four-bit example loses just one history dimension. The 16-bit toy involution has 56 swaps and all 16 toggle directions on 65,536 inputs. The toy uses a two-bit AND and tests the guard wiring only.
* At nine sites the probe checks all 512 binary words under all nine shifts, all 81 ordered pairs, and the weight-nine spectrum of a unit. The packed test compares 65,536 lists to 256 references by an exact dictionary join. All 6,144 matches are the tagged permutations. Dropping the second payload trit loses injectivity.
* For all 65,536 four-record lists over $\mathbb F_{16}$ it checks odd coefficients, odd power sums, even multiplicities and all 16 selector masks. Equation (2) accepts precisely the 43,680 injective lists. Removing the parity constraint makes 10,920 errors.

These finite checks establish neither the imported theorems nor the asymptotics, clock simulation or compiler hypotheses.

**Kill** the iterative one-product accounting as a path to $3N$, the recursive $s^8$ suffix call at its stopping scale, and the substitution of fixed-board or linear coding bounds into a nonlinear Boolean DAG. **Mutate** the sparse problem to an explicitly priced packed target, and the blind matching to the all-mask involution. **Escalate** (2)–(4) as the shortest fully matched transfers, and §4.3 for independent checking of the processor modification.

**Distance to the requested goals.** With the external many-list theorem, the charged superlinear target is attained for a concrete polynomial-time scalar operation, even on shared batches. The clean and MC floors in §1 are linear. No unconditional superlinear MC result or dense $B_{N^\delta}$ superlinear result for $0<\delta<1$ is claimed. If choosing one missing lemma specifically for **unconditional superlinear MC in $\mathrm E^{\mathrm{NP}}$**, choose §5.3. Even that theorem would concern a different class and a much smaller size threshold than a superpolynomial lower bound for an NP language. These welds yield no proof of $\mathrm P\ne\mathrm{NP}$.
