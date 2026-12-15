# Seam 18C · Avoiding a supplied truth-table generator

## Executive verdict

* **De Morgan formulas pass the quadratic scale.** A single Andreev table avoids every supplied tree with fewer than $c\ell^3/(\log^2\ell\log\log\ell)$ public occurrences for some absolute $c>0$. This is an application of Tal's theorem. No description search, common simplifying restriction or new formula lower bound is needed.
* **The proposed common restriction fails sharply.** At $p=\Theta(\ell 2^r/r)$ one fixed programmable De Morgan tree can realize **every labeling on every affine $r$-flat**, for $r=\Theta(\log\ell)$. Even $s=2^r+O(2^{r/2}r\log\ell)$ bits suffice. This pins down the order of the single-flat enumeration threshold over either basis.
* **Sharing changes the threshold.** A supplied fan-in-two DAG of size $O(\ell)$ admits direct enumeration. Conversely a fixed programmable fan-out-two DAG of size $O(\ell+t)$ realizes all labelings on **every set of $t$ distinct rows** for polynomial $t$. Thus at any superlinear size scale the method of enumerating a small projected image can fail even with arbitrary row selection. There are superlinear positive results under structural conditions below.
* **Sparse errors can be handled at the compiler itself in a restricted range.** At $n=4d$ a modified three-local compiler covers one arbitrary error per row, has positive stretch for $d>9$, and has an explicit hole at every syndrome. The construction extends to $b-1$ errors at $n=b^2d$. Its enlarged image has an exact partition criterion that explains its failure at linear rank and growing $b$.
* **Limits.** No unrestricted superquadratic full-basis formula result, superlinear general-circuit lower bound or Valiant-parameter rigidity construction is claimed. Two premises about the implications of those goals need correction in §§3 and 6.

## Four-part compatibility ledger at entry

1. **Upstream.** Work over $\mathbb F_2$. One evaluator $C(w,x)$, one common $w\in\{0,1\}^s$, all $L=2^\ell$ rows $x$. In a tree $p$ counts public occurrences with multiplicity. In a DAG $S$ counts actual binary gates in the output cone, allowing free wire negations. Use $g$ for the size of circuits **being simulated**. On matrices use side $n$, rank bound $d$ and row cap $t$. Specify the coordinates where the cap is imposed.
2. **Downstream.** Direct avoidance produces a word outside the image. For a compiler let $I_e=\{y:\exists z,\ G(z)=(e,y)\}$ and $D_e(y)=y+\tau(e)$. For the required image $\mathcal S$ the test is $\mathcal S\subseteq D_e(I_e)$ **for every** $e$. Extra decoded words are allowed. An explicit hole in the larger set solves both problems.
3. **Budget.** Polynomial work in $L$ means $2^{O(\ell)}$, with an accessible input of at most that size. Logs are base two. Unbounded private size in a structural statement requires no inspection when the output is independent of the evaluator. For compilers count every input, even inactive allocated positions, and all checks. A matrix algorithm must run in $\operatorname{poly}(n)$.
4. **Adversaries.** Descriptions may be repeated, private gates arbitrary, XOR regions long, fan-out bounded or unbounded as specified. The adversary knows the chosen restriction. A local obstruction has to hold for the same supplied evaluator across all choices of rows. Matrix errors can be simultaneous and unrelated, including at nonzero syndromes.

Local inputs are [17C §1 and §4](/home/futurepaul/dev/bitcoinmath-wt-seam17c/rhofloor/sketches/blueprints/seam_17c_avoid_chasm/SEAM_REPORT.md), [16D's one-sided contract, interpolation and table cuts](/home/futurepaul/dev/bitcoinmath-wt-leap16d/rhofloor/sketches/blueprints/leap_16d_sabotage_compass/LEAP_REPORT.md), and [Track 89's recovery and error statements](../../frontier_tracks/track89_alien15a_valiant_uv_pc_sos_and_4p309_avoid/BRIEF.md). The arguments and [finite probe](probe_seam18c.py) here are mathematical and computational, with no formalization or priority claim.

## 1. De Morgan formulas and the order of quantifiers

### Private bits block even semantic public shrinkage

Take $C(w,x)=\bigvee_{i=1}^{\ell}(w_i\land x_i)$. Every restriction leaving $r$ variables live still needs exactly $r$ public occurrences. For each live $i$, $w=e_i$ selects $x_i$, regardless of all fixed values. Substitution gives the matching upper bound. With independent survival probability $q$ the expected optimum for the jointly represented map is $q\ell$. The same lower bound $r$ holds for any injective affine substitution of dimension $r$, since every parameter affects at least one input coordinate.

The usual theorem for a **fixed Boolean function** of the public variables, in the convention that constants cost zero, is
$$
 \mathbb E_\rho L_{\rm DM}(f|_\rho)
 \le O\big(q^2 L_{\rm DM}(f)+q\sqrt{L_{\rm DM}(f)}\big).
$$
See [Tal, revision 1, Theorem 1.2](https://eccc.weizmann.ac.il/report/2014/048/revision/1/download/#page=3). The second term matters. Even adding it to a putative $q^{3/2}\ell$ or $q^2\ell$ bound for the *joint* tree fails at $q\ell=\Theta(\log\ell)$. Short-circuiting a pair of bare public literals works, but the sibling of a public leaf can be private. The gate $w_i\land x_i$ can become $w_i$ instead of a propagation constant. With both outcomes protected, $(w_i\land x_i)\lor v_i$ becomes a nonconstant private function at either value. Section 2 gives an information-theoretic obstruction also at large $p$.

For each fixed $w$ one may first replace private inputs by constants and propagate. The public tree then has size at most $p$. A statement about $\max_w\mathbb E_\rho L_{\rm DM}(C_w|_\rho)$ does not control $\mathbb E_\rho\max_w L_{\rm DM}(C_w|_\rho)$ or the size of a common programmable tree. Even exhaustive testing of all $3^\ell$ restrictions cannot force a false joint estimate. Computing conditional expectations of an unknown minimum-size formula is a separate issue.

### A deterministic hole through the near-cubic range

**Theorem 1.** For all sufficiently large $\ell$, a uniform $\operatorname{poly}(L)$ algorithm avoids simultaneously every De Morgan evaluator with
$$
 p<c\,\ell^3/(\log^2\ell\log\log\ell)
$$
for a universal $c>0$. There is no $s$ term.

Take $a=\lfloor\log(\ell/2)\rfloor$, $M=2^a$, $m=\lfloor(\ell-M)/a\rfloor$. From the public input read $M$ data bits indexed by $a$ bits, followed by $a$ disjoint blocks of $m$ bits. Return the data bit at the address given by the block parities. Ignore leftovers. This is an Andreev table and takes $O(\ell L)$ elementary bit operations up to addressing overhead.

* Among the possible data strings some truth table $h$ requires $\Omega(M/\log a)$ De Morgan leaves. With $j$ leaves, binary tree shapes number at most $4^j$, the internal labels at most $2^j$ and literal labels at most $(2a)^j$. Sum over $j$ up to a sufficiently small multiple of $M/\log a$ and include constants. Fewer than $2^M$ tables occur.
* [Tal, Lemma 7.1 and §7](https://eccc.weizmann.ac.il/report/2014/048/revision/1/download/#page=13) give $L_{\rm DM}(h\circ\oplus_m)=\Theta(m^2 L_{\rm DM}(h))$ for disjoint blocks. In the one-survivor-per-block distribution every restriction leaves $h$ up to input complements. The tailored shrinkage estimate in that proof gives the quadratic factor without a coupon-collector loss.
* If a common $w$ hit the output, specialize **that** $w$, then specialize the public data bits to the hard $h$. This leaves a formula of size at most $p$ computing $h\circ\oplus_m$, a contradiction. The algorithm never finds $h$. Every possible $h$ is already present in the output.

This is why the positive result coexists with §2. It constrains one function on many slices at once. The logarithmic loss displayed here includes $\log\log\ell$ from counting literal labels. There is no deduction of a constant times $\ell^3/\log^2\ell$ from the proposed shrinkage calculation.

**Transfer test.** For AND, XOR, NOT, expand a binary XOR by $(u\land\neg v)\lor(\neg u\land v)$. Each public occurrence incurs a factor two per XOR ancestor. Thus $\sum_{\text{public leaves }i}2^{a_i}$, with $a_i$ the number of such ancestors, suffices in place of $p$. For a DAG compute the same weighted path count by addition at AND/OR and twice the sum at XOR, starting with public value one and private value zero. Saturate at the comparison threshold. More generally use any certified upper bound on the specialized De Morgan sizes. For example $p\le\ell^{2+\epsilon}$ and XOR depth at most $(1-\epsilon-\eta)\log\ell$ work for fixed positive $\epsilon,\eta$ with $\epsilon+\eta<1$. A long associative parity can first be balanced. Unrestricted XOR costs the parity of $m$ bits only $m$ leaves, so the quadratic composition argument does not transfer.

## 2. The sharp single-flat barrier over both bases

Call a projection useful **for image enumeration** if its image is proper and contains at most $2^{O(\ell)}$ words. This is a necessary condition to list that image and take a hole. It says nothing about testing an implicit invariant of a much larger image.

**Lower side.** On a coordinate $r$-cube with $u$ surviving public occurrences, contract private-only sides and then all maximal unary chains. For $u\ge1$ there are $u-1$ binary branch nodes and at most $2u-1$ chains including the root. Each chain is one of four unary maps. The restricted log-image-size is at most $4u-2$, or one if $u=0$. Enumerating the free maps gives a superset. Choosing the $r$ least frequent public variables gives $u\le pr/\ell$. With $r=\lceil\log\ell\rceil+C$ and $p\le c_0\ell^2/\log\ell$, a sufficiently large fixed $C=C(c_0)$ guarantees $4u+1<2^r$ and $u=O_{c_0}(\ell)$. Enumerate, take a missing word and fill other positions arbitrarily, as in 17C. Conversely shattering every coordinate $r$-cube requires $p\ge(2^r+2)\ell/(4r)$ for $r\ge1$.

### A matching programmable tree

**Theorem 2.** Let $r=\Theta(\log\ell)$ and take sufficiently large $\ell$. There exists a fixed De Morgan formula on $(w,x)$ with
$$
 p=O(\ell\,2^r/r),\qquad s=2^r+O(2^{r/2}r\log\ell)
$$
whose restrictions to **each** affine $r$-flat have full image. The wiring can be constructed deterministically in $2^{O(\log^2\ell)}$ time and has polynomial size. For AND, XOR, NOT replace OR by complemented AND, preserving public occurrences.

Here are the details. A selector for a variable indexed in a fixed set $P$ is the OR over $i\in P$ of $x_i$ AND a private index-equality test. It costs $|P|$ public occurrences. A two-way multiplexer in a tree uses its control twice and each data subtree once. Copies of a selector can share the *private index bits* without sharing gates.

Put $h=\lfloor r/2\rfloor$, $m=r-h$, $a=\lceil\log r\rceil$ and $B=2^{h+1}$. Prepare $B$ slots. In each slot put $a$ fixed sets of permissible coordinates $P_1,\ldots,P_a$ of sizes
$$
 k_j=\min(\ell,\lceil 32j\ell/r\rceil).
$$
Require that for every $m$-subset $W$ of the coordinates, at least $2^h$ slots satisfy $|P_j\cap W|\ge j$ for every $j$. In such a slot one can greedily select $a$ different members of $W$, the $j$th from $P_j$.

**Construction of the sets.** For uniform $k_j$-subsets the mean intersection is at least $16j$ unless the whole universe is used. The lower-tail bound for sampling without replacement gives failure probability at most $\exp(-16j/8)=\exp(-2j)$ using the half-mean threshold. Summing gives $\beta<1/4$ for the sum of failure probabilities. Equivalently use the exact hypergeometric sum
$$
 \beta=\sum_j\sum_{i<j}
 \binom mi\binom{\ell-m}{k_j-i}\big/\binom{\ell}{k_j}.
$$
Initially give every $W$ weight one. For each new slot choose its sets so the sum over $j$ of weights failing test $j$ is at most $\beta$ times the current total. This follows by conditional expectation, deciding in/out for each coordinate of each set, using hypergeometric counts on the remaining positions. Double each bad $W$'s weight once for that slot. At the end the total is at most
$$
 \binom{\ell}{m}(1+\beta)^B <2^{B/2}
$$
since $\log\binom{\ell}{m}=O(\log^2\ell)$ and $B=\ell^{\Omega(1)}$. Thus no $W$ was bad in half the slots. This uses polynomial-bit arithmetic per set and step. The enumerated $W$'s cost $2^{O(\log^2\ell)}$ during construction only. The elementary tail estimate also follows by expanding $\mathbb E[2^{-X}]$ for intersection size $X$ as an average of products of $k_j$ distinct weights, $1/2$ on $W$ and $1$ elsewhere. This average is at most the arithmetic mean raised to $k_j$ by pairwise averaging, giving $\Pr[X<j]\le 2^j e^{-8j}$ in the uncapped case.

**Wiring.** OR all enabled slot outputs. A slot has a guard testing a prescribed pattern on $h$ freely selected prefix coordinates. Its data part is a depth-$m$ decision tree on selected coordinates, with the bottom level numbered one. Every control on level $j$ uses the same index and takes it from $P_j$ for $j\le a$, or from all coordinates for $j>a$. The $2^m$ leaves per slot are private data bits. A literal implementation with separate bits has $2^{r+1}$ data bits. To obtain the stated $2^r$, give each enabled slot a private $h$-bit bank index and replace each data leaf at address $v$ by a private-only multiplexer over data bits $(u,v)$ indexed by that bank. This incurs zero public leaves. The additional private-only tree size is polynomial. Controls, enables, guard patterns and bank indices cost $O(Br\log\ell)$ private bits.

The public cost per slot is at most
$$
 O(h\ell)+2\sum_{j=1}^a 2^{m-j}k_j+
 2\sum_{j=a+1}^m2^{m-j}\ell
 =O(\ell\,2^m/r).
$$
Indeed $\sum j2^{-j}=2$, $2^{-a}\le1/r$, and $hr\le O(2^m)$. Multiplication by $B$ proves the budget.

**Programming.** On $x=Ay+b$ with $\operatorname{rank}A=r$, choose $r$ independent rows of $A$. Those $r$ input coordinates run bijectively over all patterns. Split them into $h$ prefix coordinates and the remaining set $W$. Assign one distinct good slot to each prefix pattern, disabling the others. Its guard tests that pattern and its bank index equals the pattern. Program the cheap bottom $a$ levels greedily from $W$, then the higher levels with the remaining members in any order. Every point on the flat now addresses a distinct private data bit. All labels are attainable by a **single** common assignment. This also covers smaller flats by extension. The formula has no XOR gate to compress.

**Linear shrinkage is sharp even at the larger leaf counts.** For this formula every $r$-flat requires at least $(2^r+2)/4=\Omega(pr/\ell)$ public occurrences in any common tree on the new parameters. This follows from the same unary-chain argument, independent of what private computation a simplifier introduces. Even if each $w$ gets its own tree, the maximum specialized minimum is $\Omega(2^r/\log r)$ on **each** such flat by counting all labeled trees, allowing a constant-size binary basis. For independent survival with $q=2r/\ell$, the live count is at least $r$ with probability $1-O(1/r)$ by the variance bound. Further fixing down to $r$ dimensions cannot increase either minimum. Hence the common expected cost is $\Omega(qp)$ in this regime. Choosing $r$ near $(1+\gamma)\log\ell$ puts $p$ at order $\ell^{2+\gamma}/\log\ell$ for any fixed $\gamma\ge0$. This rules out a uniform exponent above one for the public-only restriction with free descriptions, including when $p$ is already superquadratic.

**Exact consequence for 17C's strategy.** For any public budget $p_{\max}=\omega(\ell^2/\log\ell)$ choose $r=\lceil\log\ell\rceil+f(\ell)$ with $f\to\infty$ so slowly that $r=\Theta(\log\ell)$ and $\ell 2^r/r=o(p_{\max})$. On this one template every smaller or equal flat is full. Every larger flat contains an $r$-flat and hence at least $2^{2^r}=2^{\omega(\ell)}$ different restricted words. There is **no useful affine flat of any dimension** for enumeration. This works even with a cap $s_{\max}=\omega(\ell)$ by slowing $f$ further. In particular, a supposed common simplification to $O(\ell)$ public leaves on the larger flats would contradict the unary-chain count in their parameter coordinates. This last count presumes fixed literal labels and fixed gates in that simplification.

For the separate classical approach of adding subfunction counts over disjoint blocks, the log-count for a block of size $q$ is at most $\min(2^q,\ell-q)$ after fixing one description. Its ratio to $q$ is $O(\ell/\log\ell)$ by splitting at $\lfloor\log\ell\rfloor$. Summing gives the familiar $O(\ell^2/\log\ell)$ ceiling for this accounting. Theorem 2 additionally addresses a supplied programmable shape, arbitrary affine changes and exact local images. It does not exclude several coordinated flats, arbitrary nonlinear measurements, or a global hard word like Theorem 1.

## 3. What the circuit parameters actually buy

### Evaluator size, description size, and Korten's theorem

In a connected single-output fan-in-two cone of $S$ binary gates there are at most $S+1$ distinct sources. Count incoming wires and use connectedness, suppressing unary gates. If $a$ public variables occur and $s_*$ distinct private bits are read, then $s_*+a\le S+1$. Unread private positions, even exponentially many, need no search. If $a<\ell$ return a table distinguishing two inputs differing only in an unused public bit. Otherwise direct enumeration works whenever $s_*=O(\ell)$, in particular at **every fixed** $S\le c\ell$. Evaluate each description on the $L$ rows and take a missing word, for instance the first absent integer among $0,\ldots,2^{s_*}$ when $s_*<L$. The small-length case requires a proper-image promise if the seed bound does not force one.

At $s_*=\ell^2$ the $2^{s_*}=L^{\log L}$ loop is superpolynomial and already $S\ge \ell^2+\ell-1$ if all public bits occur. At $s_*=\ell^k$ it costs $L^{(\log L)^{k-1}}$. A $\operatorname{poly}(\ell)$-gate cone cannot read $2^{\epsilon\ell}$ independent bits. An actually universal circuit for arbitrary $g$-gate DAGs usually has **more** than $g$ program bits. The standard gate list uses $O(g\log(\ell+g))$ bits. Already the functions $\bigoplus_i x_i y_{\pi(i)}$ on two halves give $\lfloor\ell/2\rfloor!$ distinct functions of linear size, forcing $\Omega(\ell\log\ell)$ program bits for that universality.

For a uniform canonical generator whose image is exactly all tables of $g(\ell)$-gate circuits, deterministic polynomial-in-$L$ avoidance at every sufficiently large length is equivalent to a **single language in $\mathbf E$** with size **greater than $g(\ell)$ at every sufficiently large length**. Generate and index the missing table in one direction, and evaluate a hard language at all inputs in the other. The same reasoning with an NP oracle pairs $\mathbf{FP}^{\mathbf{NP}}$ with $\mathbf E^{\mathbf{NP}}$. Ordinary noncontainment with infinitely many hard lengths or asymptotic big-O size conventions needs the corresponding changes of quantifiers and constants.

[Korten, Theorems 9 and 10](https://arxiv.org/pdf/2106.00875#page=19) link **general** Empty/AVOID in polynomial time **with an NP oracle** to a $2^{\Omega(\ell)}$ circuit lower bound in $\mathbf E^{\mathbf{NP}}$. They do not identify deterministic oracle-free avoidance of one polynomial-size truth-table generator with $\mathbf E^{\mathbf{NP}}\not\subseteq\mathrm{SIZE}(\ell^k)$. Likewise, a separate construction for each fixed $k$ need not give one language outside P/poly.

[Valiant's universal-circuit construction](https://eprint.iacr.org/2016/017.pdf#page=6) uses $O((\ell+g)\log(\ell+g))$ gates and control bits. High fan-out in the simulated circuit can first be split with a linear number of copies. Setting switches simulates each desired circuit. Inclusion of those tables suffices for the following implication, without needing every switch setting to encode a small circuit.

* A uniform avoider for **all supplied** $S=O(\ell^2)$ DAGs would yield an $\mathbf E$ lower bound against $g=\lfloor\ell^2/\log\ell\rfloor$ gates, with the universal construction's constant absorbed by the big-O. The same implication holds with fan-out two. A budget of $\ell^2$ private bits suffices after reducing $g$ by a fixed constant factor.
* More generally any constructible budget growing faster than $\ell\log\ell$ (of at most polynomial size here) would permit a constructible $g=\omega(\ell)$ by the same simulation, assuming enough program bits. This implication places no impossibility threshold on such algorithms.

The largest unrestricted actual-gate **order proved sufficient here** is linear. Section 4 gives a matching obstruction for one precise family of algorithms. It would be unjustified to state a largest possible size for all algorithms.

### Eliminating gates with the descriptions still present

Fixing $w$ collapses private gates and gates with a private-only input to constants or unary operations. The number $B_{\rm all}$ of binary gates with two structurally public-dependent inputs bounds the remaining binary size after absorbing unary maps into truth tables. One may apply a conventional gate lower bound to **each specialization**. For scale, [Find, Golovnev, Hirsch and Kulikov](https://eccc.weizmann.ac.il/report/2015/166/) broke $3\ell$, the $3.1\ell-o(\ell)$ result is attributed to Li and Yang, and [Mishra and Santhanam, TR26-260 rev. 1, Theorems 1.1 and 4.1](https://eccc.weizmann.ac.il/report/2026/260/revision/1/download/#page=1) give $4\ell-O(\log\ell)$ for an explicit function over the full binary basis. These numbers measure the specialized circuits. For example, the disperser of dimension $D$ in their Theorem 4.1 avoids when $B_{\rm all}<4\ell-10D$. This literature comparison is independent of the new projection tests.

For a joint public restriction, keep the gates reachable from surviving public sources, without traversing an already propagated constant. The exact structural bookkeeping below works even without value propagation. Let $a'>0$ be the number of active sources, $B'$ the number of gates with two active incoming wires and $F$ the sum of excess fan-outs $(\deg^+-1)_+$ on this active graph. Count wires with multiplicity, include one output stub and discard irrelevant nodes. Then
$$
 B'=a'-1+F.
$$
Indeed all internal nodes have one or two active inputs. Sum outdegrees and indegrees, counting the stub on the output side. Every binary merge stays a known gate. Cut at merges and at unary nodes with fan-out at least two. Contract every remaining unary path to one free map of two bits. Include a unary fork's operation at the end of its incoming path, so every use sees the same result. If $J$ is the number of unary forks, there are at most $2B'+J+1$ paths ending at merge ports, unary forks or the output stub. Edges with no operation need no guess. This bounds the projected log-image-size by
$$
 H_{\rm path}=2(2B'+J+1).
$$
For $a'=0$ use one bit. With $H=O(\ell)$ and $H<2^r$ on $r$ live inputs, enumerate the guesses and extend a hole. All $3^\ell$ public restrictions are affordable for finding such a certificate. With values propagated, if a surviving public variable no longer reaches the output, a pair of rows already suffices.

**A size test without unrolling.** For every vertex $v$ in the original cone let $P_v$ be its structural public support and $f_v$ its excess fan-out. Put
$$
 W=\ell+\sum_v f_v|P_v|.
$$
For a uniform live $r$-set, $\mathbb E[a'+F]\le rW/\ell$ by the union bound on each support. With $J\le F$, $W=O(\ell^2/\log\ell)$ suffices just as in §2. Choose the best set by enumeration or the $r$ smallest weights $1+\sum_{v:i\in P_v} f_v$. This includes arbitrary private-only DAGs and pays for each active fork, regardless of its number of paths to the root. As a concrete separation, carry $z=x_1$ through $\ell$ successive diamonds $z\leftarrow(z\land a_i)\oplus(z\lor b_i)$ and combine with the other public bits by a tree. Add $\ell^2$ private gates and independent bits upstream of the $a_i,b_i$ if desired. The syntactic expansion has at least $2^\ell$ occurrences of $x_1$ while $W=O(\ell)$. This example illustrates the parameter only, since the entire diamond chain also computes a unary map of $x_1$.

### XOR rank, with the coefficient cost included

A second direct test works on the same active graph over AND, XOR, NOT. Rewrite OR using complemented AND first. Mark the $h$ two-active-input ANDs. Treat their outputs as placeholders. Up to any next AND port or the root, gates are affine after fixing $w$ and the public constants. This includes a one-active-input AND, whose slope is a private-dependent bit. For each of the $2h+1$ ports (root included) allow an arbitrary affine function of its reachable live inputs and nearest upstream placeholders, stopping at marked ANDs. Write $R_j$ for the number of these distinct symbols at port $j$. Then
$$
 H_{\rm aff}=\sum_j(1+R_j)
 \le (2h+1)(r+1)+h^2.
$$
The two inputs of marked gate $i$ see at most $i-1$ previous marks and the root sees at most $h$. In a tree each placeholder flows into just one port, improving $h^2$ to $h$. Evaluate in topological order, retaining a single output per shared AND. For an affine public substitution use the rank of the accessible public linear forms in place of the public symbol count, absorbing offsets in the intercept. The same enumeration test applies to $H_{\rm aff}$. For example $h=O(\sqrt{\ell})$ in a DAG or $h=O(\ell/\log\ell)$ in a formula suffices at $r=\lceil\log\ell\rceil+C$ for suitable $C$, regardless of the number of XORs, provided these bounds hold for the chosen $r$.

This counts possible coefficients, even those derived from very long private subcircuits. It does not count a rank-$r$ linear space as $r$ possible vectors. The full-rank local family of §2 defeats every sound exact-image or superset test on one small flat, including this one.

## 4. A sharp obstruction for arbitrary row projections of DAGs

**Theorem 3.** For $2\le t\le\operatorname{poly}(\ell)$ there is one deterministically constructible evaluator of size $O(\ell+t)$, with $O(\ell+t)$ private bits, fan-in and fan-out at most two, and depth $O(\log(\ell+t))$, that realizes every labeling on **each** set of $t$ distinct public inputs. Even the AND, OR, NOT basis suffices. The witness can depend on the set and labels. There is no assertion of statistical independence under a random witness.

**Step 1, short keys.** Use a binary code of length $N=O(\ell)$, constant relative distance $\delta>0$ and a linear-size logarithmic-depth encoder, as supplied by [Spielman, Theorem 19 and Lemma 3](https://www.cs.yale.edu/homes/spielman/PAPERS/linearTimeIT.pdf#page=7). Pad the message to the next supported length within a constant factor. Choose $q=O_\delta(\log(t+1))$ such that $\binom t2(1-\delta/2)^q<1$. Pad the encoded word by fewer than $q$ zeros so it divides into $q$ equal disjoint groups. Its relative distance remains at least $\delta/2$ for large $\ell$.

Select one position in each group by a private index. The multiplexers cost $O(N+q)$ gates **in total**. For two distinct words, let $p_i$ be the fraction of agreeing positions in group $i$. Independent uniform choices leave the pair equal with probability
$$
 \prod_{i=1}^q p_i\le\left(\frac{\sum_i p_i}{q}\right)^q\le (1-\delta/2)^q.
$$
Thus some choices separate the entire sample. They can even be found deterministically by conditional expectation using the product of remaining agreement fractions per pair. The fixed circuit just reads the indices, producing $q$-bit keys.

**Step 2, a geometric sequence of tables.** Initially at most $u=t$ keys remain. For each positive cap $u=t,\lfloor t/2\rfloor,\lfloor t/4\rfloor,\ldots$, allocate $M=2^{\lceil\log(2u)\rceil}$ slots of two private bits each. Use a fresh private binary matrix to hash the key to $\log M$ bits. For a sample of size $v\le u$ a uniform matrix gives pair collision probability $1/M$. The expected number of keys in nonsingleton buckets is at most $v(v-1)/M<u/2$, since a bucket of size $k\ge2$ accounts for $k(k-1)$ ordered pairs. A good matrix exists. One can greedily halve the remaining colliding pairs per output bit by trying all $2^q$ linear forms.

Enable singleton slots and store the required bit. Leave other slots disabled. Recurse only on the unserved keys. Read all tables in parallel, returning the first enabled bit, defaulting to zero. Each previously served key is protected by priority. At the last cap one the construction finishes. Matrix entries, table enables, contents and group indices together specify **one** description for the sample.

**Budget.** The slots cost $O(t)$, and hash computation and matrix bits together cost $O(\log^3(t+1))=O(t)$. The encoder and first selectors cost $O(\ell)$, with $O(q\log(\ell+1))$ index bits. Parallel hash evaluation, balanced table lookup and a priority tree fit the claimed depth. XOR gates have constant-size De Morgan circuit replacements. To bound fan-out without losing log depth, let $P_v$ count directed paths from $v$ to the unique output with $P_{\rm out}=1$. Distribute each signal to uses at successors $u$ by a binary copy tree with leaf depths at most $\lceil\log(P_v/P_u)\rceil$. The Kraft sum is at most one since $P_v=\sum_{v\to u}P_u$. Suppress unary tree nodes. Copy cost is linear in the wire count. On each original path the logarithms telescope and $\log P_v$ is at most the original depth by fan-in two. A copy can use two NOTs. This also handles the private and public inputs.

**Consequence.** For any $S_{\max}=\omega(\ell)$ choose polynomial $t=\omega(\ell)$ slowly enough that the construction fits, likewise for a superlinear private-bit allowance. Up to $t$ rows every projection is full. More rows have at least $2^t$ patterns. Consequently **no projection onto any set of rows has both a hole and a polynomially enumerable image**. This includes adaptive choices of the set from the entire white box. For example on any coordinate cube with $2^r\ge t$, a simultaneous gate elimination in the original fan-in-two model that leaves a fixed programmable DAG still needs $H_{\rm path}\ge t$. Since $J\le F\le B'$ for a nonempty active graph, this forces $B'\ge (t-2)/6$. Eliminating gates separately for each $w$ is outside that assertion. The same obstruction applies to any decoded superset in the original row coordinates, at each syndrome. A translation preserves the sizes of these row projections.

For $t\ge\ell$ the gate and private costs are of the right order for this obstruction. Realizing all labels at $t$ rows requires $\ge t$ private bits, and separating every pair requires every public variable, hence $\ge\ell+t-1$ binary gates. At $t=O(\ell)$ the local saturation and the global brute-force avoider coexist. At $t=\omega(\ell)$ the obstruction concerns explicit lists of projected words. It gives neither computational hardness of finding a hole nor a barrier to general parity measurements on the output.

## 5. A direct 16D test on the DAG

**Shared tables.** Cut the supplied DAG at a list of intermediate outputs $g_j$, each with structural public support $U_j$. Require that the residual from these ports to the root has no further private inputs, or count remaining private inputs as ports of empty support. Known public inputs are free at wiring time. Store the value of each cut gate on its $2^{|U_j|}$ public patterns. All downstream occurrences share that table. One common $w$ fills all tables correctly. Independent entries enlarge the image to $\mathcal S_*$.

On a row set $X$ the exact number of allocated entries touched when every port is read is
$$
 A(X)=\sum_j|\{x|_{U_j}:x\in X\}|.
$$
Ignore unused ports or count their reads conservatively. With all rows, $A=\sum_j 2^{|U_j|}$. On a coordinate cube with live set $R$, $A(X)=\sum_j2^{|R\cap U_j|}$. On an affine flat use the ranks of the corresponding row submatrices of its direction matrix. If $A(X)=O(\ell)$ and $A(X)<|X|$, enumerate the entries, evaluating the arbitrary remaining DAG directly. This is a deterministic avoider with no depth bound. For a constant number of ports each omitting a constant fraction of public inputs the disjoint omitted groups in 17C give such an $X$ at constant cost. For example two arbitrary private-dependent circuits on opposite halves of the variables can feed any public residual DAG through two such ports. Two free variables in each half give 8 entries on 16 rows. Neither cone needs a formula expansion. More generally $\min_{|R|=r}A(X)$ can be found by trying all $R$. Theorem 3 precludes this test succeeding uniformly at superlinear size.

**Actual syndrome bounds.** If each residual row uses at most four distinct table entries, the enlarged generator is already four-local with zero checks. More generally, if the residual has an available small path-sum representation, one may use 16D's determinant construction on it. For a formula residual let $K=1+\#\mathrm{AND}$ and $J=\#\mathrm{leaves}+\#\mathrm{NOT}$ in its path representation over XOR, AND, NOT. For fixed 16D wiring, $q_{ij}$ counts unsimplified terms of masked upper entry $(i,j)$. With one check per pad the exact uniform budget is
$$
 R=\binom K2+K-1+\sum_{i\le j}\max(0,2q_{ij}-3),
 \quad m=s+A+LR,\quad N=L+LR,\quad
 N/m-1=\frac{L-s-A}{m}.
$$
Here $R=O(K^2+KJ)$ since each middle term occurs at most $2K$ times. This convention charges the original private positions even when ignored. For nonuniform rows replace $LR$ by $\sum_x R_x$. First set all shared entries once. For any syndrome, the upper-triangular masks are fixed by noncorner upper entries, and each parity tree can then realize all its checks. The remaining corner has cofactor one, giving the prescribed row after translation by its public correction. Thus $D_e(I_e)=\mathcal S_*$ for every $e$. A direct DAG evaluation of the residual for enumeration incurs no such pads. A small arbitrary DAG alone supplies no small formula here. One may unroll and pay for the actual expansion, or exhibit a path-sum graph separately.

An elementary example that shares an intermediate result is
$$
 (U(x_0)V(x_1))+(U(x_0)x_2).
$$
One pad per row gives check $e=UV+p$ and payload $y=Ux_2+p$. Then $D_e(y)=e+y$ exactly. At $L=8$ the four free table bits realize 13 words, with the same decoded set at all 256 syndromes. The accounting with the original $s$ slots is $(m,N)=(s+12,16)$. In contrast, guessing $z_x=a+x$ internally and publishing $e_x=z_x+a+x$ with payload $z_x b$ on the two rows $x=0,1$ gives 3 clean words but only 2 at $e=(1,0)$. No permutation can fit the old image inside that smaller fiber. This is the simplest 16D fault and survives duplicating rows. Thus sharing an unverified whole table is safe for containment, whereas pricing an arbitrary DAG as one guessed wire and one residual per internal gate can fail the contract outright. Neither the ratio nor locality of the determinant implementation proves avoidance of its output.

## 6. From clean rank to sparse errors

Define, in the **specified** entry coordinates,
$$
 \rho_t(Y)=\min_{E:\ \forall i,\ \mathrm{wt}(E_i)\le t}\operatorname{rank}(Y+E),
 \qquad
 R_d(Y)=\min_{\operatorname{rank}X\le d}\mathrm{wt}(Y+X).
$$

**Exact generator.** If the generator ranges over every $UV+E$ with $U$ of size $n\times d$, $V$ of size $d\times n$ and each error row of weight at most $t$, a hole is precisely a $Y$ with $\rho_t(Y)>d$. Factor a rank-$\le d$ matrix and pad the factors with zeros for the reverse inclusion. Enumerative coding of each row using $\lceil\log\sum_{j=0}^t\binom nj\rceil$ bits per row suffices, mapping excess indices to zero. This gives equivalence of deterministic polynomial-time avoidance and explicit **row** rigidity for this canonical family, also after a known efficient invertible change of coordinates with efficient inverse. An overparameterized generator may fall outside a required length promise. For instance, $2nd$ factor bits already reach $n^2$ at $d=n/2$. Under $d=\epsilon n$, $\epsilon<1/2$, $t=n^\delta$, $0<\delta<1$, the additional index cost is $O(nt\log n)=o(n^2)$ and the usual length promise holds. For larger fixed $\epsilon<1$, one can encode rank-$\le d$ matrices by a basis of columns with their positions as described below.

**A shorter exact rank description.** For rank $j\le d$, choose $j$ independent columns of the matrix, write them out and give $j$ coefficients for each other column in that basis. Include $j$ and the chosen indices. Pad to the maximum size and decode malformed indices to zero. The total is at most $d(2n-d)+O(n\log n)$ bits since $j(2n-j)$ is increasing on $[0,n]$. This leaves quadratic slack at every fixed $\epsilon<1$. The rank description is for the exact generator. Its decoding is not a three-local circuit.

**Clean and scrambled cases.** At $t=0$, $I_n$ avoids for $d<n$. With the clean invertible input/output scramble promise, Track 89's verified product chart gives the image of $I_n$ in a recovered chart. Its polar and diagonal tests matter. At $d=n$ there is no clean hole. At $t=1$ even $0+I_n$ hits the usual identity. A general rank-preserving change of matrix basis need not preserve row errors. If all that is supplied is the clean map and the error coordinates are hidden, the ambiguity is absolute. For any proposed decoded matrix of rank $k$, there are invertible $A,B$ with $Y=A\,\mathrm{diag}(I_k,0)B$. Change the output chart by $Z\mapsto AZB$ and compensate in the two factor inputs by $A^{-1},B^{-1}$. This is the same clean map. In that chart the proposed word is an error of weight at most one per row. Clean-map information alone cannot pick a hole robust to all compatible charts. This does not rule out learning the chart from an actual error interface. For instance, if separate known controls supply each elementary error at zero factors, their outputs recover the linear output map column by column.

**Basic positive and negative tests.** The $d+1$ disjoint nonzero rows of width $w=\lfloor n/(d+1)\rfloor$ from Track 89 have exact row radius $w$. Any nonempty dependence on $j$ selected rows has target sum of weight $jw$, requiring at least that many corrections among them. Erasing one row suffices. In particular $t=1$ is easy at $n=4d$, regardless of the failure of identity. At the other extreme all $Y$ satisfy $\rho_t(Y)\le d$ for $1\le d\le n$ and $t\ge\lfloor(n-d+1)/2\rfloor$ by keeping $d-1$ columns and approximating each remaining row by its closer constant. Even at $t=1$ a binary covering code gives a sharper no-hole range. Take a full-rank check matrix with $a=\lfloor\log(n+1)\rfloor$ rows containing every nonzero $a$-bit column. Any row can have its syndrome cleared with one flip, so $\rho_1(Y)\le n-a$. The elementary sufficient and impossible regions leave a gap for intervening ranks.

**A stronger known positive range for growing errors.** [Friedman, Theorem 1](https://www.cs.ubc.ca/~jf/pubs/web_stuff/matrix.pdf#page=2) gives the coding argument. Use as the first $K=\Theta(n)$ rows a basis of an explicit good binary linear code of distance $\Delta=\Omega(n)$, padding other rows by zero. For instance one may use concatenated codes as in that reference. For $2at<\Delta$ the sums of at most $a$ distinct basis rows remain pairwise different after all the allowed perturbations. Otherwise a nonempty sum of at most $2a$ original rows of weight at least $\Delta$ was canceled by at most $2at$ flips. Thus
$$
 \rho_t(Y)\ge\log\sum_{j=0}^{a}\binom Kj.
$$
Taking $a$ a sufficiently small constant times $n/t$, rounded down, gives $\Omega((n/t)\log(t+1))$ for $1\le t=o(n)$. At $t=n^\delta$ this yields explicit holes up to a small constant times $n^{1-\delta}\log n$ in rank, still below linear rank. This result concerns the exact error image.

**Total and row errors.** The exact implications for the reductions used here are
$$
 R_d(Y)>nt\ \Longrightarrow\ \rho_t(Y)>d
 \ \Longrightarrow\ R_{d-j}(Y)\ge(j+1)(t+1)\qquad(0\le j\le d).
$$
For the second implication at most $j$ rows can exceed weight $t$ if the total is below the stated threshold. Absorb their errors into the rank-$(d-j)$ approximation, increasing rank by at most $j$. Thus at linear rank and polynomial row cap the two targets transfer with a constant-factor rank or radius adjustment. They differ at fixed parameters. The identity at $d<n$ has $R_d(I_n)=n-d$ by rank subadditivity and diagonal deletion, yet $\rho_1(I_n)=0$.

For $d=\lfloor\epsilon n\rfloor$, $t=\lfloor n^\delta\rfloor$, $0<\epsilon,\delta<1$, take $j=\lfloor d/2\rfloor$. Success would yield total rigidity $\Omega(n^{1+\delta})$ at linear rank. [Valiant's criterion in Lokam, Theorem 2.1](https://www.cs.toronto.edu/~toni/Courses/CommComplexity/Papers/lokam-book.pdf#page=14) then gives $\Omega(n\log\log n)$ size for bounded-fan-in **linear** circuits of depth $O(\log n)$ computing the transform. The proof cuts $O(S/\log\log n)$ wires to leave depth at most $\delta\log n/2$, hence a low-rank contribution plus at most $n^{\delta/2}$ live input coefficients per output. This also gives the direct row version. There is no $\Omega(n^2/\log\log n)$ implication here.

**What the original 16D quotient preserves.** Let $\mathcal R_d$ be the rank-$\le d$ ball. After solving the XOR residuals $c$ and projecting out the tree pads, the decoded set is exactly
$$
 \mathcal R_d+
 \bigcup_J\big(P_J\delta(c)+\operatorname{im}(P_J H^\top)\big).
$$
Here $J$ ranges over block sets and $P_J$ masks to those blocks. On the union of blocks meeting the desired support, independent columns of $H$ solve all required entries, including zeros, with **one** interpolation vector. A code covering total weight $nt$ therefore covers every allowed row error at every syndrome. At the asymptotic 16D radius, $nt=o(n^2)$ fits eventually. At $n=4d$ the 16D ratio remains $1+(31/28+o(1))/n$ with its charged triangular slots and code. Algebraic elimination preserves coverage, including the identity, while leaving a union of translates. A missed compiled word implies rigidity. A rigid matrix need not avoid that union. The next construction makes the overcoverage exactly analyzable.

**A reason to expect dense extras.** At a fixed syndrome suppose a separately generated error term $W(z)$ is coordinatewise of Boolean degree at most $D$ in unrestricted free bits and covers all single-entry errors. Every coordinate polynomial is nonzero, hence equals one with probability at least $2^{-D}$ under uniform $z$. To see this, take a maximum-degree monomial. At every fixing of the other variables its coefficient stays one, so at least one completion gives one. Consequently the expected total weight is at least $n^2/2^D$, and some output has a row of weight at least $n/2^D$. For 16D's flag times affine interpolation and the gadget below, $D=2$. Such an error gadget cannot have exactly the sparse row image for $t<n/4$. This argument concerns the error summand alone. A dense extra might still be absorbable into a different low-rank factorization. The argument also requires the unrestricted polynomial parameterization after solving the checks.

## 7. A three-local compiler with a hole at every syndrome

**Theorem 4.** Let $b\ge2$, $n=bk$, $1\le d<n$. There is a mixed product-XOR-pin and ternary-XOR generator whose decoded image, for **every** syndrome, is
$$
 \mathcal R_d+\mathcal B_b,\qquad
 \mathcal B_b=\{E:\text{in each row at least one of the }b
                   \text{ consecutive width-}k\text{ blocks is zero}\}.
$$
This includes all errors of weight at most $b-1$ in each row. When $k=bd$ an explicit matrix misses this enlarged image. In particular $b=2$ covers one arbitrary error per row at $n=4d$. The construction changes the sparse gadget of 16D and keeps its triangular factorization and parity trees.

### One omitted block, enforced by the wiring

In each row allocate $b-1$ private bits $f_a$ and $b-1$ private $k$-bit strings $z_a$. Define
$$
 f_b=((b-1)\bmod 2)+\sum_{a<b} f_a,\qquad z_b=\sum_{a<b} z_a.
$$
The error blocks are $f_j z_j$. The selector parity is opposite to that of the all-ones vector. Thus one block always vanishes. Conversely for any desired row with block $j$ zero, set every selector except $j$ to one. Choose the enabled data blocks as prescribed and use the disabled block to enforce the data parity. These are consistent with both definitions even when $j=b$. This proves exact equality of the row image. No independent assignment per entry is used.

Avoid guessed parity checks on these two definitions. Instead, for each last-block bit expand the product as
$$
 \sum_{a,c<b}\big(f_a+[(a=1)\land (b-1\text{ odd})]\big)z_{c,\mathrm{bit}}.
$$
There are $(b-1)^2$ binary products with a possible literal complement, and precisely one product per bit of the earlier blocks. When $b=2$ this is simply $(fz,(1+f)z)$.

### Product, checks and budget

Scan the rows of a matrix of rank at most $d$ and append a new basis row whenever needed. This gives factors with $U_{ij}=0$ for $j>i$. Keep exactly $k_i=\min(i,d)$ coefficient positions in row $i$. With $d$ full basis rows the allocated product bits are $2nd-d(d-1)/2$. There are **no** private slots for the deleted upper triangle. The row selectors and data cost $n(b-1)(k+1)$. The upstream object here is the image, with a fresh parameterization. The upper triangle can be reassigned to the row controls when reserving a common input prefix of the old length. For example, at $b=2,n=4d$ and large $d$ the nonpad budget exceeds $2nd+n\lceil\log(n+1)\rceil$ and can include that entire original description length. The one-sided witness is allowed to change the contents. If a different interface insists on keeping the upper triangle unused, add back $d(d-1)/2$ inputs, which loses the positive gap at $b=2,n=4d$.

A cell has $q=k_i+1$ products in the first $b-1$ blocks and $q=k_i+(b-1)^2$ in the last. For $q=2$ use the same pad at both leaves. For $q\ge3$ put the $q$ product leaves on a trivalent tree and assign private pad bits to all $2q-3$ edges. A leaf emits its product plus its incident bit and an internal node emits the XOR of its three incident bits. Designate the last leaf as payload and the other $2q-3$ outputs as checks. Total XOR equals the cell. For fixed data and arbitrary prescribed checks solve uniquely for all pads by eliminating nodes toward the omitted leaf. This is a translation by the XOR of the cell's checks. It proves the claimed decoded image at every simultaneous syndrome.

Let $T=n\sum_i k_i=dn^2-nd(d-1)/2$. The error terms contribute $nk((b-1)+(b-1)^2)=n^2(b-1)$ products. Exact totals are
$$
 \begin{aligned}
 Q&=T+(b-1)n^2,& X&=Q-2n^2,\\
 P&=2Q-3n^2=2T+(2b-5)n^2,& N&=n^2+P,\\
 m&=2nd-d(d-1)/2+n(b-1)(k+1)+P,\\
 N-m&=n^2/b-2nd+d(d-1)/2-n(b-1).
 \end{aligned}
$$
Here $Q,X$ count product and parity outputs, $P$ is both check and pad count, and $N=Q+X$. For $b=2,n=4d$ the gap is $d(d-9)/2$. Since $P=(7/16)n^3+O(n^2)$, the excess $N/m-1$ is $(1/14+o(1))/n$. For any fixed $b\ge2$ at $n=b^2d$ the gap is positive for sufficiently large $d$ by substitution. At varying $b$ use the exact test. The compiler gives no generic constant-stretch solver. Its merit is the direct hole below, despite overcoverage.

### Exact membership by a partition of the rows

For $Y$ write $Y_{R,j}$ for rows $R$ of column block $j$. Then
$$
 \min_{E\in\mathcal B_b}\operatorname{rank}(Y+E)
 =\min_{R_1\sqcup\cdots\sqcup R_b=[n]}\ \max_j\operatorname{rank}Y_{R_j,j}.
$$
Allow empty parts. For the lower bound assign each row to one block left clean. For the reverse, if the displayed maximum is $a$, take an $a\times k$ matrix of spanning rows for each $Y_{R_j,j}$, padding as necessary. Concatenate these $b$ matrices into one basis matrix. For a row assigned to $j$, use the coefficients expressing its clean block in basis $j$. This constructs an approximation of rank at most $a$ with all prescribed blocks correct. The errors elsewhere are allowed. The identity does not require a polynomial-time algorithm to find an optimal partition.

**An explicit exact minimum.** Suppose $k=bd$. Let $A$ be $b-1$ vertically stacked copies of $I_k$ followed by one copy of the upper bidiagonal matrix $T_0$ with ones on the diagonal and first superdiagonal. The target $Y$ consists of $b$ horizontal copies of $A$. Its minimum rank under $\mathcal B_b$ is **exactly $d+1$**.

1. Some part has at least $k$ rows. Take any $k$ of them. If their rank were $\le d$, each of the $b$ invertible row bases could contribute at most $d$ rows. Hence each contributes exactly $d$, and all selected spans are the same coordinate space on a set $I$ of $d$ indices.
2. If the selected rows of $T_0$ have indices $J$, then $J\subseteq I$ by their diagonal entries. Thus $J=I$ and every $i\in I$ with $i<k$ forces $i+1\in I$. This allows a **terminal interval**. To preclude it one must also use the remaining parts of the partition.
3. In fact, if **all** parts have rank $\le d$, each part has at most $bd=k$ rows, hence every part has exactly $k$. The preceding argument forces every part's coordinate set to be the same terminal interval of size $d$. This contradicts disjointness of the identity-basis rows. Thus the maximum in every partition is at least $d+1$.
4. Partition the indices into $b$ consecutive intervals of length $d$. In each part take those indices from all bases. Its row span uses only that interval and possibly its successor coordinate, giving the matching upper bound.

Consequently for any requested syndrome $e$, output $(e,Y+\tau(e))$ as the compiled hole. The rank proof handles simultaneously every allowed error and every extra decoded word. No NP oracle or sparse-error search occurs. The partition argument is essential for this bidiagonal example. A claim that *each* $k$-row submatrix has rank above $d$ would be false.

**Where this compiler stops.** Every target has partition cost at most $k=n/b$ by block width. Once $d\ge n/b$ the enlarged image is the whole space at every syndrome. This is an exact failure of the omitted-block method at $d=\epsilon n$ and $b=1+\lfloor n^\delta\rfloor$ (on divisible sizes, or use nearly equal blocks and the maximum width for the same saturation argument). The original sparse family can still be far from full there. Indeed the short rank description in §6 and row indices use $[1-(1-\epsilon)^2+o(1)]n^2$ bits. No inference of computational hardness follows from this loss of the promise.

## 8. Reproduction and scope of evidence

Run from this directory.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B probe_seam18c.py)
~~~

The [probe](probe_seam18c.py) uses the standard library and integer or rational arithmetic. Assertions must be enabled.

| Test | Observed |
|---|---|
| Exact De Morgan minimum by truth-table closure | Maxima 4 and 10 on two and three inputs, 256 parity-block restrictions and all 6,561 partial assignments on the masked 8-input OR |
| Palette derandomization | Worst-case 10 good slots out of 12 at $(\ell,r)=(5,3)$ and 28 of 32 at $(10,6)$, risk sum $1/10$ in both finite parameter choices |
| Affine programming | All 620 affine 3-flats in five variables, all 158,720 flat/label pairs, also all 210 six-coordinate charts in ten variables |
| DAG cuts | 3 actual words inside 8 contracted words, 13 shared-table words with all 4,096 table/check pairs, $3\to2$ at the bad internal fault |
| Active DAGs | 304 combinations of gate choices and partial assignments, checking the merge identity and affine spans for all private values |
| Arbitrary-row interpolation | All 4,368 samples of five distinct four-bit keys using a repeated Walsh code for the finite test, plus a forced two-stage collision example |
| Error coordinates and degree | All 512 binary $3\times3$ matrices by two-sided orbits, 8,192 row/total budget tests, and minimum support 4 among the 2,047 nonzero degree-at-most-two functions on four bits |
| Row gadget | Exact images of sizes 31, 37 and 175 for $(b,k)=(2,4),(3,2),(4,2)$ |
| Every $4\times4$ target at rank one | 35,326 attainable under one error per row versus 62,368 under one clean half per row. Extra word `0x003c`, packing row zero in the low nibble. The partition test agrees with direct expansion |
| Partition minimum | $2,3,4,2$ for $(b,k)=(2,2),(2,4),(2,6),(3,3)$ |
| Tree and joint assignments | 37,448 exhaustive tree lifts through six products. At $(b,n,d)=(2,64,16)$, $(m,N,P)=(115656,115712,111616)$ with 55,925 set checks. At $(3,36,4)$, $(12450,12528,11232)$ with 5,671 set checks |

The finite code test stores a distinct payload index per occupied singleton to certify arbitrary binary labels. It uses a tiny code in place of the asymptotic encoder. The affine test checks the selector addressing and the data-bit permutation. The joint matrix examples realize individual triangular products plus simultaneous sparse errors at prescribed irregular syndromes. The proofs give the general statements. No probe attempts to prove Tal's theorem, implement universal-circuit routing or recognize an unknown scrambled tensor.

## Four-part compatibility ledger at exit

1. **Upstream.** The De Morgan bound holds for unbounded private descriptions by specialization. The two obstruction families are supplied once, with a common program per requested labeling. The DAG positive tests count actual active structure. Matrix input coordinates are known or explicitly recoverable when discussing sparse errors.
2. **Downstream.** Direct holes need no local solver. Shared tables give one-sided containment, arbitrary internal faults can lose it, and the omitted-block compiler has exact decoded fibers at every syndrome. A hole for the exact row-error generator is exactly a row-rigid matrix. The compiled problem can require a strictly stronger witness.
3. **Budget.** The near-cubic De Morgan bound uses the published logarithmic factors. Single affine image enumeration has threshold order $\ell^2/\log\ell$ for formulas. Arbitrary row image enumeration has threshold order $\ell$ for DAGs under the stated private budgets. These are method boundaries. No largest size for unrestricted avoidance has been established. All checks and all physically allocated bits appear in the compiler counts.
4. **Adversaries.** Private masking defeats simultaneous public shrinkage. The local obstructions include white-box choices of the projection. One error per row defeats the identity but admits explicit alternatives at $n=4d$. Growing errors at linear rank saturate the new enlarged family. The Valiant regime for the original sparse family remains unresolved.

**Decision.** Use the global De Morgan target and the structural DAG tests. Retire single-flat enumeration as a way to improve the general formula exponent, and arbitrary-row enumeration as a way to cross linear DAG size. For sparse products the useful next condition is to control the **extra** words at all syndromes while retaining a rank test at growing row radius.
