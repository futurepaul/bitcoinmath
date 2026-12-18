# Seam 39I · Joint residues through shared rows

Stage 1 mathematical report for review. [Exact probe](probe_seam39i.py). The target throughout is
\[
                 T(x)=[\,|x|\equiv0\pmod5\,],\qquad x\in\{0,1\}^n.
\]
The full separation from polynomial-size constant-depth $\mathrm{AC}^0[6]$ **remains open here**. The main partial result is a tradeoff for an unbounded middle AND layer. No priority claim is intended.

## Results and conventions

A modular gate outputs the indicator of zero modulo its subscript. Repeated wires and constants allow integer coefficients reduced modulo the subscript. An affine test includes its bias. A layer of such gates uses one gate per test. AND and OR have unbounded fan-in, NOT has fan-in one. Depth is the longest gate path, counting explicit NOTs. A statement with free input literals costs at most one more layer of shared NOTs on raw inputs. A co-singleton output costs one final NOT. Allowing integer multiplicities strengthens the lower-bound model even if parallel wires are forbidden. Size counts gates, with the following more precise parameters.

* **Depth three.** In $\mathrm{MOD}_6\circ\mathrm{AND}\circ\mathrm{MOD}_6$, let $M$ be the number of distinct bottom linear forms before biases, and $s$ the number of middle conjunctions. All rows may be shared. Each conjunction can test any number of equations, with arbitrary overlap and repeated forms. Even allowing a bias and arbitrary multiplicities at the top, $M=O(n)$ forces $s=\exp(\Omega(n))$. More generally $M=O(n(\ln n)^{1/2-\epsilon})$ for fixed $0<\epsilon<1/2$ forces $s\ge\exp(n^{1-o(1)})$. See Loop 4 for a finite test, a more precise tradeoff and the proof. A co-singleton top has the same bound, with the output NOT counted as above. The bottom tests here are **equalities**. Negated bottom tests under the AND are outside this statement.
* **Depth two.** For $\mathrm{MOD}_6\circ\mathrm{MOD}_6$ with arbitrary residue sets at the bottom and a singleton or co-singleton at the top, $8(s+1)\ge\exp((n-34)/30)$, with $s$ bottom rows. The exponential order is already in Tomar v5. Loop 2 gives a short proof with an explicit rate and a stronger vanishing conclusion. Arbitrary residue sets on a row enlarge the analytical model. In an integer sum they can be implemented by summing at most six disjoint equality tests.
* **Other cuts.** Loop 3 gives a bound for arbitrary functions of local collections of affine residues, with no global bound on the bottom pool, including a depth-four outer AND. Loop 5 describes a sufficient condition at arbitrary depth, and examples defeating the attempted unconditional induction.

Unless indicated, logs are natural. All bounds are nonuniform, exact, worst-case and for sufficiently large $n$ when given asymptotically. No running-time or wire lower bound is substituted for a gate lower bound.

### Comparison used before the attacks

[Tomar v5, §§3.1 and 3.10, especially Theorem 3.40, pp. 31–34](https://arxiv.org/pdf/2612.00720v5) is the relevant unconditional one-party result. It assumes $q,m,m'\ge2$, $\gcd(q,mm')=1$ and a nonempty proper target residue set modulo $q$. Bottom gates may use arbitrary integer linear forms modulo $m'$ and arbitrary accepting subsets. The top is an integer sum modulo $m$ tested for zero or nonzero. With $D=\max_{p^e\parallel m}(p^e-1)$, or the digit version $D'=\max p^{e-1}$ in place of $D$, set
\[
 c=(m')^D,\qquad \alpha=0.24(0.93)^{m'}/m',\qquad
 \varepsilon=\frac{\alpha^2}{10^4(m'+2)q\,4^{m'} c^{4m'}}.
\]
The stated bound is $s+1\ge\exp(\varepsilon n/D)$ for large $n$, with $s+2$ for a shifted singleton or its complement. Thus $(q,m,m')=(5,6,6)$ is explicitly covered, even with $D'=1$. Theorem M (3.3) instead concerns two-party inner product with bounded-weight linear-form bottom gates, $\gcd(q,m)=1$ and fixed parameters giving $\exp(\Omega(k))$ on two $k$-bit inputs. Its symmetric-gate allowance cannot simply be used for Hamming weight. The rate below improves the displayed one-party constant for this specialization. The unrestricted conjunction layer in Loop 4 is a separate issue. One conjunction of $r$ equations can require exponentially many terms in the direct character expansion.

[Chattopadhyay–Goyal–Pudlák–Thérien](https://users.math.cas.cz/~pudlak/cgpt.pdf) give linear gate and constant-depth superlinear wire bounds for circuits of modular gates on coprime MOD, among other results. [Chattopadhyay–Lovett](https://www.math.ias.edu/files/Lovett_Linear.pdf) treat systems of modular tests and majority above them. A modular top does not supply a majority margin. [Razborov–Smolensky, exposition](https://www.cs.toronto.edu/tss/files/papers/Smolensky.pdf) uses low-degree approximation in a suitable field for prime-modulus circuits. A single such field cannot evaluate both CRT factors at bounded degree for free. [Barrington–Beigel–Rudich (BBR)](https://cis.temple.edu/~beigel/papers/bbr-mods-cc.html) distinguish representing a zero set from computing a Boolean polynomial. They also give polynomial degree lower bounds for the coprime MOD target. Loop 3 proves the OR control directly. The arguments below do not depend on an external lower-bound theorem.

## Loop 1 · Preserve the same sum and price its characters

**Attack.** Bound the correlations of the two CRT tests separately and multiply. **Failure already on a linear row.** Fix four input ones, leave two independent bits $u,v$, and take $S=3u+4v$. Here $T=u\mathbin{\mathrm{XOR}}v$. With $Z=(-1)^T$, both $(-1)^u$ and $(-1)^v$ have zero correlation with $Z$ and multiply to $Z$. More precisely every function of $S\bmod2$ alone or $S\bmod3$ alone is orthogonal to $Z$. Yet $\mathbb E Z[S=0\bmod6]=1/4$.

**Repair.** Put $\zeta=e^{2\pi i/6}$. For every integer $S$,
\[
 [S=0\bmod6]=[S=0\bmod2][S=0\bmod3]=
   \frac16\sum_{t=0}^5\zeta^{tS}.
\]
The mixed frequencies are $1,5$. In this example their signed expectations sum to $3/2$ before division by six. The pure terms contribute zero.

[Track 114](../../../RhoFloor/Frontier/Track114Walsh.lean) combines signed rows before summation. [Track 115, omitted recovery](../../../RhoFloor/Frontier/Track115Masks.lean#L48) skips transmissions with no downstream effect. The related binary Seam 33A §1.1 and 34A §§3.2–3.4 project common values and scan masks in reverse. The following argument gives the corresponding rule over six residues. For a bank $L$ of linear forms over $\mathbb Z/6$, its ambient image is the product of its two field images by CRT, of size
\[
                            N=2^{r_2}3^{r_3},\qquad r_p=\operatorname{rank}_{\mathbb F_p}(L\bmod p).
\]
Indeed lift any pair of field input witnesses coordinatewise by $3x_2+4x_3$ modulo six. An omitted row is recovered separately by linear combinations of pivot values in each field, adding its bias back and then applying the same CRT formula. The two pivot lists may differ. The Boolean image can be smaller, and its law need not factor. Evaluate any two readouts on the **same** image point and transform their product there. A phase on their shared wires uses the sum of the masks modulo six. Only an aggregate zero mask can be dropped without a charge by this rule. No binary counting exponent is imported.

For a Boolean decoder of this bank extend by zero to its ambient image. The normalized character coefficients have absolute sum at most $\sqrt N$ by Cauchy–Schwarz and Parseval (sum the geometric series on each field coordinate to obtain orthogonality). Every pulled-back character is a sixth-root linear phase. For $\eta=e^{2\pi i/5}$ and $1\le j\le4$,
\[
 \left|\mathbb E_x \eta^{j|x|}\zeta^{a\cdot x}\right|
 =\prod_i \frac{|1+\eta^j\zeta^{a_i}|}{2}\ \le\ \rho^n,\qquad \rho=\cos(\pi/30)<1 .
\]
The nearest nonzero angle is at least $2\pi/30$. For $T$ the same expectation against $\eta^{j|x|}$ equals $\Pr[T=1]\ge (1-4\cos(\pi/5)^n)/5$ by the five-character filter. Thus a decoder giving $T$ needs $\sqrt N\rho^n\ge1/10$ for large $n$. This includes any symmetric top. It gives only a linear rank requirement. In fact the rows $[x_i=1]$ and a symmetric decoder already compute $T$.

### Composition and error ledger

Process physical gates in reverse topological order in each term. Combine all demands on each shared wire first. For $G=[b+\sum a_i y_i=0\bmod6]$ at incoming mask $t$ the outgoing frequencies are $u a_i$ with coefficient
\[
 K_t(u)=\mathbf1_{u=0}+(\zeta^t-1)\zeta^{ub}/6.
\]
This follows from $\zeta^{tG}=1+(\zeta^t-1)G$. The absolute mass is
\[
 (|5+\zeta^t|+5|\zeta^t-1|)/6\ \le\ 7/3 .
\]
For $t=0,1,2,3$ the numerators are $6,\sqrt{31}+5,\sqrt{21}+5\sqrt3,14$, and the others are conjugates. NOT sends $t$ to $-t$ up to a unit. AND is $\prod_i((1-\zeta^{3y_i})/2)$, so its phase costs at most $1+|\zeta^t-1|\le3$. OR uses $1-\prod_i((1+\zeta^{3y_i})/2)$ and the constant phase $\zeta^t$, with the same bound. Here a phase means the sixth root raised to the masked gate bit. The output bit itself is $(1-\zeta^{3G})/2$.

Let $L_i$ bound the absolute row sum for the $i$th eliminated gate. Starting from coefficient mass one gives at most $\prod L_i$ over all gates, or the product of the corresponding per-layer products. If coefficient errors of absolute mass $e_i$ are added just after step $i$, their final cost is at most $\sum_i e_i\prod_{j>i}L_j$ by linearity and the triangle inequality. Terminal expectation errors bounded by $\delta$ cost at most $\delta$ times the actual terminal mass. For replacements of whole Boolean gates with error probabilities $\delta_i$ on the true input traces, the first incorrect gate instead costs at most $\sum_i\delta_i$ in output-bit mean by union bound. Neither accounting requires independent rows.

The coefficient loss can occur even at depth two. Use disjoint blocks of five bits with sums $S_i$ attaining all six residues. The parity phase on the $k$ zero tests has the unique Fourier table on the full residue grid with mass $(7/3)^k$ by tensoring $K_3$. Parity is available by tripling wires. This is a sharp cost for that table, even after merging equal masks. It places no lower bound on every possible representation of the Boolean function.

## Loop 2 · Replace absolute mass by exact vanishing on a residue class

For a prime $p\in\{2,3\}$ work over a splitting field of the required roots of unity in characteristic $p$. All root orders used there are prime to $p$. A finite alphabet $A$ of $m$ nonzero letters defines terms
\[
          P(x)\prod_i a_i^{x_i},\qquad a_i\in A,
          \qquad W=\sum_{\rm terms}2^{\deg P}.
\]
Use multilinear representatives on the cube and omit zero terms. Bounds may use upper estimates for the degrees. A product of two sums has cost at most the product of their costs if $A$ is a multiplicative group, by expanding, reducing $x_i^2=x_i$ and merging identical terms when helpful.

**Contraction lemma.** Assume $F\ne0$ has such a representation.

1. Its relative support is at least $2^{-2m\ln W}$.
2. If $A$ is the group of second or third roots with order prime to $p$ and $F$ vanishes on one class $|x|\equiv r\bmod5$, then
\[
                      n\le 10m\ln W+8m\ln4.                         \tag{1}
\]

**Proof.** On a coordinate write $D_aF=F_1-aF_0$. For a term with letter $a$ this takes the polynomial difference times $a$ and drops its degree by at least one, killing a constant. On every other term the degree cannot go up. Taking a most frequent letter by cost reduces the cost by a factor at most $1-1/(2m)$, provided we use that contraction.

For the first assertion, use it if the result is nonzero. Otherwise $F_1=aF_0$ and keeping $F_0$ costs no support density. A nonzero contraction has support contained in the projection of the old support, costing at most a factor two in density. At most $2m\ln W$ successful contractions are possible because final cost is at least one and $1-z\le e^{-z}$. Working back from a nonzero scalar proves the claim.

For the second assertion use a primitive fifth root $\theta$. Pointwise
\[
                 F=-\sum_{j=1}^4\theta^{j(|x|-r)}F.
\]
This follows from vanishing on the class and the geometric sum off it. The right side has cost at most $4W$ over the disjoint alphabet $\bigcup_{j=1}^4\theta^j A$ of size $4m$. At each coordinate try the most frequent left letter. If it kills the whole function, use the most frequent right letter $b$ instead. The result $(a-b)F_0$ is nonzero in that case. Apply the chosen operator to **both** sides. Each step decreases one cost by its stated factor and cannot increase the other. Both representations remain nonzero. There are at most $2m\ln W+8m\ln(4W)$ steps, proving (1). This proof does not require the term list to be linearly independent. $\square$

**Application to depth two.** Write $q=6/p$ locally. Over characteristic $p$, a test of an affine residue modulo six is the product of the degree-$p-1$ indicator $1-(L-b)^{p-1}$ and the $q$-character filter for the other coordinate, on the same bits. For an arbitrary accepted subset, group by the $q$-residue and use all $p$-residue values as a lookup polynomial of degree at most $p-1$, then Fourier transform in the $q$-coordinate. There are at most $q$ terms, of total cost at most $q2^{p-1}\le8$. Thus the top integer sum reduced modulo $p$ has $W\le8(s+1)$. It vanishes on the target class for a singleton top, or on a complementary class for a co-singleton top after shifting the bias. Both fields are applied to the **same** vanishing set. If $n>30\ln(8(s+1))+34$, (1) makes both sums identically zero and the circuit constant. This proves the announced bound. Multiplying two separate correlation estimates would not give this implication.

**Stress test.** An arbitrary top acceptance table can split every column of the $2\times3$ CRT grid. For example allow exactly the pairs $(a,b)$ with $a=[b=0]$. Neither projection is forced to vanish on a target class. More generally, (1) applies also to the indicators of particular top residues in either field, with cost at most $1+W^{p-1}$, using $W=8(s+1)$ to include any bias shift. At subexponential cost every *attained* row and column must occur on every weight class. A correct nonconstant decoder must therefore have both colors in every row and column of the rectangle formed by the two sets of attained marginal values. With two rows, this requires two oppositely split columns. Among the $64$ possible tables, $2\cdot3^3-2^3=46$ lack this pattern, and the argument rules them out at subexponential cost. The other 18 pass this necessary test. It is not a construction for them.

## Loop 3 · Charge local rank and challenge the bound with BBR

**Attack.** Allow an arbitrary decoder per group of shared rows. Its field-$p$ coordinates have rank $r_p$ and its other coordinates rank $r_q$. For each of the $q^{r_q}$ possible frequencies, interpolate the coefficient on the $p$-pivots using indicator polynomials of degree at most $(p-1)r_p$. Pulling back the $q$-characters gives letters from the $q$th roots. The resulting cost per decoder is bounded by
\[
                         q^{r_q}2^{(p-1)r_p}.                       \tag{2}
\]
This is a cost upper bound even if some coordinate pairs never occur. Omitted rows are recovered as in Loop 1. For $s$ decoders and bias, sum (2) with a one. If the maximum $W$ of those two sums satisfies $30\ln W+34<n$, no singleton-top modular test of the decoders can be nonconstant and accept an entire weight class. This also rules out **any AND of such tests** for $T$. Every test would be constant one since each must accept the whole zero class. With bottom affine $\mathrm{MOD}_6$, arbitrary middle gates and modular sums then AND this is depth four in the enlarged basis. With middle AND, OR or $\mathrm{MOD}_6$ it is depth four in the stated basis. The same argument gives depth three without the outer AND. The input bank of a middle $\mathrm{MOD}_6$ on the *bits* of many affine tests need not have small rank, even though it has one output.

For $\mathrm{AND}\circ\mathrm{MOD}_6\circ\mathrm{AND}$ of literals, one can do better than charging the rank of an AND. Freeze each input independently with probability $1/2$, to a fair value if frozen. Contradictory ANDs vanish, and repetitions can be removed. An AND of width at least $w=\lfloor n/100\rfloor$ survives with probability at most $(3/4)^w$. With at most $\exp(n/1000)$ bottom gates the union probability tends to zero. At least $n/3$ inputs remain free with probability tending to one by variance $n/4$ and Chebyshev's inequality. On such a restriction each modular sum is a polynomial of degree at most $w$ over each field, hence one term of cost at most $2^w$. The target becomes a shifted class with both truth values. Inequality (1) excludes a nonzero sum vanishing on that class, since $30 w\ln2+34<n/3$ for large $n$. This includes a single top $\mathrm{MOD}_6$ above ANDs. The argument uses the common restriction across all gates.

**BBR test.** Transferring the same conclusion to a gate vanishing only at a single input would contradict BBR. For $p=2,3$ choose $a_p$ least with $p^{a_p}>\sqrt n$ and on Boolean inputs put
\[
 G_p=1-\prod_{j=0}^{a_p-1}(1-e_{p^j}(x)^{p-1})\pmod p,
\]
where $e_k$ is the elementary symmetric polynomial. At weight $w$ the coefficient of $z^{p^j}$ in $(1+z)^w$ is the $j$th base-$p$ digit modulo $p$. Indeed expand $\prod_i(1+z^{p^i})^{w_i}$ in the field, where $w_i$ are the digits. Thus $G_p=[p^{a_p}\nmid w]$ and its degree is at most $p^{a_p}-1$. Take coefficient lifts in
\[
                              B=3G_2+4G_3\bmod6 .
\]
It is zero exactly at weight zero since the two powers have product greater than $n$. Its degree is below $3\sqrt n$ and $B$ can have values $0,1,3,4$. For example $n=8$ gives powers $4,3$ and realizes all four. Expanding squarefree monomials gives depth-two $\mathrm{MOD}_6\circ\mathrm{AND}$ for NOR with $\exp(O(\sqrt n\log n))$ bottom gates. Complementing costs an output NOT for OR. The zero-set representation has the BBR convention. It neither computes a Boolean polynomial equal to OR nor vanishes on the full zero class modulo five. For $n\ge5$, at least one field then violates the shifted-copy identity of Loop 2 on weight five.

**Remaining failure.** A conjunction with rank proportional to $n$ can make (2) too large, even though its accepting set is tiny. Simply deleting such conjunctions can leave errors on the very points used by (1). The next repair removes the errors by multiplication with an exact function.

## Loop 4 · Unbounded conjunctions from a shared pool

### 4.1. Finite tradeoff

Take a depth-three circuit
\[
 C(x)=\left[b+\sum_{j=1}^s a_j\,\mathbf1_{E_j}(x)=0\bmod6\right],
 \qquad E_j=\{x:L_i(x)=b_{ij}\bmod6\text{ for every }i\in I_j\},
                                                                    \tag{3}
\]
using $M$ linear forms. Inconsistent equations give the empty set. Either a singleton or its complement may be tested at the top. Let $H=n+3M$, let $r\le n$ be a positive integer rank threshold, and define
\[
 B(d)=d\ln(3eH/d),\qquad \Gamma(d)=1+H/(d+1).
\]
For positive integers $d_2,d_3\le H$, $1\le h_2,h_3<r$, the following conditions **exclude** exact computation of $T$:
\[
\begin{aligned}
 n &> 30\big(\ln(s+1)+r\ln 8+\max_p B(d_p)\big)+34,\\
 s\left(\frac{2h_3\Gamma(d_3)}r\right)^{h_3}
     &<2^{-30(B(d_2)+\ln5)},\\
 s\left(\frac{4\Gamma(d_2)}{\ln(r/h_2)}\right)^{h_2}&<1.             \tag{4}
\end{aligned}
\]
The indices $2,3$ specify the field of the auxiliary function. We prove all ingredients next. In particular no general-position assumption on the forms is used.

### 4.2. Two elementary dimension estimates

In characteristic $p$ let $V_d$ be the span on the Boolean cube of products of at most $d$ features. The features are the $n$ raw bits and every single-residue indicator of the $M$ forms **modulo $q=6/p$**. Thus there are at most $H$ Boolean features. Use the same splitting field as in Loop 2, and write $D_d=\dim V_d$. Every member has cost at most $\exp B(d)$ in the alphabet of $q$th roots. Indeed a degree-$d$ product expands at cost at most $3^d$ and there are at most $\sum_{i\le d}\binom Hi\le(eH/d)^d$ monomials. The last bound follows by evaluating $(1+z)^H$ at $z=d/H\le1$ and dividing by $z^d$. Also
\[
                          D_{d+h}\le \Gamma(d)^h D_d.               \tag{5}
\]
To see this, scan all feature monomials in graded lexicographic order, keeping an evaluation exactly when independent of earlier ones. Kept monomials are squarefree by idempotence. They form a downset by divisibility, since any dependence on earlier monomials multiplies to a dependence on earlier ones. If $f_i$ counts the kept monomials of degree $i$, then $(i+1)f_{i+1}\le H f_i$ by deleting one feature. Hence $D_{i+1}\le(1+H/(i+1))D_i$, proving (5). The same argument works on an arbitrary finite evaluation set.

The next interpolation estimate is needed when the features are ternary tests read in characteristic two. On $N$ distinct strings from any finite alphabet, use all coordinate-value indicators as Boolean features. If products of length at most $h\ge1$ have evaluation dimension $K$, then
\[
                              K\ge(\ln N/(2h))^h.                   \tag{6}
\]
Indeed the full downset has size $N$ because point indicators are products. Write $f_j$ for its level sizes. For $j\ge h$, order the $j$ labels of a uniform level-$j$ member uniformly at random. The entropy of this tuple is $\ln(j!f_j)$ whenever $f_j>0$. Every projection onto $h$ positions has at most $h!K$ possible values. By the chain rule, the sum of entropies of the $j$ cyclic windows of $h$ positions is at least $h$ times the full entropy. In each window expose positions in original index order, and observe that conditioning only on previous positions in that window gives at least the entropy conditioned on all previous positions. For completeness the chain rule expands the log of a joint probability into the logs of successive conditional probabilities. Conditioning reduces average entropy by concavity of $-u\ln u$, which also bounds entropy on $l$ outcomes by $\ln l$. Consequently $j!f_j\le(h!K)^{j/h}$. Summing over $j$ gives $N\le K+\exp(hK^{1/h})\le\exp(2hK^{1/h})$, since $\ln K\le hK^{1/h}$ and $hK^{1/h}\ge1$. This proves (6) over either field.

### 4.3. Rank of restriction to a large system

Let $E$ satisfy $r$ independent affine equations from one prime projection of its own bottom tests. Select $r$ original independent rows and $r$ pivot columns making the square coefficient matrix invertible over that prime field. Put $R_E=\dim(V_d|_E)$. For $1\le h<r$, we claim
\[
\frac{R_E}{D_d}\ \le\
\begin{cases}
 (2h\Gamma(d)/r)^h &\text{if the equations are over }p\text{ or over }2,\\
 (4\Gamma(d)/\ln(r/h))^h &\text{if }p=2\text{ and the equations are over }3 .
\end{cases}                                                       \tag{7}
\]
An empty $E$ is harmless. Choose $R_E$ points in $E$ with independent evaluation functionals on $V_d$. For every $h$-subset $J$ of the pivot columns, keep the most common bit pattern on $J$ among the chosen points, retaining at least $2^{-h}R_E$. Flip exactly these $h$ bits on the retained points. On this subfamily the flip is translation by a **fixed integer vector** $v_J$ with entries $+1$ or $-1$ on $J$ and zero elsewhere.

The translated points still have independent evaluation functionals. In any degree-$d$ expression substitute $x_i-v_{J,i}$ for raw bits and shift the residue of each opposite-field feature by the constant $L_i(v_J)$, with indices understood as form indices for $L_i$. This gives a member of $V_d$ agreeing with the old expression on preimages of these translated points. No translation outside this subfamily is needed. Each translated group has a constant syndrome on the selected equations, obtained by adding the pivot matrix times $v_J$ to the original syndrome. These syndromes are distinct since their pivot displacements have different supports, including modulo two.

If the equations are over $p$, apply the inverse pivot matrix to the syndrome change. Each recovered displacement coordinate is affine in raw bits over $p$. The product over $J$ is nonzero on its own group and zero on all other groups of size $h$. Divide by its nonzero value. This supplies $\binom rh$ group selectors in $V_h$.

If $p=2$ and the equations are over three, use (6) on the $\binom rh$ ternary syndromes. Some $K$ syndromes have independent evaluations, where
\[
            K\ \ge\ \left(\frac{\ln\binom rh}{2h}\right)^h
                 \ \ge\ \left(\frac{\ln(r/h)}2\right)^h.
\]
Here $\binom rh\ge(r/h)^h$ follows factor by factor. On these $K$ groups take interpolating selectors in $V_h$ using the **original** row indicators. Values on unselected groups are irrelevant. In either selector case, multiply each group's degree-$d$ interpolants by its selector. The resulting functions in $V_{d+h}$ interpolate independently on the union of the selected groups. Thus $D_{d+h}\ge K 2^{-h}R_E$, with $K=\binom rh$ in the matching case. Apply (5).

The last case, $p=3$ with binary equations, admits a better argument than (6). In characteristic three, $V_d$ has as a basis the distinct parity characters with frequencies in $A_d$, the sums of at most $d$ generators over $\mathbb F_2$. Generators are the raw unit vectors and the binary projections of the bottom forms. Indeed each feature is a linear combination of $1$ and its character and conversely, and character orthogonality holds because $2^n$ is invertible. On $E$, frequencies in the same coset of the span of the $r$ binary equations restrict to proportional characters. Each coset meeting $A_d$ gives at least $\binom rh$ distinct frequencies in $A_{d+h}$ by adding $h$ of those independent generators to one representative. Therefore $D_{d+h}\ge\binom rh R_E$. This avoids charging an inverse binary pivot as one ternary linear form. All cases of (7) follow.

### 4.4. Couple the two exceptional sets

Call a term high if **either** rank is at least $r$ and put $U=\bigcup_{\rm high}E_j$. Let $S_p$ be the whole top sum including bias modulo $p$, and $F_p$ its low part, omitting the high terms. They agree outside $U$. By (2) the low part has cost at most $(s+1)8^r$ in either field. If necessary shift the top bias. Correctness implies that $S_2,S_3$ vanish together on a full weight class $Z$, and at least one is nonzero at every point of a different full class $Y$.

For **every** $P\in V_{d_p}$ vanishing on $U$, $P S_p=P F_p$ on the cube. Its cost is at most $e^{B(d_p)}(s+1)8^r$, so the first inequality of (4) and (1) force it to vanish identically. Equivalently the support of $S_p$ lies in the set of points whose evaluation functional belongs to the span of the evaluations on $U$. This equivalence follows by extending a basis of that span if any functional lies outside it. This is exact elimination even when the high terms have adversarial coefficients.

For $p=3$, (7) and subadditivity of restriction rank give
\[
 \dim(V_{d_3}|_U)/D_{d_3}\le
                 s(2h_3\Gamma(d_3)/r)^{h_3}.
\]
This is also an upper bound for the relative size of $\operatorname{supp} S_3$. Indeed $V_{d_3}$ is invariant under all bit flips by its parity description. Take $D_{d_3}$ independent point evaluations and flip all their inputs by the same uniform mask. They stay independent, so at most $\dim(V_{d_3}|_U)$ of them can be in that span. Taking expectations proves the assertion.

For $p=2$ the ternary features need not be invariant under arbitrary bit flips. Use only the existence of **one** nonzero $P\in V_{d_2}$ vanishing on $U$. This follows from (7), the last inequality of (4) and $2h/r\le4/\ln(r/h)$ (use $\ln z\le z$). Then $P S_2=0$ and (1) forces $P$ to be nonzero somewhere on $Y$. The product $P\mathbf1_Y$ has cost at most $5\exp B(d_2)$ on an alphabet of size at most 15 by the five-character filter, including the unshifted copy. The support part of the contraction lemma gives
\[
        \Pr[P\mathbf1_Y\ne0]\ge 2^{-30(B(d_2)+\ln5)} .
\]
By (4) this exceeds the entire support density of $S_3$. Somewhere on $Y$ both sums must be zero, a contradiction. This is where the two calculations actually interact. A small density bound for two independently approximated tests would give no such certificate. $\square$

### 4.5. Rates

Set $R=H/n$, $L=\ln(2R)$ and $r=\lfloor n/1000\rfloor$. There is an absolute $K_0$ such that for $R^2L^2=o(\ln n)$ the bound implied by (4) is
\[
                        \ln s\ \ge\ n\exp(-K_0 R^2L^2)             \tag{8}
\]
for large $n$. Here and below constant choices do not depend on the circuit. The following details justify the hierarchy even for bounded $R$.

Choose positive constants $a,b,c$ in that order and finally large $K$. Use floors of
\[
 d_3=a n/L,\qquad h_3=b n/(RL),\qquad
 d_2=c n/(RL^2),\qquad h_2=n\exp(-K R^2L^2).
\]
All quantities tend to infinity in this regime. Choose $a$ so small that $B(d_3)<n/1000$, possible since $a\ln(3eRL/a)/L$ tends uniformly to zero as $a\downarrow0$ for $R\ge1$. Floors can only decrease $B$. Now $\Gamma(d_3)\le 1+RL/a$, so $b$ can make $2h_3\Gamma(d_3)/r\le1/4$ and $h_3<r$. Choose $c$ with $d_2\le d_3$ so small that $30(B(d_2)+\ln5)\le h_3/2$ eventually. Indeed $B(d_2)/h_3\le(2c/b)\ln(3e R^2 L^2/c)/L$, uniformly small. Finally $\Gamma(d_2)\le1+R^2L^2/c$ and $\ln(r/h_2)\ge KR^2L^2-\ln2000$. Take $K$ large enough for the last base in (4) to be at most $1/4$ and $h_2\le h_3$. If $\ln(s+1)\le h_2/2$ then all three strict inequalities hold for large $n$ (increase $K$ also to ensure $h_2/2<n/1000$). Absorbing constants and floors into $K_0$ gives (8). This proves the stated depth-three rates.

One useful variant is an outer AND over circuits (3) with singleton tops, each required to accept $Z$. The witness argument in §4.4 used a whole opposite class for a *single* check. With many checks, take the union of their high terms in both fields, use their **total** term count in (4), and include one bias per check in the low cost bound. The common $P$ kills every binary sum. Every ternary support lies in the **same** span closure, so their union obeys the same density bound. This gives a point on $Y$ accepted by every check. Hence (4) also excludes $\mathrm{AND}\circ\mathrm{MOD}_6\circ\mathrm{AND}\circ\mathrm{MOD}_6$ with the same common bottom pool and total number of middle terms, counting a reused conjunction once if desired. The same reasoning with the two truth values reversed covers OR of co-singleton checks when the common zero class is a rejecting class.

### 4.6. Further tests

* Full interpolation of the translated groups at degree $h$ can fail for opposite-field tests. Index a $4\times4$ matrix by two-bit strings and set $A_{uv}=(-1)^{u\cdot v}$. It is invertible modulo three since $AA^{\mathsf T}=4I$. Take the all-zero input and the four one-bit flips. Their ternary syndrome vectors are the four columns of $A$. Every individual residue indicator on those columns is affine in the two label bits over characteristic two. The constant and the two bits occur, so the dimension is three, short of four. This rules out carrying over the matching-field pivot argument directly.
* A uniform flip need not preserve the binary auxiliary space. Take four inputs and a single ternary form $|x|$. In $V_1$ over characteristic two the difference between values on $\{1\}\cup J$ and $\{2\}\cup J$ is independent of $J\subseteq\{3,4\}$, since the weight terms cancel. After flipping bit one, the function $[|x|=0\bmod3]$ has this difference one at $J=\varnothing$ and zero at $J=\{3,4\}$. This is why §4.4 uses a support estimate on a nonzero binary multiplier.
* A repeated nonzero field row has rank one regardless of fan-out. The pivot calculation uses **distinct independent** equations and works even if the binary and ternary pivots are disjoint. For a conjunction imposing all $x_i=0$, $R_E=1$ although the ambient rank is $n$. Discarding the term in an exact zero-set proof would change the value at the origin. Multiplication by a function vanishing there is safe.
* The BBR construction above uses one shared raw pool and unbounded conjunctions after replacing raw bits by their equality tests. It computes NOR. It evades (4) as a lower bound for NOR precisely because a singleton input cannot supply the required two full classes. For $T$, even the small pool admits an exponential upper bound by summing the minterms for rejection under one zero test, using the two biased copies of each raw form as needed.
* When $M$ is polynomially larger than $n$, (4) can be vacuous even with $s$ polynomial. Its last inequality already requires $\ln r>4\Gamma(d_2)$ for $s\ge1$. Since $B(d_2)\ge d_2$ the first inequality forces $d_2<n/30$. Thus a pool of order $n\ln n$ with a large enough coefficient defeats **these numerical conditions**. This explains why a gain for arbitrary polynomial pools has not been obtained by this proof.

## Loop 5 · Attempt full layer induction and locate the failure

**Attack.** Propagate the cost of Loop 2 to an arbitrary cut below the top modular sum. In each field start with the raw alphabet of $q$th roots. Use summed costs for addition and product costs for multiplication. NOT of cost $w$ costs at most $1+w$, AND at most the product of the input costs, OR at most one plus the product of the complemented costs. For a modular gate with distinct child bits $f_i$, weights $a_i$ combined on each child, bias $b$, and $S=b+\sum_i a_i f_i$, its exact field-$p$ expression is
\[
 (1-S^{p-1})\,q^{-1}\sum_{t=0}^{q-1}
       \omega^{tb}\prod_i\bigl(1+(\omega^{ta_i}-1) f_i\bigr),
                                                                    \tag{9}
\]
where $\omega$ is a primitive $q$th root. Integers in the polynomial factor are read in the field and exponents modulo $q$. For input costs $w_i$, a valid bound is
\[
 \left(1+\bigl(1+\sum_{p\nmid a_i} w_i\bigr)^{p-1}\right)
 \left(1+(q-1)\prod_{q\nmid a_i}(1+w_i)\right).
\]
One may retain a symbolic DAG frontier, reduce powers $f_i^j=f_i$ for $j>0$ and collect coefficients before paying for an earlier gate. The formula never assumes independent traces. It illustrates the problem even when the other-prime product is caused by just one layer. Freezing all raw affine contributions in that product as a single character recovers the cheap case of Loop 2.

**Repair with explicit scope.** At any depth, write a singleton-top integer sum (or every such sum below a final AND) modulo each $p$ as a sum of products of affine-row tests. If each of $J_p$ products uses at most $k_p$ distinct tests, including literals as tests, the cost is at most $J_p8^{k_p}$ by (2), including the bias as an empty product. Thus $30\max_p(\ln J_p+k_p\ln8)+34<n$ rules out $T$, assuming at least one term per representation. In particular for subexponential $J_p$ and sublinear $k_p$ this suffices, regardless of depth or sharing. When the products are equality conjunctions with a small common pool, Loop 4 removes the length bound. The latter argument even allows separate term lists over the two fields, using their joint union of high terms and the total list size. These are conditional description bounds. Expanding (9) at a polynomial fan-in node can violate them at once.

**Barrier even after combining all like terms.** Put
\[
                   G(x,y)=[\textstyle\sum_{i=1}^k x_i y_i=0\bmod6].
\]
This is one depth-two $\mathrm{MOD}_6\circ\mathrm{AND}_2$ on $2k$ bits with $k+1$ gates. Over **both** fields, every representation of $G$ by the terms in Loop 2 has
\[
                          W\ge (8/5)^k/(2(k+1)^6)                       \tag{10}
\]
for $k\ge12$, even with any nonzero alphabet. To prove it, take the matrix with rows and columns indexed by subsets of $[k]$. Its entries are $f(|X\cap Y|)$, $f(t)=[6\mid t]$. Put $c_j=\Delta^j f(0)$ for the forward difference. Since the shift is $1+\Delta$, the matrix factors as
\[
       Z\,\operatorname{diag}(c_{|S|})\,Z^{\mathsf T},
       \qquad Z_{X,S}=[S\subseteq X].
\]
Ordering by size makes $Z$ unit triangular. Six consecutive $c_j$ cannot vanish. If they vanished starting at $j$, the first six values of $\Delta^j f$ would vanish by the shift formula. Period six would make this function identically zero. Taking any $p^a\ge j$ then gives $\Delta^{p^a}f=0$, i.e. invariance under shift by $p^a$, impossible at zero. Among the six indices starting at $\lfloor k/2\rfloor$ some $c_j$ is nonzero. The central binomial coefficient is at least $2^k/(k+1)$, and each of at most five subsequent steps loses a factor at most $k+1$. This gives rank at least $2^k/(k+1)^6$.

For one degree-$d$ term, assign each polynomial monomial to a side where its degree is at most $d/2$, breaking ties toward $x$. Collect by monomials on that side. Each coefficient is a function of the opposite side and the letter factors separate across the cut. Rank is at most $2\sum_{i\le d/2}\binom ki\le 2\cdot 2^d(5/4)^k$, by weighting with $4^{-i}$. Subadditivity proves (10). A top sum equal to a single copy of this gate already defeats any universal subexponential cost invariant of this type. Yet $G$ itself has a cheap zero-set description. A bound on its indicator and a bound on a sum defining that indicator are different tasks.

**Why approximation does not automatically fix the problem.** A nonzero cost-$W$ sum in either field cannot have arbitrarily tiny support by Loop 2. If it is zero except for errors on a class where it should vanish, multiply by that class indicator. Either the product vanishes identically or the errors occupy at least $2^{-30\ln(5W)}$ of the whole cube, by the 15-letter bound. Thus a sufficient error guarantee for using (1) this way gets stricter as the description grows. A random linear zero-test for a nonzero vector over $\mathbb F_p$ misses with probability $1/p$ by exposing one coefficient. Repeating $l$ times gives error $p^{-l}$ and a product of $l$ degree-$(p-1)$ factors. Charging even the raw polynomial by $W=2^{(p-1)l}$ makes the displayed sufficient tolerance smaller than $p^{-l}$ for both primes. A union bound for many gates only increases the discrepancy. The calculation leaves open the use of other approximation schemes.

**What remains.** A proof for arbitrary depth would need control of the joint exceptional sets or another vanishing argument beyond these costs. Even the polynomial-pool case of (3) and unrestricted $\mathrm{MOD}_6\circ\mathrm{MOD}_6\circ\mathrm{MOD}_6$ are unresolved here. The small example in Loop 1 rules out replacing the joint condition by two marginal correlations. Equation (10) rules out the immediate repair of keeping every intermediate Boolean gate cheap in the two specified expansions. Neither obstruction gives a circuit computing $T$.

## Reproduction and finite scope

Run from the worktree root with the command below.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B rhofloor/sketches/blueprints/seam_39i_mod5_vs_ac0_6_joint_signed_rows/probe_seam39i.py)
~~~

The probe checks finite identities, rank comparisons and examples with exact arithmetic. It verifies a symbolic instance of (4) using $n=2^{2^{58}}$, $M=n$, $r=n/1024$, $d_3=n/2^{17}$, $d_2=n/2^{48}$, $h_3=n/2^{34}$, $h_2=\sqrt n$ and $s=2^{h_2/2}$. Ratios suffice, using $1/2<\ln 2<1$. This intentionally loose certificate illustrates the size of the constants. The probe also rejects optimized runs with disabled assertions. The asymptotic claims rely on the proofs above. No floating-point tolerance or finite search is used to infer them.
