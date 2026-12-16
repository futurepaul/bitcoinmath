# Seam 17C · Affine signing and the stretch gap

## Four-part compatibility ledger at entry

1. **Upstream.** Work over bits. The matrix target is every $n\times n$ product $UV$ of inner dimension $d$, especially $n=4d$. A second target allows weight $\le t$ errors in specified entry coordinates. For tables, one supplied evaluator $C(a,x)$ and one common $s$-bit description give **all** $L=2^\ell$ rows. Count $p$ public leaf occurrences after actual expansion over binary AND, XOR and unary NOT. A fixed shape and a universal evaluator are different inputs.
2. **Downstream.** Write $S$ for the required image and $I_e=\{y:\exists w,\ G(w)=(e,y)\}$. Require $D_e^{-1}(S)\subseteq I_e$ at **every** syndrome. Keep 16D's translations $D_e(y)=y+\tau(e)$ as the main interface. Audit the broader permutation interface separately. The signed product XOR pin gate $Q$ is the `0x03fc` orbit and affine ternary XOR $X$ the `0x3cc3` orbit. General four-local outputs need their own solver.
3. **Budget.** Charge all $m$ input bits and $N=L+E$ outputs, including $E$ syndrome bits. For tables $m=s+A+LR$, $E=LR$ under uniform masking. For 16D matrices charge $m=2nd+B+h+C_H+P$, $E=C_H+P$. A solver threshold is a sufficient **lower** bound on $N$. A gain tending to zero does not meet a fixed positive excess.
4. **Adversaries.** Allow arbitrary signs, repeated wires, unrelated simultaneous faults, one common witness, arbitrary linear scrambles under 15A's promise and errors in the original error coordinates. A degree barrier must specify representation and targets. Bias, low-degree refutation and efficient avoidance are separate tests.

**Verdict in brief.** The two general ends still miss. A new rational affine signing pass needs only
$$
 N\ \ge\ \left\lceil \frac{951301}{256909}m\right\rceil
 \quad (3.702872m\text{ rounded upward as a real coefficient})
$$
for pure $Q$, and $m$ additional outputs suffice for the mixture. Assume $m>0$ or at least one output throughout. A weighted centroid gives a zero-pad four-wire compiler for supplied formulas through $p\le(2-\eta)\ell$ at fixed $\eta>0$, with a direct avoider even where the generic four-wire bound does not apply. A separate reversible change of matrix coordinates gives ratio two for **clean** rank under general permutation decoding. Its decoder does substantial work. It gives no translation-only shortcut for rigidity.

## 1. Exact budget and the zero-pad boundary

With total row pads $P_*=\sum_x R_x$ and $a_0=(s+A)/L$, the exact ratio is
$$
 \frac{N}{m}=\frac{1+\bar R}{a_0+\bar R},
 \qquad \bar R=P_*/L.
$$
At target ratio $c>1$ the test is $(c-1)\bar R\le1-ca_0$. Thus even at negligible $a_0$, the old pure and mixed limits on average pads were $1/3.309$ and $1/4.309$. The new ones are $256909/694392$ and $256909/951301$. One pad on every row caps the ratio at two. In a split with $E$ independent public checks, simply identifying pads while keeping every check cannot work at fixed data if fewer than $E$ private bits remain. In the image-only model the weaker necessary bound is $m\ge E+\lceil\log_2|S|\rceil$ for permutation decoders, by counting the disjoint fibers. Neither statement excludes coordinated changes to the checks.

### What the original cut actually leaves

Use 16D's marked-tree cut with $b=\lfloor\ell/4\rfloor$. Write $T$ for terminals and $J$ for unary groups. A fixed row reads at most **$T+2J$** distinct table bits. There are $T-1$ branching gates for a marked root. Each unary group stores the intercept and slope of a unary Boolean map and needs two bits. With all counts for the actual pieces,
$$
 A=\sum_i\lambda_i 2^{u_i},\quad
 T\le p/b,\quad J\le p/b+2T-1
$$
when marked, since there are at most $2T-1$ chains including the root chain. An unmarked root uses one table. The individual $u_i$ count distinct public variables and satisfy $u_i\le2b$. For fixed $p/\ell$ and $s=\operatorname{poly}(\ell)$ this gives $m=O(2^{\ell/2})$ and $N=\Omega(m^2)$ **at locality $T+2J$** with no row pads. With $s=2^{\epsilon\ell}$ retain that extra term in $m$. Even at $p=10\ell$ the arity bound is constant. It need not be four. Counting gates instead of the input support of the composed function gives the wrong test. Fan-in two and depth at most two **on table wires** do suffice. Four AND gates can already need five independent leaves.

For a fixed cut with free entries and direct pointwise evaluation of its enlarged table map, zero pads at locality four are possible exactly when each row has at most four essential inputs. Necessity follows by flipping each relevant bit and sufficiency by storing the resulting truth table in the wiring. This is an exact test in the direct model. Further image reparameterizations are not covered by that necessity. Neither $p$ nor depth alone determines a global minimum. A long formula depending on only one public variable can use a single two-entry table. In the other direction a parity of $k$ independent table bits needs exactly
$$
 \max(0,\lceil(k-4)/2\rceil)
$$
pads for pointwise full-fiber affine decoding with four-local outputs and one check per pad. All $k$ inputs must occur, each pad must occur in at least two contributing outputs by full fibers and cancellation, and $4(R+1)\ge k+2R$. Delete any unused decoder columns first, applying the same argument with the projected fiber and its number of essential pads. A path of $R+1$ vertices with one pad per edge and the $k$ data inputs distributed among the $4+2R$ remaining slots attains this by XORing incident bits, with one output omitted from the checks. For example five inputs require one pad. The argument even allows nonlinear local outputs when decoding is affine.

### A different cut that actually gives four wires

For $p>1$ take a weighted centroid of the undirected formula tree, giving weight one to each public occurrence and zero elsewhere. Walk toward any component of weight $>p/2$ until none remains. For $p=2$ choose an internal centroid. Unary nodes and the root can be handled by constant dummy branches. Each child subtree and the entire exterior above the node use at most $\lfloor p/2\rfloor$ occurrences. Tabulate the two child outputs $U,V$ and the two coefficients $q,h$ of the exterior as a unary function of the node's output. The row is
$$
 q+h\,g(U,V),\qquad A\le4\cdot 2^{\lfloor p/2\rfloor},\quad R=0.
$$
The same description fills every entry once. A missing word for the enlarged image therefore avoids the original. For $p\le1$ tabulate directly. At an AND node this is signed three-tail AND XOR pin (`0x01fe`), including literal negations after recoding. OR also works by complementing and modifying $q$. XOR gives $q+h(U+V)$, a four-wire product of a bit and a parity, XORed with a pin. At $p\le(2-\eta)\ell$ and $s=o(L)$ the ratio diverges. For AND use Track 86's $8(m+1)$ once the inequality holds. For arbitrary four-wire rows Track 81's fixed-power polynomial-work bound scales as $(m+1)^{27/16}$, so $p\le(32/27-\eta)\ell$ suffices for polynomial $s$. Track 81's adaptive $O(m^{3/2}\log m)$ count comes with a quasipolynomial direct expansion in that brief.

**Direct avoider for the whole centroid range.** Each of the four tables misses at least $\eta\ell/2$ public variables. Choose four disjoint triples, one omitted by each table, greedily for sufficiently large $\ell$. Fix all remaining variables. The resulting $2^{12}$ rows see at most $4\cdot2^9$ free entries, counting even unused ones. Exhaust the constant-size image, find a hole on those rows and extend by zeros. This is uniform polynomial work for fixed $\eta$, with a very large constant. More generally $k$ tables each missing a linear fraction allow $k$ disjoint groups of $r=\lceil\log_2(k+1)\rceil$ variables at fixed $k$. The count is $k2^{(k-1)r}<2^{kr}$. This also solves the $10\ell$ example at its true arity. A simpler direct restriction on the supplied evaluator follows below.

### Beyond linear size

For the specified determinant implementation the **exact convention-dependent** count is
$$
 R=\binom K2+K-1+\sum_{i\le j}\max(0,2q_{ij}-3),
$$
with $K=1+\#\mathrm{AND}$ in the residual path formula and $q_{ij}$ the unsimplified masked-entry term counts of 16D. There are $O(1+p/\ell)$ edges and ANDs, giving $R=O((1+p/\ell)^2)$. For $p=\Theta(\ell^k)$, $k>1$, a residual with $\Theta(\ell^{k-1})$ ANDs already costs $\Theta(\ell^{2k-2})$ pads per row and gives $1+\Theta(\ell^{2-2k})$. The direct sparse construction with $\Theta(p)$ ANDs and edges costs $\Theta(p^2)$, giving $1+\Theta(\ell^{-2k})$. Track 83's dense formal convention instead counts $4\binom K3+6\binom K2+K-2$ for its own $K\ge2$. These are implementation comparisons. There is no general optimality proof for shared checks or arbitrary one-sided encodings. Even growth as slow as $\ell^{1.01}$ no longer gives a bounded residual by that cut alone.

**A direct deterministic extension for a supplied formula.** Take $r=\lceil\log_2\ell\rceil+C$ of the least frequent public variables and set all others to zero. There are $u\le pr/\ell$ surviving occurrences. Collapse every maximal private-only side computation and contract every unary chain, giving at most $u-1$ binary branch nodes and $2u-1$ unary chains, including the root chain. The leaves are the known public literals. Each chain has at most four unary maps. For $u=0$ use one constant. Thus at most $2^{4u+1}$ candidate restricted words need enumeration, with no description search. If $p\le c\ell^2/\log_2\ell$, choose fixed $C$ with $2^C>8c+2$. For sufficiently large $\ell$, $4u+1<2^r$ and $u=O_c(\ell)$. Find a missing restricted word by enumeration and extend by zeros. This runs in $\operatorname{poly}(2^\ell)$ for a polynomially accessible supplied tree. It uses the shape promise, even when the private descriptions are long. It is a direct algorithm, without any claim that the determinant compiler attained constant stretch there.

A read-once formula has $p\le\ell$ on its public leaves, and a bounded-read formula has $p=O(\ell)$. Counting $2^{O(\ell\log\ell)}$ possible labeled formulas alone gives a superpolynomial enumeration bound in $2^\ell$. For a fixed constant linear size bound a separate elementary avoider against **all** those formulas is available by counting subfunctions. Split variables into blocks of $r=\lceil\log_2\ell\rceil$ bits and a remaining address of at least $2\ell/3$ bits. Use the address to select one block and encode an arbitrary truth table on $r-2$ of its variables, outputting that addressed bit. There are $\Theta(\ell/\log\ell)$ disjoint blocks and enough remaining address bits for the selector and $2^{r-2}$ values. Varying the outside variables gives $2^{2^{r-2}}$ subfunctions on every block. The unary-chain count forces $\Omega(\ell)$ occurrences per block and hence $\Omega(\ell^2/\log\ell)$ overall.

Generic linear-size DAGs, unbounded-fan-in constant-depth circuits and universal circuit evaluators require their **actual** public-occurrence count after conversion. Log-depth bounded-fan-in evaluators give polynomial expansion, with no automatic linear bound. For multiplicative complexity $k$ in the XOR/AND model, every computed polynomial has Boolean degree at most $k+1$. Expand output monomials backwards in reverse AND order, reducing repeated gate variables by idempotence. Replacing one AND by two affine factors raises term length by at most one. Partition inputs into $k+2$ near-equal blocks. Each monomial misses one block, so assign it to such a block and tabulate each partial sum on the complement. This gives $k+2$ XOR inputs and $A\le(k+2)2^{\ell-\lfloor\ell/(k+2)\rfloor}$, with zero pads for $k\le2$ at locality four. Higher fixed $k$ can use the preceding parity tree, or just a violated affine dependency in the unsplit map. The full monomial already avoids degree $<\ell$. None of these counts imply small $p$ from $s=O(\ell)$ or $s=2^{\epsilon\ell}$ alone.

## 2. Pure signed avoidance below four

**Result.** For $m>0$ a deterministic polynomial-bit algorithm avoids every signed $Q$ family on
$N\ge\lceil951301m/256909\rceil$ rows. It allows repeats, complements and constants. For $Q,X$ together, $N\ge m+\lceil951301m/256909\rceil$ suffices. At $m=0$ take any single output and invert it.

The change to 15A is to track the minimum of an **affine quadratic** together with its inverse trace. The positive-definiteness test lives on the $m$ variable coordinates. The tail's constant offset at initialization can now differ from the offset used while signing. Both offsets are independent of the chosen sign. This last restriction matters for the averaging argument.

### Algorithm

Use real variables $z$ for the spins and restrict to $z_i=(-1)^{x_i}$ only to test a hit. Let $u$ be the signed pin spin and $w$ the sum of the two signed tail spins, both affine forms including possible constants. Write $U,W$ for their column gradients. For a requested output spin $s$, absorbing known output flips, a hit requires $su=\sigma(w)$, where $\sigma(-2)=-1$ and $\sigma(0)=\sigma(2)=1$.

Fix the following **exact** decimals
$$
 p_0=.55,\quad t_0=.174,\quad \lambda=9.513,\quad h=2.5691,\quad
 \varepsilon=.00001 .
$$
Initialize
$$
 F(z)=\varepsilon\|z\|^2+\sum_i[u_i^2+p_0(w_i+t_0)^2],\qquad
 D=\sum_i[U_iU_i^\top+p_0 W_iW_i^\top].
$$
At any stage write $F=z^\top A z+2l^\top z+c_0$, with $A\succ0$, and use
$$
 z_*=-A^{-1}l,\qquad \mu=\min_{\mathbb R^m}F=c_0-l^\top A^{-1}l,\qquad
 \Phi=\lambda\,\operatorname{tr}(D A^{-1})-\mu .
$$
Initially $\mu\ge0$ and $\Phi<\lambda m$. Process gates in any fixed order. Compute
$$
 g=U^\top A^{-1}U,\quad f=W^\top A^{-1}W,\quad q=g+p_0 f.
$$
Choose $t=.804$ if $q\le.17$ or $g\le.735q$, else $.68$ if $q\le.24$, else $.545$. Set
$$
 b=p_0\frac{(1+t_0)t-2t_0}{t(1-t)},\qquad r=\frac{2(p_0+b)}{2-t},\qquad
 C=1+p_0t_0^2+bt^2-2rt.
$$
All three $b,r$ are positive. Round **up** to a multiple of $\varepsilon$ the quantity
$$
 a_*=\max\left\{\frac{r^2 f}{1+bf},\ \frac{r^2}{b}-\frac1g\right\}
$$
to obtain $a$, omitting the second term for $g=0$. Delete $UU^\top+p_0WW^\top$ from $D$ to give $D'$. Choose the sign minimizing the new potential at $D'$ for
$$
 F_s=F+a u^2+b(w+t)^2-2sr u(w+t).
$$
Keep the update, output the corresponding bit and break ties consistently.

### A single sign pays for both terms

Let $V=[U,W]$, $G=V^\top A^{-1}V=\left(\begin{smallmatrix}g&j\\ j&f\end{smallmatrix}\right)$,
$H_s=\left(\begin{smallmatrix}a&-sr\\-sr&b\end{smallmatrix}\right)$,
$\delta=r^2-ab$ and $A_s=A+VH_sV^\top$. If $\delta\le0$, the added quadratic is nonnegative everywhere, so either sign works. Otherwise $b\ge\delta g,\ a\ge\delta f$ by the two prices. Both updates have $A_s\succ0$. Indeed
$$
 d_s=\det(I+H_sG)=1+ag+bf-2srj-\delta(gf-j^2)>0 .
$$
The worst sign decreases the expression in $|j|$ up to $\sqrt{gf}$ since $\delta\sqrt{gf}\le\sqrt{ab}<r$. Thus the lower bound is $1-2(r-\sqrt{ab})\sqrt{gf}\ge1-2\sqrt{ab}/(r+\sqrt{ab})>0$. The symmetric perturbation after conjugation by $A^{-1/2}$ has at most one negative direction. Positive determinant proves the claim, also for dependent gradients.

Put $v_*=(u(z_*),w(z_*)+t)^\top$. By multiplying the two-by-two matrices and completing the square at $z_*$,
$$
 K_s=(I+H_sG)^{-1}H_s
 =\frac1{d_s}\begin{pmatrix}a-\delta f&-sr+\delta j\\-sr+\delta j&b-\delta g\end{pmatrix},
$$
$$
 A^{-1}-A_s^{-1}=A^{-1}VK_sV^\top A^{-1},
 \qquad \mu_s-\mu=v_*^\top K_s v_*.
$$
For the second identity the new linear term in $z-z_*$ is $2VH_s v_*$, so the correction to $v_*^\top H_s v_*$ is $-v_*^\top H_sV^\top A_s^{-1}VH_s v_*$. Both identities thus use **the same** $K_s$. The gain after deleting the current term is
$$
 \Phi-\lambda q-\Phi_s=
 \operatorname{tr}\left(K_s\left[
 \lambda V^\top A^{-1}D'A^{-1}V+v_*v_*^\top\right]\right).
$$
The bracket is PSD and independent of $s$. Both diagonal numerators are nonnegative. The off-diagonal numerators bracket zero since $|\delta j|<r$. One sign makes the trace nonnegative. At termination $D=0$ and therefore
$$
 \mu_{\rm end}>\lambda\sum_i q_i-\lambda m.
$$

### Scalar certificate

At a hit the gate's initial and update terms sum to precisely $C+a$, because
$$
 1+p_0(w+t_0)^2+b(w+t)^2-2r\sigma(w)(w+t)=C
 \quad(w=-2,0,2).
$$
To verify $C+a_*\le\lambda q-h$ put $d_0=-h-C$. The following covering regions use $g\le Xq,\ p_0 f\le Yq$. Bounds overlap intentionally.

| $t$ | $q$ interval | $X$ | $Y$ |
|---|---|---:|---:|
| $.804$ | $[0,.17]$ | $1$ | $1$ |
| $.804$ | $[0,\infty)$ | $.735$ | $1$ |
| $.68$ | $[.17,.24]$ | $1$ | $.265$ |
| $.545$ | $[.24,\infty)$ | $1$ | $.265$ |

On each row $\lambda q+d_0>0$. The two sufficient polynomials are
$$
 X\lambda q^2+X(d_0-r^2/b)q+1,\qquad
 \lambda bYq^2+(\lambda p_0+Y(bd_0-r^2))q+d_0p_0 .
$$
Both are positive. This follows by substituting the displayed rationals at $q=\max(q_{\min},-B/(2A))$ capped at $q_{\max}$ for each $Aq^2+Bq+C'$. In row order the minima of the two polynomials, multiplied by $10^6$ and rounded down, are $(58165,108334)$, $(10485,87)$, $(16348,296837)$ and $(24,4478)$. The probe evaluates all eight rational minima exactly. Equivalently the first controls the price at $g=Xq$ and the second at $f=Yq/p_0$, with monotonicity in the respective variable. A hit of all chosen signs would give
$$
 \mu_{\rm end}\le F_{\rm end}(z)\le
 \varepsilon m+\lambda\sum_iq_i-(h-\varepsilon)N,
$$
contradicting the strict lower bound when $N\ge(\lambda+\varepsilon)m/(h-\varepsilon)$. This is the stated fraction, accounting for the missing $+1$ in the dimension relative to homogenized signing. Because $0\le a_*\le r^2/b$, coefficients stay on a fixed rational grid with magnitude $O(N+1)$. Determinants, inverses and comparisons have polynomial bit length. Nothing requires computing an irrational norm.

### Why this pricing argument stops above three

There is a $3.6$ floor for a precise class of **scalar certificates**. Allow any initial $p_0=p>0$, any initial offset $t_0$ and adaptive $b>0,r,t,a$ depending even on both $g,f$. Require the two price inequalities above and a common affine upper bound $\lambda q-h$ on **every** hit loss for **every** $g,f\ge0$, with $h,\lambda>0$. Ignore rounding. This allows unequal losses at the three tail values.

At $(g,f)=(q,0)$ use $a\ge r^2/b-1/q$ and complete the square with $b$. Taking the worse of $w=\pm2$ forces loss at least $1+p(2+|t_0|)^2-1/q$. At $(g,f)=(0,q/p)$ use $a\ge r^2/(b+p/q)$ and **average** the losses at $w=0,-2$. On these two points $w=\sigma-1$, with $\sigma$ an unbiased sign under this averaging. The result is at least
$$
 1+p[1+(t_0-1)^2]-p/q
 +b(t-1)^2+\frac{(r-b-p/q)^2}{b+p/q}.
$$
Discard the squares and minimize $\lambda q+1/q$ or $\lambda q+p/q$ over $q>0$. Give the first resulting upper bound on $h$ weight $1/3$, the second $2/3$. Since
$$
 [(2+|t_0|)^2+2+2(t_0-1)^2]/3\ge 8/3,
$$
we obtain $h\le 2\sqrt{\lambda}(1+2\sqrt p)/3-1-8p/3$. Completing the square in $\sqrt{\lambda}$ gives
$$
 \frac{\lambda}{h}\ \ge\
 \frac{9(1+8p/3)}{(1+2\sqrt p)^2}\ \ge\ \frac{18}5 .
$$
The last inequality reduces to a nonnegative multiple of $(4\sqrt p-3)^2$. This is a barrier for a pointwise leverage budget with the stated initial matrix and update. It does not assert that both extreme leverage patterns occur in one run, or rule out amortization using the wiring, a different initial form, or higher-degree algorithms.

### What this settles

For the mixture, a dependent affine row gives an immediate target violating a row dependency, including the affine offsets. Otherwise there are at most $m$ affine rows and the pure algorithm suffices under the mixed count. For compatible affine targets one can also restrict to the fiber, merge equal or opposite spins and remove constants. Count the distinct nonzero coordinate functionals left on that fiber. Treating their values as **independent** gives a superset to avoid. This is Track 86's effective size. A single constraint $x_1+x_2+x_3=0$ already has dimension two but three distinct nonzero coordinates. Substituting $x_3=x_1+x_2$ at a pin gives $ab+x_1+x_2$, which on $a=b$ restricts to ternary parity and has no real quadratic sign representation by character orthogonality.

At $N=4m$ pure signed gates now always admit a degree-two wire certificate. Indeed $F_{\rm end}-\mu_{\rm end}$ is a sum of squares of affine forms, and on the cube the difference from the upper bound uses only constants and local quadratic fiber identities. So an all-target pure SOS obstruction at $4m$ is impossible. The general pure interval $m<N<\lceil951301m/256909\rceil$, including $2m$ and $3m$, remains unresolved here. Track 83's $N>3m$ bias claim has distinct tail coordinates for the signed two-tail statement. Its repeated-wire extensions have additional hypotheses. A nonzero Walsh coefficient need not locate a hole. No computational hardness threshold follows.

## 3. Mixed hard instances with explicit degree and elimination audits

Here is an all-target **wire SOS through degree three** obstruction, even approaching $2m$ with independent XORs and no loss of coordinate classes on their kernel. Use 15A's convention of local real vanishing equations and multiples through total degree three before Boolean reduction. Squares have affine roots. This also works for the consistent-marginal SA version there.

Take $n=2^k-1$, $k\ge3$. Use $n$ left bits $a_i$, $n$ right bits $b_j$ and $n^2$ pins $c_{ij}$. Emit all $n^2$ independent-pin gates $a_ib_j+c_{ij}$. Partition the complete bipartite graph into $n$ perfect matchings by $j-i\bmod n$. Within each matching label its leaves by the nonzero binary $k$-vectors. Allow any subset of triples $\{i,j,i+j\}$ of these labels as ternary XOR outputs. Each pair belongs to just one triple. There are $n(n-1)/6$ choices per matching.

* **Independent case.** For each label $i$ of weight at least two take its triple with its lowest set bit and the remainder. These $n-k$ rows per matching have separate pivots by weight. On the homogeneous kernel a pin equals its label applied to $k$ free bits for that matching. Every label is distinct and nonzero. Thus $m=n^2+2n$, $N=2n^2-nk$, $N/m=2-(k+4)/(n+2)$ and $m_{\rm eff}=m$. No affine dependency or binary coordinate merge helps. A different projection gives an easy hole as shown below.
* **Exact densities.** At $n=31$, $m=1023$ and the independent version has $N=1767$. Add triples up to $N=2046,3069,4092$ for exactly $2m,3m,4m$. These three versions have affine dependencies and binary elimination wins immediately. They defeat the stated real wire relaxation at every target, including targets violating those dependencies. This is no barrier to a method using arbitrary binary preprocessing.

**A direct hole for the independent version.** Choose the same labeling by left vertex in every matching. For zero product-gate targets, the pins form the rectangle $a b^\top$. Use a **constant set of left rows**, with dependencies among the pin labels supported there in every matching. Take all seven nonzero labels on a three-dimensional coordinate subspace. Its four basis checks from the independent construction occur in every matching. Restrict to a constant number $t_*$ of consecutive cyclic shifts. Choose the labeling so the seven selected rows are consecutive, and choose $t_*=5$. Only $7+11=18$ source bits affect these $20$ checks on the rectangle. Enumerate the $2^{18}$ assignments and take a missing 20-bit vector. For $n=7$ the column count is smaller and the same upper bound works. Lift by the zero product targets and arbitrary remaining XOR targets. This projection is independent of the SOS proof. With natural labels $1$ through $7$ and shifts $0$ through $4$, the probe finds 94,092 projected words and first missing integer 4, packing by increasing pivot within each shift, least significant first.

### Why the real relaxation accepts every target

Flip each pin to normalize its product-gate target to zero, updating XOR signs accordingly. Begin with independent source bits of probabilities $2/3$ on the left and $3/4$ on the right and set the pins to the actual products. Pin spins are fair. Different pins sharing exactly one source have spin correlation $1/2$ or $1/3$, by conditioning on that source. Disjoint pins are independent. The affine Gram is positive definite since the constant, the input bits and the distinct squarefree product monomials are linearly independent on a full-support law.

Keep all moments through order two. In a triple of pin spins $A,B,C$ with requested sign $s$, impose cyclically
$$
 \mathbb E[ABZ]=s\mathbb E[CZ]
$$
for every wire spin $Z$. For repetitions this already holds by fairness and pair independence within a matching. Leave other triples at their old values. Two prescriptions on the same three distinct wires, unless they come from the same triple, require all three in the same matching because the two pairs overlap. Then both right sides are zero. On a gate triple the value is $s$.

No changed moment includes a pair of wires from a product gate. With three pins this follows from having only one pin per product gate. With an input $Z$ incident to $A$ or $B$ the right side is zero and the old moment vanishes by the other independent fair leaf. This preserves every product-gate multiple. At each XOR gate the three pair-minus-signed-single equations and their linear multiples hold by construction, including the cubic parity equation. For each gate the constant and three singles span the functions on its four fiber points, so the three independent quadratic relations exhaust the quadratic kernel, and the cubic relation completes it. These are all local requirements. The Gram did not change.

For nonnegative triple marginals, when $Z$ is a source incident to $C$ the only possible nonconstant Fourier terms are its mean and the new triple. Their absolute sum is at most one since $C$ is fair under the old law. For an outside pin $Z$, it may share **one source with each of two distinct matching leaves**. Thus among the two pair coefficients with $A,B$ and the triple coefficient from $C$, at most two are nonzero and their absolute sum is at most $1/2+1/3$. This also handles an old nonzero triple reset to zero. A gate triple itself has just the prescribed parity. The other cases are unchanged or uniform. Fourier inversion therefore gives consistent nonnegative marginals. This argument rules out every contradiction based on these local identities and affine squares, including signed matrix certificates expressible in that system. It says nothing about arbitrary matrix algorithms or an SOS proof after substituting a nonlocal binary chart.

## 4. What 16D actually leaves after elimination

Write $L=n^2$, $k_i=\min(i,d)$, and
$$
 T=n\sum_{i=1}^n k_i=dn^2-nd(d-1)/2.
$$
In the error-tolerant construction there are $q_i=k_i+1$ products in a cell including the flag product. Thus the exact library split and input count are
$$
 P=2T-L,\qquad N_Q=T+L,\quad N_X=T-L+C_H,\quad
 m=2nd+B+h+C_H+2T-L.
$$
The $C_H$ linear residuals have separate pivots in topological order. The $q_i-2$ internal tree rows per cell are independent by leaf elimination. These two systems have disjoint variables. Thus
$$
 \operatorname{rank}X=N_X,\qquad \dim\ker X=2nd+B+h+T.
$$
Unused upper-triangular slots are still charged. Deleting the unreferenced coordinates would remove $d(d-1)/2$ from the actual domain. Even the optimistic dimension gives $N_Q/\dim\ker X\to1$ at $n=4d$.

**Exact coordinate count.** On each tree take $q-1$ free leaf pads. The last is their sum and the internal edges are partial sums, up to known constants. Equivalently each edge gives the sum on one side of its leaf cut modulo the all-ones relation. Distinct edges cut distinct nonempty proper sets up to complement, since there are no degree-two nodes. For two products there is just one edge. Thus every one of the $2q-3$ tree pads remains a distinct nonzero coordinate function. Write $Z$ for the number of distinct nonzero linear forms produced at guessed XOR nodes other than the original unit forms in the $h$ variables. Compute them by propagating binary masks. For all original seed coordinates
$$
 m_{\rm eff}=2nd+B+h+P+Z.
$$
To retain only coordinates actually read by $Q$, omit unused triangular positions and replace $h+Z$ by the number of distinct nonzero columns of $H$ used in final flag products. Known complements do not change this count. A kernel with all XOR targets fixed to zero suffices for these counts. The same homogeneous classes apply at any other compatible affine target.

At $n=4d$ with 16D's asymptotic parameters $B+h=(1/64+o(1))n^2$ and $C_H=O(n^2)$, $P=7n^3/16+O(n^2)$. The gap is $L-2nd-B-h=(31/64+o(1))n^2$. This yields the advertised $(31/28+o(1))/n$ excess ratio. Both $N_Q$ and $N_X$ are $7n^3/32+O(n^2)$, roughly one half of the effective size each.

For the finite 16D example $n=4096,d=1024$, each of 64 blocks per row repeats the same 63 nontrivial prefixes, so $Z=4096\cdot63$. Counts are as follows.

| $m$ | $N_Q$ | $N_X$ | $\dim\ker X$ | $m_{\rm eff}$ |
|---:|---:|---:|---:|---:|
| 30,077,616,128 | 15,051,259,904 | 15,034,220,544 | 15,043,395,584 | 30,061,359,104 |

In particular $Q$ alone is shorter than the full effective coordinate count. The original untriangularized clean split at $d\ge2$ has $N_Q=dL$, $N_X=(d-2)L$, $m=2nd+(2d-3)L$, kernel dimension $2nd+(d-1)L$ and **all** $m$ coordinate classes intact. For the triangular clean variant and $d\ge2$, $N_Q=T$, $N_X=T-2L+n$, $P=2T-3L+n$, counting the singleton cells as unmasked products with a constant pin. Its kernel dimension is $2nd+T-L$ and again all seed classes remain.

### Quotient by the pads, then check the recovery promise

A second operation is available because the pads enter linearly. At fixed XOR targets project out the remaining tree-pad directions. Within each cell exactly one independent linear combination of leaf outputs survives, namely their XOR, adjusted by the fixed tree signs. Conversely the tree lift is unique for every attainable adjusted value. This recovers the **image** of ordinary $UV$ in the clean case. For the standard unrestricted presentation the resulting tensor is exactly 15A's input. An invertible input and output scramble is covered by its adjoint-algebra test, which is a polynomial-time result. There is no $O(n^\omega)$ bound for the entire test established here.

The triangular presentation misses coefficients of the unrestricted tensor. For $d>1$ the unused slots give a nontrivial radical, and dropping them changes the input dimension. A row-basis scan proves equality of images, so $I_n$ still avoids it for $d<n$. One cannot silently feed that triangular tensor to the promised recognizer. If the triangular presentation is known, replace it by the standard parameterization in the known matrix coordinates for the image question.

For the error-tolerant construction let $c$ denote assignment of the interpolation residuals and $\delta(c)$ the induced linear offsets. After the same tree projection the attainable words are **exactly**
$$
 \{Y:\operatorname{rank}Y\le d\}+
 \bigcup_J \left(P_J\delta(c)+\operatorname{im}(P_J H^\top)\right),
$$
where $J$ ranges over active blocks. The flag and interpolation product remains quadratic, with additional linear terms when $c\ne0$. Even at zero residuals this is an enlarged union. For every $c$ it includes the required Hamming ball translates by 16D's simultaneous solve. At $t\ge n$, $I_n$ is hit in all decoded fibers by the zero matrix plus the identity error. The finite one-error-per-row variant also hits it. A scrambled output basis need not preserve those supports. Thus a missed compiled word yields rigidity, but a rigid matrix outside the required set might still lie in the extra image. The reduction is one-sided.

## 5. A boundary for universal compiler lower bounds

**General permutation decoders allow a clean counterexample to a universal $1+O(m^{-1/3})$ cap.** Here is a uniform construction for $n=4d\ge16$ with $m=2nd$, $N=n^2$, zero syndrome and locality one. It uses the full original seed budget. It is a separate model result, since its payload permutation is nonlinear.

Maintain an ordered basis of $\mathbb F_2^n$, initially the standard basis, whose first $r$ vectors span the preceding rows. Encode the current row in basis coordinates $y_i$. If the tail after coordinate $r$ is nonzero, swap its first nonzero basis position with position $r+1$, then replace vector $r+1$ by the original row and increment $r$. The nonzero pivot ensures invertibility. The inverse reads the coordinates, reconstructs that row and performs the same update. This is a permutation on all matrices, with no rank cutoff in its execution.

At rank at most $d$, at most $d$ rows have any nonzero bits past column $d$ in this chart. Let $\mathcal B$ consist of **all** such chart words. Counting their first $d$ columns freely, a support subset and the nonzero tails gives
$$
 |\mathcal B|=2^{nd}\sum_{j=0}^d\binom nj(2^{n-d}-1)^j
 \le2^{nd+n+d(n-d)}\le2^{2nd}.
$$
Order the chart words by suffix support size $0,1,\ldots,d$, then $n,n-1,\ldots,d+1$, then lexicographically by support, prefix data and nonzero suffix digits within each size. This ranking and its inverse take polynomial time by binomial counts and ordinary base conversion. Use $G(w)$ equal to the unsigned integer $w$ with leading zeros to length $n^2$. Its image consists of the first $2^{2nd}$ indices. Define $D$ by unranking followed by the inverse row chart. It is a permutation and $D^{-1}(S)\subseteq\operatorname{im}G$ as required. Every output can be given as a degenerate signed $Q$ gate using constants. The ratio is two, the maximum with $N=n^2$ and $m\ge2nd$. It already exceeds any gain tending to zero. The signed solver is unnecessary since a leading one avoids directly.

The chart does not make sparse errors disappear. The first $d$ rows $e_{d+1},\ldots,e_{2d}$ with all subsequent rows zero have rank $d$. Adding $e_{2d+1}$ to row $d+1$ gives a chart with $d+1$ nonzero suffix rows, since none of those fresh basis positions has yet been changed when used. The $n$-active part alone has $2^{nd}(2^{n-d}-1)^n>2^{2nd}$ words, so this one-bit perturbation lies outside the decoded image by the chosen order. This would already break the stronger implication. The construction illustrates how much work a general decoder can do on a problem with a known easy avoider. With $E=0$ a translation could only add a fixed vector. **No improvement of the 16D exponent under its translation-only contract for general $UV$ is proved here.** Its pointwise lower bounds do not cover arbitrary one-sided witnesses.

## Verification and source map

The local sources are [16D's compiler and contract](/home/futurepaul/dev/bitcoinmath-wt-leap16d/rhofloor/sketches/blueprints/leap_16d_sabotage_compass/LEAP_REPORT.md), [15A's summary](/home/futurepaul/dev/bitcoinmath-wt-alien15a/rhofloor/sketches/blueprints/alien_hunter_15a/ALIEN_HUNT_15A.md), [15A's wire convention, adjoints and two prices](/home/futurepaul/dev/bitcoinmath-wt-alien15a/rhofloor/sketches/blueprints/alien_hunter_15a/HIGHER_ORDER_UV_PROOFS_15A.md), [Track 86's signing and kernel statements](/home/futurepaul/dev/bitcoinmath/rhofloor/sketches/frontier_tracks/track86_alien14a_schur_4p5m_sos_collapse_and_1be4_cycles/BRIEF.md), [Track 83's split and bias hypotheses](/home/futurepaul/dev/bitcoinmath/rhofloor/sketches/frontier_tracks/track83_alien13a_aik06_9m_avoid_and_p5_walls/BRIEF.md) and [Track 81's two power schedules](/home/futurepaul/dev/bitcoinmath/rhofloor/sketches/frontier_tracks/track81_alien11b12a_nc04_kikuchi_and_demibit_kill/BRIEF.md). The results here are mathematical arguments and finite tests, with no formalization or literature-priority claim.

Run [the probe](/home/futurepaul/dev/bitcoinmath-wt-seam17c/rhofloor/sketches/blueprints/seam_17c_avoid_chasm/probe_seam17c.py) from its directory.

~~~sh
nice -n 10 taskset -c 6 python3 -W error -B probe_seam17c.py
~~~

It checks exact scalar minima, both positive-definite choices and the potential inequality in 30 small signed runs, all three branches and every input of those runs. It checks triple-prescription overlaps in one representative matching, the small rectangle projection, tree kernel masks through nine products, the 4096 counts, all 65,536 four-by-four row-chart round trips and the one-bit obstruction at side 16. It checks local centroid truth tables and parity slot arithmetic. It does not run a general SOS solver, recover a hidden tensor or build the asymptotic expander.

## Four-part compatibility ledger at exit

1. **Upstream.** Same shared descriptions and public occurrence count. The centroid and direct restrictions need the stated formula structure. The clean rank chart uses every rank-$\le d$ matrix. Its one-bit error failure is explicit.
2. **Downstream.** Translations suffice for the table cuts and 16D. General permutations give the extra clean chart result. The new solver covers pure signed $Q$ and has a mixed corollary. Determinant cubic leaves and arbitrary four-wire gates do not inherit this bound.
3. **Budget.** Every shared entry, pad and inactive triangular position is charged. The pure sufficient coefficient is $951301/256909$ and the mixed coefficient is $1208210/256909$. The scalar method has floor $18/5$. The 16D error-tolerant ratio remains $1+(31/28+o(1))/n$ at $n=4d$, and the kernel calculation does not close the gap. The clean chart gives two with a general permutation.
4. **Adversaries.** The matrix quotient holds at every syndrome. The sparse target hits the identity in the stated regimes. The mixed matching construction passes wire SOS through three at every target, with an independent affine block approaching density two and explicitly dependent blocks at two, three and four. No hardness or pseudorandomness claim follows.

**KILL** the rank-equals-coordinate-count shortcut and the inference from biased outputs to avoidance. **MUTATE** the signing potential by including the affine minimum, and use a centroid when the top can fit on four wires. **ESCALATE** the exact signed coefficient and mixed moment obstruction. General avoidance through $3m$, the exact critical ratio, an optimal one-sided translation compiler, and explicit rigidity against growing sparse errors remain unresolved.
