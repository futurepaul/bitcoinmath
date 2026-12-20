# Seam 80X · Latin tensors, dense quadratics and border rank

All logs are base two. A NOF term is $a(x,y)b(x,z)c(y,z)$ with arbitrary pair functions. $R_K$ counts terms in an exact sum over a field $K$. A Latin support has exactly one point above each pair in each of the three projections, with side $N$. Write $z=L(x,y)$ on it. For a finite abelian group $G$ of order $N$, $E_G=[x+y+z=0]$ is one example. All bounds below are unconditional except where a hypothesis or an open question is specified.

## 1 · Loops 1–2. Exact rank with cancellation

**Theorem 1.** Over **every field**, for arbitrary nonzero values on any Latin support and zeros elsewhere, rank $r$ implies
$$
 \log N < (1+2\log r)2^r .
$$
In particular $r\ge(1-o(1))\log\log N$. This gives $\Omega(\log h)$ on $\mathbb F_q^h$ for fixed $q$, and $\Omega(\log\log M)$ on $\mathbb Z_M$. Restricting the three inputs cannot increase rank.

*Proof.* We use the following matrix fact. If an $m$-square matrix of rank at most $D$ has nonzero diagonal and $w_i$ nonzeros in row $i$, then
$$
 \sum_i 1/w_i\le D,\qquad \sum_i w_i\ge m^2/D .
$$
Order indices uniformly at random and select each $i$ that comes first in its own row support. The selected principal matrix in this order is triangular with nonzero diagonal. Take expectations and use Cauchy–Schwarz.

Put $v_z(x,y)=(b_i(x,z)c_i(y,z))_{i=1}^r$. At every pair $(x,y)$ the vector $a(x,y)$ pairs to zero with every column except $v_{L(x,y)}$, with which its pairing is nonzero. For a fixed ordered list $Z$ of distinct symbols, call a pair good if $L(x,y)\notin Z$ and the columns indexed by $Z$ are independent at that pair.

Suppose a list of length $t-1$ has good density $\delta$. Some new symbol has $m\ge\delta N$ good pairs matched to it. They form a matching, indexed $(x_j,y_j)$, since each symbol occurs once per row and column. Append the symbol. On each matched pair the new $t$ columns are independent by the pairing. Choose a witnessing $t$-row minor separately for each $j$. Make an $m$-square matrix whose $(i,j)$ entry evaluates **column $j$'s chosen minor** at $(x_i,y_j)$. Its diagonal is nonzero. Its rank is at most
$$D_t=r(r-1)\cdots(r-t+1).$$
Indeed expand over injections from the $t$ column slots into the $r$ rows. For each injection the product of the selected $b$ entries depends only on $i$. The signed product of the $c$ entries, set to zero if the row set is wrong, depends only on $j$.

At least $m^2/D_t$ entries are nonzero, and at most $tm$ entries of the square have their matching symbol already in the enlarged list. If $m\ge2tD_t$, the next good density is therefore at least $\delta^2/(2D_t)$. At $t=r$ no good pair is possible, since $a$ would annihilate a basis.

Start with $d_0=1$ and set $d_t=d_{t-1}^2/(2D_t)$. Then
$$-\log d_t\le 2^t\sum_{j\ge1}2^{-j}(1+j\log r)=(1+2\log r)2^t$$
by geometric summation. If $\log N\ge (1+2\log r)2^r$, then $N d_{t-1}\ge2^{(1+2\log r)2^{r-1}}\ge2tD_t$ for $1\le t\le r$, using $2^{r-1}\ge r$, $D_t\le r^t$ and $2^r\ge2r$. Thus induction reaches the contradiction. Taking logs gives the asymptotic claim (it suffices to consider $r\le\log\log N$). $\square$

**Sharp local loss.** For the matched-square step alone take one row and column per injection $\pi$, setting both lists of vectors $b,c$ in slot $j$ to the coordinate vector $e_{\pi(j)}$. Independence at a cross entry requires identical injections. Repeating each type equally attains $m^2/D_t$ and rank $D_t$ over every field. Zero extension outside that square shows why the local test alone can square the density. A tempting asymmetric shortcut is to retain a frequent $b$-value on a large row set. When only a small subset of columns remains, every matched row may be in a rare class. Even a two-class partition can isolate the entire matching this way. These examples concern the step alone, without imposing the other Latin equations.

### Corners and the proposed cap-set shortcut

Let $k$ be the fewest colors of $G^2$ avoiding a monochromatic $(x,y),(x+d,y),(x,y+d)$ with $d\ne0$. For every finite abelian $G$ and prime $p$,
$$R_{\mathbb F_p}(E_G)\le k=R_+(E_G),\qquad
 k\le\frac{(2+(p-1)^2)^r-2^r}{(p-1)^2}$$
for $r$ the $\mathbb F_p$ rank of any tensor of this support. Here $R_+$ requires nonnegative real factors. In fact the three pair projections of completed points in a class accept $(x,y,z)$ precisely when those three pairs of the corner belong to the class, with $d=-x-y-z$. Thus each color gives a product indicator and every nonnegative term has corner-free support. Assign each positive to a covering term.

For the converse record $a_i=0$ if so, otherwise $b_i=0$ if so, otherwise the two nonzero entries at the completed point. On the nonempty set of double nonzeros normalize each vector by its own first entry there. Counting gives the displayed bound. Mixing $a$ and $b$ from two same-record points gives a coordinatewise product proportional by a nonzero scalar to the product at any third one. Pairing against the third $c$ gives a nonzero output. Hence the three projections accept only positives.

**The cap-set inference fails.** Corners and progressions are different configurations. Even $\{(x,0):x\in G\}$ is corner-free and contains lines for $G=\mathbb F_3^h$. More decisively, the indicator tensor of ordered corners allowing $d=0$ has **full slice rank $N^2$ over every field**, also on every Cartesian power with the corresponding side. To see this, reindex the three pair slots as $(x,y),(y,s),(s,x)$, using $s=x'+y=x+y'$ for the other two points $(x',y),(x,y')$. The trilinear form is $\sum_{x,y,s}A_{xy}B_{ys}C_{sx}$.

A decomposition into $a,b,c$ slices (a linear form in one slot times a bilinear form in the others, grouped by slot) makes this vanish on a product of subspaces of codimensions at most $a,b,c$, by killing the linear forms. Give the $3N$ vertices distinct powers of two as integer labels. Weight an oriented edge by tail label minus head label. Within each slot these weights are distinct by unique binary expansion of positive differences. Echelon bases with highest-weight pivots omit at most $a,b,c$ edges respectively. If $a+b+c<N^2$ some triangle uses three pivots, since each missing edge excludes $N$ triangles. Evaluate on those three basis vectors. Only the pivot triangle contributes, since any decrease in a weight would make the sum negative while triangle weights sum to zero. This contradiction proves the lower bound, and expansion in one slot gives equality. Thus direct diagonal restriction of this tensor to a corner-free set gives only the trivial ceiling. An exponential corner-density bound would imply linear field rank by the record argument. That density bound remains open here.

### Linear scale and limitations

For each fixed prime $p$ there is an elementary $\Omega_p(h)$ bound for the Boolean tensor $F=\bigoplus_{i=1}^h x_i y_i z_i$ (GIP). For any product of three complex pair functions bounded by one, its uniform correlation $D$ with $(-1)^F$ satisfies
$$
 |D|^4\le\mathbb E_{y,y',z,z'}\left|\mathbb E_x(-1)^{\sum_i x_i(y_i+y_i')(z_i+z_i')}\right|=(3/4)^h .
$$
Cauchy–Schwarz in $(x,y)$ removes the first factor and duplicates $z$, then in $(x,z,z')$ removes the $xz$ factors and duplicates $y$. The remaining factors are independent of $x$. Orthogonality requires disjoint difference supports. In a field decomposition put $\omega=\exp(2\pi i/p)$. Each $\omega^{abc}$ expands into at most $p^2$ bounded products by specifying $a,b$ and leaving the phase on the third pair. Thus $\omega^F$ costs at most $p^{2r}$ such products. Its correlation magnitude with $(-1)^F$ is at least $|1-\omega|/2$ since it is a convex combination of $1,-\omega$. This proves the claim. In characteristic two $r\le h$ by the formula. For odd $p$ bit and sign ranks differ by at most one by affine conversion.

Two method ceilings are linear. The record inequality alone cannot exceed this scale since $k\le N$ by coloring rows. Any bounded-product norm argument charging a fixed exponential cost $C^r$, $C>1$, for a phase expansion has a ceiling $\log_C N$ since fixing one input gives $N$ bounded terms for every phase tensor. The latter order is attained by the GIP correlation estimate.

For clarity about explicitness, a **slow uniform** superlinear example is available. For $m=h^2\le2^h$ take the lexicographically first Boolean table on $[m]^3$ omitted by all lists of $\lfloor m/(6\lceil\log p\rceil)\rfloor$ terms. There are at most $2^{m^3/2}$ lists by counting the $3m^2$ entries per term. Enumerating tables and lists uses $2^{O_p(h^6)}$ time and polynomial space. Extend by zero to side $2^h$. This gives $\Omega_p(h^2)$. A polynomial-time explicit superlinear result remains open here. Also the general modulus-six circuit expansion below costs $S^2+S+2$ terms, so a superlinear rank alone would not exclude linear $S$ by this implication. Superquadratic rank would suffice.

## 2 · Loops 3–5. A growing menu of dense quadratics

Use $h$ disjoint triples of bits, $F=\mathrm{GIP}_h$ or $\mathrm{AND}_{3h}$, and $e(f)=(-1)^f$ over $\mathbb F_3$. Binary polynomials are multilinear on bits. Local means a sum of polynomials on individual triples, including affine terms. The polar matrix $B_Q$ of a quadratic has zero diagonal and symmetric off-diagonal entries equal to the quadratic coefficients. Rank of a quadratic means full binary rank of $B_Q$.

**Theorem 2.** Suppose $C=[W\bmod m\in A]=F$ for arbitrary $A$, $m=3$ or $6$, $W=c_0+\sum_{j=1}^S c_j Q_j$ with integer weights and binary quadratics $Q_j$. For $3\nmid c_j$ suppose
$$Q_j=H_{\lambda(j)}+E_j\quad\text{over }\mathbb F_2,\qquad H_0=0,\quad 0\le\lambda(j)\le J.$$
Each $H_i$ is an arbitrary binary quadratic (degree $\le2$). For modulus six include the single quadratic $P=W\bmod2$ in the background list. Take $d$ to be its combined binary span dimension **modulo local quadratics**, counting just the $H_i$ for modulus three. Thus $d\le J+[m=6]$. Put $L=3d+1$, $D=(m/3)(1+S+\binom S2)$, $\gamma=\log(4/3)$ for GIP and $\gamma=1$ for AND.

* If $E_j$ is local plus a quadratic of rank at most $r$, then
$$
 \gamma\lceil h/L\rceil\le \log(D+1)+2r . \tag{1}
$$
In particular $S+1\ge 2^{\Omega_\epsilon(h/L)}$ when $2r\le(\gamma-\epsilon)h/L$ and $h/L\to\infty$. This passes $J=\sqrt h$ and is superpolynomial for $J=o(h/\log h)$ with bounded $r$.
* If each $E_j$ has at most $ch$ cross-triple monomials, put $c_*=\max(1,c)$. For $h/(c_*L^2)\to\infty$,
$$
 S\ge 2^{\Omega(h/(c_* L^2))}. \tag{2}
$$
In particular for fixed $c$, $J=o(\sqrt{h/\log h})$ gives a superpolynomial bound. The graphs may vary arbitrarily by gate.

These statements allow any number of gates with $3\mid c_j$, charged only to $S$ and possibly $P$. They also apply directly to a menu in a span of dimension $d_0$, using $d\le d_0+1$ even with exponentially many labels. If the active gates admit a cover by centers with polar differences of rank at most $r$ modulo local polynomials, take those centers for the menu in (1). In particular bounded pairwise polar differences need only one center.

### Loop 3. Simultaneous restriction

**Lemma.** There is an affine substitution leaving at least $\lceil h/(3d+1)\rceil$ free triples. It sends every background and every local quadratic to a local quadratic. For GIP it preserves the GIP bit. For AND it sends the all-ones indicator exactly to the smaller all-ones indicator.

*Proof.* Work in displacement coordinates from zero for GIP and from all ones for AND. Use $d$ representatives of a basis modulo local quadratics. We will choose full center triples, each of whose coordinates is its own free displacement bit. From every other triple at most one bit is allowed to vary, as a linear form of the free bits. Such auxiliary coordinates form a reservoir. All unused displacements are zero.

For a linear lift $T$, the new polar is $T^\top B_Q T$ by expanding second differences, also with translation. Maintain that the existing lift columns from distinct centers are mutually orthogonal for every representative polar. For each coordinate $u$ form the column of all values $v^\top B_i e_u$ for existing lift columns $v$ and representatives $i$. Before each choice of center the reservoir columns span the columns of every still fresh coordinate. Initially the list of constraints is empty.

Take any fresh triple. For each of its three coordinates add to its unit vector a combination of reservoir vectors (coordinate unit vectors) canceling that constraint column. These three new lift columns are orthogonal to all old ones. They need no mutual adjustment within the new triple. The constraint columns now have $3d$ extra entries. While some fresh coordinate has column outside the reservoir span, add it to the reservoir and remove its entire triple from the fresh pool. At most $3d$ additions are needed. Indeed projection deleting the new entries maps the enlarged span of reservoir and fresh columns onto the old reservoir span, which is already covered by the existing reservoir. The dimension gap is thus at most $3d$, and decreases with each addition. Previously chosen lift columns never change. This proves the invariant and the count by exhaustion.

On each auxiliary triple the two fixed bits make its GIP contribution zero. In the AND case all inputs are one exactly at zero free displacement, by the center bits and linearity. Express the center bits in their original coordinates. Local polynomials stay local since on any auxiliary triple they become affine. Orthogonality makes the representatives local, proving the lemma. $\square$

**Order of the restriction bound.** For $d\ge1$ independent uniform random alternating forms (sampled independently, without conditioning on linear independence), any fixed injective linear lift on $3l$ bits gives independent uniform alternating restrictions, since the image basis extends to an ambient basis. Locality costs $9\binom l2$ binary coefficients per form. There are at most $2^{9hl}$ lifts. Thus if $l>1+2h/d$ some list admits no such lift, even permitting arbitrary affine translations and ignoring the target. Larger lifts could be restricted to $l$ triples. This proves sharp order for simultaneous localization up to constants and the additive one. It gives no $\sqrt h$ barrier for circuits.

### Loop 4. Local lower bounds and the top gate

An even product is a product across triples of signs each having an even number of negative entries. This includes every local quadratic sign, since XOR of all eight values of the bit polynomial extracts its cubic coefficient. Scalar coefficients are allowed. To express the GIP sign as a sum of even products needs at least $(4/3)^l$ terms on $l$ triples. At one triple the target has odd sign pattern $g$. Each even pattern $u$ differs from $g$ at $a$ positions, $a$ odd. Of the 28 unordered pairs of positions, $a(8-a)\ge7$ have $u_q/u_p=-g_q/g_p$. Some pair thus kills at least one quarter of the current list by the functional
$w\mapsto w_q+(g_q/g_p)w_p$.
The target survives since $2\ne0$. Repeat on successive triples. The final nonzero scalar requires a surviving term. For the all-ones point indicator, take $p$ its supported local position and any $q\ne p$. Subtract the most frequent ratio times $w_p$ from $w_q$, killing at least half while preserving the target. This gives $2^l$.

In particular, for binary quadratics $H_i$ spanning dimension $d$ modulo locals, the abstract elimination problem for a GIP sign or AND sign expressed as $\sum_{i=1}^K e(H_i)p_i$ with $s_0$ even products per $p_i$ obeys
$$ \gamma\lceil h/(3d+1)\rceil\le\log(Ks_0+1) . $$
Indeed every even sign on a triple is a quadratic sign by multilinear expansion and the same cubic coefficient test. Apply the restriction once, adding a constant and scaling for the AND indicator. The dimension counts the original span modulo locals, even when the $H_i$ are pairwise sums from a much shorter menu.

For a binary quadratic of rank $b$, its sign is a sum of at most $2^b$ linear signs over $\mathbb F_3$. The characters $e(w^\top x)$ are a basis by orthogonality, since $2$ is invertible. Translation by any $v\in\ker B_Q$ multiplies the sign by a scalar because the derivative has linear part $B_Qv$. Thus all occupied frequencies agree on that kernel, giving the bound. Restriction cannot increase polar rank.

Over $\mathbb F_3$ the bit $Q_j$ equals $e(Q_j)-1$. Every function of the residue $W\bmod3$ is of degree at most two there by indicators $1-(W-u)^2$. For modulus six interpolate the two parity branches by a constant and a multiple of $e(P)$, each coefficient a function of the ternary residue. Apply this to the output sign. Expansion and $e(Q_j)^2=1$ leave at most $D$ terms, each a product of up to two active signs and optionally $e(P)$. Without restrictions, each quadratic sign splits into three pair factors by assigning monomials to pairs, proving the circuit-to-rank bound in Section 1 (also for parities of arbitrary pair functions).

After the lemma, all background signs are local. A sum of two residual polars has rank at most $2r$ after local terms are removed. The character expansion costs at most $2^{2r}$ even products per term. Adding at most one term for AND and applying the local bounds proves (1).

### Loop 5. Separate sparse changes

Independently retain triples with probability $\rho=1/(8192c_*L)$ and put $k=\lceil \rho h/(256L)\rceil$. Suppose $S\le2^k$. The chance any given residual graph on triples retains a matching of size $k$ is at most
$$
 \binom{\lfloor ch\rfloor}{k}\rho^{2k}\le (3ch\rho^2/k)^k\le (3/32)^k .
$$
Use the union bound over edge sets, disjointness of matching endpoints and $k!\ge(k/\exp(1))^k$ by integrating $\ln x$. The bound is zero for too few edges. The retained count has variance at most $\rho h$, so the chance of fewer than $\rho h/2$ is at most $4/(\rho h)$ by the second moment. Since $k\to\infty$ there is a choice avoiding all failures.

Set discarded bits to zero for GIP and one for AND. In each surviving graph the endpoints of a maximal matching cover all edges, using at most $2k$ triples. The cross polar vanishes outside the corresponding $6k$ rows and columns, hence has rank at most $12k$. The span dimension cannot increase. Now (1) implies
$$
 128\gamma(k-1)\le\gamma\rho h/(2L)\le 26k+3
$$
since $D+1\le 2^{2k+3}$. This is impossible for large $k$ since $(4/3)^5>4$. This proves (2).

**Scope.** The quadratic loss in (2) is a cost of this two-stage analysis. For a matching of $\lfloor h/2\rfloor$ disjoint single-bit edges its retained rank has expectation $2\lfloor h/2\rfloor\rho^2$ and variance at most $4\lfloor h/2\rfloor\rho^2$ by independence. Thus when $h\rho^2\to\infty$ this rank is typically of that order. Comparing this raw rank to a budget proportional to $\rho h/L$ requires $\rho=O(1/L)$ for that comparison. This does not bound the rank after a tailored lift or establish a circuit threshold. Unrestricted unrelated dense quadratics remain open.

## 3 · Loop 6. 79N to 80X · SPLIT PORT

For a real nonnegative tensor let $P(T)$ minimize the common size of real symmetric PSD pair matrices $U(x,y),V(x,z),W(y,z)$ in
$$T=\langle U\circ V,W\rangle=\sum_{i,j} U_{ij}V_{ij}W_{ij},$$
where $\circ$ is entrywise product. Underlines in this section mean entrywise limits of fixed-size representations over the indicated real or complex domains. A bounded-term approximation requires the **values of each product** to stay bounded as the approximation improves, with no bound on the individual factors and no prescribed bound uniform in the side length.

**Theorem 3 (PORT).** For fixed $q=2$ or $3$ on $E_h=E_{\mathbb F_q^h}$ the following quantities tend to infinity.

1. Exact rank over every field, at least $\Omega(\log h)$, and exact PSD size, even after any nonnegative constant shift, at least $\Omega(\sqrt{\log h})$.
2. Nonnegative border rank, and even real or complex border rank with bounded terms. This remains true with any fixed scalar shift for bounded terms (nonnegative shifts in the nonnegative model).
3. PSD border size if the diagonal contributions $\sum_i U_{ii}V_{ii}W_{ii}$ stay bounded entrywise, also for nonnegative constant shifts.

**Exact and border conversions.** Let $D_s=s(s+1)/2$. For Boolean $T$, $\rho\ge0$,
$$
 P(T+\rho)-[\rho>0]\le R_{\mathbb R}(T)
 \le D_{P(T+\rho)}+[\rho>0].
$$
The same inequalities hold with both ranks underlined. Indeed symmetric expansion gives $D_s$ products and one term can subtract the shift. Conversely use outer products of the three vectors of real summand entries. This computes the square of the approximating tensor, tending to $T^2=T$. A scalar block adds the shift. This proves part 1 using Theorem 1 and shows that unrestricted PSD and real border boundedness are equivalent here. Complex border boundedness is equivalent as well, since taking real parts expands each complex product into four real ones. In the bounded-term version the outer products have bounded diagonal sum, and conversely
$$|U_{ij}V_{ij}W_{ij}|^2\le
 (U_{ii}V_{ii}W_{ii})(U_{jj}V_{jj}W_{jj})$$
by the two-by-two principal minors. Nonnegative approximants have bounded terms automatically. Subtracting any constant costs one bounded term. Thus it suffices to prove the unshifted bounded-term claim.

**A finite word lemma.** For alphabet size $a$ and $k$ colors some length forces a monochromatic combinatorial line (some nonempty set of coordinates takes a common variable letter, the rest are fixed). For $a=1$ take length one. Given a forcing length $l$ for $a-1$ letters with $k$ colors, set $b_0=0$ and
$$b_j=b_{j-1}+k^{a^{b_{j-1}+l-j}}\qquad(1\le j\le l).$$
In length $b_l$ use blocks of lengths $b_j-b_{j-1}$, processing from last to first. Compare the words in block $j$ consisting of an initial segment of the last letter followed by copies of the first, over every raw prefix and assignment of the later block variables. The number of color profiles is at most the block length. Two of the length-plus-one choices have the same profile. Their differing positions form one variable in this block, with the rest fixed. In the final $l$-variable space switching first to last in any variable preserves color. A line on the first $a-1$ letters extends to the last by those switches. This proves the lemma by induction.

It follows that any fixed coloring budget on pairs in $\mathbb F_q^h$ admits, for every fixed $l$ and all large $h$, a monochromatic
$$ (x_0+H)\times(y_0+H),\qquad \dim H=l .$$
Indeed group coordinates into length-$l$ blocks and use alphabet $\mathbb F_q^l\times\mathbb F_q^l$, fixing leftovers. The variable blocks repeat the two vectors, giving the same direction space on both axes.

**Removing terms on the boundary.** Suppose at fixed $h$ a sum of $r$ bounded terms tends to $E_h$. By subsequences each term has a limit $A_i$ on the finite cube. Color positive pairs by the subset of limits nonzero there, using at most $2^r$ colors. Restrict to the preceding monochromatic grid and the third coset $-x_0-y_0+H$. Every limit is either present at all positives or absent at all positives.

A present limit is everywhere nonzero. Indeed the product over the sum-zero fiber equals that over each translated sum fiber, as every pair occurs exactly once, and the identities survive limits. It is an exact pair product. In coordinates based at any fixed triple denoted $(0,0,0)$ the formula
$$
 A(x,y,z)=\frac{A(x,y,0)A(x,0,z)A(0,y,z)A(0,0,0)}
 {A(x,0,0)A(0,y,0)A(0,0,z)}
$$
follows by cancellation before passing to the limit.

For an absent limit $A$, there is a real **sum of three pair functions** $B$ vanishing on its support and strictly positive everywhere else. Here is a proof including zero factors. Perturb any zero factors of each product in the sequence to nonzero numbers so that every entry changes by less than the reciprocal of the sequence index, possible by continuity on the finite cube. The negative logarithms of the absolute product values form vectors $u_n$ in the linear space of sums of three pair functions. On the support coordinates they converge to finite values. On the others they diverge to positive infinity. The restriction map from this space onto its image on the support has a linear right inverse there (lift a basis). Subtract the lift of the restricted $u_n$. That lift stays bounded. A sufficiently late difference gives $B$.

Now multiply the sum of the present limits by the product of all these $B$'s, with empty product one. It equals $E_h$ on the grid times that same multiplier, since each omitted limit is annihilated. The result has exactly Latin support and rank at most $r3^r$ over $\mathbb C$ by expansion. Choose $l$ so Theorem 1 forbids that rank at side $q^l$, then $h$ large enough for the word lemma. This proves parts 2–3. The same proof applies to every fixed finite field as the input alphabet, with the analytic factors still real or complex. $\square$

**PORT even with bounded pole order.** Over any characteristic-zero field, fix $r,k$ with $k\ge0$ integral. No sum of $r$ Laurent-series pair products, each of order at least $-k$ entrywise, equals $E_h+O(t)$ for all large $h$. Individual factors can have arbitrary poles.

Multiply each term by $t^k$. Replace identically zero factor entries by sufficiently high powers to preserve each product through degree $k$ (finitely many entries). Each resulting order $w$ is nonnegative and is a sum of three integer pair functions, the factor orders with the shift absorbed. Color positives by all $r$ values $\min(w,k+1)$ and pass to the same monochromatic grid.

The degree-$k$ coefficient of the shifted sum is $E_h$. If $w>k$ on positives, multiply the whole degree-$k$ identity by $\prod_{j=0}^k(w-j)$ to annihilate this term without killing positives. Do this for every such term. Otherwise $w=s\le k$ on positives. Every grid point lies in a subgrid of side $q$ based at a positive triple, using the common direction spanned by its coordinate sum (any line for sum zero). On that subgrid each sum fiber has total order $q^2s$, by counting pairs. Thus $0\le w\le q^2k$ everywhere.

Strip the leading powers from each factor. For $0\le j\le k$ multiply the degree-$(k-j)$ coefficient of the unit product by the Lagrange indicator of $w=j$ on $0,\ldots,q^2k$, then sum over $j$. This gives its original shifted degree-$k$ coefficient. Each unit coefficient costs at most $(k+1)^2$ products by convolution, and each degree-$b$ factored polynomial in $w$ costs at most $3^b$ by expansion. Hence the multiplied identity has Latin support and rank bounded solely in $r,k,q$, contradicting Theorem 1 for large grid dimension.

**STOP for the unrestricted inference.** At any sufficiently large fixed $h$ relative to $r$, a putative $r$-term signed or complex approximation must have maximum absolute term tending to infinity, since a bounded subsequence would contradict the proof. Likewise for the diagonal sum at fixed PSD size. Bounded output does not ensure this hypothesis. Two constant products $t^{-1},1-t^{-1}$ sum to one. Squaring by the outer-product construction gives output one and divergent diagonal sum. Unrestricted real, complex and PSD border divergence on the vector groups remains open here, as does the unrestricted algebraic border question there.

### Trace test, cyclic control and limits of transfer

For a nonnegative square matrix $A$ with positive row sums, matrix PSD size is at least $\sum_i \frac{A_{ii}}{\sum_j A_{ij}}$. Indeed if $A_{ij}=\mathrm{tr}(U_iV_j)$, compress to the support of $M=\sum_j V_j$ (its kernel is the common kernel), then conjugate rows by $M^{1/2}$ and columns by $M^{-1/2}$. The new columns sum to identity. Each diagonal fraction is at most the corresponding column trace since each column is bounded above by its trace times identity. Summing proves the test. The ordinary rank version follows from the triangular selection proof for support counts when rows are uniform on their supports, and in general by row normalization, since the stochastic matrix has all eigenvalues of modulus at most one by the maximum-coordinate bound and at most rank many nonzero eigenvalues counted with multiplicity.

With the $xz$ factor fixed to the all-ones matrix, fixing $y$ yields a permuted $I+\rho J$ for a shifted Latin tensor (here $J$ denotes all ones). The test gives $N(1+\rho)/(1+N\rho)$, hence size $N$ for $0\le\rho<1/(N(N-2))$, $N>2$, also for limits by continuity. Diagonal factors realize any nonnegative matrix at size $N$ by storing its rows and using coordinate projectors. For unrestricted pair factors the same slice test fails. For instance $[x=z]$ has NOF size one and identity slices.

More sharply, for cyclic side $N\ge2$ the unshifted nonnegative, real, complex and PSD border sizes are exactly two, even with bounded terms. Use representatives $1\le X\le N$, $0\le Y,Z<N$ and the sum
$$
 t^{(X+Y+Z-N)^2}+t^{(X+Y+Z-2N)^2}.
$$
Each integer exponent splits into three pair functions by expansion, with individual negative powers allowed. At $t\downarrow0$ this tends to the indicator since precisely those two multiples are possible. Diagonal PSD factors suffice. The fiber-product identity forbids size one. The same Laurent construction and polynomial obstruction give algebraic border two over every field, including Zariski closure over its algebraic closure. Theorem 1 therefore gives an unbounded exact-to-border separation over all fields on cyclic groups. The vector-grid step is essential to the bounded-term obstruction.


## Finite replay

The probe checks finite cases only. Both CPU-4 modes exited zero with identical 366-byte stdout and empty stderr. Both detected 74/74 named data edits and 8/8 sampled source edits at seed 80. The verification transcript includes both outputs and all mutation results.
