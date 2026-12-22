# Affine restrictions with prescribed values and routing with a shared linear map

**PROVED, with hypotheses.** A two-value certificate calculation gives degree $2^{O(1/\alpha)}$ at codimension $\alpha S$ for trees with controlled affine dependencies. The more general bound has a multiplicative factor given by a pruned tree. All signed versions of the fresh sparse bursts admit exponentially cheap constant restrictions. Independently, a polynomial-time routing function has a shared-mask threshold of order $\log^2 N$ with addresses of length $O(\log N)$. At the lower end of that threshold a joint signature condition gives $\Omega(N^2\log N)$ leaves. We give a VC dimension test for the condition, including a version conditional on part of the signature.

**OPEN.** Neither unrestricted improvement follows. In particular the second function itself has an unrestricted formula of counting order. The obstructions below specify which inference or rule they exclude.

All vector spaces and Boolean polynomials use the binary field. Logs are binary. A formula is a tree, with repeated leaves counted separately. The first three sections count products $S$, the last three count leaves $L$. A binary gate has form $c+au+bv+duv$ by evaluating the four inputs in order of weight. For $d=1$ use $(u+b)(v+a)+c+ab$. Thus XOR, signs, products and pruning suffice without copying. A sign adds one. Degree is squarefree polynomial degree, with constants assigned degree zero. Uniqueness follows by recovering coefficients from subset evaluations in increasing size. XOR takes at most a maximum and multiplication at most a sum. Affine substitutions never raise degree. A restriction always leaves a nonempty affine flat. In successive restrictions the additional codimensions add.

## 1. Two output prices pay for a whole sequence of cuts

**PROVED.** First work in independent coordinates on the starting flat. Suppose every nonconstant leaf is a distinct coordinate up to sign. Prune constants and unary gates, retaining signs. For $t$ remaining leaves and integer $J\ge1$ one can achieve degree at most $2^{J-1}$ by fixing at most $2t/J$ coordinates, or by imposing at most $6S/J$ affine equations if the basis can change.

Here are the rules. A request for output $b$ at a vertex is discharged by fixing its leaf, by choosing a pair of child outputs of XOR $b$ at a sum, or at a product by choosing one zero child for zero and both one children for one. Signs swap requests. Keep both prices until the parent request is known. An unrequested branch costs nothing. Within a cut, different subtrees have disjoint coordinates, so every chosen assignment extends. These are also exact minimum coordinate certificate sizes for both outputs. Indeed a product identically zero on a coordinate subcube has a zero factor there by disjointness, and a constant XOR requires both terms constant by independent variation. Both outputs are attainable before fixing, by induction.

Write $(a,b),(c,d)$ for child prices in output order $0,1$. The product prices are $(\min(a,c),b+d)$, and XOR prices are $(\min(a+c,b+d),\min(a+d,b+c))$. For a vertex $v$ let $W_v$ be its price sum and $m_v$ the cheaper price. XOR has $W_v\le W_l+W_r$ by averaging the two options for each output. At a product
$$
 W_l+W_r-W_v=\max(a,c)\ \ge m_v .
$$
The same statements hold with all signs. Summing gives
$$
 W_{\rm root}+\sum_{v\ {\rm product}}m_v\le 2t
$$
for $t$ coordinate leaves. A cheap output at one level can be the expensive choice for its parent. This inequality charges all levels without requiring the minimizing assignments on different levels to agree.

For the affine version, at the root and at each of the $2S$ product inputs expand through XOR and signs until reaching products. Pool the affine terms into one leaf per region, omitting constants or keeping a sign. Each product is reached once. The resulting $t\le2S+1$ nonconstant forms have disjoint nonempty supports in the original coordinates and are therefore independent. Pinning one costs one affine equation. In a fixed basis we instead use the original $t$ and do not pool.

Index each product by its number of strict product ancestors. Some index $j$ from zero through $J-1$ has total cheaper price at most $2t/J$, counting an empty level as zero. Issue just these requests and propagate downward. Every remaining path has at most $j$ products above the cut, so degree is at most $2^j$ by induction, including paths ending early. For $S=0$ take no action. For positive $S$, $2(2S+1)\le6S$. Equivalently, for arbitrary affine leaves on any given starting flat it suffices that the nonzero linear parts after pooling and pruning be independent there. They extend to a coordinate basis by elimination.

**EXACT OBSTRUCTION to a uniform charge for prescribing either output.** For an AND of $t$ independent coordinates the prices are $1,t$. Even an arbitrary affine flat forcing one consists of the single all-one point. In contrast the sum above only bills the cheaper output, and the cut delays the other decisions. No nonlinear equation is counted as a codimension-one restriction.

## 2. Allowing dependencies by evaluating unary paths twice

**PROVED.** Pool once at the start as in Section 1, with $S\ge1$ and $t\le2S+1$ nonconstant affine occurrences. Mark any set of $r$ of these occurrences such that the unmarked linear parts are independent on the starting flat. For instance, keeping a maximal independent family gives $r=t-\operatorname{rank}$. Marked leaves can be any affine functions of the same coordinates and of further coordinates. The following parameter can be much smaller than $r$.

For $r>0$ retain the marked leaves and their binary joins, with one path from each such vertex up to the next join or the output. A path excludes its starting vertex and the next join. Its side trees contain only unmarked leaves. Include the path above the highest join and permit empty paths. Give each retained leaf weight one. At a binary join take the maximum at XOR or the sum at product. Add one on each nonempty path after its starting vertex. Call the final weight $P$, taking $P=1$ when $r=0$. Then $P\le 3r-1$ for $r>0$ since there are $r-1$ joins and $2r-1$ paths. For every $J\ge1$ there is a restriction of additional codimension at most $12S/J$ giving
$$
 \deg\le P\,2^{J-1}.
$$

To see this, extend the unmarked linear parts to a common basis. On each path first substitute a formal zero at its lower end, then, in a separate calculation, a formal one. Both endpoint functions use only its side coordinates, once each before simplifications in each calculation. Reduce the first by Section 1 using the original basis and no further pooling. Substitute those pins into the second, prune, and reduce it too. If the path had $t_i$ side leaves this costs at most $4t_i/J$ in total. Each calculation on the pruned tree includes signs and may already be constant. All path side leaves are disjoint and $\sum t_i\le t$. Thus the cost is at most $4(2S+1)/J\le12S/J$. The case of no marks uses Section 1 directly.

If the endpoint results are $A,B$, feed the actual lower value $z$ through by
$$
 A+(A+B)z .
$$
This is a pointwise identity even when $z$ depends on all the side variables. The extra degree is at most $2^{J-1}$, zero on an empty path. Marked leaves still have degree at most one. Induction through the joins proves the weight bound. The path identity is used to bound degree only. It need not preserve formula size. In particular no expression for a correlated lower value was fixed while reducing a side tree.

Take $J=\lceil12/\alpha\rceil$, $0<\alpha\le1$. This proves the linear inverse exponent whenever $\log P=O(1/\alpha)$, and a subquadratic inverse exponent for any family with $\log P=o(1/\alpha^2)$ as $\alpha$ decreases, uniformly in size. One may minimize $P$ over markings. This is a sufficient invariant, with no necessity claim. The estimate also holds after preliminary restrictions if their cost is added separately, applying the criterion anew on the resulting flat.

Here are two useful extensions. First, take any XOR of trees in a fixed coordinate basis, each with distinct unmarked coordinate leaves within itself and at most $2S_i+1$ total affine leaves after initial preparation. The same coordinate can recur in arbitrarily many summands. Process positive-size summands successively. Earlier coordinate pins merely prune later calculations or specialize their marked affine forms. One can keep the original marked skeleton, even when a mark becomes constant. Each cost is at most $12S_i/J$ and the final degree uses the maximum $P_i$. Zero-size summands are already affine. Second, a top tree of multiplicative depth $D$ combining such pieces on disjoint formula occurrences costs at most another factor $2^D$ in degree by the same sequential argument. Coordinates may overlap between pieces. The common basis condition matters here, since arbitrary affine equations chosen by one piece could identify two coordinates needed by the next.

For example, XOR many products of pairs of repeated affine forms. Mark their inputs. One can insert arbitrarily deep trees on fresh independent coordinates along each path entering a product. The number of marked occurrences can diverge while $P$ stays bounded, since a path contributes only one and the top XOR takes a maximum.

## 3. Signed bursts and a failure of simultaneous requests

**PROVED.** Let $q\ge16$, $H=q^2$, $S_0=q^2$. A bottom expression XORs $S_0$ fresh pair products. At step $i$, pad each of two fresh copies by XORing $p_i$ fresh pairs and multiply the padded operands, where
$$
 p_i=[q\mid i]\lceil S_i/q\rceil,\qquad S_{i+1}=2(S_i+p_i)+1 .
$$
For unsigned products send a zero request down just one child per level, requiring zero from its old expression and each padding pair there. Pin one input per requested pair to zero. Since $S_{i+1}\ge2S_i$ and $p_i\le2S_i/q$ at a burst, the cost relative to $S_H$ is at most
$$
 2^{-H}+(2/q)\sum_{a\ge1}2^{-aq}\le 2^{1-q}.
$$
This is an inductive certificate on the stated parse. The entire other operand at every level can be ignored, including its padding.

Now allow **arbitrary signs** on wires and gates, independently at every occurrence. In the last $q$ levels the only padding enters the bottom of this interval. Regard the $2^q$ padded operands there as atoms of size $V=S_{H-q}+p_{H-q}$. Both values can be prescribed for each for at most $V+1$ affine equations. Indeed the fresh signed tree is nonconstant by independence. Choose a point attaining the desired value and process products from the bottom up. Fix one now-affine input to its value at that point, making the product affine. After all products one more equation fixes the output. Atoms have disjoint variables. We may therefore use the same two-price recursion with both initial prices $V+1$.

At a signed product the product of the two new prices is at most the sum of the two old price products since $\min(a,c)(b+d)\le ab+cd$. Thus the cheaper root value costs at most $2^{q/2}(V+1)$. As $S_H+1=2^q(V+1)$, the cost fraction is at most $2^{1-q/2}$. For the earlier inverse-square test fraction $1/(4096q)$ even this mixed case attains degree zero for all sufficiently large $q$. The estimate applies to any pure product cap above independent attainable atoms with two given prices, by summing their price products.

**EXACT OBSTRUCTION to retaining the unsigned rate for all signs.** Over independent bits take a complete height-$q$ tree alternating AND and OR by level, starting with AND just above the bits. OR is a signed product. The two prices starting at $(1,1)$ alternately double the second and the first. The smaller is $2^{\lfloor q/2\rfloor}$. Arbitrary affine equations cannot do better. On a codimension-$c$ flat solve for $c$ pivot coordinates. Setting the free coordinates zero gives a point with at most $c$ ones. If the flat forces one, monotonicity makes its ones a coordinate certificate. For output zero set all free coordinates one and use the zeros. This proves exactness for the pure cap on bits, without a lower bound for the padded family.

**EXACT OBSTRUCTION to one extension of the rules.** Consider the following more permissive choice of cuts but restricted reasoning about shared leaves. Allow any consistent pins of affine leaf occurrences, including pins inferred by their linear span. Simplify by gate truth tables on constants, passing signs through, then use formal degree (one on each live leaf, maximum at XOR, sum at products, pruning zero products). One can repeat pins and simplifications. This includes prescribing outputs by the requests of Section 1 and retaining arbitrary remaining gate trees. It excludes deriving constant values by identities between two live children, and excludes the two-endpoint calculation.

For $n=2^H$ use a common bit $b$ and distinct private bits $x_{si}$ for $s=0,1$, $1\le i\le n$. XOR two balanced AND trees, tree $s$ having inputs
$$
 x_{si}\ \lor\ (x_{si}+b+s).
$$
Here $S=4n-2$. Take any point of the final flat and the side with $b+s=1$ there. All its widgets evaluate to one. No AND there can be killed by an actual zero. Each widget reduced to constant by these rules requires a fixed occurrence involving its private bit. Such forms from distinct widgets are independent by projection onto private coordinates. Each unresolved widget contributes at least one formal degree. Consequently certification of degree $d<n$ costs at least $n-d$. This remains true with arbitrary extra affine equations if only fixed leaves and the stated gate rules are used. With the semantic identity $x\lor(x+t)=x\lor t$, one pin of $b$ and one private zero suffice for a constant answer. Thus even the freedom to vary cut depths does not by itself resolve conflicts. This example attacks the pin rules only. The general semantic problem with many dependent occurrences stays open.

## 4. A joint VC test on a smaller control grid

**PROVED.** Here is the general routing lemma used below. Let $n=2^b$, $2\le k\le b^2$, and let $x,y$ be length $k-1$ words over an alphabet of size $M=2^{64bk}$. Define $c(x,y)$ as the first differing index, or $k$ for equality. Use only a common subalphabet of size $m_0=2^{32bk}$ at each position on both sides. All row averages and all ranks in this section are on the smaller grid. Thus no bound elsewhere is needed. We allow any such choice before the experiment. Write $E_i$ for coordinate vectors of length $k$.

First suppose on rows $D$ and all columns that $E_{c(x,y)}$ belongs pointwise to the column span of a $k$ by $k-1$ array $A$ of bits. Each entry as a scalar grid matrix has rank at most $R$. Then, for $R\ge1$,
$$
 |D|/m_0^{k-1}\le (k-1)2^{2k} k! R^{k-1}/m_0 .
$$
Indeed adjoin $E_1,\ldots,E_{k-1}$ successively. Each full minor at any stage has grid rank at most $k! R^{k-1}$ by expansion. Entrywise products multiply rank bounds by distributing sums of rank-one matrices, sums add bounds, and constant columns cost at most one. There are at most $2^{2k}$ choices of minors per stage. In a surviving common-prefix square of depth $i-1$, restricted to its available rows, rank is still below $k$ pointwise before adjoining $E_i$. This holds initially by width. Outside the matching next-symbol subblocks $E_i$ was already spanned. Thus each new full minor is supported on the matching blocks. Its rank is the sum of the ranks of these blocks by disjoint row and column supports. Delete the subblocks with any nonzero minor. The number deleted per square is at most $2^{2k}k!R^{k-1}$. At each depth the fraction of ambient rows lost is bounded by this number divided by $m_0$, even for irregular $D$. Continue in the remaining subblocks. Any surviving diagonal entry originally spanned $E_k$, contradicting rank below $k$ after all additions. This proves the estimate.

Consider a block of address variables occurring $v>0$ times. Keep those leaves and their binary joins. Each of the $2v-1$ paths above a retained vertex, up to its next join or the answer, acts by a unary letter $z\mapsto az+d$ once all exterior inputs are set. Include empty paths. Call these the sites. The retained joins have their fixed gate tables. Thus a restriction to the address alone has at most $4^{2v-1}$ possibilities. When working with several blocks, set other addresses to defaults and pin part of a shared table, leaving $n'\ge n/2$ free table bits $T$. Suppose the answer on this slice is
$$
 (F_a T)_{c(x,y)}
$$
for a $k$ by $n'$ binary matrix depending on the address $a$. Assume that for **every** linear subspace $V$ of dimension $>n'/2$ some address has $F_a V$ of dimension $k$. Section 5 constructs such matrices. This hypothesis also ensures nontrivial address dependence for our construction with a zero default.

At fixed $x$ let $e_x(J)$ be the binary logarithm of the number of distinct joint signatures on sites $J$ as $T$ varies. A signature lists both letter bits at every column at every indicated site. Union costs at most the sum of the costs by projection. Partition sites into exceptions $B$ and $p$ groups $G_j$. Fix a switching order. For each row one may choose a different address and a reference and $k$ comparison tables agreeing in signature on $B$ within the row. Switch letters in order from reference to each comparison, evaluating the retained tree after each switch. Assume for **every** such experiment that in group $j$ each single-switch change has the form
$$
 g_j(x,y)Q(x,y),\qquad \operatorname{rank} Q\le n^4 .
$$
There is just one mask per group across all its sites and comparisons in that experiment. It may depend on the experiment and have arbitrary rank. The residuals $Q$ may differ. This hypothesis concerns changes of the whole output, including the effects of all siblings and intermediate settings.

Assume $L<n^3$. For any $J$ comprising $B$ and all but at most $k-1$ groups,
$$
 e_x(J)\ge n'/2
$$
except on a fraction at most $\epsilon=(k-1)2^{2k} k!(2kn^7)^{k-1}/m_0=o(1)$ of rows. Indeed on each violating row a largest fiber has more than $2^{n'/2}$ tables. Differences from one member span a space of dimension greater than $n'/2$ by counting. Use the hypothesis to choose $a$. The actual projected differences span the image, so choose $k$ comparison tables whose projected differences as rows form an invertible matrix $D_x$. Outside the violating set take identical tables.

All switches in $J$ have zero change. For each remaining group sum its residuals over sites, separately for the $k$ comparisons, making a column with scalar grid ranks at most $2Ln^4$. Telescope and multiply the comparison vector by $D_x^{-1}$ on each violating row. Row-dependent scalings and addition increase the rank bound by a factor at most $k$. Now the masked sum is exactly $E_{c(x,y)}$. Pad to $k-1$ columns by zeros and apply the minor bound. For large $b$, $2kn^7\le n^9$ and $k!\le n^k$, giving the stated decay. No simultaneous union bound over choices of $J$ was used.

Write bars for uniform row averages. Assume $\bar e(B)\le n'/8$ throughout. The case $p<k$ is impossible at this size for large $b$ by taking $J=B$. For $p\ge k$, average over all subsets of $p-k+1$ groups. Each group occurs with probability $(p-k+1)/p$. Subadditivity gives, for large $b$,
$$
 \sum_j\bar e(G_j)\ge {n'\over4}\,{p\over p-k+1}.
$$
In particular the condition $\sum_j\bar e(G_j)\le C v A$ implies $v=\Omega(n p/(A(p-k+1)))$ for a constant $C$. We take $A\ge1$.

**VC version.** A signature family is a family of subsets of the $U_j=2|G_j|m_0^{k-1}$ queries (site, column, letter bit). Its VC dimension $d$ is the largest number of queries on which all binary patterns occur. Then
$$
 e_x(G_j)\le \log\sum_{i=0}^{d}\binom{U_j}{i}\le d\log(\mathrm e U_j/d)
$$
with zero assigned for $d=0$, and $\mathrm e$ the natural exponential base. For the first inequality split by one query and project it away. The union has dimension at most $d$ and the intersection at most $d-1$ since any shattered set there extends by that query. Sizes add by inclusion-exclusion. Induct by Pascal's identity with the singleton-family and empty-domain bases, treating empty intersections as size zero. For the second multiply the sum by $(d/U_j)^d$, bound by $(1+d/U_j)^{U_j}\le\exp(d)$, and take logs.

One can replace the entropy charges by these VC upper bounds, averaged **after** computing them per row. Duplicate queries as functions of the table may first be identified. More generally expose a preliminary record with at most $2^{a_x}$ possible values. Within each record class bound the VC dimension of the remaining signature by $d_x$ on at most $U_x$ distinct queries. Then charge $a_x+d_x\log(\mathrm e U_x/d_x)$, maximizing the second term over nonempty classes. This follows by summing the family sizes. The record can for example specify all column-independent letters. With $L<n^3$ the raw logarithmic factor is $O(bk^2)$. Thus total preliminary cost $O(vA)$ and total remaining dimension $O(vA/(bk^2))$ in row average suffice. Alternatively, within each group identify duplicate queries and sum the resulting counts over groups (counting a query once in every group using it); an $O(vA)$ row average of this sum, including per-group record costs, suffices. No individual constant bound is assumed.

## 5. Quadratically many colors from a linear number of address bits

**PROVED.** Take every sufficiently large integer $b$, $n=2^b$, $r$ the largest power of two at most $b/64$, $k=r^2$, $m=\lfloor n/b\rfloor$. Here $r$ is local to the construction. Use one table of length $n$ divided into buckets of $32k$ bits, each with $4r$ chunks of $8r$ bits. There are $m$ separate address blocks. An address consists of a bucket index in binary, a $4r$-bit subset and a seed of $9r-1$ bits. Select the indicated $r$ chunks in increasing order, using the first $r$ for invalid subsets. Index seed bits starting at zero. Apply the **same** $r$ by $8r$ matrix
$$
 C_{ij}=s_{i+j},\qquad 0\le i<r,\quad 0\le j<8r
$$
to each selected chunk and concatenate the answers to make $F_aT$ of length $k$. This is a Toeplitz matrix after reversing columns. With the controls of Section 4, output
$$
 \bigoplus_{\ell=1}^{m}(F_{a_\ell}T)_{c(x,y)} .
$$
The total input length $N$ is $\Theta(n)$ since each address has $\Theta(b)$ bits and the controls cost $O(bk^2)$ bits. Evaluation is polynomial time by decoding and binary linear algebra. The input lengths at consecutive $b$ have bounded ratio. For a family at every length one can choose the largest fitting parameter and ignore spare inputs, retaining $n=\Theta(N)$.

Set other addresses to bucket zero with zero seed and pin the first bucket to zero, so $n'=n-32k$. Write $F_a$ also for the restricted matrix. To prove the image condition, take an echelon basis for $V$ with leading coordinates in table order. Some bucket contains more than $16r^2$ pivots. At least $r$ of its chunks contain at least $2r$ pivots each. Otherwise even allowing $r$ rich chunks and $3r$ others gives at most $8r^2+6r^2$. Select any $r$ rich chunks. For each, the basis vectors leading there vanish on all earlier chunks and project onto a space of dimension at least $2r$ in that chunk.

For a uniform seed and any fixed nonzero row combination $u$, the vector $uC$ is uniform on $8r$ bits. Indeed the equation at column $j$ uses the fresh seed bit with index $j+\max\operatorname{supp} u$ and earlier bits. Fix the initial earlier bits and solve successively. The probability of annihilating a particular space of dimension at least $2r$ is at most $2^{-2r}$ by elimination. Union over the $2^r-1$ combinations and $r$ selected chunks gives failure at most $r(2^r-1)2^{-2r}<1$. Thus one seed gives rank $r$ on each of the indicated projected spaces. No independence between chunks is needed. Taking suitable combinations of vectors leading in each chunk gives an identity block there after applying $C$, with earlier output blocks zero. This triangular system has rank $r^2$. This proves the full image assertion even when the original space couples all buckets.

Using a separate seed for each chunk would use order $b^2$ address bits. Using just raw coordinates with the same short address has a different obstruction. For any list of at most $2^{Cb}$ fixed $k$-subsets of free table positions, choose a uniform set of $\lfloor n'/2\rfloor+1$ positions. The chance of containing any listed subset is at most $2^{Cb}(1/2+1/n')^k<1$ for large $b$. The coordinate subspace supported on an avoiding set fails full image for every raw selection. This is an **EXACT OBSTRUCTION** to that selection scheme for the image hypothesis. It does not apply to linear combinations.

Suppose on a positive constant fraction of address blocks the assumptions of Section 4 (including $\bar e(B)\le n'/8$) hold with common $p\ge k$ and row-average total group charge at most $CvA$. Exception and mask choices may vary by block. Since the address leaf sets are disjoint, summation gives
$$
 L=\Omega\left({N^2\over bA}\,{p\over p-k+1}\right).
$$
The case $L\ge n^3$ fits automatically since $p/(p-k+1)\le k$. At $p=k$ this gives $\Omega(N^2\log N)$ for $A=1$, quadratic for $A=b$, and $\Omega(N^2/\sqrt b)$ for $A=b^{3/2}$. At constant $A$ the quadratic bound continues through $p=k+O(b)$, and the square-root loss through $p=k+O(b^{3/2})$. For $p<k$ even one block with the exception and rank hypotheses forces $L\ge n^3$. In particular the old $2h$ budget for $h=\Theta(b)$ cannot realize this target at counting size under those hypotheses, even with unrestricted group entropy.

For comparison the same VC test also applies directly to the smaller first-difference router. Take $k=h$ a power of two of order $b$ with $h\le b/8$, buckets of $2h$ bits, and an address selecting a bucket and any $h$ positions there in increasing order, with a fixed legal fallback. Pin bucket zero and default other addresses there. More than half the free coordinates as pivots give a bucket with at least $h$ pivots. Selecting them has full image by triangularity. The same proof works for the $n$-parameter bound with any alphabet containing the indicated subgrid; requiring $N=\Theta(n)$ (e.g., $h\lceil\log|\Sigma|\rceil=O(n)$ with fixed-length encoding, as in §4) gives quadratic in $N$ for $A=1$ or $\Omega(N^2/\sqrt{\log N})$ for $A=\sqrt h$ at $p=h$. This comparison requires no change to the signature definition.

## 6. Matching endpoints and limits of shattering

**PROVED and EXACT OBSTRUCTIONS.** At $p=k$ expand separately for each address and color. Multiply the color indicator by the XOR over all $32k$ positions of that position's bucket lookup times its coefficient in the specified output row. XOR the terms. Each lookup costs $O(n/(32k))$ by a binary selection tree with two selector tests per join. A coefficient uses only the subset and seed, costing $O(b2^{13r})$ by assignment expansion. Color indicators cost polynomial in $b$ by prefix equalities. Thus size is $O(mnk)$. At $p=32k$ instead form each coefficient for the actual color by summing its products with color indicators over colors, then multiply once by the position lookup. All coefficient work per block is $\mathrm{poly}(b)2^{13r}=o(n)$. Size is $O(mn)$.

In both parses use the joining products in the address skeleton, retaining even redundant address tests if needed. Control factors give one mask per color in the first parse. In the second the whole actual coefficient gives one per position, evaluated at the chosen row address. All table switches inside lookups have row-only residuals even in hybrids. Coefficient sites never change and exterior blocks contribute zero on the pinned slice. Thus no exceptions are needed. Changing letters are column-independent so duplicate-query compression costs at most two bits per site. For a matching unrestricted counting bound fix color one. Any bit in the first $3r+1$ chunks of any unpinned bucket can be read by choosing the first chunk and a unit first row. The resulting address functions distinguish at least $2^{n'/2}$ tables. The unary-letter count forces $\Omega(n)$ address leaves per block. Thus the cheap mask threshold is between $k$ and $32k$.

VC dimension alone misses a logarithm. A unary letter can add the equality test of $w$ table bits against a $w$-bit column label. This costs $O(w)$ exterior leaves and realizes all singleton supports on $2^w$ labels, dimension one and entropy $w$. Independent sites on disjoint table fields ($sw\le n'$) give dimension exactly their count and additive entropy. For $w=b$, exact attainment holds for $s\le\min(\lfloor v/b\rfloor,\lfloor n'/b\rfloor)$, while for the $O(v)$ upper bound alone even $\lfloor v/b\rfloor$ sites (possibly overlapping) cost $O(v)$ by duplicate-query VC ($d\le s$, $\le sn$ active queries). At one site the change has rank at most $n$ before propagation by grouping columns by label. Conversely a letter adding a table bit selected by the column shatters every independently addressable bit. Neither example gives a general signature budget.

**Finite scope.** The probe enumerates distinct price and layer profiles through eight leaves, checks one two-mark replay on 256 inputs, all four-bit affine cosets for the alternating cap, four burst sizes and shared-bit guards through six widgets per side. It counts all nonempty families on four queries, checks one three-color sieve, tests seed uniformity at three sizes, and finds at least 12 working seeds among 32 for each of 11,051 subspaces of dimension at least six in two four-bit chunks. It checks 65,536 small routing outputs. These tests do not certify the asymptotic bounds. **OPEN.** The exact intermediate mask tradeoff, a general charge for unrestricted formulas, and a subquadratic inverse exponent without a dependency condition remain unresolved.
