# Joint program changes in full-basis trees

**PROVED.** Sections 2–4 give a quadratic lower bound under a joint factor condition, allowing even full-rank individual changes. Section 1 gives a sharp order-of-magnitude obstruction for actual sibling products. Sections 5–6 give an inverse-square barrier for ordered interruption with arbitrarily large reserves and asymmetric choices. **OPEN.** Neither the unrestricted formula separation nor the unrestricted semantic linear inverse exponent is established.

Size counts leaves with multiplicity. All logs are binary. Functions, ranks and determinants use the binary field. A two-input truth table is uniquely $c+ax+by+dxy$ by evaluating successively at 00,10,01,11. For $d=1$ it is $(x+b)(y+a)+c+ab$. Thus we may prune unused branches and use XOR, products and signs without copying.

## 1. Actual trees can saturate the activity bound

Retain the $v>0$ occurrences from a block and their binary joins. On fixing everything else, the path above each retained node up to the next join or the answer acts by $z\mapsto az+c$. These $2v-1$ unary maps are the sites. A single change contributes the difference of its maps on the incoming value times the path slopes and the siblings at product joins. This follows by propagating the difference one gate at a time, including through arbitrary hybrid settings. A block therefore has at most $4^{2v-1}$ restrictions, or only constants for $v=0$.

**EXACT OBSTRUCTION.** Put $n=2^b,k=512b=2r,m=\lfloor n/k\rfloor$. Use $m$ data blocks of $k$ bits each, a shared $r$ by $k$ matrix $H$ and a shared table $T$ of length $n$, with $T[0]=0$. The following polynomial-time function has size $\Theta(n^2/b)$, including all exterior work. Every block has $n-1$ independent sites whose individual changes, in any order, have mean normalized rank bounded below by an absolute positive constant for a common choice of $H$. The trivial upper bound on the sum of these means over all sites is $2v-1$, so the maximum order is linear even with $v=\Theta(n)$. Normalization divides by $2^r$ on balanced coordinate cuts.

In each block use $b$ address bits $a_1,\ldots,a_b$ and $b+c$ flag bits, for a fixed integer $1\le c\le b$. Level $j$ above the terminals, starting at one, uses the two selectors
$$
 D_{j,e}= [\text{some of the first }c+j\text{ flags are one}]\ \lor\ [a_j=e],\quad e=0,1.
$$
At a node XOR the two selected child outputs (multiply each by its own selector). Terminals are table bits. Multiply the root by $[Hx=0]$, then XOR the block results. Setting flags zero gives a genuine lookup. A table bit enters at the path above its bottom selector, so each nonfixed bit controls a distinct site. Inside the selector use a data-only tree. The bottom product with the exterior table bit then precedes a retained XOR. One may retain the zero terminal as an exterior input fixed on this slice. With other blocks at zero the change is exactly
$$
 [Hx=0]\prod_j D_{j,e_j}
$$
for the changed address $e$. It is independent of the other settings. The cost per block is $O(k^2+\sum_{j=1}^b 2^{b-j}(c+j+1))=O(n)$ for fixed $c$, by row parities and the geometric series (sum $j/2^j$ by counting $j$ unit contributions). Taking $H=0$ and using the lookup proves the matching lower bound by the site count.

For each block one can specify any linear coordinate basis in advance. With uniform $H$, each half on a fixed cut is invertible independently with probability $\prod_{i=1}^r(1-2^{-i})\ge1/4$ by exposing columns and bounding the tail failure sum after the first factor. Its kernel on success is the graph of a uniform invertible map $M$ from left to right, by invertible changes of basis. The $2b+c$ address and flag forms restrict surjectively except with probability at most $(2^{2b+c}-1)/(2^r-1)$. Indeed for any nonzero combination $(u,v)$, $u+vM$ can vanish only for $v\ne0$, when $vM$ is uniform nonzero. The invertibility event has probability at least $1/16$, and conditional success for the forms is at least $1/2$ for large $b$. Thus a fixed $H$ works on at least $1/32$ of cuts for a given basis, simultaneously for all blocks using that basis. For different prescribed bases the same average fraction over block-cut pairs holds. On a good cut the matrix is supported on a permutation, so its rank counts surviving entries. Every address survives whenever the first $c+1$ flags are not all zero. Hence the normalized rank there is at least $1-2^{-c-1}$. The changes are linearly independent across addresses by restriction to zero flags. This supplies $2^{n-1}$ settings, without dummy cancelling copies. Even the single shared syndrome factor uses only $O(b^2)$ leaves in the block.

**A pair-test obstruction.** For words $w_i$ of length $b$ adjoin a zero word and multiply $T[w_i+w_j]$ over all unordered pairs of distinct positions, denoting the result by $V_T$. For the target $V_T((Px_i)_i)V_U((Hx_i)_i)$ with the vectors split into words, take fixed $P=I$, programmable square $H$, $U$ the zero test and $T[0]=1$. On *all* inputs with at most two nonzero raw words, at arbitrary positions, the exact answer is
$$
 \prod_i[Hx_i=0]\ \prod_j T[w_j]\ T[\bigoplus_j w_j].
$$
The adjoined zero forces every syndrome word zero. Two nonzero words contribute their two individual tests and their sum test, and repetitions are idempotent. This includes equal words. The formula costs $O(n^2/b)$ since there are $512m$ words, a binary lookup costs $O(n)$ with two tests per internal node, and each bit of the final address costs $512m$ leaves. A single active word gives the matching counting bound. Even any fixed constant number of preassigned buckets with one active word per bucket works by testing the XORs of bucket pairs in addition to the individual words. This does not implement general programmable $P$ or arbitrary simultaneous occupancy.

## 2. A rank test that eliminates shared factors

**PROVED.** Here is a replacement for bounding the ranks of the changes themselves. Let $x,y$ be strings of length $h-1$ over $M$ symbols. Their color $c(x,y)$ is the first differing index, or $h$ if equal. Let $E_i$ be the $i$th unit vector in dimension $h$. Suppose on rows $x\in D$ and all columns $y$ there is an $h$ by $(h-1)$ array $A(x,y)$ of bits such that
$$
 E_{c(x,y)}\in\operatorname{colspan} A(x,y).
$$
Each scalar entry, viewed as a matrix on the grid, has rank at most $R\ge1$. Then
$$
 |D|/M^{h-1}\le (h-1)K/M,\qquad K=2^{2h}h!R^{h-1}.
$$
Extra zero columns are permitted. In particular the coefficients expressing the unit vector can be arbitrary masks on the whole grid.

Here are details. A rank-$r$ matrix is a sum of $r$ column times row matrices by choosing a column basis. Thus entrywise multiplication multiplies rank bounds, addition adds them and restriction cannot increase them. Every order-$h$ minor after adjoining any subset of the unit columns has rank at most $h!R^{h-1}$ by determinant expansion, and there are at most $2^{2h}$ minors. Rank $h$ is equivalent to a nonzero such minor by elementary elimination.

Begin with rank less than $h$ everywhere. Inside a square of strings with a common prefix of length $i-1$, restricted to its available rows, suppose this bound holds after adjoining $E_1,\ldots,E_{i-1}$. Append $E_i$. Off the $M$ matching subblocks the new column was already spanned. Each minor is now block diagonal and can be nonzero in at most its rank many blocks, since the column spaces there have disjoint row supports. Discard at most $K$ subblocks and recurse within each remaining one. At each depth at most a $K/M$ fraction of the original ambient rows is discarded, even for irregular $D$. At a surviving diagonal entry $E_h$ was already spanned by the original columns, which together with the appended columns contradicts rank less than $h$. This proves the bound including sparse row sets. The column threshold is exact, since $h$ constant unit columns suffice with the color indicators as masks.

## 3. A direct sum for overlapping changes with common factors

**PROVED.** Take $b$ a large power of two, $n=2^b$, $h=b/8$, $M=2^{32b^2}$, $m=\lfloor n/b\rfloor$. Use shared controls $x,y$ as above encoded in binary, a shared $n$-bit table $T$ and $m$ independent address blocks. Each address $a$ specifies one of $n/(2h)$ buckets and a $2h$-bit subset. Decode the increasing list of its $h$ chosen positions, using the first $h$ positions if the subset has the wrong size. Write $a[j]$ for the resulting absolute table index. Our stronger routing test is
$$
 G=\bigoplus_{i=1}^m T[a_i[c(x,y)]].
$$
It has $N=\Theta(n)$ inputs and polynomial evaluation time. Successive powers-of-two choices for $b$ are sparse. To obtain all lengths one may instead take every large integer $b$ and the largest power of two $h\le b/8$ throughout. This changes no order estimate. Consecutive lengths then have bounded ratio, so unused bits fill gaps.

Fix a block, set other addresses to a common default selecting the first $h$ positions of bucket zero, and pin the first $2h$ table bits to zero. Write $n'=n-2h$. The functions of address and controls distinguish all $2^{n'}$ tables, since any unpinned position can appear. Even with color fixed to one, every one of the first $h+1$ positions of each unpinned bucket can be the first selected position. Thus the address alone gives at least $2^{n'/2}$ restrictions, forcing $v=\Omega(n)$ by Section 1. In the next argument the color need not be a block variable. We use the address skeleton, with $v$ address leaves and its sites. A signature of a site at row $x$ and program $T$ is the whole function of $y$ giving its unary letter. For a set $J$ let $e_x(J)$ be the log of the number of distinct joint signatures as $T$ varies. These quantities are subadditive under union by projection. A letter independent of $y$ at fixed row costs at most two bits. There is no general two-bit bound for a function of $y$.

Here is the joint condition, stated precisely to distinguish its two resources. Let $L$ be the total leaf count of the formula for $G$, alongside the block occurrence count $v$. Fix a partition of the block's sites into exceptions $B$ and $p\ge h-1$ groups, and fix a switching order. For every row-wise experiment—allowing each row to choose its own address $a$, reference program and $h$ comparison programs, agreeing on $B$ within that row—telescope from the reference to each comparison, and require that there exist one mask $g_j(x,y)$ per group shared by all its sites and all $h$ comparisons in that experiment such that each single-site output change in group $j$ is
$$
 g_j(x,y)\, Q(x,y),\qquad \operatorname{rank}Q\le n^4.
$$
The masks $g_j$ may depend on the experiment. The $Q$'s can all differ. No rank bound applies to the masks or the changes. Here is one sufficient syntactic check. Factor out a common sibling product per group in the change formula of Section 1, leaving a sum of at most $n^4$ products of row-only and column-only terms after the row choices. Those products may overlap arbitrarily within either side. More generally it suffices that the sum of products of individual rank bounds is at most $n^4$. Factors originally involving the table can become row-dependent, so a check only for constant programs would not justify arbitrary row choices.

For $L<n^2$, **for every** set $J$ made of $B$ and any $p-h+1$ groups,
$$
 e_x(J)\ge n'/2
$$
except on at most a fraction $\epsilon=(h-1)2^{2h} h! (2h n^6)^{h-1}/M=o(1)$ of rows. Indeed $h!\le h^h\le 2^{bh}$, which also proves the decay. The exceptional rows can depend on $J$.

To prove this, take $D$ the violating rows. At each such row a fiber of the joint signature has size $>2^{n'/2}$. Subtract one member. The resulting differences span dimension $>n'/2$ by counting and have as many independent coordinate projections on that span by row reduction. Hence one unpinned bucket contains at least $h$ such positions. Select them in the address. The actual projected differences span dimension $h$, so choose $h$ comparisons with an invertible matrix of projected differences, with comparisons indexing rows. These choices are independent between rows. Extend the experiment elsewhere by identical programs.

On $D$ all changes in $J$ vanish. For each remaining group sum the $Q$'s over its sites to form a column of $h$ entries, one per comparison. Each entry has grid rank at most $2L n^4$. The vector of answer differences equals these columns combined with the masks. Multiply on the left at each row by the inverse of that row's comparison matrix. Each entry now has rank at most $2hL n^4$ by row scalings and addition. The result is exactly $E_{c(x,y)}$. Section 2 proves the assertion with that bound.

Write $\bar e$ for the uniform row average. If $\bar e(B)\le n'/8$ and $p\ge h$, we get
$$
 \sum_{j=1}^p\bar e(G_j)\ \ge
 \frac{p}{p-h+1}\,\frac{n'}4
$$
for large $b$, where $G_j$ denotes group $j$. Average the preceding bound over the subsets and use subadditivity and inclusion probability $(p-h+1)/p$. For $p=h-1$ the preceding fiber bound applies to $J=B$ itself and contradicts the small exception budget. This is a joint information lower bound without a bound on individual signature size.

If moreover $\sum_j\bar e(G_j)\le C(2v-1)$ for a constant $C\ge1$ on a positive fraction of blocks, then for common $p\ge h$ on those blocks
$$
 L=\Omega\left(\frac{N^2}{\log N}\frac{p}{p-h+1}\right).
$$
Sum the disjoint address leaves. The case $L\ge n^2$ already fits. Thus $p=h$ gives quadratic size, and $p=h+o(h)$ beats counting order. For varying $p$ one can sum the separate block charges in the small-$L$ case. A constant average number of bits per site suffices, even if many individual sites exceed it. If signatures instead specify the functions on the *whole grid*, the identical proof needs only a single address and programs common to all rows, since the large fiber is then common. The inverse in that case is constant.

## 4. Sharpness, a syntactic application and the remaining joint gap

**PROVED.** A concrete syntax for the quadratic result is XOR of terms consisting of a control factor times a response subtree. For a given address block, allow $h$ distinct control factors across terms involving it. Factors may be arbitrary functions of $x,y$, repeated as trees. Responses may use all the addresses, $x,T$ and signs with arbitrary nesting. Within each response also allow arbitrary repetitions of at most a constant number of distinct $y$-only functions, charging all copies. There is no restriction on terms omitting that block.

To avoid charging exterior terms, subtract the value at the default address, pointwise at the same controls and program. The target there is zero. Take separate address skeletons in the responses involving this block, at most $2v$ sites in total, and telescope each twice at the chosen and default addresses with the same switches. The exterior terms cancel. At fixed row each letter is a function of constantly many column bits, giving at most $2\cdot2^{O(1)}$ bits per signature by truth tables. In a response change the control mask factors out. Both evaluations of the remaining change together have rank at most $2^{O(1)}$ by grouping identical column types, even for adaptive row choices. Thus the argument of Section 3 applies verbatim with at most $2v$ changes, grouped by mask. If fewer masks occur, add empty groups. It suffices to meet this syntax on a positive fraction of blocks. No further constraints on sibling supports occur.

**EXACT OBSTRUCTIONS and matching constructions.** The syntax at $p=h$ has size $O(mhn)=O(n^2)$ for $G$. For each address and color multiply the color indicator by the XOR over $2h$ positions of the following two factors.

* The first says the decoded subset has this position at this color.
* The second looks up this position in the addressed bucket.

Multiply the two factors for each position before taking the XOR. The first has $O(h2^{2h})$ leaves by assignment expansion, and the second $O(n/(2h))$ by binary lookup. Color indicators cost polynomial in $b$ by testing word equalities and signs. This gives $O(n)$ per color. Indicators can themselves have arbitrarily high grid rank as parameters grow. The final color contains the entire identity. No low expected rank of a program change follows from the low rank of the residual matrix.

In the **joint condition** of Section 3 one can instead use just $2h$ groups at size $O(mn)$. For each position form once per block the predicate that this position is selected by the actual color, by XOR over colors of the corresponding conjunctions. Multiply by the position's bucket lookup, and XOR over positions and blocks. The additional cost per block is at most a fixed polynomial in $b$ times $2^{2h}$, which is $o(n)$ since $2h\le b/4$. The selector and lookup both involve address bits. Their joining product stays in the address skeleton. The predicate, independent of $T$, supplies the group mask for lookup changes and may depend on the chosen row address. Sites internal to the predicate never change. The lookup after programming is row-only. Terms from other blocks give zero on the pinned slice. Thus $Q$ has rank at most one, all varying site signatures need at most two bits each, and no exceptional set is required. Any fixed address-only signs can be left on their respective branches. The block count proves a matching $\Omega(mn)$ lower bound.

This example also explains why a bound just on the number of distinct factors depending on *both* controls outside response trees would be sensitive to how the product is distributed. Charging a separately expanded lookup for each color overcounts the second tree. The theorem handles shared factors with arbitrary grid rank, while a bound by disconnected support groups handles a different class. The argument requires no inference between these conditions. In particular the present route would need a new target or an additional cost for the many cheaply routable groups. The general pair target remains open.

## 5. Interruption with ordered tickets and a surviving lower envelope

**PROVED for the following numerical proof rules.** Here degree means degree in the unique squarefree expansion (recover coefficients by subset evaluations in increasing size). XOR takes at most the maximum and product at most the sum. A residual budget $t$ means a computation with $t$ products, affine operations and reuse. On any starting nonempty affine flat, fix a now-affine factor at each successive product to its value at a chosen point. Each step costs at most one further equation, so budget $S$ reduces to $t$ for $(S-t)_+$ equations, and any attained value can be forced for $S+1$. Such costs add on successive flats. Affine substitutions preserve budgets and degree upper bounds.

We specify the ordered rule to make the barrier reproducible. A summary at size $S=B+s$ has integer reserve $B$, core price $a$ and $s$ ordered tickets $d_i\in[0,1/2]$ summing to $a/2$. Positive core length has price at least one. The certified cost at integer residual $t\in[0,S]$ is
$$
 (B-t)_++C(t),\qquad C(t)=a-\sum_{i\le(t-B)_+}d_i.
$$
Allow the full endpoint for free. A budget-one atom can be reserve or one half ticket. XOR pools reserves and interleaves tickets preserving internal orders, adding prices. Allocate residual first to reserves and then to tickets in that order. Reserves can become half tickets at the front, raising core price by one per unit. Ticket entries can also be increased up to halves with twice the increment added to price. These weaken the upper bound. In particular $C(t)$ cannot decrease under them, since conversion gains a price unit and consumes at most one additional half ticket.

At a product choose tested and passing children freely. Write their summaries $(p,s,a,d)$ and $(B,l,b,e)$ in reserve, core length, price, list order. Convert tested reserve until $p\le r=\lfloor b/4\rfloor$, updating the other quantities. Put $u=\min(s,r-p)$, $a'=a-\sum_{i\le u}d_i$. Output reserve $B$, core price $1+b+a'$ and list
$$
 (1/2),\quad e,\quad (a'/a)d,\quad p\text{ zeros},
$$
using multiplier one at zero price. Its length and sum give the claimed accounting. There is no initial cap on the tested reserve.

Here is a verification. For $t\le B+l$, test the first child at $p+u$, paying at most $a'$. If nonconstant, force the product's absorbing value for at most $p+u+1$ more. A constant either finishes or passes to the other child at $t$. The new ticket before $e$ leaves enough for passage. Beyond the test cost the allowance is at least $1+b$ for $t\le B$, and at least $(1+b)/2$ otherwise. In the latter case $l>0$, $b\ge1$ and $r+1\le(1+b)/2$ (split at two). For $t=B+l+1+j$ retain the product and passing child, and request $j$ from the tested one. This costs at most $p+a-\sum_{i\le\min(j,s)}d_i$ since skipping at most $p$ tickets loses at most that much and the unspent reserve plus skipped ticket cost is at most $p$. The rescaling loses at most $a-a'$, covered together with $p$ by $(1+b)/2$ since $p+a-a'\le r$. This proves the rule.

**New lower envelope.** Suppose two children of equal total size $V$ satisfy
$$
 C(t)\ge \rho(V-t),\qquad 0\le t\le V,\qquad 0<\rho\le1.
$$
Every ordered product summary above satisfies the same bound at size $2V+1$ with
$$
 \rho'=\rho/(1+\rho/2)
$$
provided $\rho\le1/2$. This is a lower bound on the stored core curve, excluding the unpaid reserve. No uniformity, symmetry, prefix density or equal program choices are assumed.

Indeed for $t\le V$ the inserted half ticket gives
$$
 C_{\rm new}(t)\ge 1/2+C_{\rm pass}(t)+C_{\rm test}(\min(r,V)).
$$
The last term equals $a'$ after conversion and the passing prefix can only shorten. In particular $C_{\rm new}(t)\ge b/2$. Consequently
$$
 C_{\rm new}(t)\ge 1/2+\rho(2V-t)-\rho b/4
 \ge \rho(2V+1-t)-(\rho/2)C_{\rm new}(t).
$$
At larger $t$, $C_{\rm new}(t)\ge C_{\rm new}(0)/2$ by total ticket mass, enough by the zero case. This also allows either child to be re-summarized differently for different calls, as long as each resulting summary obeys the rules.

**Reset by a burst.** Pad both children of size $S$ with an XOR of $p$ fresh unit atoms before multiplying. In each padded child the sum of core price and reserve is at least $p$. In the tested one after conversion $a\ge p-b/4$. Hence the output core price is at least $1+b+a/2\ge p/2$. Everywhere its core curve is at least $p/4$. The converted tickets may be buried anywhere in the output. This lower bound uses neither their locations nor a prescribed XOR allocation.

## 6. A sparse burst obstruction at the inverse-square scale

**EXACT SYNTACTIC OBSTRUCTION.** Let $q\ge16$ be integral, $H=q^2$, $S_0=q^2$. Start with XOR of $S_0$ pair products of fresh bits. At level $i$ pad each of two independent copies by XOR with $p_i$ new such atoms and multiply, where
$$
 p_i=\begin{cases}\lceil S_i/q\rceil &q\mid i,\\0&\text{otherwise},\end{cases}
 \qquad S_{i+1}=2(S_i+p_i)+1 .
$$
Use this parse, with arbitrary binary XOR bracketings within each added padding sum. At each burst $S_{i+1}\le3S_i$, so the reset gives $\rho\ge1/(12q)$ as a valid envelope parameter. Every intervening step adds just $1/2$ to the reciprocal of the guaranteed parameter. There are fewer than $q$ intervening steps. Every level above zero therefore has
$$
 C_i(t)\ge (S_i-t)/(13q).
$$
In particular the obstruction restarts periodically, even if the summaries before a burst were ideal. The bottom may itself be entirely reserve.

For clarity specify the degree rules granted in this comparison. At XOR add costs for the same degree request. At a product retain and split degree additively, or test a child at any residual $r$, adding its ordered bound to the maximum of $r+1$ and the other child's degree cost at the original request. Use any summary from Section 5, also allowing the direct residual cost $(V-r)_+$ at a node of size $V$, and arbitrary residual splits through the padding XOR when testing a padded child. The full endpoint is free. At any node grant direct cost $V$ to affine, $V+1$ to constant, the zero-residual bound to affine plus one for a constant, and free retention for degree at least $V+1$. The latter follows by induction on products and XOR. At a pair atom use one to affine and at least one to constant. Allow unused degree and excessive requests. These are upper-bound rules on every starting flat. The barrier concerns what they certify. It does not cover reopening arbitrary product summaries in residual calls, a different parse, or extra semantic simplifications.

Put $\beta=1/(64q)$. Every derived degree cost for a level $i$ tree at nonnegative integer $d$ satisfies
$$
 D_i(d)\ge\beta S_0(2^i-d)_+ .
$$
At the bottom only $d=0$ needs checking, by summing atom charges. The padded child retains this bound by the degree XOR rule. At a test of that child with $r\ge\beta 2^{i+1} S_0$, forcing already pays the entire next-level bound. Otherwise $r<S_i/2$ since $S_i\ge2^i S_0$. For $i\ge1$ the residual cost is at least $(S_i-r)/(13q)\ge\beta 2^i S_0$. Indeed interleaving padding into a list cannot consume more old tickets than the full request would, the old reserve precedes all old tickets, and explicit splitting allocates at most $r$ there. For $i=0$ the bottom residual bound is at least $S_0-r$ because reserves and half tickets begin with total price $S_0$ and save at most one per unit. Conversions and increases preserve these bounds. Add the passing child's induction bound, using $a+(a-d)_+\ge(2a-d)_+$ for $a=2^i$. Retention uses $(a-d_1)_++(a-d_2)_+\ge(2a-d)_+$ when $d_1+d_2\le d$. All direct rules at levels and padded children fit by the size lower bound, the residual estimates at zero and the free degree threshold. This proves the induction.

Finally $S_H\le16\cdot2^H S_0$. Each growth factor after division by two is at most $1+[q\mid i]/q+2/S_i$, so their product is at most $(1+1/q)^q\prod_i(1+2/S_i)$. The first is at most three by the binomial expansion and $j!\ge2^{j-1}$ for $j\ge1$. The second is at most two by bounding the sum of the increments by $4/q^2$ and summing the geometric series of that ratio. Therefore at degree $2^{H-1}$ the charge is at least $S_H/(2048q)$. Here $S$ counts budgeted products (not leaves), and a universal exponent $f(\alpha)$ would certify degree at most $2^{f(\alpha)}$ at charge at most $\alpha S$ for every tree under these rules. At fraction $\alpha=1/(4096q)$ the rules cannot give any universal exponent $f(\alpha)=o(1/\alpha^2)$, in particular no linear inverse exponent. The lower bound allows the entire ordered rule. No comparison between all possible variants of summary systems is needed.

**Semantic check on the very same trees.** For the unsigned products and fresh quadratic pairs just specified, follow one root-to-bottom path. Set one input in each bottom pair there to zero. At each ancestor do the same for all pairs in the padding attached to the followed operand. Its padded value stays zero, so every ancestor vanishes. The cost is at most
$$
 S_0+\sum_{q\mid i,\ i<H} p_i\le S_0+(2/q)S_H\sum_{d\ge1}2^{-dq}
 \le 2^{1-q} S_H ,
$$
using size doubling and $q\ge16$. This is below $S_H/(4096q)$ for sufficiently large $q$. This direct certificate exploits a specified attainable value and the fresh variables, which the numerical maximum in the test rule forgets.

**OPEN.** Ordered interruption loses information when a burst enters the core. More flexible residual optimization may avoid that loss. The numerical obstruction supplies no lower bound on the semantic cost of a flat. On the formula side the missing estimate is a joint charge for unrestricted groups with many different masks or large column-dependent signatures. The small formulas in Sections 1 and 4 rule out inferring it solely from large individual ranks, sparse pair tests, or a slightly larger factor library for this routing function.

**Finite checks.** The probe uses two address bits, three flags and $H=[I_5\ I_5]$. It finds 32 good cuts out of 252, with rank 27 out of 32 on each for all four addresses including the normally pinned bit. It also tests four-word pair instances, all two-by-two arrays of binary two-by-two matrices in the determinant inequality, and a three-color pruning witness with 14 available rows falling to six and then zero. It enumerates every fiber of more than four tables on a four-position bucket, all ordered binary bases of dimension two and both routings on two buckets. The interruption checks cover both product branches, unequal summaries at equal sizes, burst resets, long integer size recurrences and a direct zero-path restriction on a small tree. These are finite witnesses. The quantified results rely on the proofs.
