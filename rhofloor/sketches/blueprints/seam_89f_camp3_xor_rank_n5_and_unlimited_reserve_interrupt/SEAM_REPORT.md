# Six attacks with binary products and XOR

**OPEN.** I do not prove the unrestricted separation. Sections 1–3 give a programmable target, a necessary sum over individual locations in the formula and a superquadratic theorem allowing exceptions and overlap. Sections 4–6 study interruption. In particular an unrestricted degree reduction follows with an inverse-square exponent. The final example separates two kinds of interruption summaries on the same trees.

All logs are binary. Size counts leaf occurrences. Arithmetic of functions is over the binary field. A two-input table is uniquely $c+ax+by+dxy$ by evaluating in order at 00, 10, 01, 11. For $d=1$ this equals $(x+b)(y+a)+c+ab$. Otherwise one has a signed XOR, a projection with possible sign, or a constant. Thus signs, XOR and products suffice with no duplication. We can prune unused inputs.

## 1. Programming an entire cut after the tree is known

**PROVED.** Write $n=2^b$, $k=512b=2r$, $m=\lfloor n/k\rfloor$, for large integers $b$. Use $m$ blocks of $k$ data bits and two shared programmable binary matrices $P,H$ of size $k$ by $k$. For a list of vectors, concatenate their successive $b$-bit words and adjoin a zero word. Let $V_T$ multiply the table entries $T[u+v]$ for all unordered pairs of distinct positions. Our function on $N=mk+2k^2+2n=\Theta(n)$ bits is
$$
 F=V_T((Px_i)_{i=1}^m)\ V_U((Hx_i)_{i=1}^m).
$$
This is a polynomial-time variant of the pair-table construction with programmable preprocessing. One can ignore extra bits up to the next length. With $P=I$, $U$ all ones and all data zero except one word, every table with $T[0]=1$ is realized on that word.

Here is an exact tree description for any chosen block of variables. Keep its $v>0$ leaves and the binary branching nodes joining them. Each of the $2v-1$ nodes has one outgoing path, including the path to the answer. Under exterior assignments a path acts by $z\mapsto az+c$. Its two bits form one **site**. The branching gates stay fixed. Thus $4^{2v-1}$ bounds the number of functions. For $v=0$ only constants occur. Applying this to each word gives $\Omega(N^2/\log N)$ leaves. The raw log-count statistic cannot give more in order even with fractional block weights of total load at most one on each variable. A block of size $s$ gives at most $\min(N,2^s)$ bits, at most $O(sN/\log N)$ by splitting at half the log. Sum by variable.

The description also has an exact converse with costs. In a normalized tree each step on a path combines the running bit with a disjoint exterior formula by a signed XOR or a signed product, with free signs on the running bit. Conversely insert any such lists on the paths, using fresh occurrences for every exterior formula. This realizes the specified computation with exactly $v$ plus all list operand leaf counts. Constants and unused inputs can be pruned or kept explicitly. Treating the site settings as arbitrary independent letters is a relaxation, used below only for bounds on changing one letter.

Fix a block and any invertible linear coordinates on it. Set all other data to zero. For **each** balanced coordinate cut write its halves as $u,v$. Program the first word of $Px$ to be any surjection $A u$ to $b$ bits, the rest zero. Put $v+Mu$ in the first $r$ coordinates of $Hx$, the rest zero, with $M$ any invertible matrix. Set $U$ to the zero test. For $T[0]=1$ the restricted answer is
$$
 [v=Mu]\ T[Au].
$$
Hence the binary truth matrix of a difference has rank exactly $2^{r-b}$ times the table distance. Indeed its nonzeros lie on a permutation and all fibers have equal size. Different cuts may use different exterior assignments. This avoids requiring one fixed matrix to have large rank on every cut.

## 2. A sum of capped ranks of individual changes

**PROVED.** For a fixed block and cut let $R_z$ bound the binary matrix rank of the change in output when site $z$ alone is reprogrammed. It suffices to cover the changes in a prescribed telescoping order between any two actual settings, including the intermediate hybrid settings. Taking every four-letter setting always works. Define
$$
 w_z=\min(1,n R_z/2^r).
$$
Then on every cut $\sum_z w_z\ge n/16$ for large $b$.

To see this, pack at least $2^{n/4}$ tables with first bit one and pairwise distances at least $n/8$. Greedily delete balls of radius $\lfloor n/8\rfloor$ around chosen tables. Each deletes at most $4^{n/8}(1+1/4)^n<2^{5n/8}$ by weighting binomial terms by $4^{-i}$ and using $5^8<2^{19}$. If at least $n/16$ sites saturate we are done. Otherwise their settings have fewer than $2^{n/8}$ possibilities. Two packed programs agree there. Telescoping on the other sites and adding ranks gives $\sum_{w_z<1} R_z\ge 2^r/8$, proving the claim. Rank subadditivity follows by adding column spaces. This argument needs entropy as well as a large single rank.

Here are combinatorial certificates for $R_z$. In the tree, changing one site gives its local affine difference applied to the incoming subtree, multiplied by all sibling factors at product ancestors and by scalar path slopes. Indeed differences pass unchanged at XOR and multiply by the unchanged operand at products. Signs cancel outside the changed expression. One can factor these functions further or distribute sums exactly. In a product term draw a graph on the coordinates, joining pairs occurring in a common factor support. A support can be any set determining the function. On a cut keep only crossing edges. If their maximum matching has size $\nu$, the rank is at most $2^\nu$.

Here is the full argument. Starting with unmatched left vertices follow nonmatching edges to the right and matching edges back to the left. No unmatched right vertex is reached or reversing a simple alternating path would enlarge the matching. Take unreached left and reached right vertices. Every edge is covered since from a reached left vertex even its matched neighbor, if any, is reached. Exactly one endpoint of each matched edge and no unmatched vertex is taken. Fixing these $\nu$ bits leaves each factor on one side. Sum over the fixings, including the fixing indicators as local factors. Each term has rank at most one. For sums of products add the bounds.

**EXACT OBSTRUCTION.** With only factor supports and one cut this product estimate is optimal. Assign each matched edge to a containing factor and in each factor multiply the assigned equality tests. The result contains an identity of order $2^\nu$ after fixing unmatched bits. This also works for overlapping supports. There is no claim that all cuts have a common optimizing choice.

## 3. Accumulation even with exceptional sites in every block

**PROVED.** For each block choose any linear basis before programming. The following model allows arbitrary depth. With other blocks zero, $U$ the zero test and matrices fixed as below, allow an exceptional set of sites with at most $2^{n/8}$ **joint settings** as $T$ ranges over tables with first bit one. This includes any $n/16$ sites and even arbitrarily many correlated sites. Require the condition for every choice of the two matrices of the indicated dimensions, allowing a different exceptional set for each choice. For each pair of tables agreeing on those sites there must be an order of changing the remaining sites such that each resulting difference is an XOR of at most $n^4$ products. In each product support graph delete at most $4b$ vertices so the rest splits into at least $128b$ nonempty groups with no edges between groups. Groups, deletions, factors and order can depend on the pair. The unexpanded sibling product is one syntactic option.

Then $L=\Omega(m n^4)=\Omega(N^5/\log N)$. The key is to choose **one program good for many cuts**, so the decompositions need not be uniform over assignments. Put a uniform binary $r$ by $k$ matrix in the first rows of $H$ and an independent uniform $b$ by $k$ matrix in the first rows of $P$, filling the rest with zeros. On any fixed cut both halves of the first matrix are invertible with probability at least $1/16$. Each half succeeds with probability $\prod_{i=1}^r(1-2^{-i})$ by exposing independent columns, at least $1/4$ by retaining the first factor and subtracting the sum of remaining failure probabilities from one. Conditional on success the kernel is a permutation graph. The second matrix maps it onto all addresses with probability at least $1/2$, since each nonzero row combination vanishes on the kernel with probability $2^{-r}$ and there are $2^b-1$ combinations. Thus some fixed matrices give the Section 1 distance formula on at least $1/32$ of cuts.

Fix these matrices. Two packed tables agree on every exceptional site. Fix their order of changes and all product decompositions **before sampling the cut**. On the good cuts their total difference has normalized rank at least $1/8$ (divide ranks by $2^r$), so its mean over all cuts is at least $1/256$.

First color each vertex independently left or right with equal probabilities. In every group the probability of a nonzero imbalance is at least half, by exposing all but one bit. For the number $Z$ of imbalanced groups, independence gives $\mathbb E 2^{-Z}\le(3/4)^{128b}$. Conditioning on balance costs at most $k+1$, since the central binomial coefficient is largest by successive ratios. A matching misses at least $Z-4b$ vertices, as within-group edges leave at least one vertex in each imbalanced group and deleted vertices can match at most $4b$ of these. Thus on a balanced cut
$$
 \mathbb E 2^{\nu-r}\le 2^{2b}\sqrt{(k+1)(3/4)^{128b}}\le \sqrt{k+1}\ n^{-22}.
$$
Use mean square at least squared mean and $(3/4)^8<1/8$. Consequently the mean normalized rank per changed site is at most $n^4\sqrt{k+1}\ n^{-22}\le n^{-4}$. Subadditivity forces at least $n^4/256$ changed sites per block. Each block contributes at most twice its own leaf count in sites. Add over the disjoint blocks. The same argument works on a fixed positive fraction of blocks. With mean normalized rank per change at most $\epsilon$ it gives $m/(512\epsilon)$ for all blocks. Alternatively the uniform-over-settings capped bounds of Section 2 give $mn/(64\epsilon)$ when mean capped weight per site is at most $\epsilon$ off $n/32$ exceptions.

**Unrestricted consequence.** For the fixed matrices just obtained and any fixed site order, mark sites where some pair of tables produces a change with mean normalized rank greater than $1/(1024 L)$ in that order. The marked sites must realize more than $2^{n/8}$ joint settings on the packed tables. Otherwise two agree there and even $2L$ remaining changes sum to at most $1/512$, a contradiction. Thus more than $n/16$ sites per block must individually admit high mean rank, with substantial joint variation. The witnessing pair can differ from site to site.

This model of Section 3 is nonempty even for arbitrary functions in the original data coordinates. In a disjunctive truth table expansion written as XOR of full assignment indicators, with products of signed literals and an XOR on top, every change has a constant or product-of-literals description for actual and hybrid exterior path maps. For this last assertion use products with no internal signs except at literals, so exterior factors internal to a product only scale. A path ending at the top XOR can add an exterior constant as well. Fixed signs at retained leaves can be included in the literals. Alternatively arrange each assignment term block by block with each block's product built first.

**EXACT OBSTRUCTION to just counting rank demand.** On the simpler target
$$
 \prod_i \big([Hx_i=0]\ T[A x_i]\big)
$$
take $A$ to be a shared programmable $b$ by $k$ matrix. The same rank demand holds in every basis and cut. This target has a small formula, though the straightforward dense programmable address costs $O(kn)$ per block by a binary lookup tree. To attain the counting order use instead a fixed surjective address per block and still allow arbitrary coordinates and cuts. Write that fixed address as $Cu+Dv$. Some invertible $M$ makes $C+DM$ surjective. For uniform invertible $M$ any fixed nonzero row times $M$ is uniform on nonzero rows by change of basis. For each nonzero row combination of $C,D$ the two rows are not both zero. Cancellation has probability at most $1/(2^r-1)$. Sum over $2^b-1$ combinations. This proves existence and hence the identical demand.

Choose the fixed address as the XOR of all 512 words. A lookup by successive binary selections uses two copies of the tested bit at each internal node, hence $O(n)$ leaves per block since 512 is constant. The syndrome costs $O(k^2)$ by row parities of products. With $T[0]=1$ other blocks at zero contribute one. Every data word can also be programmed freely up to its origin with $H=0$. Thus this fixed-address version has size $\Theta(N^2/\log N)$ and satisfies, on every basis and balanced cut, the distance formula for a suitable permutation graph and induced surjective address. It rules out inferring low average site activity from size and these demands alone. The pair tests of Section 1 could impose extra constraints.

## 4. An ordered list of marginal savings with unlimited reserve input

**PROVED.** Work on any nonempty affine flat. A semantic budget $s$ means a straight-line computation using at most $s$ products with arbitrary affine operations and reuse. These budgets survive affine substitution. Process products in order, fixing one now-affine factor to its value at a chosen point with at most one equation. Thus reducing to budget $t$ costs at most $(s-t)_+$ in additional codimension. One more equation after complete reduction forces any attained value by choice of point. Costs add in sequence. If a tested factor after interruption is nonconstant, force its zero. Constant zero finishes, constant one passes to the other operand. Ordinary signs on inputs or the result cost nothing.

An expression of full budget $B+s$ gets a reserve $B$ and a list of $s$ nonnegative rational numbers $d_i\le1/2$ with sum $a/2$. Its promise at integer residual budget $0\le t\le B+s$ is cost at most
$$
 (B-t)_+ + q((t-B)_+),\qquad q(j)=a-\sum_{i\le j}d_i.
$$
Use zero cost at the full endpoint if better. The promise holds on every starting flat. A budget unit may start in the reserve or as a ticket $1/2$, by the preceding reduction. This also initializes an arbitrary budget atom with any split. At XOR pool the reserves and interleave the lists in any order preserving each internal order. Allocate to reserves first and then by the list. Process children in sequence. At any time convert any number of reserve units to tickets $1/2$ at the front of the list. This only increases the cost bound since the corresponding unit saving fell to half.

At a product name the tested core $(s,a,d)$ and passing core $(l,b,e)$ with reserves $p,B$. Choose
$$
 r=\lfloor b/4\rfloor.
$$
If $p>r$, convert just $p-r$ tested units to tickets as above, updating $s,a,d,p$. There is **no input cap**. Write $u=\min(s,r-p)$, $D=\sum_{i\le u}d_i$, $a'=a-D$. Pass $B$ intact. Output a core of length $1+l+s+p$ and price $1+b+a'$ in the order
$$
 (1/2),\quad e,\quad (a'/a)d,\quad p\text{ zeros},
$$
with multiplier one when $a=0$. The sum and entry bounds follow immediately. This is a list with potentially many different slopes. Only the tested list is rescaled.

For $t\le B+l$ test at residual $p+u$ for cost at most $a'$. Passage at $t$ costs $(B-t)_++q_e((t-B)_+)$, covered because the new ticket precedes $e$. For forcing we need $p+u+1\le r+1$. When $t\le B$ the remaining allowance is at least $1+b$. When $t>B$ it is at least $1/2+b/2$. Here $l>0$, and we maintain $b\ge1$ for every positive-length core, immediate at initialization and preserved by all operations. For $1\le b<2$ use $r=0$, otherwise $b/4+1\le b/2+1/2$.

For $t=B+l+1+j$ keep the passing child and product. Request $j$ from the tested child. Its cost is at most $q_d(\min(j,s))+p$ since all ticket slopes are at most one. The new allowance is
$$
 1/2+b/2+(a'/a)q_d(\min(j,s)).
$$
The shortfall from rescaling is at most $D$, and $D+p\le r$. This proves the rule even for two zero cores. When a reserve is much larger than the other price the conversion can lose a lot. The statement is a quantitative strategy, not free absorption of arbitrary mass.

Call the entries tickets. A useful property for repeated applications is that every prefix of length $i$ earns at least $ia/(2s)$. It holds for uniform tickets. At a merge it holds if each input has it and the consecutive pieces are ordered by decreasing mean (non-strict), by linear interpolation between the piece endpoints. In particular identical cores with the prefix property preserve it when the tested reserve is at most $\lfloor b/4\rfloor$, so no preliminary conversion is needed (for prefix preservation with larger identical reserves, first convert the excess on both sides). One may increase the core price from $a$ to any $a''\le s$ by interpolating the whole list with all halves. Each extra ticket increment raises the price by twice the increment, so every request stays valid and the prefix property persists.

## 5. A universal degree bound by a plateau in the interruption curve

**PROVED.** A tree with $S$ products, arbitrary affine leaves and arbitrary XOR mixtures can on every starting flat be reduced to degree at most $2^{M^2}$ for codimension at most $4K S/M$, for every integer $M\ge64$, $K=4096$. Thus cost $\alpha S$ suffices for degree $2^{O(1/\alpha^2)}$ when $0<\alpha\le1$. This is an independent upper bound, not a claim that this exponent is best. Degree means squarefree polynomial degree. Substituting affine forms never increases it, XOR takes at most a maximum and product at most a sum. Squarefree expansions are unique by recovering coefficients from subset evaluations in increasing order of size.

Put $\lambda=1/M$. We give each tree a real price $0\le A\le S$ with $A\ge1$ if $S>0$. A residual request $0\le t\le S$ costs at most
$$
 Q(S,A,t)=A\left(1-(t/S-\lambda)_+/8\right),
$$
with zero for zero size. The actual endpoint is free. Use zero at affine leaves and sum prices at XOR. Indeed let the denser child (larger price per unit) have size $d$ and price $c$, the other size $e$ and price $f$. For $t\le d$ put all residual in the denser child. Its saving $c(t/d-\lambda)_+$ dominates $(c+f)(t/(d+e)-\lambda)_+$ by density, with the common divisor 8 suppressed. For $t>d$ leave it untouched and request $t-d$ on the other. The desired saving before division by 8 is at most $c+ f(d/e)+ f((t-d)/e-\lambda)_+\le 2c+f((t-d)/e-\lambda)_+$. Zero sizes at XOR can be omitted.

Use a fixed price update throughout a degree request $j$ and its recursive subrequests by the following convention. At each product take the **largest** discount among those certified below, including zero. With sizes $s\le l$, prices $a,b$, let $m=s+l$, $S=m+1$ and
$$
 A=1+a+b-\delta.
$$
Allow $\delta=u\lambda l/64$ whenever
$$
 s\ge\lambda l,\quad a\ge us,\quad b\ge ul,\quad 4\lambda\le u\le1,\quad ul\ge8.
$$
These are closed conditions, so a largest choice exists if feasible. They ensure $\delta\le a/64$. For $m=0$ one equation suffices at zero residual. For $m>0$ it suffices for $t\le m$ to fit
$$
 (a+b)(1-(t/m-\lambda)_+/8)+7/8-\delta,
$$
which is at most the parent allowance. At $t=S$ do nothing.

Here is the detailed comparison. Denote the denser child by $(d,c)$ and the other by $(e,f)$ as at XOR, taking a zero size as the other child. For $t\le d$, interrupt the other at zero, then force or pass. Passage fits even without the $7/8$ by the density comparison. Forcing after interruption costs one, covered since the passing price bound is at least $7c/8\ge7/8$ plus the available $7/8$ slack. For $t>d$ retain the denser child and request $t-d-1$ on the other, using the product. The desired saving before division by 8 is at most
$$
 c+f(d+1)/e+f((t-d-1)/e-\lambda)_+
 \le 2c+1+f((t-d-1)/e-\lambda)_+.
$$
Thus we even have room for $3c/4$ of discount. This proves the zero update and the discounted case for $t>d$ since $c\ge us\ge u\lambda l$ then.

Suppose a positive discount is claimed and $t\le d$. If the larger size $l$ is denser, or if $t\le\lambda m$, test the smaller at $v=\min(s,\lfloor b/2\rfloor)$. Its saving is at least $\delta$: when $v=s$, the saving is at least $a/16\ge\delta$; when $v<s$, we have $v\ge3b/8$ (since $b\ge8$), giving $v/s-\lambda\ge ul/(8s)$ and hence saving at least $u^2 l/64\ge\delta$. The larger child can pass at $t$ (here $t\le l$), covering all required slope by density or because the desired slope contribution is zero. Its allowance $7b/8$ also covers $v+1$ for forcing. In the remaining case the smaller is denser and $\lambda m<t\le s$. Test the larger at zero and pass to the smaller. Before dividing by 8 the surplus saving is
$$
 (a/s-(a+b)/m)t+b\lambda\ge b\lambda.
$$
This pays the discount. The forcing alternative fits too, since $Q(s,a,t)+7/8-\delta\ge1$ for $a\ge1$ and $\delta\le a/64$. This completes the price induction.

**Coupling to degree.** For $0\le j\le M^2$ put $z_j=4K/(K+\lambda j)$. We prove cost at most
$$
 z_j (S-A/2)
$$
for degree $2^j$. If $z_j\ge2$ use the full budget. If $S+1\le2^j$ no action is necessary by structural degree induction. Otherwise use tree induction, with XOR adding the bounds at the same $j$. At a product set $z=z_j<2$, $z'=z_{j-1}$. We have $z\ge32\lambda$ and $z'-z\le\lambda z^2/K$ by subtraction. Also $j>KM$ and $l\ge(2^j-1)/2$, hence $\lambda l\ge8$ (use $2^j\ge j+1$).

If $s<\lambda l$, test the smaller **without** interrupting. If nonconstant force zero for $s+1\le z l/2$, otherwise stop or pass at the same degree request. Both fit since the parent allowance dominates $z(l-b/2)$. If $s\ge\lambda l$, allocate degree $2^{j-1}$ to each child. Compared to charging $z$ on each child, the excess is at most $2\lambda z^2 l/K$. If a child of size $v$ has price $w<zv/8$, make it affine for $w$ instead, saving at least $zv/2$ against its charge at $z$. This covers the excess since $v\ge\lambda l$. Otherwise $u=z/8$ qualifies in the price update, including $ul\ge8$. The parent charge exceeds the two charges at $z$ by $z(1+\delta)/2\ge\lambda z^2 l/1024$, again sufficient. All operations are successive on arbitrary starting flats. Taking $j=M^2$ proves the stated theorem.

## 6. A moving window for two incompatible kinds of padding

**PROVED.** At level zero take arbitrary atoms of common budget $S_0\ge1$. At step $i$ XOR an arbitrary budget-$p_i$ atom into each of two level-$i$ expressions and multiply, so $S_{i+1}=2(S_i+p_i)+1$. Allow signs, affine additions, overlap and unrelated functions at each occurrence. Assume bottom and padding degrees at most $D_0\ge1$. For any $0\le u<j\le H$, put
$$
 e=\max_{u\le i<j} p_i/S_i,\qquad
 W_j=2^{H-j}S_j/S_H .
$$
One can achieve degree $D_0 2^{H-j}$ at cost fraction at most
$$
 C W_j \left(e+1/(j-u+1)\right)
$$
of $S_H$ for an absolute constant $C$. Take the best window ending within the allowed degree range. Also one may always use just $W_j$, including $j=0$. Thus large low-degree reserves may occur at unrestricted positions, with a precise price even when the root cannot absorb them. The result is strongest when the final steps contain either a long quiet interval or enough growth.

Reset to all half tickets at level $u$ and run Section 4 symmetrically. If $e>1/512$ the trivial bound suffices. Otherwise the inherited reserve obeys $B_u=0$, $B_{i+1}=B_i+p_i\le e S_{i+1}$ by induction, provided we can absorb on the tested side. Write $s_i=S_i-B_i$ and raise the core price $a_i$ to at least $64e s_i$ at each step. The total tested reserve $p=B_i+p_i\le2eS_i\le a_i/16$ is integral and hence fits $r=\lfloor a_i/4\rfloor$. Both cores have the prefix property, which persists by Section 4, including the trailing zeros. For $a_i\ge16$, $r-p\ge a_i/8$, so $D\ge a_i^2/(16s_i)$. Since $s_{i+1}\ge2s_i$, writing $y_i=a_i/s_i$ gives
$$
 y_{i+1}\le\max\{64e,\ y_i-y_i^2/32+ 10/2^{i-u}\}.
$$
For $a_i<16$ the omitted discount costs at most $8/s_i$ in this normalized inequality, and the new product adds at most $1/(2s_i)$.

For clarity let $g(y)=y-y^2/32$. On $[0,1]$ this is increasing with slopes at most one by subtraction. The comparison values $f(t)=32/(32+t)$ satisfy $g(f(t))\le f(t+1)$ by multiplication. Begin halfway at $v=u+\lfloor(j-u)/2\rfloor$ with $y_v\le1$. Inductively $y_{v+t}$ is at most $\max(64e,f(t))$ plus all additive errors since $v$, using $g(64e)\le64e$. These errors total at most $20/2^{v-u}=O(1/(j-u+1))$ since $2^d\ge d+1$. Add the reserve and process all $2^{H-j}$ level-$j$ subtrees to affine in sequence. The remaining degree doubles at most $H-j$ times. This proves the formula.

For example take $h\ge2$, $H\ge 3h$, and arbitrary padding up to $S_i/h$ in the interval $[H-3h,H-2h)$. There is no restriction on any other padding except degree. The bound is $O(S_H/h)$ for degree $D_0 2^{2h}$. Even $p_i=S_i$ throughout the last $2h$ steps is allowed. More generally if $p_i\ge S_i$ at just $\lceil\log h\rceil$ arbitrary positions in the last $h$ steps then $W_{H-h}\le1/h$ regardless of everything else by multiplying the growth ratios. This strategy does not require the root itself to have a small affine price.

**EXACT OBSTRUCTION to a single compressed curve, with a comparison on the same instances.** Here is a self-contained benchmark for the gain from ordering tickets. Use syntactic costs. For residual requests at size $v$ compress to $A\phi(t)$ with $\phi(0)=1$, $\phi(t)\ge1-t/v$ for $v>0$. This shape constraint would be necessary for a common shape with $A\le v$ on all size-$v$ inputs. For $v$ independent pair products in XOR, the alternating polar $q(x+y)+q(x)+q(y)+q(0)$ exchanges the paired coordinates, with rank $2v$. Restriction to a codimension-$c$ flat loses at most $2c$ by deleting rows and columns in adapted bases, translation adding only affine terms to $q$. Another $t$ equations suffice if budget $t$ was achieved. Thus at least $v-t$ equations were necessary, and that cost suffices.

Specify the proof system. Use the compressed bounds for child residual calls, with the full endpoint free. At XOR split the residual arbitrarily, or give each child the same degree request. At product retain and split residual minus one, or split degree additively. Alternatively test either child at residual $r$, adding to its compressed cost the maximum of $r+1$ and the other child's cost at the original request. Allow excess requests, direct cost $v$ for affine, $v+1$ for constant, free retention for degree at least $v+1$, and the zero-residual bound for affine plus one if constant required. At atoms consisting of a pair product use cost one to affine, and at least one to constant. Degree calls need no shape compression. The zero entry of a summary must majorize the best derived cost at zero. This describes worst-case numerical rules only. The following obstruction is the single-curve benchmark from the previous report, included to verify the comparison.

Let $q\ge128$ be an integer, $a=1/q$, $S_0=q^2$, $H=\lfloor q^2/4096\rfloor$, $p_i=\lceil 8S_i/q^2\rceil$. Use XORs of independent pair products at the bottom and for padding. In this system at height $i$ the zero price and the derived degree cost obey
$$
 A_i\ge a S_i,\qquad D_i(d)\ge a S_0 (2^i-d)_+ .
$$
At the bottom sum the atom bounds. At a padded child of size $v=S_i+p_i$ the zero price is at least $a S_i+p_i$, since residual zero cannot move. For a test at $r\le a(2v+1)$,
$$
 (aS_i+p_i)(1-r/v)\ge a(v+1).
$$
Indeed $v\le(1+9a^2)S_i$, $r/v\le1/2$, and $(1-a)p_i/2\ge a(2av+a+1)$ by substitution using $S_i\ge q^2$. Larger tests already pay $r+1>a(2v+1)$. At zero a small test plus the other zero price proves the induction. At degree $d$ a small test pays at least $a S_0 2^i$ plus the other degree bound. Retaining adds the two child lower bounds at the degree split. Padding preserves the degree claim, and all direct rules fit since $S_i\ge2^i S_0$. This proves both inequalities.

Finally $S_H\le 2^H S_0(1+10/q^2)^H\le2^{H+1} S_0$ by bounding the binomial series by the geometric series of ratio $10H/q^2$. At degree $2^{H-1}$ the cost is at least $a S_H/4$. In contrast the full window of Section 6 makes the function affine for $O(S_H/H)$, since $e\le9/q^2$. The gap concerns the rules, not the semantic hardness of these polynomials. It also explains why the plateau proof alone cannot give a linear inverse exponent in that system.

**OPEN.** An unrestricted linear inverse exponent does not follow here. Even if it held, comparison with degree $d$ persisting through codimension $c$ would test only the scale $c\log d\le s\log s$ in $s$ variables. Summing over disjoint blocks gives at most $N\log N$. In contrast Section 2 charges program changes after many distinct exterior settings. The missing step for the full basis is to control those changes, or charge additional work for realizing them jointly, in the presence of arbitrary overlapping products. Neither a size-only activity bound for the simple target nor an unrestricted improvement on $N^2/\log N$ is claimed.

The companion probe checks finite instances independently using binary matrices, explicit hybrid settings, exact rational comparisons and enumerated residual requests. The proofs, rather than the finite examples, establish the quantified claims.
