# Track 65 • Proof guide

All theorem names below are in `RhoFloor.Track65`. The module `Track65` imports the three package entry points. Their supporting modules separate algebra, counting, circuit semantics and worked instances.

## 1. Clean Toffolis

### Filtration and compression

Use `Track59.LogicGate` with target distinct from either control. The model even permits a repeated control. Each wire is a function of the original $N$ data bits. The scratch inputs start at zero. `computesClean` specifies the entire final register and `computesDirty` specifies only the data coordinates. Here “dirty” permits garbage at output. It does not require restoring borrowed bits of unknown initial value.

Include the constant function one in every affine span. A segment `Trace A B U t` has endpoint spans $A,B$, cumulative span $U$, and $t$ products. NOT and XOR preserve the span. At a Toffoli, write $R$ for the span excluding the target $z$. Both controls $f,g$ belong to $R$. The endpoints adjoin $z$ and $z+fg$ to $R$, respectively. Adjoining $fg$ to either gives the same cumulative span. This proves reversibility of the trace and $\dim U\le\dim A+t$. `run_trace` derives the trace from a physical gate list.

`Trace.scan` keeps a product exactly when it increases the accumulated span. An affine witness for every element of the span of the retained wires supplies the control forms at the next retained product. At the end these witnesses also supply the output forms of a `Frontier.Track38.MCCircuit`. The construction charges exactly $\dim W-(N+1)$ products to the full span $W$. Thus a lower bound $L$ valid for every such MC program gives $\dim W\ge N+1+L$. This is the straight-line model with two affine inputs per AND and arbitrary affine outputs, as in the `LayerSliceMCFloor` definitions used by `BeyondDegreeMCFloor`. The implementation uses the live Track 38/51 program and restriction lemmas.

For a cut with forward and backward cumulative spans $U,V$ and live span $S$, we have $S\subseteq U\cap V$ and $U+V=W$. Clean input and output both have affine rank $N+1$. Grassmann gives

$$
\dim S\le \dim U+\dim V-\dim W\le N+1+t-L.
$$

This shared-span argument draws on `/home/futurepaul/dev/cave-math/geometry/reverse/finite/README.md`. `cleanToffoli_cutHull_finrank_le` proves the inequality at arbitrary surplus. The parity application needs a compressed encoding only at zero surplus.

### The tight case

Assume $t\le L$. The dimension inequalities force equality throughout the two segments of each cut. Induct on the trace, starting with the identity permutation as the affine coordinate system $E$. At a product, $z\notin R$ since otherwise the new independent product would raise the endpoint rank above $N+1$. Choose a linear functional $d$ zero on $R$ with $d(z)=1$. Set $v_i=d(E_i)$ and $p=(fg)\circ E^{-1}$. Translation by $v$ leaves both controls unchanged. The update $y\mapsto y+p(y)v$ is an involution. Its coordinates span the next live state by `shift_eval` and equality of dimensions.

For a nonzero direction, moved points form a fiber of two affine tests. The kernel has dimension at least $N-2$. Thus for $N\ge4$ the number of moved points is divisible by four, so the sign is positive. Zero direction gives the identity. Invertible affine maps are even by the same argument for translations and elementary transvections, followed by matrix elimination. Consequently each step preserves the sign of the encoding. The output differs from the last encoding by an invertible affine map. An odd output therefore forces $t\ge L+1$. At $N=3$ a Toffoli interchanges exactly two inputs.

### Inversion and cubing

For a nonzero functional $L$ on the finite field $K$, the moment $\sum_x L(x^{-1})x$ cannot vanish. Multiplicative translates of $L$ exhaust the dual by injectivity and equal cardinality. Vanishing would then hold for each coordinate functional, implying $\sum_x x^{-1}x=0$. This sum equals one in characteristic two. Conversely, a component of degree at most $N-2$ has zero first moment by summing each coordinate product on the full cube. Applying the multi-output prefix bound gives $2N-3$ AND gates. Inversion fixes precisely zero and one. Its transposition count has the sign of the Jacobi symbol $(-1/(2^N-1))=-1$ for $N\ge2$. `inv_sign_jacobi` identifies these independently computed values. Finite-field exponentiation identifies the inverse with $x^{2^N-2}$.

For cubing, a low-cost component would restrict to an affine map on an injective subspace of dimension $N-\lfloor(N-3)/2\rfloor$. Polarization makes the Moore pairing vanish there after applying the same functional. The Track 51 dimension bound excludes this. The prefix argument gives $(3N-3)/2$. For odd $N\ge5$, write $2^N-1=6k+1$, where $k$ is odd. Group nonzero exponents into inverse pairs. Multiplication by three permutes these pairs and reverses the order of precisely the middle $k$ pairs. Reordering whole pairs is even, giving sign $-1$. The odd-permutation theorem raises both MC bounds by one.

For $N=4$, an element of order 15 or its inverse satisfies $z^4=z+1$. This follows by factoring $X^{15}-1$ in characteristic two and excluding the factors of orders three and five. `tower_mul` checks that the five-product output times the input is one for every nonzero coordinate vector in the ordered basis $(z,z^3+z^2,z+1,z^3+z)$. This proves injectivity of the encoding and gives a basis by cardinality. The result is instantiated on `GaloisField 2 4`. `dirtyFive` uses 19 scratch bits. `dirtyToffoli_mc` extracts an MC upper bound from any garbage-allowing implementation. `bennett` computes into a second bank, reverses the preparation, exchanges the banks, and repeats. Involutivity clears the second bank. Lean checks five and twenty physical Toffolis, respectively.

## 2. Communication through a cut

An `Operation` reads two specified bits and updates one local register using their product. A constant read realizes a single-control operation. Local computations can use an arbitrary register type and update rule. A fixed choice of initially borrowed bits can be included in each site's initialization. A crossing operation sends just the product of the controls remote from its target. With no remote control the message is one. Equal messages imply that mixing the inputs across the cut commutes with updating the target.

By induction on the list of operations, fixing transcript bits preserves rectangularity and the same mixing law for the current state. At a leaf fix a representative $z$. Map $x$ into the two mixed inputs obtained from $x,z$ in opposite orders. This map is injective and the mixed inputs belong to fixed input/output view fibers on opposite sides. The leaf thus has size at most $M_A M_B$. Splitting only on crossing gates gives $2^N\le 2^c M_A M_B$. Lean indexes `maxFiber` by the fixed side. The product is symmetric.

Taking binary logarithms gives the cut bound. Every charged operation uses one edge or a tree of two edges. Summing over nonnegative cut weights and bounding every edge load by maximum congestion gives `graphLocal_cnotToffoli_cutComm_lb`. Pigeonholing a view of a side of size $a$ into at most $2^{2a}$ values gives $\mathrm{comm}\le2\min(a,N-a)$. Summing edge boundaries yields `expander_ratio`.

Grid reversal fixes the values of at least $\min(j,L-j)L^{d-1}$ opposite-side input bits in each view at slice $j$. Slice congestion is at most one. The sum of $\min(j,L-j)$ is $\lfloor L^2/4\rfloor$. For the upper bound, move one endpoint of a transposition along a coordinate that reduces the Manhattan distance, recurse, and undo the adjacent swap. An adjacent swap uses three XORs. Choosing one representative per two-cycle of reversal costs at most $6dL^dL$ gates in total. `grid_theta` sandwiches the cost between $dL^dL/4$ and $6dL^dL$ for $L\ge2$.


## 3. The proof-DAG separation

### A skew-valued walk

The live presentation uses `F₄ = FreeGroup (Bool ⊕ Bool)` and `F₂ = FreeGroup Bool`. `fourLetters` transports the action to `FreeGroup (Fin 4)`. Write $p=(g,h)$ for a base point in $F_2\times F_2$. A vector is indexed by triples $(g,h,i)$ with $i$ a first-factor letter. Keep a finite common support certificate for the vector and skew matrix. Use

$$
(v,A)(w,B)=(v+w,A+B+(vw^\top-wv^\top)/2).
$$

Bilinearity proves associativity. The inverse negates both coordinates. A first-factor positive edge adds its basis vector when $h\ne1$, and the identity otherwise. Second-factor edges only move the base point. Lift the generator assignment into the group of motions with multiplication
$(g,f)(h,k)=(gh,p\mapsto f(p)k(pg))$. This proves cancellation, the right action law and the homomorphism `magnus` on the kernel by evaluation at base point one.

### Support and extensions

Call a value quiet at $g$ if its vector vanishes in the entire first-coordinate block $g$ and its skew form vanishes on that block times itself. Products and inverses preserve quietness. Conjugation adds a wedge with the conjugated vector, so quietness survives even with an arbitrary conjugator. For a loop, impose quietness at $p_1 g$ for **every** starting point $p$. This quantifier absorbs the base-point change under translation. A square can activate only the identity relative block.

Apply `Track59.supportProduct` after retraction. Each definition relator maps to one. A shift prepends the projected first coordinate of the conjugator to the list of optional factors. This bounds the union of linear and diagonal supports by the ordered products of the shifts. The proof never bounds the size or normal component of a conjugator. `track56_extension_lb` also applies the Track 56 retraction theorem and projects its depth-annotated registers to Track 59 steps, retaining shared operands. A free-identity output is impossible by the nonzero target diagonal.

### Detecting the target and counting its area

Let $x,y$ be the squares for the two matching generator pairs. At each spike $g_i$ use the translate of $[x,y]$. The signed path of a commutator of loops vanishes against every integer edge cochain from every base point. This is the zero-chain statement `evalAbelian = 0`. The skew commutator contributes one at the two prescribed labels over $g_i$ and zero at the other spikes. Bifix markers give distinct spikes whenever their repetition count $M$ is positive.

For each translated commutator, the two cells with words $x$ and $yx^{-1}y^{-1}$ give the upper bound. In any filling, missing a site would force quietness there. At a fixed site a marked cochain measures each cell as $+1$ or $-1$, and vanishes on all other cells. The target's marked total is zero, so a single occurrence is impossible. Summing over sites proves base area exactly $2n$ for all $M>0$.

### Brooks obstruction and sector lock

Split a product at its cancellation word. Count occurrences crossing each of the three seams in either orientation. The bifix markers permit at most one marker per eligible seam. Endpoint signs and the cancellation at the common junction allow at most two eligible oriented seams in total. This gives `l1_defect`. Thus an ordered product of $q$ optional shifts has count vector within $2(q-1)$ of the corresponding sum, with truncated subtraction at zero.

Put the shift counts into the columns of $U$ and the binary choices into $V$. For $M=2n-3$, if $q<n$, every column of $UV-MI$ has $\ell_1$ norm strictly below $M$. A nonzero rational vector killed by the transpose would contradict this bound at a coordinate of maximum absolute value. Hence $UV$ has rank $n$, contradicting its factorization. At least one proof instruction is a seed, so proof size is at least $n+1$.

The partial forward path has states `Fin m`. Reading $j$ positive steps succeeds precisely for $j<m$. Complete the forward rotation on $m+1$ states, and use a second rotation on the first $m$ states fixing the sentinel. Represent $B$ by the first rotation and $A$ by the inverse of the second. The stabilizer of zero contains all $A^jB^j$ with $j<m$. At $j=m$ only the forward rotation reaches the sentinel. The closure therefore excludes $A^mB^m$.

### Variation ceiling

Decompose a group tuple into single-coordinate elements. Repeated use of the defect inequality costs $(k-1)D$. For coordinate variation budgets $V_i$, put $\delta=\sum V_i/s$ and group visits by the integer part of cumulative variation divided by $\delta$. At most $s+k$ representatives are needed. Each coordinate differs from its representative by at most $\delta$, including the separately handled zero-variation case. Adding representatives yields rank at most $s+k$ and uniform error at most $k\delta+(k-1)D$. This formulation takes the variation data explicitly and works for any finite-dimensional real normed space.

## 4. Single-box rigidity transfer

Expanding the determinant at the final diagonal entry makes its coefficient the preceding leading minor. Once that minor is one, a unique bit makes the next determinant one. Induction also gives uniqueness of the full diagonal. Adding the diagonal changes at most $N$ entries, giving the claimed rigidity loss by comparison to a minimizing low-rank approximation.

`singleBox_dyadic_twoSweepCnot_lb` uses the Track 60 dyadic deletion theorem on the two linear factors with zero direct term. Suppose $rR(r)\ge c_0 N^2B^2$ throughout $[l,u]$, $a>0$, $a^2\le c_0$, and $d\ge1$ satisfies
$$2aBN/u\le d,\qquad d2^K\le aBN/l.$$
Then the sum of the two nonzero counts exceeds $aKNB$. Relabeling either axis preserves rigidity. `Sweep` represents a set of CNOT pairs with no control ever targeted in the same sweep. Its matrix has at most $N$ plus the number of pairs nonzero entries. Repetitions of a pair cancel in pairs. These two observations account for the subtraction of $2N$ in the gate and PLU estimates.

For the explicit single box let $b$ be the bit parameter, $t$ range from $\lfloor b/16\rfloor$ to $\lfloor b/3\rfloor-1$, and $k=2^t$. Take rank threshold $r_t=bk/4$, distance fraction $\delta=b/(112k)$ and moment parameter $4k$. The live overlap theorem applies when distinct $k$-column subset sums have normalized sign overlap at most $2^{\lfloor b/3\rfloor}/\sqrt N$. The symmetric difference of the two subsets has size at most $2k$, proving the sufficient parity-bias condition. Degree-one Legendre shifts satisfy this overlap estimate by the live polynomial Weil bound.

The signal estimate is $(1-2\delta)^k\ge 2^{-\lambda}$ for $\lambda=\lfloor b/32\rfloor+1$. Both the inverse binomial coefficient and the overlap to power $4k$ are bounded by $2^{-(b-\lfloor b/3\rfloor)k}$. The moment comparison reduces to
$$r_t+1+8k(\lambda+1)\le (b-\lfloor b/3\rfloor)k.$$
The first eligible threshold for rank $r$ satisfies $bk\le8r$. Even after the $N$ diagonal loss the rigidity is at least $bN^2/(128k)$, since $1024k\le bN$. Thus $a=1/32$ works. With $K=t_{\rm hi}-t_{\rm lo}-1$ and $B=b\ge128$ this gives the strict $NB^2/150$ bound after subtraction. The transfer uses natural powers, rational constants, and ordered real inequalities. Its analytic estimates use the exponential and square root.

For an unconditional all-sizes construction take $b=B-1\ge127$. Bertrand gives a prime $N/2<p\le N$. Place the $p$-square Legendre matrix in a leading corner, extend the index map to the remaining rows and columns, and greedily complete the whole diagonal. Restriction to the corner cannot increase rigidity. The restriction of the diagonal costs at most $p$ edits. The factor $p^2\ge N^2/4$ permits $a=1/64$ in the same box, and the numerical comparison now gives $NB^2/400$. The extension to $b=127$ handles the smallest allowed $B$. This is separate from the conditional parity-bias transfer. No explicit Justesen/expander code construction is required for this bound.

## 5. Literal width and cut budgets

Use $N=2^B$, $H=\lfloor B/2\rfloor-4$, and $0\le i\le H$. Put
$$
D_i=2^{5+i},\qquad x_i=\tfrac3{10}N(3/8)^i,\qquad
m_i=\max(D_i,\lfloor x_i\rfloor).
$$
The ceiling-based exponent in Stage 1 would give $D_H^2=8N$ for odd $B$. At $B=129$ that one block alone costs $24N$, and the complete profile exceeds $132N$. The corrected exponent gives $D_H^2\le4N$ and $D_H^4\ge4N^2$ for both parities.

Since $D_i\ge32$, we have $(31/32)x_i\le m_i\le x_i+D_i$. The geometric sums give
$$
2\sum m_i\le (24/25)N+4D_H\le N,\qquad
3\sum m_iD_i\le(576/5)N+4D_H^2\le132N.
$$
Use two consecutive intervals of length $m_i$ for each block. Put the cyclic shifts by $0,\ldots,D_i-1$ from the top into the bottom half. The offsets separate blocks and $D_i\le m_i$ makes the edges distinct. Each shift is a permutation. This gives a unit lower triangular sweep $L$ and its transpose $U$. The construction uses $LUL$ with determinant one and the unused wires fixed.

At thresholds $j,k$ put $m=\min(j,k)$. Count deleted vertices conservatively by $\sum_{5+i\ge m}m_i$. Every block below both thresholds supplies $m_iD_i^3$ distinct three-step walks. `route_inj` and `route_edges` witness them in the three actual sweeps. Take one quarter of this path count for slack $s$. `widthN_cut_mono` also covers any larger deletion count $r$ or path budget.

* For $m\le5$, the first block alone gives $4r>N$ and $r^8>N^7$.
* For $m>5+H$, the final block alone gives $s\ge N^2$, and another block makes the inequality strict.
* For $m=6+i\le5+H$, use the first deleted block and the last surviving block to get $rs>256(9/8)^iN^2$. Also $N\le 2^{4+2i}r$. Every integer $\ell$ with $2^\ell r\le 2N$ therefore satisfies $\ell\le5+2i$. This includes the upward rounding of the Friedman–SSS logarithm in its valid rank range. If $r^8\le N^7$, squaring the geometric estimate gives $B\le12(i+3)$. The inequality $(12(i+3))^2<32\cdot256(9/8)^i$ follows by finite base cases and induction from 14. Together these give $10rs>N^2\ell$ and, in the second range, $32rs>N^2B^2$.

These are statements about the deletion and path-count method for the specified parameters. They give neither a lower bound on surviving matrix entries nor the additional numerical margin factors or the variable-$\gamma$ asymptotic family discussed in Stage 1. The full machine and the new lower bounds in WL65-B1 and WL65-B2 remain open.
