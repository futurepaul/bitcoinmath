# Leap 16A · The Return Fare

## Compatibility ledger at entry

1. **Family and currency.** Take 11C's actual $L=F_{\mathbb F_3^{2h}}$ over $\mathbb F_4=\mathbb F_2[\omega]/(\omega^2+\omega+1)$, $m=3^h$, $N=m^2$, **$2N$ bits in and out**. Each binary XOR and AND costs one. Constants and fan-out are free. Separately, 13B charges products with free affine wiring on $b$ independent copies of a fixed total map, or physical Toffolis with clean scratch.
2. **Acceptance.** One program on the bit ball $B_r$, one with the literal 11C projections and products planted, and one on a union of balls in different bases. Full-domain acceptance means $r=2N$. For 13B require every input tuple, with scratch restored in the clean model.
3. **Budget to beat.** Charge packing, selection, every transform and correction. Test $O(N)$ and $o(N\log N)$ as $r$ grows. For copies record total products $t$, peak simultaneous mixed dimension and dimension across the entire run. The interesting saving is against $b$ times single-copy cost.
4. **Adversaries.** Two same-plane bits at $(0,0),(1,1)$, swapped column pairings invisible to the projections, arbitrarily many colliding suffixes, and $g_1=x_0x_1,\ g_2=(g_1+y_0)(x_2+y_1)$ with positive slack and later cancellation allowed.

**Verdict — KILL fixed-order tests, MUTATE the radius question, ESCALATE the copy argument.** A single pair of masks repairs the planted circuit through weight three. Both costs are $O(N\log(r+1))$ for $r\ge1$, including on a union allowing sparse errors in two mutually Fourier-related bases. The packing and distribution alone can cost $O(N)$. In 13B a bounded historical mixed span buys at most a bounded saving for a fixed total map. In particular the three exact pair costs of Track 84 extend to **$5b,6b,4b$** in its AND model.

## What one circuit must do

For $n$ input bits fix
\[
 A_r=\mathbb F_2[x_1,\ldots,x_n]/(x_i^2-x_i,\ x^S:\ |S|>r).
\]
Use squarefree $S$. Multiplication unions supports and discards unions larger than $r$. Evaluation on $B_r$ is triangular with diagonal one under inclusion, hence an isomorphism. Each paid gate operates on **whole** tables with the same two operands. Let $C_{\rm uncond}(L,r)$ be the least gate count producing the prescribed rows of $Lx$ in $A_r$. For bases $\mathcal T$ use the union $\bigcup_{T\in\mathcal T} TB_r$ in physical coordinates, or shared gates in all tables initialized at $x=Tz$. There is no basis label. Free XOR would make the unconditional target free.

Let $C_{\rm cond}(L,r;P)$ be the minimum under the additional requirement of a prescribed sub-DAG $P$ with its literal projections, products and recombination $S$, followed by outputs $S+D$, with $D=0$ on $B_1$ for $r\ge1$. Charge all gates and allow arbitrary use of inputs and intermediates. Merely requiring projection wires is weaker. Even the displayed requirement admits $D=S+Lx$ from a separate solver, so
\[
 C_{\rm uncond}\le C_{\rm cond}\le C_{\rm uncond}+|P|+4N.
\]
Dead wires or syntactic use cannot confer an asymptotic separation here. The repairs below have a stronger property. They actually calculate cross terms. One construction feeds a transform **only spatial products of distinct bits**. Conversely, if the repair sees *only* the two marginals and their descendants, even unlimited computation fails at radius two. The two diagonals of a $2\times2$ rectangle have identical marginals and distinct invertible Fourier images. That restriction would change the question.

## B · Keep the planted intersections

Write $x_{uv}=\sum_{t=0}^1\omega^t x_{uv,t}$, $\chi_f(u)=\omega^{f\cdot u}$. For plane $t$ take row and column parities $R_t,C_t$ and their half transforms $U_t,V_t$. Define
\[
 H(a,b)_{fg}=\sum_t\omega^t U_t(a)_f V_t(b)_g,\quad
 S(x)=H(x,x),\quad \beta(a,b)=H(a,b)+H(b,a).
\]
This is 11C-2A including the three bit products per plane $(a_0 b_0,a_1 b_1,(a_0+a_1)(b_0+b_1))$. Sum the first with the second and the third respectively to get the two field bits. On unit bits $e$, $S(e)=Le$. For active unit bits $z_i$ in input order,
\[
 S(x)=Lx+\sum_{i<j}\beta(z_i,z_j).
\]

**Two extra crossed products through weight three.** At radius two take $A=z_1,\ B=x$. At radius three take $A=z_1+z_3,\ B=z_2+z_3$, padding absent slots by zero. Output $S(x)+\beta(A,B)$. Alternation kills the shared third slot. More concretely, take odd-numbered active bits for $A$ and all after the first for $B$. At weight four the second and fourth receive identical labels, so their pair alone survives. Bits $0,2,4,6$ in layout $2(um+v)+t$ witness failure at $m=3$.

Here are upper budgets for the 11C projections evaluated by direct XOR sums. A full set of projections on one vector costs at most $4(N-m)+8m(m-1)+4m\le12N$ XORs by direct sums including Karatsuba sums. Each $H$ then costs $6N$ ANDs and $7N$ XORs. The plant costs at most $25N$. At radius two track an initially true unseen flag $q$, emit $x_iq$ and toggle $q$ by that bit, at most $4N$ gates. Reuse the plant projections for $B$. At radius three also keep an initially true odd-slot flag toggled by $x_i$, emit its product with $x_i$ and XOR the first-bit mask off $x_i$ for $B$. This costs at most $10N$. Including $4N$ final XORs gives **$71N$ and $89N$** respectively. If the planted prefix fixes a particular butterfly schedule, replace the $25N$ plant allowance by its actual size. The same repairs reuse its output projections.

For each odd slot $i<r$ put $T_i=\sum_{j>i+1}z_j$ and add $\beta(z_i+T_i,z_{i+1}+T_i)$. This pays exactly the pairs whose earlier endpoint lies in this pair of slots. Maintain flags for each possible preceding count below $r$, passing a flag one place on a hit (one AND and at most two XORs per flag). Generate the tail masks by suffix XORs at each position. Total $O(rN)$. Within fixed linear slot masks representing the formal off-diagonal matrix, $\lfloor r/2\rfloor$ such $\beta$ calls are optimal. Each contributes rank at most two, and $I+\mathbf1\mathbf1^\top$ has rank $2\lfloor r/2\rfloor$ over the bits. This restriction has no force against the next repair.

**Move the correction before the transform.** Independently per bit plane set
\[
 E_{uv}=\left(\sum_{v'\ne v} x_{uv'}\right) C_v
          + x_{uv}\left(\sum_{u'\ne u}x_{u'v}\right).
\]
Within each product the two factors have disjoint variable supports. The two terms partition the ordered distinct pairs with first row $u$ and second column $v$. Thus $E_{uv}=R_u C_v+x_{uv}$ by idempotence, and
\[
 \boxed{S(x)+L E(x)=Lx,\qquad |E(x)|_{\rm bit}\le r(r-1)\text{ on }B_r.}
\]
Exclusions use one XOR each from existing marginals. The two ANDs and final XOR give five gates per plane per site. Consequently $C_{\rm cond}\le |P|+12N+C_{\rm uncond}(L,\min(2N,r(r-1)))$. This identity works at full weight too, with the corresponding decoder bill. No full transform of $x$ is hidden in the error generator.

## A · Pay for isolation once

For at most $s$ nonzero **symbols** ($s\le r$ on a bit ball), the following nonuniform Boolean construction costs
\[
 O(N)+(N/M)\,C_{\rm full}(F_{\mathbb F_3^q}),\qquad
 M=3^q\in[s^8,3s^8),\quad 1\le s\le N^{1/16}.
\]
Use $M=1$ for $s=1$. Either Fourier sign works. A radix-three butterfly uses constantly many bit gates, so the result is $O(N\log(s+1))$. For larger $s$ the ordinary full radix circuit already meets this bound. Substituting the spatial error radius proves the same order for planted repair. Powers 8 and 16 are convenient sufficient parameters.

**A small routing network.** For $D$ possible positions choose eight edges per position into $K=\lceil\sqrt D\rceil$ cells such that every set of $\ell\le D^{1/8}$ positions has more than $4\ell$ neighbors. For independent uniform edges the failure probability is at most
\[
 \sum_{\ell=1}^{\lfloor D^{1/8}\rfloor}
 {D\choose\ell}{K\choose4\ell}(4\ell/K)^{8\ell}
 \le \sum_\ell (C\ell^3/D)^\ell=o(1).
\]
Fix the first good graph in enumeration, using identity wiring for bounded exceptional sizes. This is a nonuniform synthesis rule with potentially expensive offline search. On any live set some cell has exactly one incident live edge. Mark such cells by saturated counts on binary trees, let each live position with private edges pick its first, and remove these positions in parallel. Chosen cells never touch later live sets. Unroll $s$ rounds for $O(sD)$ gates, including saving the chosen switches. Moving $w$ payload bits in either direction then costs $O(Dw)$ by masking and XOR. No lookup or matching oracle is free.

**Pack.** Mark occupied rows and columns of the $m\times m$ grid by OR (three gates suffice per binary OR). Peel each axis once with $D=m$, since $s\le m^{1/8}$. Route whole rows and then columns, preserving their original indices as tags. This costs $O(N+sm+m\log m)$ and leaves $O(m)$ sites. Scan those sites with the count flags above to extract a padded list of $s$ occupied addresses and values for $O(ms\log N)$ gates. Thus total packing is linear, even if all hits share one row. The reverse scatter from a list of distinct locations also costs $O(N)$ by computing row/column flags and cell tags from the list, filling the small grid by explicit comparisons and reversing the switches. For example comparing all $s$ records to every small site costs $O(ms\log N)$ after their compressed tags are known.

**Evaluate and distribute.** Split each active record as $(a_i,b_i,v_i)$ with $b_i$ a $q$-trit suffix. For each record grow *all* $v_i\chi_f(a_i)$ along a ternary tree. Appending a frequency digit uses fixed-size operations controlled by the corresponding address digit, hence $O(sN/M)$ gates overall. Build flags for the **distinct** suffixes and their switch settings once, at $O(sM\log(2M))$ gates. Obtain each record's selected cell by masked sums over the suffix positions. At each $f$, XOR its contributions into $O(\sqrt M)$ cells by comparing the saved cell tags (or precomputing one-hot tags once). Repeated suffixes must add in the same cell. Reverse the switches to obtain
\[
 z_f(b)=\sum_{i:b_i=b} v_i\chi_f(a_i).
\]
This costs $O(M+s\sqrt M)=O(M)$ per $f$ with one-hot tags. A length-$M$ suffix transform now gives exactly $(Lx)_{fg}$. The control work fits in $O(N)$ since $M\le3\sqrt N$. There are $N/M$ short transforms. Hashing the whole input into $s$ isolated lanes and running a length-$N$ singleton routine in each lane would have paid $\Theta(sN)$.

**Explicit alternative without graph search.** To obtain the same $O(N\log(s+1))$ total, allow that much routing. On a power-of-two line assign marked positions their zero-based ranks by prefix counts. At stage $j$ starting with $j=0$, route each marked item to bit $j$ of its rank, leaving other index bits alone. In each aligned interval of size $2^{j+1}$ the ranks are consecutive, hence distinct modulo that size. Two marked items in a switch therefore demand different exits. Save the switches for reverse scatter. A length-$D$ line with $w$ payload bits costs $O(D\log D\,(w+\log D))$ including rank tags.

Tile the flattened input as padded $D\times D$ squares with $D$ the next power of two above $s^2$. Compact marked rows, then columns, with $w=O(D)$, keeping axis labels separately. Scan the $s\times s$ corner with slot flags in $O(s^3\log D)$ gates. Merge sibling lists up a binary tree by scanning their $2s$ slots into $s$ slots with local addresses. At height $j$ this costs $O(s^2(\log D+j))$ per node, geometrically fewer nodes each level. To scatter distinct records, split lists by the next address bit, dropping that bit, down to tiles. In each tile mark axes from the list, fill the compact corner by comparing retained row and column labels to the list, then reverse both routes. For the short transform stage compact distinct suffix positions on a padded line of length $O(M)$ once, group records by rank in $O(s^2)$ masks, and reverse the switches per prefix in $O(M\log(2M))$ gates. Control setup $O(sM\log(2M)+M\log^2(2M))$ fits in $O(N)$. These bounds use $s\le N^{1/16}$ as before. Converting packed indices to trits by repeated division costs $O(s\log^2 N)$.

**Radius accounting.** Fixed $r\ge1$ costs $\Theta(N)$ already by distinct non-input output rows on $B_1$ (invertibility and dependence on multiple sites). Logarithmic $r$ costs $O(N\log\log N)$, and every $r=N^{o(1)}$ costs $o(N\log N)$. For $N^\delta$ with fixed $\delta>0$ or $N/\operatorname{polylog}N$ the displayed radix implementation takes $\Theta(N\log N)$. The isolation overhead is linear in its stated range. The residual short transforms cause the growth. There is no lower bound here excluding $O(N)$ for growing $r$, nor a claim about the best full-domain algorithm. The reduction works with any better short-transform circuit. A bounded-degree expander parity map already has a full linear circuit by summing its edges. The real sign Hadamard table reduced mod two is constant. Neither example substitutes for the nonsingular 11C target.

## The same program in dense and sparse bases

The $O(N\log(s+1))$ bound survives even on
\[
 x=a+L^{-1}b,\qquad |\operatorname{supp}a|,\ |\operatorname{supp}b|\le s
\]
in symbols. This contains every radius-$s$ bit ball whose basis columns are chosen from the standard and inverse Fourier bases, including mixed choices that form a basis. It also allows cancellation between the two descriptions. Arbitrary bases are different. Their union already at radius one is the full domain.

**Sampling fact.** A nonzero vector on $\mathbb F_3^k$ of support at most $u$ has a nonzero Fourier sample at a point of trit weight at most $\lfloor\log_2 u\rfloor$, for either sign. Indeed, vanishing through weight $j$ means every marginal on at most $j$ coordinates vanishes by invertibility on those coordinates. At $j=0$ the zero sum needs at least two entries. Split on a varying coordinate. Each of at least two nonempty slices has zero marginals through $j-1$, giving at least $2^{j+1}$ entries by induction. A product of $j+1$ two-point differences attains this threshold.

**Recover $b$ without knowing the errors.** Put $k=2h$, $t=\lfloor\log_2(3s)\rfloor$ and let $D$ count weight-$\le t$ trit strings. For a clean sample set of $L^{-1}b$ through weight $2t$, maintain the list of occupied prefixes of the spectrum. Extend each prefix by all three trits, giving at most $3s$ candidates $p$ (start with the empty prefix). For every suffix test $g$ of weight $\le t$, solve
\[
 x_{(f,g)}=\sum_p \chi_{-f}(p)\,z_p(g),\qquad
 z_p(g)=\sum_v b_{pv}\chi_{-g}(v),\qquad |f|\le t.
\]
The candidate columns are independent by the sampling fact. Keep $p$ iff some recovered $z_p(g)$ is nonzero, again by that fact. At full length these are the desired values. Orthogonality has no scalar cost since $3^k=1$ in the field.

Use $2s+1$ disjoint translates of that sample set. Translation multiplies the unknown spectrum by known nonzero phases. Undo them on each returned list. At most $s$ translates meet an error of $a$. Majority on fixed-length padded lexicographic lists gives the exact spectrum. Use capped lists and arbitrary defaults on failed solves. No clean-set oracle is needed.

For explicit slack, take $s\le N^{1/256}$ and large $N$. Then $D=\sum_{i\le t}{k\choose i}2^i\le N^{0.06}$ by $(t+1)(2ek/t)^t$. The sample set has size at most $D^2$ by splitting supports, so each center excludes at most $D^4$ others. Greedy fixed centers suffice. Even $O(k^2s^4D^2)$ gates cover all solves and majority. At each level per translate there are at most $3s$ pivots in a $D$ by $(3s+D)$ augmented array. Scan for the first pivot and use masked row operations, with $O(k)$ work per candidate character and $O(s^2 k)$ for list compaction. Fixed field operations have constant cost. This whole stage is $o(N)$. Scatter $b$, compute $d=L^{-1}b$ by the sparse circuit, and return $L(x+d)+b$ by another sparse call. Larger $s$ or bounded exceptional sizes can use the full circuit within the stated big O.

Even a planted repair can compute $LE(a)+LE(d)+\beta(a,d)$ and add it to $S(x)$. The first term uses the sparse spatial repair. For the second, $LE(d)=b+S(d)$ is spectrally sparse. Each bit plane of $d$ is a fixed field-linear combination of $d$ and its pointwise square, whose spectra are supported on $\operatorname{supp} b$ and its negative. The half transforms restrict these spectra to the axes. Hence $S(d)$ has at most $8s^2$ nonzero symbols. Apply the clean sampling decoder to $E(d)$ itself with cap $s+8s^2$ and scatter its recovered transform. If this cap exceeds $N^{1/256}$, full radix cost is already $O(N\log(s+1))$. The last term needs just crossed projections.

## C · Mixed directions in 13B

Let $F$ be a fixed total Boolean map, $c=\mathrm{MC}(F)$ and $\rho$ its output dimension modulo affine functions. Write $A$ for the space of affine signals (including constants) and $J$ for **all sums of separate block functions**, equivalently ANFs with no monomial meeting two blocks. For a program let $W$ be the span of $A$ and every product ever formed. Set
\[
 d(W)=\dim W-\dim A,\qquad
 \mu=\dim((W+J)/J).
\]
For reversible circuits take the history of all wires on the promised initial slice. Each Toffoli product is the difference of its target before and after, so $t\ge d(W)$. Peak mixed dimension uses just simultaneously live wires. These are distinct statistics.

**Eliminate the first mixed product.** For any $b$-copy program there is an integer $0\le l\le\min(\mu,b-1)$ with
\[
 \boxed{\quad t\ge d(W)\ge (b-l)c+l(\rho+1).\quad}
\]
In particular a saving $\Delta=bc-t>0$ forces $c>\rho+1$ and $\mu\ge\Delta/(c-\rho-1)$. The use of the single-copy **AND** price here matters even for a reversible input program.

*Proof.* Before the first product outside $J$, the available space consists of a sum of independently generated local spaces. To see this, normalize each operand as a constant plus local functions $f_i,g_i$ vanishing at zero. For a product in $J$ the mixed rectangle differences give $f_i\otimes g_j=g_i\otimes f_j$ for $i\ne j$. If $f_i,g_i$ are independent for some $i$, both operands are local there up to constants. Otherwise each nonzero pair is $(a_i h_i,b_i h_i)$ for a nonzero bit pair $(a_i,b_i)$, and the equalities force all these pairs to coincide. The product is affine in $\sum_i h_i$ by Boolean idempotence and adds no direction. This proves the prefix assertion by induction. If there is no mixed product, each independent local product adds one dimension and dependent gates can be omitted. Projecting the outputs to their blocks gives $d(W)\ge bc$.

Otherwise let $q=fg$ be the first mixed product. Choose a block $j$ on which $f=f_j+u$ varies, including the constant in $u$. The other-block sum $u$ is available from the local prefix on the remaining blocks. Choose two fixed words $p_0,p_1$ with $f_j(p_e)=e$. Substitute $X_j=p_{u}$, leaving all other inputs free. This substitution $T$ is linear **on signals**, preserves products and takes $J$ into the corresponding $J'$ because any function of $p_u$ is affine in the one bit $u$. It kills $q$.

The image $TW$ is achievable by a program on the remaining inputs. Replay their local prefix first. Every discarded local input and local prefix signal is now affine in the available $u$, so the suffix can be replayed. This timing check is essential when $u$ is nonlinear. All remaining outputs are still prescribed. The mixed quotient loses at least one dimension, witnessed by $q$.

If the discarded block has $n_0$ bits, take those inputs and $\rho$ of its outputs independent modulo affine. Subtract from each its substituted value, a constant plus a multiple of $u$ already in $W$. These $n_0+\rho$ kernel elements are independent by restriction to the discarded block. They are in $J$, so $q$ supplies one more. Rank-nullity, subtracting the $n_0$ lost affine dimensions, gives $d(W)\ge d(TW)+\rho+1$. Repeat until no mixed product remains. Each step consumes a historical direction and removes one block. This proves the bound.

**Consequences.** If the output rank modulo quadratics is $r_3>0$, then $c\ge r_3+1$ by the first non-affine product being quadratic, and $\rho\ge r_3$. Hence joint cost is at least $b(r_3+1)$, with arbitrary slack, depth and cancellation allowed. Track 84 §7 supplies $(r_3,c)=(4,5),(5,6),(3,4)$ for GF(16) inversion, inverse $\chi_5$ and the **two-pass** $H_3$. Concatenation now gives equality for every $b$. No cubic assumption on $H_3$ is needed. This concerns fixed maps. A section allowed to choose preimages jointly across blocks need not have such outputs.

**Independent check of the rank bound.** Even for unequal blocks with positive ranks $r_j$ modulo quadratics, $d(W)\ge\sum_j(r_j+1)$. Take the first non-affine product, necessarily quadratic. Pick one input bit in one factor, fix the rest of its block $j$ to zero, and solve for that bit affinely in the other blocks to kill the factor. All of block $j$'s outputs now become affine because at most one bit varies. Restriction costs at least $r_j+1$ dimensions modulo affine. Indeed the $r_j$ selected outputs were independent modulo quadratics and the killed product was non-affine quadratic. All remaining inputs are free and the restricted program starts from affine signals. Induct. This check avoids every structural assumption about mixed products.

**Try recycling anyway.** For $b\ge2$ run cyclically over adjacent blocks. In block $i$ form clean scratch $a=x_0x_1$, let $z=x_2$, and borrow $u=y_0,v=y_1$ as unchanged controls from the next block. XOR into the local target, in order,
\[
 (a+u)(z+v),\qquad av,\qquad u(z+v).
\]
Their sum is $az$. Undo the scratch. Each control sum can be formed and restored by CNOT. This is exactly $5b$ Toffolis (and $6b$ CNOTs using the scratch and $z$ for sums), peak mixed dimension one, history $2b$ from the independent pairs $av,uz$. It loses to $3b$ clean Toffolis by separate compute, toggle and undo. The literal first mixed product permits the substitution $y_0=x_0x_1,\ y_1=0$.

Peak stock can thus be recycled indefinitely. Repeated uses of a fixed mixed direction need not each consume a new one. **A linear net AND saving requires linear historical dimension** for fixed $F$. This does not rule out savings with linear history and bounded peak, or savings relative to a larger clean single-copy price. Sublinear total cost for any fixed nonlinear $F$ is impossible already by $b\rho$.

## Evidence, limits and exit audit

Run `nice -n 10 taskset -c 4 python3 -W error -B probe_leap16a.py` in this directory. On $N=9$ the gate simulator gives $363+180=543$ XOR plus AND gates on $B_2$ (172 assignments), $459+198=657$ on $B_3$ (988 assignments), and verifies the spatial identity on all 262,144 assignments. It checks the two outside failures, mask matrices through 32 slots, all 65,536 masks on a 16-site rank network, small peeling and collision instances, translated spectrum recovery, and the nonlinear deletion example. Only the bit-table circuit counts gates. The asymptotic bounds and all-copy statement come from the proofs.

Local inputs were 11C-2A in `EUCLIDEAN_BOOLEAN_PROOFS_11C.md` and Experiment 5 at `b46d1b5`, 13B-2C and [Track 84 §§3,7](../../frontier_tracks/track84_alien13b_reversibility_2x_bijection_and_nonsharing/PROOF_DRAFT.md) at `aa090dd`. The latter corrects the cubic-section description. No external Fourier lower or upper bound is assumed.

1. **Family unchanged.** Same $2N$-bit transform, charged XOR and AND. Free affine wiring is confined to the separate copy argument.
2. **Acceptance unchanged.** Both ball problems are solved by constructions, with an additional common program for the stated mixed bases. There is no full-domain linear-size conclusion. The all-copy conclusion is for total maps, including the corrected two-pass example.
3. **Budget audited.** Linear for fixed radius, sub-$N\log N$ for subpolynomial radius, open linear threshold. The dense second-basis and packing stages include control costs. Only the sharper linear routing estimate uses offline graph search. The explicit rank network gives the same overall big O. The copy inequality counts history and total products, with a separate peak-one test. It does not identify clean cost with AND cost.
4. **Adversaries retained.** The rectangle collision defeats a projection-only decoder. The planted repair uses the original bits, the suffix circuit sums collisions, and deletion handles arbitrary earlier local nonlinear work. No assumption of a fresh direction at every syntactic fusion was made.
