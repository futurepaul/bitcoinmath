# Seam 65F · Sample the exceptional lists a second time

Stage 1 paper proofs for review on `d52e75a`. [Standalone replay](probe_seam65f.py).
Logs are binary except for $\ln$. Write $N=2^k$. All statements concern sufficiently large $k$.

**Universal composition.** For a uniformly random Boolean table $g$ on $k$ bits, with probability $1-o(1)$ simultaneously for **every** $m\ge1$, every deterministic $U_m\diamond{\rm KW}_g$ protocol with $T$ raw disagreement leaves satisfies
$$
                 \log T\ \ge\ m+\frac{6521}{10000}k-O(\sqrt k).                 \tag{1}
$$
No row-read hypothesis is imposed. The improvement over [64F](../seam_64f_moonshot_multituple_past_06226_and_unrestricted_b2/SEAM_REPORT.md) is more than $0.00947k$ in the leading term. First keep a Cartesian product of small **sample-position** lists through the centered bound. Thin these lists before contracting the expensive singleton signs. In the resulting second moment, coincidence of two *draws* can be charged independently at each slot. Distinct draws allow a smaller dictionary on the remaining singleton signs. Group the active cells to encode the anchor labels. This last cost is paid once, so the proof switches estimates according to how many lists qualify.

**Full binary basis.** For an explicit selector on $\Theta(N)$ bits, every formula of size at most $N^2 2^{\sqrt k}$ has a cut with exact joint recovery and negligible prediction advantage from
$$
 t=\left\lfloor\frac{\sqrt5-1}{2}\sqrt k-10\lceil k^{1/4}\rceil\right\rfloor          \tag{2}
$$
adaptive answer probes, even with **any $o(N)$ payload bits** interleaved with the permitted public disclosures. On 64F's original cut the corresponding leading constant is $1/2$. There is also a three-probe result at $N^{9/4}/k^5$. The new public information includes an entire switchable record and linear observations of both records, using [64X, Loops 5–6](../seam_64x_moonshot_unrestricted_ac0p_and_formula_isolation/SEAM_REPORT.md). The entropy and sampling improvements apply to 64F's selector under its coordinate disclosures as well.

This is a necessary condition on **unrestricted** formulas. Loop 6 gives an obstruction to concluding a size bound from privacy and recovery alone. I do not obtain an unrestricted explicit $\omega(n^2/\log n)$ lower bound or $2k/3$. These are proposals for independent audit, without a formalization or priority claim.

## Loop 1 · Where the old converse binds

Put $v=6521/10000$, $\gamma=2v-1$, $p=\lfloor\sqrt k\rfloor$,
$$
 s=2^{\lfloor vk\rfloor-128p},\qquad H=2^{\lfloor\gamma k\rfloor},
 \qquad D=N/2,\qquad q=64(p+1)k.
$$
Use the reductions of [56F, Loops 1–4](../seam_56f_beyond_halfk_universal_comp_and_unrestricted_b2_formulas/SEAM_REPORT.md), [58F, Loops 1–3](../seam_58f_beyond_three_fifths_universal_comp_and_unrestricted_b2/SEAM_REPORT.md) and 64F, Loops 1–2. Here are the precise inputs and uniformities.

* In the universal game, rejection is allowed for equal vectors of labels. Prune empty rectangles. Each disagreement rectangle supplies a literal true on Alice's side and false on Bob's. Each reject rectangle has one common name $j$ and supplies the positive payload bit $P_j$. Use OR at Alice's splits and AND at Bob's. For every payload the resulting subformula dominates the named bit on Alice's side and is dominated by it on Bob's, by induction. Equal inputs at the root give $P_{g^m(X)}$ with $T$ address leaves.
* Cut as in 56F into at most $\max(1,12T/s)$ connected pieces with at most two child holes and at most $s$ address leaves each. At each address some constant filling gives a projection to the requested bit on the **whole** payload cube. Indeed, tie that bit across pieces and privatize all others by piece. Monotonicity sandwiches each root output between the two coherent extremes, both correct. At a deepest piece whose two attainable output sets are disjoint, each child can be fixed to a common attainable value by independence of the private coordinates. This gives the projection.
* In one such clipping, contract onto the $w$ address leaves. The two endpoint images of each unary chain give at most $4w$ payload bits determining all responses, so at most $4w$ independent projections occur for $w>0$, and at most one for $w=0$. Test $q$ payloads. Use disjoint cells $f_j$ of equality to distinct columns of the realized projections. The columns can ensure that varying any $\le p$ rows of total weight $w$ meets at most $64\max(1,w)$ cells, even for unrealized projections on this slice. In the random-column proof guess the contracted tests in $8qw$ bits and $64w$ indices and witnesses in $(p+1)k$ bits each, against $q$ independent bits per hit. Sum over $w$ and exclude aliases. All used rows are named locally by first occurrence.
* On a fixed domain of $D$ words let $U$ be uniform and $g$ a uniform balanced sign table. The law at labels $z_i$ has independent row densities $1+z_i g$. Choose maximizing labels $z(j)$ separately for each cell. Write $h_i$ for row multiplicity. First replace rows $h_i>H$ by uniform ones. For clarity the event transfer imported from 56F (4) on $n$ rows at integer moment $p$ gives
$$
 \max_z\Pr_z(E)\le [2\exp(a_0^2/(2D)+2R_0a_0/D)]^{1/p}\Pr_U(E)^{1-1/p},
 \qquad a_0=(2^p-p-1)n,                                                    \tag{3}
$$
outside fewer than $2^{D-R_0}$ balanced tables per fixed event. It follows by a replica moment of the average density over any putative family of violators and the two-table noise bound there. Here $n\le s/H$, $a_0^2=o(D)$, $R_0=\lfloor D/a_0\rfloor\gg sk^C$ for every fixed $C$. Skip zero rows. Thus all simplified tests on fixed light sections are covered. Splitting at mass $N^{-4}$ and integrating separately against each light law gives, with $P_j(t)$ using uniform heavy and light densities $\rho_i=1+t z_i(j)g$,
$$
 \mathcal K=\sum_j\max_z\Pr_z(f_j)\le 2^{O(\sqrt k)}\sum_jP_j(1)+4sN^{-3}.             \tag{4}
$$

Condition on the common heavy values. Taylor expand the sum at zero through order $p-1$ with integral remainder of order $p$. The constant term is at most one. The order-$a$ derivative sums over ordered distinct light rows $I$ the expectations
$$
 \mathbb E_{X,Y}\prod_{i\in I}g(Y_i)\sum_j\left(\prod_{i\in I}z_i(j)\right)
                                    \Delta_I f_j(X;Y),                       \tag{5}
$$
where $Y$ are independent uniform alternatives and differences take replacement minus base. Balance kills all missing alternatives. At zero the $X$ law is common. In the remainder use one cell at a time with its own product base at $0\le t<1$.

Partition alternatives by word equality into $u$ singletons, $\ell$ pairs and $b$ positions in $e$ larger blocks, $a=u+2\ell+b$, $3e\le b$. Pay $D^{-\ell-b+e}$ for independent uniform block words with mutual distinctness imposed. Expand larger differences and fix those indices and corners at cost at most $2^b s^b$. Mark one index per pair as copy and the other as anchor. Put $J$ for singleton positions and $L$ for singletons and copies. For fixed indices in $L$, let
$$
 F_j(X;y)=\sigma_j\mathbb E_{Y_J}{\bf1}_{\rm distinct}
       \prod_{i\in J} g(Y_i)\,\Delta_L f_j(X;Y_J,y).
$$
Here $y$ lists the copy alternatives, and $\sigma_j$ includes all fixed signs except anchor labels. Exclusions include fixed larger words. For each available anchor row put $Z_i=\operatorname{diag}_j z_i(j)$ and $M_i=\delta_{X_i}/\rho_i(X_i)-U$. At zero $\rho_i=1$. As in 64F (7), before the partition weight the signed anchor sum is
$$
 \mathbb E_X {\bf1}^{\mathsf T}\sum_{\text{ordered distinct }i_1,\ldots,i_\ell}
                          \prod_h Z_{i_h}M_{i_h}^{(h)} F(X;\cdot).             \tag{6}
$$
At a replaced anchor delete its old base and use the common uniform word as its new base, dividing by its density. The copy uses that word. The unchanged term subtracts the uniform copy mean. Injectivity makes the changes simultaneous and leaves one common function $F$ for all assignments. Color available **indices** independently into $\ell$ colors. Multiply the average product of the color sums $\mathcal T_h=\sum_{i\ {\rm color}\ h}Z_i M_i^{(h)}$ by $\ell^\ell$ to get (6). Empty products have value one.

**Hostile check.** The obstruction in 64F is the exceptional bound $H T_H$ on an already contracted section, with $T_w$ the mean on the $w$ largest distinct words. At nominal $s=N^v$ use four times the exponent, $c_0=4-5v$, $b_0=8-12v$. A law of free thresholds $x\in[0,\gamma]$ with CDF $F_0$ needs
$$
 (c_0+3d)F_0(d)-\int_0^d F_0\le b_0+4d\quad(d<\gamma),\qquad
                         \mathbb E x\le 2-3v .
$$
The first condition comes from right limits at copy weights $N^d$. Saturating gives $F_*=2-2v/[c_0^{1/3}(c_0+3d)^{2/3}]$. For $G_0=\int_0^d(F_0-F_*)$, the derivative of $G_0/(c_0+3d)^{1/3}$ is nonpositive almost everywhere. Thus even a cap atom cannot make the mean small enough once $F_*(\gamma)<1$. Equality gives $(4-5v)(1+v)^2=8v^3$ between $0.64262964$ and $0.64262965$. The regular price has slack $4-6v$ relative to the singleton. The next two loops change the exceptional estimate itself.

## Loop 2 · Keep the sampled lists rectangular

Use $\lesssim$ for $k^{O(1)}$ per position. We give some details about the order of conditioning because a nested sequence of top means need not admit the compression in Loop 3.

**One step.** Conditional on everything except the samples of one color, consider deterministic Hilbert vectors $b_i(y)$ with $\|b_i(y)\|\le b(y)$, $i$ in this color. Put $M=\sum_i\delta_{X_i}$ for the positive sample measure. Except with probability $\exp(-k^{C+5}H)$, for any required fixed constant $C$, we have
$$
 \left\|\sum_i\big(b_i(X_i)/\rho_i(X_i)-U b_i\big)\right\|
 \lesssim (1-t)^{-1}
 \left(\sqrt{sH\,U b^2}+
       \max_{|S|\le H}\left\|\sum_{i\in S} b_i(X_i)/\rho'_i\right\|\right),    \tag{7}
$$
where $\rho'_i=\rho_i(X_i)/(1-t)\ge1$ and $S$ is a set of sample positions. For the actual tensor iteration one may use the finer regular term $\sqrt{H\sum_i U\|b_i\|^2}$ in (7). Here is the proof for that version. Set $V_0=\sum_i U\|b_i\|^2$. If zero the assertion is immediate. Delete separately at each $i$ the words with $\|b_i(y)\|>\sqrt{V_0/H}$. The subtracted means there cost at most $\sqrt{HV_0}$, and the expected number of deleted hits is at most $2H$. The exponential moment at one bounds their count by $k^{C+8}H$ with the required tail. Break these positions into groups of at most $H$, paying the polynomial factor by triangle inequality.

On the residual, multiply by $1-t$. The centered summands have norm at most $K=2\sqrt{V_0/H}$ and summed second moment at most $V_0$ since one factor of the density cancels. The following elementary Hilbert tail suffices. For independent centered vectors $Y_i$ with these bounds and $Q\ge2$, the sum of squared norms is at most $2V_0+QK^2$ except with probability $e^{-Q}$ by the exponential chord on $[0,1]$. Apply this also to an independent copy. Conditional on the two sequences, attach independent signs to the differences. Their signed sum has expected norm at most the square root of the sum $L$ of squared difference norms. Changing sign $i$ changes the norm by at most $2\|Y_i-Y_i'\|$. Revealing signs successively gives upper tail $e^{-Q}$ at $\sqrt L+\sqrt{2QL}$ by the two-point exponential bound $\cosh u\le e^{u^2/2}$ on the martingale differences. Unconditionally the signed differences have the original difference law. The independent copy has norm of its sum at most $2\sqrt{V_0}$ with probability at least $3/4$ by its second moment. Thus the original tail at $O(\sqrt{QV_0}+QK)$ is at most $4e^{-Q}$. Take $Q=k^{C+8}H$. This proves (7) without a dimension factor.

**Iteration.** Fix the sign table, labels, tree, coloring, marked positions and law. As $X$ ranges, the whole vector kernel $F$ lies in a deterministic list of size $\le2^{k^C H}$ by retaining the marked rows of total weight $\le pH$ in the $q$ tests, their bases and exclusions, the active columns with indices and the fixed signs. There are $\le k^{O(1)}H$ active components. The array $Z_i$ is fixed outside the list. At the outermost sum use (7) on the scalar obtained by first applying all remaining operators to a fixed list member, then the current diagonal and the final sum over components. Condition on the other color pools. For a regular choice retain the normalized Hilbert coordinates $(i,y)$ with measure $s^{-1}$ times counting measure on current indices times $U$ on words, extracting $\sqrt{sH}$. For a sparse choice retain a sum at the actual words with coefficients $1/\rho'_i$ over a list $S$ of size $\le H$. In both cases the diagonal signs remain inside. The regular measure has total mass at most one.

For the next sum, condition afresh on all pools except its own. Earlier regular coordinates are deterministic. Earlier sparse index sets can be enumerated in $O(pkH)$ bits, with their word values fixed by the conditioned pools. Union over them, the original list, and the choices of regular or sparse. No success event is conditioned on. The remaining norm is Hilbert, so the same proof applies. Thus outside probability $e^{-k^4}$ the final bound is a sum over branches, extracting $(1-t)^{-\ell}$, with an outer RMS over regular slots and an inner sum over a **product** $\prod S_h$ on sparse slots. The supremum over the lists is outside this RMS. Bin all copies by $w_i=2^{\lfloor\log h_i\rfloor}=N^{d_i}$, $0\le d_i\le\gamma$. All subsequent choices of method depend only on the branch and bins. The actual lists may depend on every sample.

**Attack.** Replacing (7) by a scalar bound at each regular coordinate separately could select a different sparse list for every value of that coordinate. Repeating this at sparse coordinates could require $H^\ell$ entries. The conditional union above is over products of lists, with the polynomial excess in the deleted count paid **before** enumerating a list for the next step. No increasing tower of polynomial factors is required. At a failed base event a bound $s^{O(p)}2^{O(p^2+p\log k)}(1-t)^{-\ell}$ covers even the outside sums.

## Loop 3 · Thin before the high singleton signs

Write $B_L=\sum_j|\Delta_L f_j|$. We prove a common bound for the squared norm remaining after Loop 2, with the extracted factors there still outside. In the plain method take $y_*=\gamma$, $z=0$. Otherwise take $y_*\in\{0.235,0.28\}$ and $z=\gamma-y_*$. Only **sparse** slots with $d_i\le y_*$ are called eligible. Let $\lambda_i=y_*$ there, $\lambda_i=\gamma$ on other sparse slots. In the plain method all $\lambda_i=\gamma$. With $U_i$ on copy alternatives, $M^{[i]}$ the positive sample measure for its color, and $U_J$ on singleton alternatives, the bound is
$$
  2^{O(a^2)}k^{O(a)} N^{2z}
  \left(\prod_{j\in J} \frac{h_j}{D}\right)
  \left(\prod_{\rm regular} U_i\right)
  \prod_{\rm sparse}\big(sH U_i+N^{\lambda_i}M^{[i]}\big)\,
                           U_J B_L^2.                                      \tag{8}
$$
Negligible errors below can be added separately. All displayed products of measures act in distinct coordinates.

### Encoding the selected sums

Color words independently into $u$ classes and require singleton $j$ to use its own class. Average with multiplier $u^u$ for distinctness, keeping all other exclusions. For no singletons skip coloring. Work first at fixed colors. The sign lemma of 58F (3) in the form used here is elementary. Integrate slots by increasing $h_j$. Given previous color signs and a fixed dictionary of at most $2^{2^a k^C h_j}$ real one-word sections, the contraction by $g/D$ on the current class costs at most
$$
                 2^{a/2} k^{C+4}\sqrt{h_j/D}
$$
times uniform RMS, simultaneously, by the independent-sign exponential moment. This is before conditioning on balance. Later arguments may be fixed arbitrarily if the dictionary includes all choices. Iterate the inequalities inside the squares. For the usual application encode all corners on later fixed rows, the earlier and current rows in the tests (at most $p h_j$ leaves before testing), bases, active columns and arbitrary component signs on those slices. This also bounds the sum of absolute values over any subcollection of the active cells, by choosing the signs and permitting zero. At most $2^a$ later corners suffice.

In the plain method apply this to $F$ at each fixed $y$ and use Cauchy on each sparse list, at cost $H M^{[i]}$ in the square. This proves (8) in this case. In the other methods fix the regular coordinates and the ineligible sparse coordinates, using the same Cauchy on the latter. Split the active cells into groups of at most $\lfloor N^{y_*-z}\rfloor$. There are at most $k^{O(1)}N^{2z}$ groups since $y_*+z=\gamma$. Cauchy on the group sum pays this number **once in the square**.

In each eligible slot with nonempty list of length $m_i\le H$, replace the sum by $m_i$ times the empirical mean of $b_*=\lceil N^z\rceil$ independent uniform draws from that list, with replacement. Make the draws independent across slots. The original signed sum is their expectation. By Jensen it suffices to bound the expected square of the new sum. At zero the per-entry coefficients are signs for each cell. In the one-cell remainder the extra scalars $1/\rho'_i$ can be replaced by random signs having those means, sampled independently per original list position and slot before thinning. Jensen allows this enlargement, and repeated draws keep the same sign.

Call singletons with $h_j>N^{y_*}$ high. First apply the preceding sign lemma **only to high singletons**, with the low singleton signs provisionally fixed and already integrated inside. At a high step encode the usual corners, retaining also all low singletons and eligible copies, of weight $O(p h_j)$. Encode the group indices, all drawn word lists, and all diagonal signs on the group for each draw. This additional length is at most
$$
       k^{O(1)}\big(N^{y_*-z}+N^z+N^z N^{y_*-z}\big)
                             \le k^{O(1)} h_j.
$$
The combined coefficient from fixed regular, ineligible and larger slots is just one more sign per cell. List lengths and fixed exclusions fit. This explains why the integral over the low singleton signs can be inside the contraction without encumbering their later, smaller dictionary. One may enumerate arbitrary legal descriptions and coefficient bits before seeing the current sign class, even when the actual choices depend on it.

To make the order of estimates explicit, write $J_-,J_+$ for the low and high singletons. For a group $G'$ and fixed draw lists, write $L_j(Y_+,y)$ for the low signed integral of the cell difference including the exclusions. Let $\omega_{j,\nu}$ be the fixed coefficient on cell $j$ and multi-index of draws $\nu$, factored over slots as just described. Write $y_\nu$ for the tuple of words at those draws. The high sign estimate on the group's thinned sum has squared right hand side, up to the indicated polynomial and $2^{a|J_+|}$ factors,
$$
 \prod_{i\in J_+}\frac{h_i}{D}\cdot
 U_{J_+}\left|\left(\prod_{\rm eligible}m_i\right)
       \mathbb E_\nu\sum_{j\in G'}\omega_{j,\nu} L_j(Y_+,y_\nu)\right|^2 .
$$
Here $\nu$ is uniform on the Cartesian product of draw indices. Its average is inside the square. Taking absolute values separately at individual draw tuples before the high contraction would forfeit the saving. This estimate also holds with no high singleton by identity.

### Independent repetitions and the positive estimate

Fix the high singleton alternatives now inside the RMS. Let $b=\sum_{j\in G'}|L_j|$ be the sum of absolute low-singleton contractions in the group as a function of the eligible alternatives, including the differences and exclusions. For two copies of the thinned sum, take absolute values of the two integrands. Per slot, two draws in its empirical square use the same draw index with probability $1/b_*$. Otherwise the two entries are independent even though the words may coincide. Consequently each diagonal contributes one list summation on the shared coordinate with coefficient $m_i/b_*\le N^{y_*}$, and each off-diagonal contributes two independent list summations with coefficient $\le1$. More explicitly, for a diagonal set $K$ this gives at most
$$
 \left(\prod_{i\in K} N^{y_*}\sum_{r\in S_i}\right)
      \left(\sum_{(r_i)_{i\notin K}\in\prod_{i\notin K}S_i}
                            b((X_{r_i})_i)\right)^2.                       \tag{9}
$$
The indices here range only over eligible slots. Empty lists give a zero term. The probability of a repeated index refers to a repeat among the positions $1,\ldots,b_*$ in the thinned list. This is where selecting a product was essential.

Each off-diagonal sum obeys the following bound on its current nonnegative section $b'$.
$$
  \left(\sum_{r\in S_i} b'(X_r)\right)^2
       \lesssim 2^a\big(sH U_i+N^{y_*} M^{[i]}\big)(b')^2.                  \tag{10}
$$
Indeed for any dictionary with descriptions of length $2^a k^C W_0$, every upper level set $V$ obeys
$$
 M^{[i]}(V)\le 4s U(V)+2^a k^{C+6} W_0
$$
outside probability $e^{-k^4}$ by the exponential moment at one (densities at most two) and the union over descriptions and at most $D+1$ levels. With $W_0=N^{y_*}$ delete the largest $\lceil2^a k^{C+6}W_0\rceil$ sampled positions globally, using all if fewer. The residual sum of squares is at most $4s U_i(b')^2$ by levels. Cauchy on at most $H$ retained positions and separately on the deleted positions gives (10).

For the iteration use the following recursion. For positive $b$, a pointwise upper bound on the inner sum is $\sqrt{L_i b^2}$ with $L_i$ the positive measure on the right of (10). For the next sum apply (10) to the section $\sqrt{L_i b^2}$ itself. Continue with accumulated measures under the square root. Earlier pools in these measures are conditioned on for the current estimate. The dictionary retains all eligible copies and low singletons at once, with fixed high corners, group membership on active columns and exclusions. Its length is $2^a k^{O(1)}N^{y_*}$. Earlier measures use the conditioned pools, with no need to encode their lists. Diagonal slots can stay fixed until the end. Enlarge their sums to the full sample measures.

Apply the low singleton sign bounds pointwise at the remaining fixed alternatives, enumerating the signs on the active components of each corner. After squaring, sum the group bounds using $\sum_G(\sum_{j\in G}|\Delta_L f_j|)^2\le B_L^2$. Drop exclusions. This proves (8). For fixed colors sign failures have probability $\le e^{-k^4}$ with constants increased as needed. Conditioning on balance costs at most $D+1$. Markov over colors leaves a bad fraction at most $N^{-100p}$ simultaneously for the required orders and splits on a $1-o(1)$ set of tables. For fixed such table average over the colors, integrating the base failures per coloring. The original kernels are bounded by $2^a$ in cell norm, and before the likelihood powers all crude losses are $s^{O(p)}2^{O(p^2+p\log k)}$ (directly $s^{a+1}2^{O(a\log k)}$ on the original colored sum). No union over base-selected trees is used in the empirical estimates.

**Final revaluation.** In (8) price each remaining $M^{[i]}$ on $B_L^2$ by
$$
           M^{[i]}\ \lesssim\ sU_i +2^a w_i T_{w_i} .                      \tag{11}
$$
This means a pointwise inequality for the specified sections. Apply in increasing $w_i$, with all singleton alternatives fixed. The same level proof uses $W_0=w_i$, retaining only the earlier and current varying copies on up to $2^a$ corners. Earlier $T_w$ operations are deterministic. Maximal word multiplicity is at most $k^5$ outside probability $D(2s/D)^{k^5}$, so deleted positions cost at most $k^{O(1)}2^a w_i T_{w_i}$ by charging values beyond the first $w_i$ words at their mean. Uniform averages can be held fixed and integrated outside. Monotonicity and subadditivity of the top sums permit the expansion. The uniform branch is bounded by $sH U_i$ in the square.

**Attack.** The diagonal in (9) is determined by the draw index. Distinct draw indices can return the same word. Omitting it would allow a point mass to lose the factor $m_i/b_*$. Encoding independent cell signs for an unthinned $H$-list would exceed the high singleton allowance. Also the low singleton inequality must hold at each fixed alternative, since moving a top mean past an average in the decreasing direction need not give an upper bound.

## Loop 4 · A finite certificate with an unbounded-order tail

At the end of Loop 2 count sparse slots in each weight interval. Use the **first** method if at least three have $d_i\le A=0.235$. Otherwise use the **second** if at least three have $d_i\le B=0.28$. Use the plain method otherwise. The first two methods use $y_*=A,B$ respectively. In particular the eligible exceptions form an initial segment of the sorted exceptional bins. Make this decision **before** (11). A sparse slot can subsequently become regular, in which case it gets no saving.

Use the free-row energy bound of [63F (8)](../seam_63f_third_repricing_past_062246_and_unrestricted_b2/SEAM_REPORT.md) at zero degree toll. For at most $p$ free rows of total weight $\le2pN^x$ and independent fresh copies on retained rows,
$$
 \sum_{I:\,|I|=n}^{\rm ordered,\ distinct}
   \mathbb E\sup_{\rm free}\left(\sum_j|\Delta_I f_j|\right)^2
                    \lesssim(\sqrt{sN^x})^n.                               \tag{12}
$$
Other rows may be fixed. To recall the argument, contract the tests onto the free leaves, recording both endpoint images on each chain. The $k^{O(1)}N^x$ recorded bits have total De Morgan cost $O(qs)$ because the side trees are disjoint within a test. Without free leaves record the test outputs. Any nonzero difference at any free setting implies nonzero signed corner multiplicities of the record. The mean squared difference of a random parity sign of this record is the sum of squares of these integer multiplicities. Each parity has a bounded polynomial approximant of degree $k^{O(1)}\sqrt{sN^x}$ to error $N^{-90p}$ by multiplying the 56F Loop 1 sign approximants and using Cauchy on the degrees. Under product inputs the energy of a fresh difference is $2^n$ times the squared orthogonal mass on supports containing $I$. Count tuples below the degree by its $n$th power and bound the tail by the squared approximation error times $2^n s^n$. The trivial squared bound $4^n$ on the difference cube finishes (12).

For $x\in[0,\gamma]$, a slot taking the top term in (11) is an exception. When $d\le x$ expand that copy difference, fix its index and base first and use a supremum over its alternative. For $d>x$ retain the copy difference and use $wT_w\le D U$. Push suprema inside averages for an upper bound. These operations apply to any nesting. Sum the remaining tuples and integrate their bases by Cauchy. In the count square singletons have total weight $\sum h_i\le s$ per slot and retained copies have at most $sN^{-d}$ choices each. In the energy square use (12), then integrate the previously fixed bases. Dropping restrictions on retained tuples is now allowed because no sample measures remain. With the likelihood factors accounted for below, a singleton costs $\sqrt{s/D}(sN^x)^{1/4}$ and a regular pair costs $D^{-1}\sqrt{sH}\sqrt{sN^{-d}}(sN^x)^{1/4}$. A low exception costs $D^{-1}\sqrt{N^\lambda w}\,sN^{-d}$ and a high one costs $D^{-1}\sqrt{N^\lambda D}\sqrt{sN^{-d}}(sN^x)^{1/4}$.

Write $r=2-3v$, $c=2-v$, $b_0'=6-8v$. At nominal $s=N^v$ the fourfold prices are
$$
\begin{array}{c|l}
 U & -r+x\\
 R(d)& -3r+x-2d\\
 E(d)&-b_0'-2d+{\bf1}_{x<d}(c+x)-2z\,{\bf1}_{\rm eligible}.
\end{array}                                                                 \tag{13}
$$
Add $4z$ once for the groups in (8). Larger blocks cost $4b(v-1)+4e\le0$. The indicator is strict. Even the plain low price now uses $\sqrt{Hw}$ because (7) kept actual samples. All thresholds now bound the same positive branch.

### Short lists by integer counts

Let $L$ denote the **number** of exceptions here, $M=u+\#R+L$, and $d_1\le\cdots\le d_L$ their bins. Use $j$ eligible exceptions in a compression method. At least $(3-j)_+$ regular pairs must then have come from eligible lists. In the second method $d_i>A$ for $i>2$, and in the plain method $d_i>B$ there. Write $a_i$ for this lower bound or zero, using weak inequalities to relax strict ones.

If $L=0$, take $x=0$. In a compression method $4z<9r$ covers three regulars. Otherwise set
$$
 q_0=\min\big(\{0\}\cup\{(M-i)d_i-ci:1\le i\le L\}\big).
$$
Testing zero and each $d_i$ in (13) gives an upper bound on the minimum total price
$$
 -Mr+2\gamma L+q_0-2\sum_i d_i
                 +4z-2zj-2r(3-j)_+.                                       \tag{14}
$$
In the plain method omit the last three terms. At zero the formula can overcount high charges for zero bins and at a repeated threshold it can overcount for subsequent equal bins. Both directions are safe. For $M<3L$, use $q_0\le(M-L)\gamma-cL$ and $M\le3L-1$. The bound is at most $(4\gamma-c-3r)L-(\gamma-r)+4(\gamma-A)<0$. For $M\ge21L$, use $q_0\le0$, $21r>2\gamma+4(\gamma-A)$.

For $3L\le M<21L$, lower bound $d_i$ by
$$
 d_i'(q)=\max\{a_i,(ci+q)/(M-i),\ y_*{\bf1}_{i>j}\}
$$
at $q=q_0$, omitting the last entry for plain. The function $q-2\sum_i d_i'(q)$ is nondecreasing as $2\sum_i1/(M-i)\le 2L/(M-L)\le1$. Hence replace $q_0$ by $\min(0,(M-L)\gamma-cL)$ throughout. No eligibility upper bounds need checking in this relaxation. For $1\le L\le41$ the maxima in **ticks of $10^{-4}$** are

|method|scores|maximum|$(L,M,j)$|
|---|---:|---:|---|
|first|444276|$-48997/3045$|$(5,30,3)$|
|second|444276|$-139022/969$|$(3,20,3)$|
|plain|15498|$-11527/68$|$(3,18,0)$|

These finite inequalities can be reproduced by the following exact loop. Multiply all prices and bin bounds by $10000$ and then clear denominators by $\operatorname{lcm}(M-L,\ldots,M-1)$. Start with $j=0$ and every slot dear. At step $j$ write $h_j=\max(a_j,(cj+q)/(M-j))$. Increment the score before the regular penalty by $2(y_*-h_j)_+-2z$, then subtract the updated penalty for this test only. The plain version uses one score per $(L,M)$.

### Long lists by one common law

Here and only here measure all parameters in ticks. Thus $G=3042$, $C=13479$, $R_0=437$, $D_0=7832$, $A_0=2350$, $B_0=2800$ stand for $\gamma,c,r,b_0',A,B$. Use $W=10^{10}$ units of probability. Starting at $f=m=0$, for each $i=0,\ldots,G-1$ set
$$
 n_i=\max\left(0,\min\left(W-f,\left\lfloor
 \frac{[D_0+2\min(i+G-A_0,\max(i,A_0))-90]W-C f-m}{C+i}
 \right\rfloor\right)\right),\quad (f,m)\gets(f+n_i,m+i n_i).
$$
Put the remainder at $G$. There are 2351 positive masses, $n_G=54831218$, and $R_0W-\sum i n_i=14133452021$.

Take $x$ according to this law and average log bounds. The singleton passes by the mean and the regular has extra slack $2R_0+2d$. For the first method exception the slack times $W$ at any $d$ is
$$
 [D_0+2d+2(G-A_0){\bf1}_{d\le A_0}]W-C f-m,                               \tag{15}
$$
where $f,m$ are the mass and moment strictly below $d$. At a right limit include the mass at $d$ and drop eligibility there if $d=A_0$. The minimum is at least $90W$. The scan uses all ties and both inward limits on the integer grid, 9127 tests. Between sites the slack slope is $2W$, also for regular, and zero for singleton. In the second and plain methods at most two exceptions lose the first-method discount, since at most two sparse slots had $d\le A$. Including the group cost, all three methods lose at most $4(2G-A_0-B_0)=3736$ ticks beyond the first-method per-slot prices. Already $42\cdot89>3736$.

For a separate exact CEGIS check, reserve 89 ticks per exception and maximize common residual slack $\tau$ by moving $b$ units of mass from the cap to zero. Start at $0\le\tau\le10$, $-n_0\le b\le n_G$. Each row is $W\tau+a b\le{\rm gap}$ after the reserve, with $a=-G$ on singleton and regular and $a=C$ on the exception whenever zero is in the prefix, zero otherwise. Gen-3 `peak.py` separates the exception at tick 59 from the right and the singleton. The optimum and nonzero multipliers in that order are
$$
 (\tau,b)=\left(\frac{73641599934409}{55070000000000},-\frac{1377817339}{5507}\right),
 \qquad \frac{507}{27535000000000},\quad \frac{4493}{55070000000000}.
$$
This optimizes the stated two-variable certificate. The unshifted law suffices. With thresholds fixed except for a moving cap, the formal tick loss rates on a fixed prefix are $3W+2n_G,9W+2n_G,(8-4{\bf1}_{d\le A_0})W-f$ respectively. The probe checks every rate directly from the unreduced costs. No continuation of a prefix through a jump is used.

### Integrate and unclip

For counts $u,R,h,l,b$ of singletons, regular pairs, high and low exceptions and larger positions, the coefficient of $\log_N s$ in the fourfold cost is $3u+5R+3h+4l+4b\ge a$. Thus the discount saves at least $32pa$ bits. The sign dictionary loss is at most $2^{au/2}$, (10) and (11) each lose at most $2^{a/2}$ per applicable slot after square root. Colorings, partitions, bins, floors and polynomial factors cost $2^{O(a\log k)}$. The $4s$ remainder cells fit when $a=p$. Each uniform retained replacement costs $(1-t)^{-1}$ inside the square to become an independent fresh base sample. Together with (7) the **exact charged power** is
$$
             R+h+l+(u+R+h)/2\le a .
$$
The Taylor weight $(1-t)^{p-1}/(p-1)!$ up to $1-N^{-4}$ therefore costs at most $4\ln N$. On the last interval integrate the original derivative crudely at cost at most $4s^{p+1}2^pN^{-4p}$. All positive orders sum to $o(1)$.

In particular, on one good table event the **uniform clipping bound** is
$$
 \sup_{\substack{\text{clippings with at most }s\text{ address leaves}\\
                  \text{all hole fillings and all local row names}}}
       \sum_j\max_z\Pr_z(f_j)\ \le\ 2^{O(\sqrt k)} .                         \tag{16}
$$
Use the good columns chosen for each clipping. This applies also to the projection events they cover. No union over $m$ is needed. For a uniform full name and independent rows on its fibers a clipping hits with probability at most $2^{-m}$ times (16). For $m\ge k/4$ the single-piece case is impossible and four fillings give $T\ge 2^m s/(48\cdot2^{O(\sqrt k)})$. For a full random table choose $D/2$ representatives of each sign without replacement. Both signs have enough words with high probability, and conditional on their union the signs are uniformly balanced by symmetry. Existence of a good such restriction suffices. For smaller $m$ use the payload returning the first label and fix all other rows on the full domain. Counting $2^{O(w\log k)}$ simplified formulas with $w$ leaves gives $T=\Omega(N/\log k)$ with high probability. This proves (1), also as a communication lower bound.

**Attack.** Charging the regular penalty for all three eligible slots after (11) would double count slots that stayed exceptional. Equation (14) charges only the necessary deficit. Choosing the method after seeing the expansion of (11) would compare different positive sums. The two original sparse counts determine it beforehand.

## Loop 5 · A switchable public record and regular advice fibers

### Transferring the two-generator construction

Use the binary spaces $\mathcal A,\mathcal B,\mathcal C$ of 64X (15)–(23) with length $n_0=\Theta(k^2)$, $\dim\mathcal A,\dim\mathcal B\ge\beta n_0$ and $d_{\min}(\mathcal C)\ge\Delta n_0$ for fixed positive constants. We need $\mathcal A*\mathcal B\subseteq\mathcal C$ for coordinatewise multiplication and the all-ones word in $\mathcal A$. To specify the import, use the alternating-word algebra on $x^2=y^2=0$ there and the three cyclic elementary matrix groups $U_i$. On every $gU_i$ the two factors depend on opposite letter coordinates, with even line sums over the subfield, while $\mathcal C$ requires even sums separately in each direction. Even line length gives constants. Thus $\mathcal B\subseteq\mathcal C$. The quotient construction of their (18)–(19) gives $\beta=3/(4q^3)$ in their notation. The rank-one nonzero Fourier modes give local correlation $q^{-1/2}$, and their (21)–(23) gives a positive distance since $q=s_{\rm field}^6$ and the local support fraction is at least $s_{\rm field}^{-2}$. We import those rate and distance proofs, without assuming local testability or a decoder. Use the first length with $\beta n_0\ge 2k^2$. The bounded length ratio of 64X (16) suffices. The constants are enormous but fixed. Enumerating the group by closure, listing the local checks and doing binary elimination takes polynomial time in $n_0$ (word length is $O(\log n_0)$ by the independent lengths in 64X). 

Choose $k^2$ independent sites $I$ of $\mathcal B$ and hence of $\mathcal C$. Let $\mathcal B_0,\mathcal C_0$ denote the subcodes zero on $I$. Choose $k^2$ rows $F$ of $\mathcal C$ restricting to the identity there. Use two length-$n_0$ raw parity vectors $U,V$, each coordinate a block of $w=\lfloor N/(2n_0)\rfloor$ bits. Reshape $X=FV$ into $k$ words of $k$ bits. The table $g$ and payload $P$ are both $N$-bit inputs. The explicit function is
$$
                        P_{c},\qquad c=g^k(X).                              \tag{17}
$$
$U$ is an auxiliary public-randomness record. It can be omitted as an input and supplied independently at no formula cost. No hardness is attributed to dummy coordinates. Equivalently use the two literal records $U,U+V$ as parity inputs, so that $V$ is their difference and both enter (17). We use this latter convention for counting leaves. Uniform independent records give uniform independent $U,V$.

Before the final address is given, permit all the following disclosures, in any order with adaptive choices based only on the transcript and public constants.

1. Give all $b\cdot U$ for $b\in\mathcal B_0$ and $h\cdot V$ for $h\in\mathcal C_0$.
2. Once, choose **any** $\alpha\in\mathcal A$ and reveal all of $U+\alpha*V$. This selects one of the two literal records at each site.
3. At fewer than $\Delta n_0$ sites, reveal both records, with repetitions allowed.
4. Interleave at most $a_0=o(N)$ binary answers depending only on the payload and the transcript so far. Query identities must be transcript-determined. Private decisions about which query to ask cannot convey additional information.

In fact the choice of switch can be postponed until all earlier answers are known. Fix coins and a transcript. Its input set is a rectangle in payload and address. To check uniformity of $X$, consider the subspace below of differences of compatible addresses.
$$
 dV\in\mathcal C_0^\perp,\qquad dV|_{\rm opened}=0,\qquad dU=\alpha*dV.
$$
Use $\alpha=0$ if no switch was used. The extra $U$ constraints hold since $\alpha*\mathcal B_0\subseteq\mathcal C_0$. If $F dV$ were not onto, a nonzero row combination of $F$ would lie in $\mathcal C_0$ plus a word supported on opened sites. Subtract the $\mathcal C_0$ part. This gives a nonzero word of $\mathcal C$ by the systematic sites, contradicting distance. Thus $X$ is uniform at every leaf and a uniform completion is an affine function of $X$ after fixing an independent kernel coordinate. Public transcripts may have been selected with knowledge of $g$. The product check is exactly what permits the switch on top of the two families of linear observations. Choosing both constant switches would reveal $V$. Opening the support of a word of $\mathcal C$ nonzero on $I$ likewise reveals a name-input parity given the $\mathcal C_0$ observations.

### A cut, and an entropy refinement before testing it

Fix a good balanced table (chosen below) and take any binary-basis formula of size $L_f$ for (17). Leave a least-used input per parity block and pin the others to zero. At most $L_f/w$ address occurrences remain. Cut at $S$ occurrences as in 64F (22), with all constant child fillings. The $J$ binary answers $W_j$ recover (17) exactly by bottom-up evaluation, and
$$
 J\le 4\max(1,12L_f/(wS)),\qquad
 \text{description per fixed-payload clipping}\ \le O(1+S\log k).           \tag{18}
$$
The latter bound follows by contracting onto the live occurrences, recording binary gates, unary chain maps and variable names among $2n_0$ possibilities. The cut is independent of the payload. Uniform $P,U,V$ are independent initially.

Let $T_0$ be the transcript above. Each address-only step leaves the conditional payload law unchanged by the rectangle property. Each binary payload step costs at most one bit in expected entropy. Thus $\mathbb E[N-H(P\mid T_0=\tau)]\le a_0$ with the true transcript probabilities. The following refinement is for the proof and can even be shown to the decoder. Write $\mu$ for a conditional payload law, and use the potential
$$
           D(\mu)=\sum_i H_\mu(P_i)-H_\mu(P)\ \ge0 .
$$
Its initial expectation is at most $a_0$. At any leaf, if some $t$-bit function $Z(P)$ has $\sum_i I_\mu(P_i;Z)>2t$, split on it. The expected potential drop is $\sum_i I_\mu(P_i;Z)-H_\mu(Z)>t$. These splits terminate since a nonconstant function strictly reduces finite support along every branch. The expected additional disclosure is at most $a_0$ bits. The choice of function uses the fiber alone, before seeing the residual address. At every terminal law $\mu$,
$$
 \sum_i I_\mu(P_i;Z)\le 2t\quad\text{for every $t$-bit function},\qquad
 \mathbb E_{\mu,i}|m_i|\le\sqrt{4(\ln 2)a_0/N},\quad
          m_i=\mathbb E_\mu(-1)^{P_i},                                    \tag{19}
$$
where $i$ is uniform and the second bound averages leaves. Indeed the expected joint entropy deficit is at most $2a_0$ and $1-H_2((1+x)/2)\ge x^2/(2\ln2)$ by two derivatives. The name is still uniform given each refined transcript and the separate kernel coordinate.

**Attack.** A fixed advice fiber could make many bits identical, so the first bound in (19) need not hold prior to refinement. Simply applying a per-set entropy bound of $a_0+t$ and then summing over probe sets would multiply the advice cost by the entire union. The potential pays for the extra splits once. Allowing advice chosen from the full residual address would reveal the target in a single bit.

## Loop 6 · Transfer rare paths at their own probability scale

After the preceding experiment give the decoder the whole address, hence the name, as well as all disclosures. Put $l=\lceil k^{1/4}\rceil$, $\eta=1/k$, $\theta=2^{-t}$. Fix a terminal law, kernel coordinate, set of at most $t$ answers $T$, address $X$ and name index $i$. For a transcript atom $u$ put
$$
 p_u=\Pr_\mu[W_T=u],\qquad
 d_u=\mathbb E_\mu\big[((-1)^{P_i}-m_i){\bf1}_{W_T=u}\big].
$$
A bad atom has $|d_u|>\eta(p_u+\theta)$. For fixed $X,T$ the number of indices with any atom satisfying even the half threshold is at most
$$
                           16t/(\eta^2\theta).                              \tag{20}
$$
In fact $\sum_{p_u>0} d_u^2/p_u\le 2\ln(2) I_\mu(P_i;W_T)$ by strong concavity of binary entropy in the sign mean, including deterministic priors by continuity. A half-threshold violation contributes more than $\eta^2\theta/4$. Use (19). The same $\mu$ works for every set and address.

**A short test.** Sample independent pairs $P,P'$ from $\mu$. A trial for $d_u$ uses $[(-1)^{P_i}-(-1)^{P'_i}]{\bf1}_{W_T(P)=u}$, and for $p_u$ just the indicator. These are unbiased, with variances at most $4p_u$ and $p_u$. Take $q_*=\lceil 2^{18} k^3 2^t\rceil$ independent pairs. Except with probability $N^{-4}$ the empirical signed and unsigned averages simultaneously err by at most $\eta(p_u+\theta)/16$ on every atom. For instance the scalar exponential bound at deviation $2\sqrt{q_*\,4p_u\,Q}+16Q$ for sums, $Q=10k$, follows by expanding the centered moment generating function at $|\lambda|\le1/8$. Divide by $q_*$ and use $2\sqrt{p_u\theta}\le p_u+\theta$, then union over at most $2^t$ atoms for $t\le\sqrt k$. Test whether any empirical absolute signed average exceeds $3\eta/4$ times the corresponding empirical mass plus $3\eta\theta/4$. On success of estimation the event includes every true bad case and implies a true half-threshold violation.

At fixed samples its description needs only the signs from the pairs, the simplified answers at each first sample, the affine map from $X$ and the parameters. Take
$$
               S=\lfloor N 2^{-t-3l}\rfloor .
$$
The bit length $k^{O(1)}+O(q_*(t+1)(1+S\log k))$ is $o(N2^{-l}/k)$, without giving the payloads, transcript law or table. For the old cut $S=\lfloor N2^{-\lceil\sqrt k\rceil}\rfloor$ this remains true if $t+3l\le\lceil\sqrt k\rceil$. At moment $l$ apply (3) on $k$ rows with domain size $N$, $a=(2^l-l-1)k$ and $R'=\lfloor N/a\rfloor$. Its multiplier is at most 2 eventually and the description union leaves a $1-o(1)$ fraction of balanced tables good. This is simultaneous over all decoder choices because the sample test only depends on the set, with the atom comparison built into the test.

Apply transfer first to the event at fixed samples under $X\mid c=i$, then average the independent samples and uniform $i$. Concavity, (20) and the two estimation directions bound the probability of a bad atom for this set by
$$
          4\left(16t k^2 2^t/N+N^{-4}\right)^{1-1/l}.                      \tag{21}
$$
Only now take the union over $(1+J)^t$ sets. A deterministic adaptive decision tree has at most $2^t$ leaves. Each consistent path fixes one atom on its own set. Their true probabilities sum to one, including when queries repeat. In the absence of bad atoms the centered correlation is at most $\eta(1+2^t\theta)=2\eta$. Adding back the prior from (19) and averaging gives success at most
$$
 \frac12+\sqrt{(\ln2)a_0/N}+\frac1k+
              4(1+J)^t(16t k^2 2^t/N+N^{-4})^{1-1/l}.                    \tag{22}
$$
The estimate is uniform, also for random decoders by fixing coins.

At $L_f\le N^2 2^{\sqrt k}$, (18) gives $\log(1+J)\le\sqrt k+t+3l+O(\log k)$. For (2), writing $\alpha=(\sqrt5-1)/2$ gives $\alpha(1+\alpha)=1$. The excess in the log of the final term over zero is at most $-[10(1+2\alpha)-3\alpha-1+o(1)]k^{3/4}$, which tends to minus infinity. On the old cut take $t=\lfloor\sqrt k/2-10l\rfloor$ since $\log(1+J)\le2\sqrt k+O(\log k)$. At $L_f\le N^2 k^{O(1)}$ the new cut permits $\lfloor\sqrt k-10l\rfloor$. At $L_f\le N^{9/4}/k^5$ take $t=3$, giving log cost $-k/4+o(k)$. Thus these bounds all tend to $1/2$ from above for $a_0=o(N)$.

**Hostile control against a privacy-only contradiction.** For any power of two $2\le J\le N$, partition the payload into independent blocks of $J$ bits. At name $i$, give the other $J-1$ bits of its block in a fixed order followed by the parity of the whole block. XOR recovers the target. Under the uniform block law, every adaptive proper-subset transcript is independent of the target by the missing fair mask, including a missing parity. Conditional on the public transcript before final address release, replace the selected block by a uniform one for this comparison. The expected total variation cost is at most $\sqrt{(\ln2)a_0J/(2N)}$, by subadditivity of entropy over the blocks, uniformity of the name and the binary entropy inequality applied to the event attaining total variation (or the two-point relative entropy inequality by two derivatives). Thus even with $a_0=o(N/J)$ advice there is privacy through $J-1$ and perfect recovery at $J$. This example uses the name as a free input to the answer functions. It has no guarantee of the short fixed-payload descriptions (18). It also does not claim the entire $o(N)$ advice range of (22). The missing result is a contradiction using the internal formula restrictions on the jointly recovering answers. Both the code transfer and (22) leave that question open.

## Replay and limits

Run from the repository root. The Gen-3 optimizer is the importable `tools/peak.py` module. The probe's ordinary entry point uses only the standard library.

```sh
d=rhofloor/sketches/blueprints/seam_65f_centered_bernstein_to_twothirds_and_multiparty_b2
p="$d/probe_seam65f.py"
taskset -c 6 python3 "$p"
taskset -c 6 python3 -O "$p"
taskset -c 6 env PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="tools:$d" python3 -c 'import peak, probe_seam65f as p; p.optimize(peak)'
taskset -c 6 ./tools/mutate "$p" --core 6 --seed 65 --limit 12 --check-opt --data-checks
taskset -c 6 ./tools/mutate "$p" --core 6 --seed 65 --limit 12 --check-opt
taskset -c 6 tools/synth cegis --inputs 3 --basis b2 --gates 2 --target 0x96 | taskset -c 6 tools/synth check
echo '{"table":"01101001","rho":"1/2","coefficients":true}' | taskset -c 6 tools/spectre
```

Probe SHA-256 `9db8385bb4cbf34fbda1d89dc01cfcaec36c959d093a13936c06a76e78e01966`.
Both executions exited zero with empty stderr and byte-identical 592-byte stdout, SHA-256 `2b940a382ab69becae323ec259af77ca8a6c41e96a2cd8322edde5cc8a30b823`.

* The 904050 finite scores use common integer denominators, then exact fractions for the maxima. The 9127 ordered sides include the two inward endpoint pairs. Every price, its interval slope and its formal lift rate are compared to direct products in exponent units. The probe also derives the optimum by the two tight rows and checks feasibility independently of the optimizer.
* All 3124 nonempty count vectors in the small box check the anchor and replacement powers separately, their sum and the exact size coefficient against a per-position expansion. The centered exchange is compared with the original alternating sum at three tilts. All 4096 vector cases check the sign index, both coordinates and the exact centered second moment. The two-list test checks all 512 signed tensors against the four coincidence patterns. The positive estimate has 10368 small cases including tied and repeated observations.
* The small switch test uses affine factors and the even code of length eight. There are 144 uniform projections and 16 boundary failures. This tests the product and rank argument independently of the large-field existence proof. The 512 advice tests pin both unequal fibers and their probability-weighted totals. There are 2048 centered pair estimates and 164 rare-atom count triples. The auxiliary synthesis check verifies a three-leaf two-gate full-basis formula for the three-share parity control. Its spectrum has all weight on degree three.
* The final audits gave **25/25** targeted corruptions at the intended first failure and **12/12** sampled source edits killed by exception out of 1826 candidates, in both modes. Earlier runs exposed weak checks for sign-mask enumeration, replacing a square by a first power, duplicating a list length, changing the summed likelihood and the path variance. Independent reconstructions now reject those edits. A strict-to-weak comparison at a fixed nonzero cubic value was replaced by its exact signed value. An in-memory extension of an iterator past the cap leaves the guarded mathematical domain unchanged. Omitting the cap or admitting an outward side fails. These checks do not certify the probabilistic uniformities or the asymptotic results.

The most consequential audit points are the conditioning for the product of lists in (7), the order of the two singleton bounds around (9), the method decision before (11), and the charge to the expected potential before (19).
