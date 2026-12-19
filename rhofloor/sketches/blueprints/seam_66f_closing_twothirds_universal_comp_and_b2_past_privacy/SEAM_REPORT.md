# Seam 66F · Keep the empirical measures through the energy sum

Stage 1 on `ceacfb5`. [Exact finite replay](probe_seam66f.py). Logs are binary except for $\ln$. Write $N=2^k$. These are paper proofs submitted for review.

**Universal composition.** With probability $1-o(1)$ over a uniform Boolean table $g$ on $k$ bits, simultaneously for every $m\ge1$, any deterministic $U_m\diamond{\rm KW}_g$ protocol with $T$ raw disagreement leaves satisfies
$$
                       \log T\ \ge\ m+\frac23 k-O(\sqrt k).                  \tag{1}
$$
There is no row-read condition. The gain over [65F](../seam_65f_centered_bernstein_to_twothirds_and_multiparty_b2/SEAM_REPORT.md) is $437/30000$ in the coefficient. The gap to $2/3$ is zero.

Separate the rows that supply the empirical measures from **all** rows being differentiated in the remaining kernel. Sum the energies of fresh differences **relative to the energy still present**, conditioning on the sample pools. On the remaining nonnegative tensor, trim the marginal in each slot against all the other complete measures. Either one slot can be paid for by a fresh difference and removed, or all surviving mass fits in a product of short lists. The latter estimate ends the recursion. There is no maximization over a replacement word inside a subsequent sum of fresh differences.

**Full binary basis.** For the coded selector of 65F, every cut of the indicated size obeys a lower bound on the sum of local failure probabilities for relations between two evaluations of its wires. This holds for every distinct payload pair on every allowed public address fiber, including relations selected by small affine comparison trees. It excludes the block-sharing example of 65F even with internal wire complements that cancel. If the sum of local failure probabilities over payload directions averages at most $d$ per piece, the size is $\Omega(N^3 2^{-O(\sqrt k)}/d)$ for $1\le d\le N/2$. The condition permits dense cancelling contributions. I do not prove it for all small formulas. The incoming `65N.affobst → 65F.affb2` test is **STOP** for direct transfer of the private-box obstruction.

## Loop 1 · Reserve the samples before choosing any remaining index

I use the following local inputs of [56F, Loops 1 and 4](../seam_56f_beyond_halfk_universal_comp_and_unrestricted_b2_formulas/SEAM_REPORT.md), [58F, Loops 1–2](../seam_58f_beyond_three_fifths_universal_comp_and_unrestricted_b2/SEAM_REPORT.md) and [64F, Loops 1–2](../seam_64f_moonshot_multituple_past_06226_and_unrestricted_b2/SEAM_REPORT.md). Set
$$
 p=\lfloor\sqrt k\rfloor,\quad D=N/2,\quad
 s=2^{\lfloor 2k/3\rfloor-128p},\quad H=2^{\lfloor k/3\rfloor},\quad
 q=64(p+1)k,\quad L=k^{30}H.
$$
Take $k$ sufficiently large. Below, powers $k^{O(a)}$ at order $a$ have absolute constants.

* Prune empty rectangles. A raw answer specifies one differing bit. Rejection is allowed only for equal row-label vectors. At a disagreement leaf use the oriented literal true on Alice inputs and false on Bob inputs. A reject rectangle has a single common label vector $j$ and supplies $P_j$ from an independent payload. With OR at Alice splits and AND at Bob splits the output dominates the requested bit on Alice inputs and is dominated by it on Bob inputs, inductively. Equal inputs at the root give $P_{g^m(X)}$ using $T$ address leaves.
* The connected cut at $s$ has at most $\max(1,12T/s)$ pieces, each with at most two child holes and $s$ address occurrences. One can isolate forks and terminals of the over-budget tree, detach terminal children, and greedily pack its unary chains with side trees. Consecutive groups exceed budget together. At each fixed address, tie the requested bit between pieces and privatize all others by piece. Monotonicity in the payload sandwiches the root output between its values with the other bits coherently all zero and coherently all one. Thus the root still returns the bit. At a deepest piece whose attainable outputs for the two values are disjoint, the children have common possible outputs, jointly attainable by independence of their private bits. Filling these holes yields a clipping projecting to that bit on the whole payload cube.
* A clipping with $w>0$ address occurrences contracts to a skeleton with at most $2w-1$ unary chains. Two endpoint bits per chain determine the response, so at most $4w$ independent payload projections occur. For $w=0$ at most one occurs. Test $q$ payloads. The disjoint cells $f_j$ of equality to the distinct response columns of the realized projections cover the corresponding projection events. Choose columns so varying any $\le p$ rows of total weight $w$ meets at most $64\max(1,w)$ cells. In the random-column proof guess the $q$ contracted tests in $8qw$ bits with local row names, then $64w$ indices and witnesses at $(p+1)k$ bits each, paying $q$ independent bits per hit. Sum over positive $w$ and exclude aliases. Each individual $f_j$ has De Morgan size at most $qs$ after fixing the test payloads.
* First use a fixed domain of $D$ words, uniform law $U$, and a uniform balanced sign table there. Choose labels $z_i(j)\in\{\pm1\}$ separately to maximize the probability of each cell under independent rows of density $1+z_i(j)g$ relative to $U$. Call their sum of maxima $\mathcal K$. Rows of multiplicity $h_i>H$ are heavy. Replace those rows by uniform ones using [56F (4)](../seam_56f_beyond_halfk_universal_comp_and_unrestricted_b2_formulas/SEAM_REPORT.md). In detail, for any fixed event on $n$ rows, at moment $r\ge2$ and $A=(2^r-r-1)n$, fewer than $2^{D-R}$ balanced tables violate
$$
 \max_z\Pr_z(E)\ \le\
 [2\exp(A^2/(2D)+2RA/D)]^{1/r}\Pr_U(E)^{1-1/r}.                            \tag{2}
$$
Here $r=p$, $0<n\le s/H$, $R=\lfloor D/A\rfloor$, so $A^2=o(D)$ and $R\gg sk^C$ for every fixed $C$. Skip an empty transfer. This covers all simplified fixed-light sections by their $sk^{O(1)}$-bit descriptions. Split at probability $N^{-4}$ and integrate against the cell's own light law. With $P_j(t)$ its mass under uniform heavy rows and light densities $\rho_i=1+t z_i(j)g$,
$$
                  \mathcal K\le 2^{O(\sqrt k)}\sum_j P_j(1)+4sN^{-3}.       \tag{3}
$$

Condition on the common heavy values. Taylor expand at zero through order $p-1$ with integral remainder of order $p$. The constant term is at most one. An order $a$ derivative sums over ordered distinct light indices $I$ the expressions
$$
 \mathbb E_{X,Y}\prod_{i\in I}g(Y_i)
   \sum_j\Big(\prod_{i\in I}z_i(j)\Big)\Delta_I f_j(X;Y).                    \tag{4}
$$
Here $\Delta$ is replacement minus base, the alternatives $Y$ are independent uniform, and balance kills missing alternatives. At zero use the common product base $X$ for all cells. In the remainder take **one cell at a time** with its own product base at $0\le t<1$.

Partition alternatives by exact word equality into $u$ singletons, $\ell$ pairs and $b$ positions in $e$ larger blocks, $3e\le b$, $a=u+2\ell+b$. Pay $D^{-\ell-b+e}$ and integrate one uniform word per block, imposing distinctness. Expand larger differences, fix their indices and corner values at cost $\le 2^b s^b$, keeping the exclusions. Orient each pair by position as anchor and copy.

**Change the coloring.** Independently color *every remaining light index* uniformly in $\{0,\ldots,\ell\}$. Only color zero, denoted $V$, can supply singleton and copy indices. Only color $h>0$, denoted $A_h$, can supply anchor $h$. Multiply the average by $(\ell+1)^{u+2\ell}$ since every admissible original tuple survives with that reciprocal probability. This convention includes $\ell=0$. Fix the coloring. Now $V$ and all $A_h$ stay fixed as we sum the singleton and copy tuples.

Write $J,K$ for these two ordered tuples in $V$, disjoint and internally distinct. Let $y$ be the copy alternatives. Write $\Delta_{J,K}$ for the mixed difference over the concatenated indices. At $t=0$ every density in the operators below is one. At positive tilt there is only one component. As in 64F (7), put
$$
 F_j(X;y)=\sigma_j\mathbb E_{Y_J}{\bf1}_{\rm distinct}
       \prod_{i\in J}g(Y_i)\,\Delta_{J,K}f_j(X;Y_J,y),
 \qquad
 \mathcal T_h=\sum_{i\in A_h}\operatorname{diag}_j z_i(j)
            \left(\delta_{X_i}/\rho_i(X_i)-U\right)^{(h)}.                  \tag{5}
$$
$\sigma_j$ includes all fixed signs other than anchor labels. The sum over anchors in (4), after the stated expansions and before the partition weight, is $\mathbb E_X{\bf1}^{\mathsf T}\prod_h\mathcal T_h F(X;\cdot)$. Indeed at a replaced anchor discard its old base, use the common word as its new base divided by its density, and let the copy take that value as alternative. At an unchanged anchor subtract the uniform average over the copy alternative. The substitutions commute by pool disjointness. In particular $F$ can depend on all sampled bases.

**Attack.** With pools chosen only after fixing $J,K$, changing a differentiated index can change the empirical measure. A fresh-difference identity on one fixed function would then need a further argument. Also $\delta_{X_i}$ by itself does not give a centered sum. The unchanged corner is essential.

## Loop 2 · Leave a linear positive measure inside every square

Define on copy argument $h$
$$
 M_h=\sum_{i\in A_h}\delta_{X_i},\qquad
 \Lambda_h=sU_h+M_h,\qquad C_{J,K}=\sum_j|\Delta_{J,K}f_j|^2 .                \tag{6}
$$
At each corner at most one cell is active, so $C_{J,K}\le4^{|J|+|K|}$ and $(\sum_j|\Delta_{J,K} f_j|)^2\le2^{|J|+|K|}C_{J,K}$.

For a deterministic vector section $B(y)$, $b(y)=\|B(y)\|_1$, we use
$$
       \|\mathcal T_h B\|_1^2\le C(1-t)^{-2}L\,\Lambda_h b^2                  \tag{7}
$$
with an absolute $C$, on the lists below. Take a component sign vector and let $b_i(y)$ be the resulting scalar after the diagonal signs, $|b_i|\le b$. Put $V_0=sU b^2$. Skip the zero case. Delete $b>\sqrt{V_0/L}$. The sum of absolute subtracted means on the deleted words is at most $\sqrt{LV_0}$. The expected deleted hit count is at most $2L$ by $\rho_i\le2$. By the exponential moment at one it exceeds $6L$ with probability $\le e^{-L}$. Thus the deleted sample part costs at most $(1-t)^{-1}\sqrt{6L M_h b^2}$ by Cauchy. Multiply the residual centered summands by $1-t$. They are bounded by $2\sqrt{V_0/L}$ with total variance at most $V_0$ by density cancellation. Their sum exceeds $10\sqrt{LV_0}$ in absolute value with probability at most $2e^{-L}$, by expanding the exponential at $\lambda=\pm\sqrt{L/V_0}/4$ and using $e^x\le1+x+x^2$ for $|x|\le1/2$. Maximize over the signs.

Fix the table, label array, tree, coloring and law. As $X$ varies the whole vector kernel in (5) ranges over a deterministic dictionary of at most $2^{k^{10}H}$ members. Retain the marked rows of weight $\le pH$ in the $q$ tests, their bases, the active columns and indices, fixed signs and exclusions. The number of active components is $O(1+pH)$. The label array is external to this list. At step $h$ condition on every other pool. Apply all inner operators to every fixed member, enumerate values of already exposed word arguments and all component sign vectors. These choices fit within $2^{k^{12}H}$. The resulting one-word sections are deterministic conditional on those other pools. Union bound (7), then remove conditioning. Repeat for each slot with its own conditioning. No earlier success event is conditioned on. Positivity allows pointwise iteration, giving $(CL)^\ell(1-t)^{-2\ell}\prod_h\Lambda_h\|F\|_1^2$ as an upper bound on the squared integrand in (5) outside base probability $e^{-k^4}$.

Use the [58F (3)](../seam_58f_beyond_three_fifths_universal_comp_and_unrestricted_b2/SEAM_REPORT.md) sign estimate at **fixed** copy words. It gives
$$
   \|F\|_1^2\le 2^{au+O(a)}k^{O(a)}
         \prod_{i\in J}(h_i/D)\ U_J C_{J,K}+N^{-80p}.                        \tag{8}
$$
Color words independently in $u$ classes and require the prescribed class at each singleton, averaging with factor $u^u$. Keep fixed exclusions. In increasing $h_i$ order condition on previous classes of independent signs. A contraction by $g/D$ on the current class costs $2^{a/2}k^C\sqrt{h_i/D}$ times uniform RMS simultaneously on the one-word dictionary by the sign exponential moment. Through this row the $q$ tests retain at most $ph_i$ leaves before testing at each of $\le2^a$ later corners. Include bases, active columns with arbitrary component signs and exclusions, all in $2^a k^{O(1)}h_i$ bits. This permits maximizing the signed sum to obtain the vector norm at the initial fixed copy tuple. Iterate inside squares, using (6) at the end. For sufficiently large $C$ failure for fixed colors costs at most $e^{-k^4}$ before balance. Balance costs $\le D+1$. Markov leaves a fraction at most $N^{-100p}$ of bad colors on a $1-o(1)$ set of tables, simultaneously across orders and splits. Use the crude norm $2^a$ there. With $u=0$ use (6) directly. This argument is uniform in the trees. The sample bounds only need to hold with high probability over $X$ for each fixed tree and law. Even summing over all tuples, partitions and cells, failed samples cost at most $e^{-k^4}s^{O(p)}2^{O(p^2+p\log k)}(1-t)^{-\ell}$ using (5).

**Attack.** A sample measure inside a square is still correlated with the response. For a single pool member the section $\mathbf1_{y=X_i}$ has sample mass one and uniform mass $1/D$. The next loop keeps the measures fixed while summing differences on *other* rows. It does not assume that a copy drawn from a pool is a fresh replacement.

## Loop 3 · A relative energy identity and simultaneous trimming

For a subset $B$ of the pair slots write $K$ for the tuple in those slots, in inherited order. Let
$$
 \mathcal E_{n,B}=
 \sum_{J,K}\mathbb E_X U_J\left(\prod_{h\in B}\Lambda_h\right) C_{J,K},
 \qquad |J|=n,\quad |K|=|B|,                                                \tag{9}
$$
with the same distinctness of indices in $V$ as before. Word exclusions have been dropped on the nonnegative right side of (8), so the replacement variables here range over their entire domains. Even the pools of removed slots stay outside $V$ and their bases are integrated as usual. We prove for $n+|B|\le p$
$$
 \mathcal E_{n,B}\ \le\ k^{O(n+|B|)}
 \left(\frac{\sqrt s}{1-t}\right)^n
 \left(\frac{sH}{1-t}\right)^{|B|}.                                         \tag{10}
$$

### First remove fresh differences

For $n>0$ the more precise reduction is
$$
 (1-t)^n\mathcal E_{n,B}\le (2d)^n\mathcal E_{0,B}+N^{-100p},
                       \qquad d=k^{O(1)}\sqrt s .                           \tag{11}
$$
Fix $K$, all bases outside $V\setminus K$, and all its copy alternatives. In particular every $\Lambda_h$ is now fixed. On the product of the remaining rows take the vector $G=(\Delta_K f_j)_j$. Replace $U_J$ by independent fresh draws from the corresponding base laws at cost $(1-t)^{-n}$. In the tensor orthogonal decomposition $G=\sum_S G_S$ by exact row support, the sum of fresh squared vector differences over ordered $J$ equals
$$
                   2^n\sum_S (|S|)_n\,\mathbb E\|G_S\|_2^2,                 \tag{12}
$$
where the falling factorial counts ordered distinct indices. Missing a row kills a term, each centered row gets two orthogonal copies, and distinct supports stay orthogonal. Up to support size $d$ this is at most $(2d)^n\mathbb E\|G\|_2^2$. We keep the original energy even when tiny.

For the tail use the uniform $N^{-100p}$ approximants of [56F, Loop 1](../seam_56f_beyond_halfk_universal_comp_and_unrestricted_b2_formulas/SEAM_REPORT.md) for each size-$qs$ De Morgan cell. The available-edge series/parallel construction there gives constant error in degree $O(\sqrt{qs})$ and majority amplification costs $O(pk)$. Fixing a corner and summing with signs gives a row-degree $\le d$ approximant per component of $G$ with error $\le2^{|B|}N^{-100p}$. Thus the high-support contribution after summing all $K$ and integrating (6) is at most
$$
       (2s)^n(1+4s)4^{|B|}N^{-200p}s^{|B|}(2s)^{|B|}<N^{-100p}.
$$
Here the masses of $\Lambda_h$ are at most $2s$. This proves (11). No free word or exceptional choice is optimized inside (12).

### Then trim every full marginal

For any nonempty $B$, put $r=|B|$. For each fixed $K$ the actual section $C=C_{\varnothing,K}$ satisfies the following inequality except with base probability at most $e^{-k^4}$.
$$
 \left(\prod_{h\in B}\Lambda_h\right) C
 \ \le\ 6s\sum_{i\in B} U_i\left(\prod_{h\in B\setminus\{i\}}\Lambda_h\right) C
           +(6L)^r\|C\|_\infty .                                            \tag{13}
$$
Here the norm is over the copy alternatives. For slot $i$ set
$$
           b_i(y)=\left(\prod_{h\ne i,\ h\in B}\Lambda_h\right) C(y,\cdot).
$$
Condition on all pools except $i$. As in Loop 2, $C$ belongs to a deterministic list of at most $2^{k^{10}H}$ sections, now just by retaining every copy row with its base, all test skeletons and active columns. Apply the other measures to every member. For each resulting deterministic $b_i\ge0$ put $m_i=sU_i b_i$. If positive, tag sample positions at words where $b_i>m_i/L$. The expected tag count is at most $2L$. With failure $\le e^{-L}$ at most $6L$ positions are tagged. The untagged sample sum is at most $5m_i$ except with probability $\le e^{-L}$, since after scaling by $L/m_i$ the summands lie in $[0,1]$, have total expectation $\le2L$, and $2(\exp(1)-1)<4$. For $m_i=0$ take no tags. Union over the list and remove conditioning, separately for each slot.

Treat $\Lambda_i$ as the disjoint sum of a uniform part and sample **positions**. Tag no uniform mass. For each $i$ the total integral off its tags in that coordinate is at most $6m_i$, using the full marginal. By nonnegativity the union of these complements costs at most their sum. The intersection of the tags has at most $(6L)^r$ tuples. This proves (13) even if every list depends on every pool. It uses no union over earlier tag selections. The multiplier on a released coordinate is $6$, independent of $r$.

### Recurse only on a released coordinate

Sum (13) and use $C\le4^r$, with the crude $(2s)^r4^r$ on failure. In the $i$ term the index formerly in slot $i$ is now precisely one uniform difference from $V$, distinct from the remaining $K$. Deleting slot $i$ and putting its index in the new one-entry $J$ gives a bijection of the tuple sums. The entire product over other slots is still present. Thus
$$
 \mathcal E_{0,B}\le
       6s\sum_{i\in B}\mathcal E_{1,B\setminus\{i\}}+(24sL)^r+N^{-100p}.      \tag{14}
$$
Use (11) with $n=1$ on each summand. Since $\sqrt s\le H$, $\mathcal E_{0,\varnothing}\le1$ and $r\le p$, induction gives (10) at $n=0$, then (11) gives it in general. For example one may use $[1000p\,s(L+d)/(1-t)]^r$ for the induction bound at zero. The terminal term $(24sL)^r$ is paid once on each branch, with no remaining fresh differences.

**Attack.** A small hit count on each one-dimensional section alone would allow a large diagonal graph. In (13) the tag test uses the *integral* over all other complete measures, hence it controls total excluded mass. Dropping the last term is also false. With one position per pool, a large domain and $C$ the indicator of the tuple of observed words, the left side is at least one while the sum of released terms goes to zero for fixed $r,s$. Even this adaptive section has a short description.

## Loop 4 · Exact prices, converse for these prices and uncutting

Cauchy on the tuples $J,K$ and bases in (5)–(8) has count factor $\le s^{(u+\ell)/2}$, since $\sum h_i\le s$ per singleton and each copy has at most $s$ choices. The other square sums exactly (9) with all pair slots present. Including the word partition and larger positions, the cost apart from the sign and enumeration factors is
$$
 \begin{aligned}
   &D^{-\ell-b+e}s^b(1-t)^{-\ell}L^{\ell/2}
       D^{-u/2}s^{(u+\ell)/2}\sqrt{\mathcal E_{u,[\ell]}}\\
   &\qquad\le k^{O(a)}(1-t)^{-(u+3\ell)/2}
       \left(s^{3/4}D^{-1/2}\right)^u
       \left(sH/D\right)^\ell s^bD^{-b+e}.                                  \tag{15}
 \end{aligned}
$$
The sign and cell losses from (8) contribute $2^{au/2+O(a)}$, all colorings, partitions, corners and polynomial factors together $k^{O(a)}$. Additive errors from (8) and bad bases after all costs are bounded by $N^{-10p}(1-t)^{-\ell}$ per order and cell collection for large $k$.

More precisely, let $r$ pairs be released via (11), $\ell-r$ left at the terminal box. At nominal $s=N^v,H=N^\gamma$, multiply the exponents by four. Each release pays $s\sqrt s$ in energy and each terminal slot pays $sH$.

| term | fourfold price | coefficient of $\log_N s$ | twice likelihood power |
|---|---:|---:|---:|
| singleton | $3v-2$ | 3 | 1 |
| released pair | $5v+2\gamma-4$ | 5 | 3 |
| terminal pair | $4v+4\gamma-4$ | 4 | 2 |
| larger positions | $4b(v-1)+4e$ | $4b$ | 0 |

At $(v,\gamma)=(2/3,1/3)$ these are $0,0,0,4(3e-b)/3$. The heavy transfer needs $2v-\gamma\le1$ in this calculation. The terminal pair needs $v+\gamma\le1$. Adding the two inequalities forces $3v\le2$, with unique $\gamma=1/3$ at equality. The singleton independently gives the same ceiling. This is a matching converse for the displayed test only. It makes no upper-bound assertion about protocols or other methods.

The fourfold discount coefficient $3u+5r+4(\ell-r)+4b\ge a$ saves at least $32pa$ bits. The exact likelihood power $\ell+(u+r)/2\le a$ includes both the anchor denominators and fresh replacements. At $a=p$ even paying $4s$ cells fits the discount. Integrate the Taylor remainder up to $1-N^{-4}$ against $(1-t)^{p-1}/(p-1)!$, paying at most $4\ln N$. On the last interval the original derivative costs at most $4s^{p+1}2^pN^{-4p}$ after integration. Thus the positive orders sum to $o(1)$ and (3) gives $\mathcal K\le2^{O(\sqrt k)}$ uniformly on the good table event.

A uniform name followed by independent rows on its fibers hits the projections of any clipping with probability at most $2^{-m}\mathcal K$. For $m\ge k/4$ one piece is impossible. The four hole fillings per piece yield $T\ge2^m s/(48\cdot2^{O(\sqrt k)})$. All dictionaries name used rows locally, so no union over $m$ is needed. For a random full table choose $D/2$ representatives of each sign without replacement. Both classes suffice with probability $1-o(1)$, and conditional on their union the signs are uniform balanced by symmetry. Existence of one good restriction suffices. For $m<k/4$ program the payload to return the first label and fix all other words on the full domain. Counting $2^{O(w\log k)}$ simplified formulas with $w$ occurrences gives $T=\Omega(N/\log k)$ with probability $1-o(1)$. This proves (1), hence the corresponding communication bound.

**Attack.** Using a common base for all cells in the positive-tilt remainder would be invalid. The cell count is paid there alone. Using $H=\sqrt s$ *after* discount in the terminal branch would silently save an extra factor. The third price keeps the undiscounted cap.

## Loop 5 · Local relations between two evaluations of a formula

Use the explicit [65F (17) selector and its public disclosures](../seam_65f_centered_bernstein_to_twothirds_and_multiparty_b2/SEAM_REPORT.md). Here $D=N$. The two literal records are $U,U+V$ over $\mathbb F_2$, each at $n_0=\Theta(k^2)$ sites of parity width $w=\lfloor N/(2n_0)\rfloor$. In this part $U$ denotes the first record. The systematic matrix $F$ gives $X=FV$ reshaped as $k$ words. The table $g$ and payload $P$ have $N$ bits each. Output $P_{c(X)}$ where $c(X)=g^k(X)$. This has $\Theta(N)$ inputs. Fix a good balanced $g$ as below. For any full binary basis formula of size $L_f$, leave one least used variable in each parity block, fixing the rest to zero. At most $L_f/w$ live address leaves remain.

The argument applies on **any affine completion** from $X$ to the two literal records with $FV=X$. In particular fix any attainable address transcript from 65F Loop 5 and a kernel coordinate. Recall the reason for surjectivity. The public observations from that construction are the $\mathcal B_0$ and $\mathcal C_0$ syndromes of $U,V$, a switch $U+\alpha*V$ for $\alpha\in\mathcal A$, and both records at fewer than $\Delta n_0$ sites. Take $dV\in\mathcal C_0^\perp$ zero on opened sites and $dU=\alpha*dV$. This preserves both syndromes by $\alpha*\mathcal B_0\subseteq\mathcal C_0$. Failure of surjectivity would put a nonzero combination of $F$ rows in $\mathcal C_0$ plus a vector supported on opened sites, violating distance by the systematic columns. Use $\alpha=0$ if unswitched. Thus $X$ is uniform after fixing an independent kernel coordinate. For transcripts also involving payload advice one may use any two payloads from that same fiber. The estimates themselves hold for every pair on the same completion.

Take $l=\lceil k^{1/4}\rceil$, an integer $\sqrt k/2\le h\le 2\sqrt k$, and
$$
 S=\lfloor N2^{-h-3l}\rfloor,\qquad Q\le\max(1,12L_f/(wS)) .                \tag{16}
$$
Cut at $S$ live occurrences, with $Q$ connected pieces and at most two child holes each. This includes the probe cut of 65F (2) with $h=t$ for large $k$. For a fixed payload $P$, let $A_v^P(X,\cdot)$ be the truth table on the child holes at piece $v$. At most four fillings suffice. After fixing $P$ each clipping has an $O(1+S\log k)$-bit description by contracting onto the live leaves, recording the binary gates, unary chains and literal sites.

### An inequality for every pair, allowing changes on internal wires

Choose distinct $P,P'$. Assign every piece a relation $R_v(X)\subseteq\{0,1\}^2$ on its two output bits. At the root require equality (or any subset). Permit arbitrary relations elsewhere, including empty, full, fixed pairs, equality and complementation. A **local failure** $E_v$ occurs when some tuple of child pairs in their relations gives
$$
        \big(A_v^P(X,b), A_v^{P'}(X,b')\big)\notin R_v(X).                  \tag{17}
$$
For a leaf use the unique empty tuple. Require each relation separately to be describable in at most $S k^{12}$ bits in a language fixed before drawing the table, without oracle access to it, for example a Boolean circuit with a self-delimiting encoding. We can include as primitives the simplifications above and real affine comparison trees with $\le S$ outcomes on the two records and fixed payloads. Indeed after fixing payloads each comparison is a threshold on $O(k^2)$ bits. It can be specified in polynomial length even with arbitrary real weights. On a finite cube shift through the gap and rescale to signed margin one. In dimension $d$ including a constant, the signed rows span since the augmented cube spans. A feasible intersection has a vertex, obtained by moving along null directions of tight rows to new independent tight rows. Cramer's rule on the $d$ tight equations gives integer coefficients after scaling with $O(d\log d)$ bits each by the determinant bound. Constants are immediate. Thus a tree takes $O(S k^4\log k)$ bits. Relations may depend on the pair, the formula and $g$, and need no common choice of partition across vertices.

For a $1-o(1)$ fraction of balanced tables, simultaneously for every such choice,
$$
       \boxed{\quad\sum_v\Pr_X(E_v)\ \ge\ (32Q)^{-1/(h-1)}.\quad}             \tag{18}
$$
Pick any name $i$ on which the payloads differ. At every address with that name some local test must fail. Otherwise induction from the leaves puts the actual pair in each relation and forces equal root bits. This uses the topology and the truth tables on child holes, including constraints that hold away from the actual computation.

Each event in (17) has a description of length $O(S k^{12}+k^{O(1)})$ by naming at most three relations, the two fixed-payload tables of the piece and the affine completion. No payloads or whole formula are needed. In (2) take $D=N$, $r=h$, $A=(2^h-h-1)k$, $R=\lfloor N/A\rfloor$. Then $A^2=o(N)$, $R/(S k^{12})\to\infty$, and the bracket is $\le32$. Union over descriptions and $h$ under balance, costing at most $N+1$ for conditioning. The resulting event is independent of the size and choice of formula. Therefore
$$
 1\le\sum_v\Pr_{X\mid c=i}(E_v)
    \le 32^{1/h}Q^{1/h}\left(\sum_v\Pr_X(E_v)\right)^{1-1/h}.
$$
This proves (18) on uniform $X$ by rearrangement. At $L_f\le N^2 2^{\sqrt k}$ and the 65F cut, its right side is at least $2^{-(1+1/\alpha)-o(1)}$, $\alpha=(\sqrt5-1)/2$.

### Structural size consequence

For each adjacent pair $P,P\oplus e_i$ allow separate legal relations. Write $d$ for any upper bound on
$$
        \frac1Q\sum_v\sum_{i=1}^N\mathbb E_P\Pr_X(E_v(P,P\oplus e_i)).        \tag{19}
$$
One may minimize the **sum** over joint edge choices for each pair first. Equality relations everywhere bound (19) by the average total payload influence summed over all constant hole fillings of a piece. Other relations can do much better. Averaging (18) gives $Qd\ge N(32Q)^{-1/(h-1)}$. Consequently whenever the following lower bound on $Q$ exceeds one,
$$
 Q\ge32^{-1/h}(N/d)^{1-1/h},\qquad
 L_f\ge\frac{wS}{12}\,32^{-1/h}(N/d)^{1-1/h}.                              \tag{20}
$$
With $h=\lceil\sqrt k\rceil$ and $1\le d\le N/2$, this is $\Omega(N^3 2^{-2\sqrt k-3l}/(k^2 d))$. Thus even $d=N^{1-\delta}$ for fixed $\delta>0$ would suffice for a superquadratic result on that class. These inequalities apply to unrestricted formulas as necessary conditions, with no upper bound assumed on their actual value of (19).

**Recoding and approximate repairs.** The adjacent pairs may instead be $\pi(Y),\pi(Y\oplus e_i)$ for any common payload permutation $\pi$ and uniform $Y$. Distinctness alone was used in (18). More generally fix a proposed collection of piece truth tables on the same tree, with no syntax condition on those tables. Let $\delta_v$ be the probability over $P,X$ that any entry of the proposed table differs from the real one. Suppose (19) on the proposed tables is at most $d_0$ using legal relations. Using those same relations on the formula gives
$$
                       d=d_0+\frac{2N}{Q}\sum_v\delta_v
$$
as an admissible bound. Each changed local test requires a table error on one of the two payloads at that piece, and each endpoint is uniform. No error propagates along an ancestor chain in this accounting. For example, with the 65F cut and size $L_f\le N^2 2^{\sqrt k}$, (18) rules out simultaneous $Qd_0=o(N)$ and $\sum_v\delta_v=o(1)$. The union of table errors can involve every piece.

### Why the block obstruction and cancelling masks fail

Represent the [65F Loop 6 control](../seam_65f_centered_bernstein_to_twothirds_and_multiparty_b2/SEAM_REPORT.md) by $J$ answer leaves and a binary XOR tree. Its leaves give the other $J-1$ bits of the named block and the block parity. Under a uniform payload any proper subset is independent of the requested bit, and the full tree recovers it. Take equality at each wire. Flipping one payload bit changes no leaf outside its block and at most two inside. No XOR vertex fails. The sum in (18) is exactly $(2J-1)/N$ for each flip, while $Q=2J-1$ gives (19) equal to one. For $J=2^{O(\sqrt k)}$ this violates (18). The conclusion is that the free-name realization cannot be such a cut.

More generally encode the output of each nonroot wire $v$ by adding an arbitrary bit $m_v(P,X)$, undoing each child mask inside its parent and masking that parent's output in turn. Set the root mask to zero. On the pair take the relation $b'=b\oplus m_v(P,X)\oplus m_v(P',X)$ whenever the mask difference has a legal description. The failures are exactly those before masking with equality. Indeed for a related pair of masked child inputs the two unmasked inputs agree, and every common unmasked input occurs this way. This works with **any** binary truth tables at the joins. Even the parity of the entire payload can be used at every internal wire, with constant mask differences for a fixed pair. Individually these masks may have influence $N$. A test of distances of the exposed answers alone can miss this cancellation. Full child relations also allow discarding branches that are absorbed at the parent.

**Attack.** With unrestricted descriptions, put the exact actual pair on every nonroot wire and equality at the root. For a flip the sole failure now costs $1/N$. The description limit, supplied on the piece tables by formula syntax and imposed on auxiliary relations, is doing real work. A proof that every small formula admits relations making (19) small is missing. Dense interactions that cannot be removed by short descriptions of how wires change remain open.

## Loop 6 · Incoming TRY 65N.affobst → 65F.affb2

**STOP for direct transfer.** The precise private step in [65N, Loop 3](../seam_65n_binform_7a_sp_and_unbounded_overlap_rcp/SEAM_REPORT.md) says verbatim

> For either choice of active copy, with the control string and the two blocks of the other number fixed, its two whole blocks satisfy the private depth and weight lemma with $r_*=r_1$.

That lemma requires an independently hard search *after* the address is fixed. Even with the whole payload cube retained and both control options still available, the coded selector at fixed address and table is exactly one coordinate $P_i$. A single affine comparison $P_i\ge1$ solves that private task with two outcomes, local price $2c$ for $c=1+1/(8H_{\rm N})$ in [65N (1)](../seam_65n_binform_7a_sp_and_unbounded_overlap_rcp/SEAM_REPORT.md). Both outcomes are necessary on the full cube. With one trivial outer cell and one local slot the corresponding two-level weight is $2c^2$. Restricting to any product or any correlated payload subset cannot increase that price. In particular a full two-choice projection of the control bits cannot force the needed expensive private leaf. This counterexample concerns the proposed transplant, without changing the supplied stores of 65N.

There is a second failure if one tries to preserve the exact uniform completion of Loop 5 through **all** affine outer comparisons. At the least-used restriction let $a$ be a nonzero row of $F$ of weight $r$. Use one integer affine value on the literal records,
$$
            B=\sum_{j:a_j=1}\big(U_j+(U_j\oplus V_j)\big)
$$
where the plus between literal bits is ordinary addition. Bisection of its $2r+1$ values by affine comparisons has depth at most $\lceil\log(2r+1)\rceil$. Every leaf fixes $B\bmod2=aV$, one of the bits of $X$. No subbox there projects onto the full $X$ cube, even before using any public opening. Its outer price with unit terminal prices is at most $(2r+1)c^{\lceil\log(2r+1)\rceil}$, polynomial in $k$. In fact $2r+1$ outcomes are optimal to determine this parity using thresholds of this **one score**, by alternation on consecutive values. This is an obstruction to exact projection, with no claim that one bit destroys all approximate spread.

What survives is the bounded-description affine extension of (18). For instance, any outer comparison tree of 65N weight $\le S$ with positive unit-or-larger continuation prices has $\le S$ leaves. Each leaf can independently prescribe a constant wire relation at every vertex. Each separate local verification still has a short description, even if the collection of prescriptions is long. Thus (18) handles such affine choices without demanding that any cell contain a full private box.

**Limit.** The size implication (20) is conditional on the structural quantity $d$. I do not have an unrestricted explicit $\omega(n^2/\log n)$ lower bound, a general scalar KRW theorem, or a formal verification of these proofs.

## Replay and audit limits

Run from the repository root. The ordinary probe is standalone. The additional optimizer replay uses [peak.py](../../../../tools/peak.py).

```sh
d=rhofloor/sketches/blueprints/seam_66f_closing_twothirds_universal_comp_and_b2_past_privacy
p="$d/probe_seam66f.py"
taskset -c 6 python3 "$p"
taskset -c 6 python3 -O -W error -B "$p"
taskset -c 6 env PYTHONPATH="tools:$d" python3 -B -c 'import peak, probe_seam66f as p; p.optimize(peak)'
taskset -c 6 ./tools/mutate "$p" --seed 66 --limit 16 --check-opt
taskset -c 6 ./tools/mutate "$p" --seed 66 --limit 16 --check-opt --data-checks
```

Probe SHA-256 `984b85849710c2a80e22095f0c067abfe255172d88c211a7c401029a1bee4d7f`. The two executions exited zero with empty stderr and byte-identical 666-byte stdout, SHA-256 `dbe19f81cb3abbed301ca69864929f4b785524868f214497d37e6bb872300925`.

* The optimizer verifies $(2/3,1/3)$ and the independent dual $(1/3,0,0,1/12)$ on the heavy, singleton, released and terminal rows in that order. All 7,775 nonempty count choices with $u,r,\ell-r$ from zero through five and $b\le15$ check the exact price, both parameter slopes, both likelihood charges and the discount. There are 1,295 ties. The symbolic argument in Loop 4 covers arbitrary orders.
* As regression checks only, all 904,050 legacy scores from 65F (14) are reconstructed by a prefix/suffix computation and a one-slot update, including every unselected split. Maxima in ticks are $-48997/3045,-139022/969,-11527/68$. All 9,127 ordered sides of 65F (15) check the three gaps and their changes under moving one actual mass unit from cap to zero and back. The loss coefficients are $-3042,-3042,13479\,{\bf1}_{0\text{ in prefix}}$. In particular the last coefficient vanishes at the zero tie.
* The 720 row injections check the coloring with an unused row. At tilts $0,1/3,2/3$ the two-anchor changes of base give $7/16,-13/16,-139/48$, versus $-1$ in all three tests after dropping the subtraction. The 8,192 support checks compare fresh difference squares to the complete orthogonal expansion of a section with a fixed sampled anchor. The 7,068 small tensor cases check the full marginal against direct integration, the union off the lists and the product inside. In 5,125 cases omitting the terminal term fails. A separate level test at the top value has two sampled positions against regular allowance $1/2$ and zero residual after deletion.
* The retained 65F atom control checks 289 types on a fair 32-point space. Nine have $0<p<1/8$. Two of these violate the strict threshold with the floor and six without it. The eight-site switch fixture pins the ordered opening masks to $0,1,2,4,8,16,32,64,128,3$, with 144 uniform images and 16 failures at the boundary. The affine-score test checks all pairs of records through weight five. The 65,536 gate and child-relation tests give 50,046 local failures. The 2,048 wire-change tests check every pair of gates and every triple of complements. The control has 120 proper-subset tests and 2,048 payload flips.
* Final mutation audit on the pinned source killed 16/16 sampled edits out of 2,121 candidates by exception in both modes. The switch mutation at line 368 produced the same failure and stdout hash in both modes. The tool marked a stderr difference because the truncated traceback retained a random temporary directory name. All 27/27 data corruptions failed at their intended obligation in both modes. Earlier runs exposed a shared last-bin parameter, weakened conjunctions, equivalent bitwise operations on disjoint masks and a change to an already broken negative fixture. The replay now reconstructs the bin constraints independently, checks separate inequalities, rebuilds fresh corners by bits, and isolates intentional negative controls in the mutation hook.

The finite replay cannot certify uniformity over random tables, the asymptotic constants, or the imported code construction. The most important review steps are the fixed index pools in (5), the relative form of (11), and using all other complete measures before tagging in (13).

