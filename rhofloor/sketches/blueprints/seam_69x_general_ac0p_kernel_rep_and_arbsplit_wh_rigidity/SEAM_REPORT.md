# Seam 69X · What a kernel transcript can see, and isolation with private cuts

Stage 1, lane X, base `f540191`. [Exact replay](probe_seam69x.py). Binary logarithms. The results below are paper arguments. The choices of tables, circuits and trees can be nonuniform.

| Question | Result |
|---|---|
| Can every private depth-two list be simulated in the probability model of 68X? | **No at the proposed word-to-budget ratio.** Even literal terms force a sharp tradeoff. With $s$ independent lookups, cost $B$ and $B\log p/s\to\alpha\in[0,1]$, optimal joint error on the example tends to $2^{-\alpha}-1/2$. |
| What survives for whole kernels? | Arbitrary correlated square or tall bases with two marginal moment tests, and alternating bases under input-dependent low-rank updates. The latter allow $16/43$ at depth $(\log t)/16$ or $4/11$ at $(\log t)/12$, for exponential menus under the stated tests. |
| Can the cuts differ? | Yes for **any two bisections**, with the same exponent as 68X. Two disjuncts already separate this from every common balanced cut. More generally there are results for many cuts specified by their coordinate patterns, higher differences with short messages, and exponentially many private sparse interaction graphs. |
| Does star-cover local evaluation furnish the general simulation? | **STOP** in Loop 3. It does give a useful way to charge matrix edits. |

Neither unrestricted isolation exponent follows. The first result obstructs a particular **joint approximation** of an OR. The last three loops use a new address table. They do not claim that every small formula has the stated syntax.

## Loop 1 · A sharp obstruction even with arbitrary adaptive branching

Use the [68X experiment and query rule, Loops 1–2](../seam_68x_pruned_adaptkern_and_formula_or_past_certsep/SEAM_REPORT.md). On a fixed instance-independent tape, each complete candidate has a separate reader of the description. Checking the candidate against the instance is free. All polynomial size bounds have a fixed exponent across scales and readers. There are $t$ tags, the first $j$ free and the rest forced to independent fair labels. The two words at a tag are independent given the labels, uniform on the indicated fibers of a balanced status bit $f$ (zero legal). Gate only the selected word into a binary verifier. Force its trace by the width-three truth-table clauses of its gates. This gives one witness per legal tag vector, with varying description bits signed projections or constants. Count all variables including padding and keep a linear number of clauses.

Upgrading the next inactive word preserves every old witness. Conditional on the new data the old child is fair. If $s_j,q_j$ are singleton and nonempty probabilities and $q'_j$ is upgraded nonemptiness on old witnesses, then $s_0=q_0$ and $s_{j+1}\le2(q_{j+1}-q'_j)$. Thus
\[
 2s_0+\sum_{j=1}^t s_j\le 2+2\sum_{j<t}(q_j-q'_j). \tag{1}
\]
Fix the other data. For the old OR $V$ of at most $2^j$ readers the absolute fiber gap is $|\mathbb E(-1)^{f+V}|$ on the fair word. Joint indicator error $\eta$ adds at most $2\eta$. Gap $o(1/t)$ uniformly, or in the corresponding average, gives value at most $(2+o(1))/t$. The matching constant-reader strategy fixes a random pattern on the first $i$ tags, choosing $i<t$ with mass $1/(t+2)$ each and $t$ with double mass. Its conditional success is $[i\ge j]2^{j-i}$. Values refer to the supremum over allowed tape laws of minimum singleton probability on this family.

### Capacity theorem

Fix a prime $p$. Use $s\to\infty$ with $s=o(t)$, $\ell=t-1-\lceil\log s\rceil$ and $s$ disjoint blocks $x_i$ of $\ell$ fair bits in a polynomial-length word. Extra bits may be used by the simulator. There are Boolean tables $T_i$ for which
\[
                  V=\bigvee_{i=1}^s T_i(x_i)                          \tag{2}
\]
has minimum joint $L^1$ error $2^{-\alpha}-1/2+o(1)$ at any budget $B$ with $B\log p/s\to\alpha\in[0,1]$. For $\alpha>1$ the error tends to zero. Each table is the OR of its positive point indicators. There are at most $s2^\ell\le2^{t-1}$ literal conjunctions altogether, each one a private reader. Use distinct old prefixes for them at the last comparison and read a fixed label of the last tag. The other readers can be zero. The displayed comparison occurs when that label was inactive. No reader needs to store a truth table.

A node may query an affine matrix of both sides at most $t$, receiving nullity and $b$ iid uniform kernel points at cost $|D|+b$ with a valid nonempty dictionary $D$. It may ask a polynomial-size depth-three Boolean question at unit cost and has a free such Boolean leaf. The budget holds on every path. Subsequent choices can use all previous declarations. External coins are independent of the input and kernel draws. Randomization of entire trees is allowed. In fact the lower bound permits **any** fixed catalogue of $2^{\operatorname{poly}(t)}$ channels with at most $p^{tc}$ answers at integer cost $c\ge1$, with the current channel chosen by the transcript. Include the free leaf as an extra unit. The catalogue must be fixed before drawing the tables. The syntax of all allowed individual queries gives such a catalogue, even for polynomial-size circuits computing matrix entries. There is no size bound on the whole tree. The channel law includes all of the information passed to the continuation.

**Proof.** Draw the table entries independently with hit probability $q=1-2^{-1/s}$. Every possible terminal history specifies a posterior $\mu$ on words, by multiplying its channel likelihoods into the uniform law and normalizing if nonzero. There are at most $2^{\operatorname{poly}(t)}$ such posteriors, since a path gives a sequence of polynomially many action names and outputs. This counts even paths of trees designed after seeing the tables. A fixed random seed choosing a tree does not change the catalogue.

For this $\mu$, call a block value heavy if its marginal exceeds $\tau=2^{-\sqrt t}$. Disallow hits on these values, and let $L(x)$ count the light coordinates. The clipped OR has $\mu$-average $Z$ with
\[
          \mathbb E_T Z=\mathbb E_\mu[1-2^{-L(x)/s}].
\]
Changing one remaining label changes $Z$ by at most its marginal. The sum of squares of these bounds is at most $s\tau$. The bounded differences inequality gives failure probability at most $2\exp(-2t^{-4}/(s\tau))$ for deviation $t^{-2}$. This pays for **all** posteriors simultaneously. Also require each table density to differ from $q$ by at most $t^{-3}$, by the same inequality on $2^\ell$ entries. Fix a passing list. Its zero probability is $1/2+o(1)$ by independence of the input blocks. These estimates can cover any fixed polynomial description exponent, even a growing description length $2^{t^{1/4}}$ per action for large $t$.

A tree has at most $p^{t(B+1)}$ terminal histories by the branch bound and induction on remaining cost. In particular a matrix has at most $(t+1)p^{tb}\le p^{t(1+b)}$ outcomes. For each history the probability **jointly** of reaching it and having at least $a$ heavy coordinates for its posterior is at most
\[
          2^s\,2^{-a(\ell-\sqrt t)} .
\]
Indeed each heavy list has size at most $2^{\sqrt t}$, the original blocks were independent, and the history likelihood is at most one. The bound uses no independence in the posterior. For $\alpha<1$ take
\[
          a=\left\lceil\frac{t(B+1)\log p+s+t}{\ell-\sqrt t}\right\rceil .
\]
Then $a/s\to\alpha$ and the **total** exceptional mass is at most $2^{-t}$. At any leaf the conditional hit probability is at least $c=1-2^{-(s-a)/s}$ minus its conditional exceptional mass and $t^{-2}$, by the clipped test. For a zero prediction event $E$, this implies
\[
 \Pr(E,V=0)\le(1-c)\Pr(E)+o(1),\qquad
 \Pr(E,V=1)\ge\frac{c}{1-c}\Pr(E,V=0)-o(1).
\]
Since $c\le1/2$, adding $\Pr(E^c,V=0)$ gives error at least $(2^{1-\alpha}-1)/2-o(1)$. The endpoint $\alpha=1$ uses nonnegativity. A randomized prediction has this same bound by averaging, since a Boolean target makes $L^1$ error of its acceptance probability exactly the expected mistake rate.

**Matching construction.** For finite $\alpha>0$ take integer budgets and let $b=B-1$, $d=b-\lceil\sqrt b\rceil$ for large $b$, and $N=(t-d)d$. Pack the first
\[
          j=\min\{s,\lfloor (N\log p-10\log t)/\ell\rfloor\}
\]
blocks by a binary-input linear map over $\mathbb F_p$ into a $(t-d)\times d$ matrix $Z$. A random map has, at each fixed input, probability at most $2^{j\ell}p^{-N}\le t^{-10}$ of another binary preimage by the union bound. Fix a map with this average ambiguity. Query $[I\ -Z]$, dictionary $\{d\}$. The last coordinates of the samples span with failure at most $p^{d-b}$ by the dual union bound. The graph points then determine $Z$, and the transcript can select the hardwired output for the decoded blocks. Both failures are $o(1)$, and $j/s\to\min(1,\alpha)$. Predict the OR of just those blocks. Its error tends to $2^{-\min(1,\alpha)}-1/2$. At $\alpha=0$ predict zero. Choosing instead the least $d\le t/2$ with $(t-d)d\log p\ge s\ell+10\log t$ and $b=d+\lceil10\log t\rceil$ gives $o(1/t)$ error at $(1+o(1))s/\log p$ cost when $s\gg\log t$. Here $d\sim s/\log p$ follows from $s=o(t)$ and $\ell\sim t$. This establishes sharpness in the stated model.

**Scale and adversarial check.** On the actual majority-bundle word of [58X Loop 2](../seam_58x_depth2_ac0p_past_third_and_superquad_formula_isolation/SEAM_REPORT.md) used in 68X (4), the length is $\omega(tB)$ for the budget used to build it, including the logarithmic slack. For $B=t^{\beta+o(1)}$, $0\le\beta<1$, one can take $B\ll s\ll t$ with $s\ell$ fitting. Thus the proposed general representation at **that budget on that word** can have error $1/2-o(1)$. Changing the budget by subpower factors on a fixed word can change the conclusion. Increasing the word again to meet the same product lemma recreates the obstruction. Arbitrary uncharged branching on the word would also change the model.

An upfront polynomial-size Boolean screen, including a screen obtained from [OpenAI family #175, *Talagrand’s discrete-convexity conjecture*, Lemma 2.1](https://github.com/openai/math/blob/main/preprints/Talagrands-discrete-convexity-conjecture-September-23-2026/paper.pdf) as in 68X Loop 1, is already one channel. A tree which omits mass $o(1/t)$ can fill in zero there. This changes its error by $o(1/t)$. The proof counts the clipped mass on the actual posterior. It makes no inference from [OpenAI family #274, *Regular trajectories, pruning and quantum parity*, Lemma 6.4 and Propositions 6.1, 6.5](https://github.com/openai/math/blob/main/preprints/Regular-trajectories-pruning-and-quantum-parity-September-24-2026/paper.pdf) about a classical history. Their quantum regularity hypothesis is absent here.

The tables are particularly easy for a **signed** simulation. The hit count across blocks has $H$th binomial moment at most $(s(q+t^{-3}))^H/H!$. Truncated inclusion-exclusion through order $H-1$ has at most this mean absolute error by the binomial identity, negligible for $H=\lceil10\log t\rceil$. Products of table hits expand into literal conjunctions with log cost $O(tH)$. Thus the obstruction gives no lower bound on actual isolation success. An extractor evaluated only on declared samples, including [Chattopadhyay, v1, Theorem 4.1 and Lemma 4.5](https://arxiv.org/pdf/2612.20055v1) on the extended kernel as in 68X Loop 2, is already covered by arbitrary transcript processing. Even perfectly uniform outputs obey the bound. It cannot repair (2).

## Loop 2 · Whole kernels after nonlinear updates

We give two sufficient conditions for the **old OR** in (1). In each, depth $D\ge1$ queries adaptively return entire kernels, with at most $J$ base matrices in a menu on the same word. All sides are at most $t$. Coefficients of matrices and of update factors may be arbitrary field polynomials of degree at most $\lceil\log^2(t+2)\rceil$ in the word. Fix the prime. Leaves are polynomial-size depth-at-most-three $\mathsf{AC}^0[p]$ predicates. Allow $o(1/t)$ joint indicator error and specify continuations even for impossible declarations. These are semantic tests on a list of private depth-two readers. For instance a sublist of projective directions for an affine matrix uses one conjunction of modular tests per direction, with $p^d\le2^{t-1}$ sufficient for $d$ columns. We do not assume that arbitrary predicates of nonlinear whole kernels have small depth-two realizations.

Write $N_p(k,l)$ for the number of $l$-spaces in a $k$-space, zero when $k<l$. For $k\ge l$ it lies between $p^{l(k-l)}$ and $4p^{l(k-l)}$ by the ordered-basis product. All tests are **unconditional** on the fair word. They concern only the base matrix even when the update is chosen by the earlier transcript.

### Square and tall matrices

Let $u=300\lceil\sqrt{\log((J+1)(t+2))}\rceil$, $h_i=4^{D-i}u$. For each base $A$ with $d$ columns put $k_0=\dim\ker A$. Require at each $h=h_i$
\[
 \mathbb E N_p(k_0,l)\le 8p^{-l^2},\qquad
 l\in\{99h/100,4h/3\},\quad l\le d.                                 \tag{3}
\]
Observe the kernel of any polynomial matrix $M$ with the same shape satisfying $\operatorname{rank}(M-A)\le u/100$ pointwise. No symmetry or layering assumption on $M$ is needed.

At a node declare an $s$-space $S$ for every $0\le s<h$ with weight
\[
  [S\le\ker M]\prod_{s<j<h}\frac{p^j-|\ker M|}{p^j-p^s}.              \tag{4}
\]
Here and below $|\ker M|$ is expanded as $\sum_v[Mv=0]$. If $k=\dim\ker M<h$, (4) is exactly one-hot. Above cutoff the row norm at fixed $s$ is at most $16p^E$, where
\[
 E=s(k-s)+\sum_{s<j<h}(k-j)
   =(h-1)k-h(h-1)/2-s(s-1)/2\le hk-h^2/2.
\]
The 16 pays for the Gaussian binomial and the geometric denominator product. A crude all-layer bound is $16h p^{hk}$.

Use $K=\max_A k_0+u/100$ over the **base** menu. At the first true failure at layer $i$, $K\ge h$. The signed computation agrees up to there by coalescing before continuing, as in [67L-X §5A](../../lean_round67l/REPORT_67L_X_TWOGEN_ADAPTKERN.md) and 68X (2). Even the wrong continuations have later cutoffs summing to at most $h/3$. Hence the pointwise error is at most
\[
 1+\left(\prod_{j\ge i}16h_j\right)p^{(4/3)hK-h^2/2}.
\]
For a value $K=k$ the probability is at most $8Jp^{-l(k-h/100)}$ whenever $l\le k-h/100$ is one of the indicated tiers. Only orders supporting that tier can cause the event. Use $l=99h/100$ until $k/h=4/3+1/100$, then $l=4h/3$. In units of $h^2$ the first net exponent increases to the left limit
\[
 (4/3-99/100)(4/3+1/100)-1/2+99/10000=-13/450.
\]
The second is constant $-73/150$. This proves the requisite strict margin, including rounding since all the listed tiers are integral.

### Alternating bases with arbitrary factored updates

Now let $u=1000\lceil\sqrt{\log((J+1)(t+2))}\rceil$, $h_i=8^{D-i}u$. For an even-order alternating $A$ require only
\[
 \mathbb E N_p(k_0,l)\le 8p^{-l(l-1)/2},\qquad
 l\in\{h,23h/20\},\quad l\le d.                                        \tag{5}
\]
Here $d$ is its order. Query $M=A+UV^\top$ for any two $d$ by $b$ polynomial matrices with $b\le u/1000$. The answer may even include the base kernel and the solution space of $Ax+Uy=0$. The update can be nonsymmetric and destroy even rank. Here the degree bound applies to the factors separately. For example $e_1e_1^\top$ applied to a two-by-two zero matrix already does so.

**Do not interpolate on the updated parity.** Use (4) for $A$ with $s,j$ even. The base nullity is even by splitting off nondegenerate alternating two-planes, valid also in characteristic two. On declaration $S$ choose a fixed basis matrix $P$ for $S$ and a complement $C$ of $S$. Pin every entry of the declared $H=P^\top U$. Compute a fixed basis $y_j$ of $\ker H$ from the declaration. For each $j$ guess a vector $x_j\in C$ and require
\[
             Ax_j+Uy_j=0 .                                            \tag{6}
\]
Pin $V^\top$ on the columns of $P$ and on all $x_j$. On a correct declaration, $\operatorname{im} A=(\ker A)^\perp$ gives exactly the admissible $y$ in $\ker H$. Every lift (6) in the complement is unique. Thus $S\times0$ and $(x_j,y_j)$ span the full solution space. Intersect with $y=V^\top x$ using only the pins and project to $x$. This gives exactly $\ker M$.

On a wrong declaration of nonzero weight, $S\le\ker A$. For any liftable $y_j$ the number of choices is $p^{k_0-s}$, since $C\cap\ker A$ has that size. The pins have unique true values for any fixed guesses. Hence the entire extra multiplicity is at most $p^{b(k_0-s)}$. Enumerating a new independent basis of the whole stacked kernel would lose this bound. The estimate applies even when $U,V$ depend on the same bits as $A$.

For $k_0\ge h$ the exponent of the unaugmented row at dimension $s$ is at most $h^2/3+h(k_0-h)$ by [68X (7)–(8)](../seam_68x_pruned_adaptkern_and_formula_or_past_certsep/SEAM_REPORT.md). In fact the difference between that bound and $s(k_0-s)+\sum_{s<j<h,\ j\ {\rm even}}(k_0-j)$ is
\[
       (3s-h)^2/12+(h-s)/2+((h-s)/2+1)(k_0-h).
\]
Let $k$ be the largest base nullity on the word. At the first overflow the current lifts cost at most $hk/1000$ in the exponent. Every later row costs at most $16h_j p^{(1+1/1000)h_j k}$ and $\sum_{j>i}h_j\le h/7$. The combined exponent is at most
\[
      h^2/3+h(k-h)+(18/125)hk,\qquad
      18/125=1/1000+(1+1/1000)/7 .
\]
For $h\le k<23h/20$, subtract $h(h-1)/2+h(k-h)$ from (5) by the same union bound. The remainder is at most
\[
          \left(-1/6+(18/125)(23/20)\right)h^2+h/2
                =-(2/1875)h^2+h/2.
\]
At $k=l=23h/20$ the second decay exponent improves by $(l-h)(l-h-1)/2$. Its subsequent slope $23/20$ in units of $h$ strictly exceeds $1+18/125$. This argument allows repeats and arbitrary correlations. It uses different tiers from 68X (6a).

### Summation and isolation for both cases

Suppose $h_1=t^{\beta+o(1)}$ with $\beta<1$. At either first failure the leading additive one is absorbed by doubling the positive upper bound. The product of row prefactors costs $2^{O((1+\log h)^2)}$. Sum over $O(t)$ possible maxima and $D=O(\log t)$ depths with the factor $8J$. The displayed choices of $u$ make the error $o(t^{-10})$ even in (5). This controls all false suffixes. For real signed expansion on all words, a node has at most $p^{O(th)}$ declarations and absolute coefficient mass at most $p^{O(th)}$. Indeed each interpolating factor costs at most $2p^t$, and all vectors, bases and pinned tables together use $O(th)$ field elements. Each term before the leaf is a conjunction of polynomial equations on the original bits. The whole tree has log mass $O_p(th_1)$ by geometric summation.

Use the product lemma of [58X Loop 2, steps 1–6](../seam_58x_depth2_ac0p_past_third_and_superquad_formula_isolation/SEAM_REPORT.md) with depth three and $T=C_p(t+1)h_1$ large enough for this mass. We spell out the extension to polynomial pins. First simulate the leaf as in that lemma. Multiplying by the extra conjunction cannot increase any previously charged absolute error. Keep its equations as a list throughout restrictions, substituting constants or signed literals. At step 6 append these equations to each final conjunction, after writing complements by subtraction. For equations $P_i=0$ use the real identity
\[
 [\forall i,\ P_i=0]=1-\frac p{p-1}\mathbb E_\lambda
          [\textstyle\sum_i\lambda_i P_i\ne0]
\]
with independent uniform coefficients. The last indicator is a Boolean field polynomial by powering to $p-1$. Its degree is $O_p(\log^2 T)$ including the pins. The external input is [Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola, TR26-208 rev. 1, Theorem 1](https://eccc.weizmann.ac.il/report/2026/208/revision/1/download/#page=2), correlation at most $(4D_0/\sqrt{\ell_0})^{k_0'}$ against XOR of $k_0'$ disjoint odd $\ell_0$-bit majorities for Boolean degree $D_0$ over the field. The $\ell_0\ge\log^6(T+2)$ and surviving $\Omega(T\log^2 T)$ groups of 58X suffice. As there, no restriction is sampled conditionally on a pin. The gap per term is at most $2^{-6T}$. Alternatively with constant leaves one can use the pure zero-system word of that lemma. Thus
\[
      n=t^{2+\beta+o(1)},\qquad
      \mathrm{value}=(2+o(1))/t=n^{-1/(2+\beta)+o(1)}.                 \tag{7}
\]
For $J\le2^{O(t)}$, (3) permits $D\le(\log t)/8$ for $4/11$, and (5) permits $D\le(\log t)/12$ for $4/11$ or $D\le(\log t)/16$ for $16/43$, with padding to the advertised scale. Polynomial menus and $D=o(\log t)$ give $1/2$.

**Realization and limits.** Uniform independent entries of an $a$ by $d$ matrix, $a\ge d$, give fixed $l$-space containment $p^{-al}$. Independent upper entries in the alternating case give $p^{-dl+l(l+1)/2}$ by a basis change. Multiplying by $N_p(d,l)$ gives (3) or (5) with constant four. On fair bits choose independent random linear forms for these entries. Every nonzero combination of an independent list of defining equations for any one such containment has a uniform coefficient vector. There are $J(t+1)^2 p^{O(th_1)}$ choices including the spaces and frequencies. On $m_0\gg_p th_1+\log J$ bits a binomial tail and union bound ensure weight at least $m_0/4$ simultaneously. Fourier inversion gives relative error $o(1)$ since nontrivial bit frequencies have modulus at most $\max_{a\ne0}|(1+e^{2\pi i a/p})/2|<1$. The word has this slack. The tests transfer to correlated copies with the same marginal laws. No such estimate for a general list is implied. Simply embedding $M$ as the off-diagonal blocks $M,-M^\top$ doubles square nullity. Uniform square matrices have zero-matrix probability $p^{-d^2}$, already too large for the alternating tier $l=2d$ when that tier is tested.

## Loop 3 · The star-cover transfer

**STOP: 68S.cliqueeval → 68X.cliquekern for a general probability representation.** In [68S Loops 1–2](../seam_68s_xiao_q5_frege_and_past_n2logn_resmod6/SEAM_REPORT.md) the common principal submatrix stabilizes an oriented eigenvector used to construct a local operator evaluation. Fourier projection takes place over $\mathbb Z[\omega_5,1/5]$ and the relevant reductions are at two and three. The minimum-growth argument compresses ORs on a common nonzero vector. It supplies neither a pointwise scalar distribution of real answers nor a small list of ordinary word-matrix nullities. A rank estimate on a subspace does not specify a likelihood for each word.

**Exact local countermodel.** Use three centers $0,1,2$ of the path-expanded clique with cross labels $x,y,z$ on $01,02,12$ modulo five. Each path has three vertices. Give demand one to the first vertex of path zero, zero elsewhere. The path sums require
\[
                    x+y=1,\qquad z-x=0,\qquad -y-z=0 .
\]
On each star give equal masses $1/5$ to the five pairs solving its equation. In path order write $c_j$ for signed cross divergence (zero on the diagonal), and $\beta_i=[i=0]$. The two directed path labels are $\beta_i-c_0,\ \beta_i-c_0-c_1$. Thus all three vertex constraints on that star hold exactly. Shared cross labels have identical uniform marginals, including their one-hot encodings. Of the 125 full cross assignments exactly 65, 45, 15, 0 satisfy zero, one, two, three of the equations. The sum obstruction is $0=1$. A joint law must pay at least one unit of total violation probability. This is a finite counterexample to gluing compatible local laws. It makes no small-order spectral assertion. For the actual large 68S operator construction, a joint scalar law satisfying every local vertex clause with probability one is impossible by the same sum. And even a wholly different compiler into the short real histories of 68X faces (2).

**What does transfer.** If two ordinary word matrices agree off rows and columns in $I$, $|I|=a$, their difference factors as $E_I R+C E_I^\top$, where $E_I$ inserts the selected coordinates, $R$ consists of the changed rows of the difference, and $C$ consists of the changed columns with those rows zeroed. Rank drift is at most $2a$, attained by the binary swap versus zero with one center. This proves two useful positive statements.

* For a known base nullity dictionary $D_0$ on the incoming support, a perturbed dictionary lies in $(D_0+[-2a,2a])\cap[0,d]$. If the base nullity is queried first, the perturbed question costs at most $4a+1$ dictionary units in addition to samples. Charge both queries and all adaptive choices. This is a containment-free instance of [68X (3)–(4)](../seam_68x_pruned_adaptkern_and_formula_or_past_certsep/SEAM_REPORT.md). The rank argument itself allows the edited coordinates to vary with the word.
* In Loop 2, when the edited rows and columns are specified by the transcript, the displayed factorization preserves entry degree. In (5) it suffices that $2a\le u/1000$. Even a single center can change linearly many entries. A word-dependent choice there must still furnish polynomial factors. In (3) only the pointwise rank bound and degree of the actual matrix are needed.

The common minor alone does not control the base dictionary. Even with no edits a free diagonal of $d$ fair bits realizes all $d+1$ nullities. Likewise the parity of a skew lift gives no small dictionary by itself.

## Loop 4 · Two arbitrary bisections, and why one cannot replace them

Reset the address parameters. Use an even number $r$ of bits. Ranks of truth matrices are over $\mathbb F_3$, ranks of bilinear forms over $\mathbb F_2$, and correlations use real signs. A cut partitions the **coordinates** of the address. Each residual disjunct can select its own cut.

### The common two-block calculation

Use [Cao, Qi and Wang, *Separating PHcc from PSPACEcc via Walsh–Hadamard Rigidity*, v1, Theorem 1.1](https://arxiv.org/pdf/2612.21418v1#page=2). For $q\ge100$ over any field of characteristic different from two, rank at most $2^{\sqrt q}$ requires more than $2^{2q}/512$ disagreements with the order-$2^q$ Walsh matrix. We use the following consequence of [68X (11)–(13)](../seam_68x_pruned_adaptkern_and_formula_or_past_certsep/SEAM_REPORT.md). For a sign $\chi$ of a bilinear form of rank $q$ times arbitrary row and column signs, and Boolean $V_i$ of total indicator rank $R$ across the two blocks,
\[
 \left|\mathbb E\,\chi\left(1-\bigvee_i V_i\right)\right|
       \le O\left(\frac{\log(2+R)+\log(2q)}{\sqrt q}\right).          \tag{8}
\]
The same estimate holds for the sign of the OR, or with an extra rectangle indicator. Use separate invertible linear changes and freeze surplus coordinates. For a rectangle indicator $L$ and a sign approximator $S$, average the two sign matrices $LS\pm(1-L)$, each of rank at most $\operatorname{rank}_3 S+2$. Restriction and local permutations preserve rank.

For clarity, the sign-matrix estimate used here follows by translating an approximator of advantage $\eta$ uniformly in both arguments, correcting by the row and column Walsh phases. This equalizes success at $(1+\eta)/2$ entrywise. For $\eta\ge1/q$ take $L=\lceil100/\eta^2\rceil$ independent trials. The positive count has the correct majority and is in the integer window $L/2\pm L\eta$ except with probability $\le2e^{-L\eta^2/8}<1/512$. On that window $[a,b]$ majority is represented by elementary symmetric polynomials through degree $b-a$. The matrix $\binom{a+i}j$ factors by Vandermonde into two unit triangular matrices, so interpolation works modulo three. For input sign rank $R'$ the resulting log rank is $O(\eta^{-1}(\log(2R')+\log(2q)))$ by the entrywise product rule. Averaging and Theorem 1.1 give the estimate. For the OR, $B=(\sum_i\lambda_i V_i)^2$ with uniform independent ternary coefficients is a bit of rank $\le R^2$ and $\bigvee V_i=(3/2)\mathbb E B$ over the reals. Apply the sign bound to $1-2B$ and the constant. The benefit is paying once for the entire list.

### A table hard on many different cuts

Choose a squarefree homogeneous quadratic $F_0$ on $r$ bits so that for **every** disjoint $X,Y$ of equal size $h\ge C\log r$, the cross-coefficient matrix has rank at least $h/2$. Independent fair coefficients suffice. For a fixed pair this is a uniform $h$ by $h$ binary matrix. Rank below $h/2$ forces a kernel containing an $\lceil h/2\rceil$-space, with probability at most $4\cdot2^{-h^2/4}$ by the Gaussian count. Sum over at most $r^{2h}$ choices and $h$. Fixing every other bit gives (8), since all remaining terms in the exponent are local. The table costs $O(r^2)$ gates. The pad in the lift supplies balance.

Orient the private cuts in a list of $K\le2^{O(t)}$ terms, and give each coordinate its membership string in those cuts. If two complementary strings occur at least $h$ times each, take $X,Y$ in those classes. After fixing the rest each private matrix restricts to its own submatrix, possibly transposed. If private log ranks are $O(t\log m)$, (8) gives gap
\[
                    O((t\log m+\log r)/\sqrt h).                     \tag{9}
\]
No product of the number of cuts with this bound is needed. One can select the pair after seeing the list. The criterion suffices also when up to $O(t\log m)$ coordinates per term are on the wrong sides of these two sets. Pin them separately per term and sum the disjoint restricted rectangles times the matrices, paying a factor two per pin.

For **any two** bisections on $r$ bits, the four cell sizes are $a,r/2-a,r/2-a,a$ in binary order. Thus $h\ge r/4$. For $k$ cuts with complementary cells of equal sizes one has $h\ge r/2^k$ by pigeonhole. This includes $k\le c\log r$ for fixed $c<1$, with the reduced exponent in Loop 6. In general the criterion permits exponentially many distinct cuts, for instance arbitrary repartitions outside two fixed linear-size sets. It can fail with just three bisections. Equal classes with signatures $111,100,010,001$ have no opposite pair. The dyadic displacement in [OpenAI family #379, *Paths, trees and grids separate Valiant's hierarchy*, Lemmas 6.2–6.3](https://github.com/openai/math/blob/main/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026/paper.pdf) concerns slot coefficients and geometric width. The missing opposite pair is a combinatorial issue even with one cut per tree. We use direct pins instead of assuming a geometric price bounds their number.

**Syntax.** For each term separately, cut $b$ wires of its binary formula tree so all components have input occurrences on only one side of that term's cut. Guess the $b$ bits. Each accepting consistent guess is a rectangle and guesses are disjoint by deterministic evaluation. This gives rank $\le2^b$ for either basis, counting occurrences. A separate sufficient condition is at most $2^b$ distinct subfunctions after assigning one side. In particular (9) covers $b=O(t\log m)$ with no shared tree. The rank of a system of $b$ affine binary equations is $\le2^b$ across every cut by grouping left syndromes. This retains the separated graph lists of [66X (9)–(12)](../seam_66x_high_chain_mass_ac0p_and_shared_score_or/SEAM_REPORT.md), including the triangular control change costing $O(\log^2 r)$ additional pins. For the smaller polynomial tag counts below, the same 66X estimates apply since $t\gg\log^2 m$ and $2^{t/2}\gg m^{1/2}$. Thus the OR can still have distance $1/2-o(1)$ from every single-bank certified OR. We do not import the simultaneous score-bank conclusion for the new quadratic table.

### Sharp separation at two

Take $4v$ payload bits in four equal cells and two selector bits, one unused. Use the two crossing payload bisections grouping the four cells by their first and second binary indices. On each side of each bisection put a quadratic with the universal cross-rank property above, in its own $2v$ variables. Let $Q_i$ be the XOR of its two side quadratics. The two terms $[e=i]Q_i$ for $i=0,1$, where $e$ is the first selector, have indicator rank at most **two** across their own bisections, putting one selector on each side. The XOR is the disjoint union of the two unequal-bit rectangles. These are $O(r^4)$-leaf De Morgan formulas by balanced parity of $O(r^2)$ products, and $O(r^2)$ leaves over $B_2$.

Consider any proposed common bisection of all $4v+2$ coordinates. At least one of the four payload halves has $\ge v/3$ bits on either side of it. Otherwise each half has a strict preferred side with fewer than $v/3$ exceptions. Opposite preferences on intersecting halves would cover their whole $v$-cell intersection by fewer than $2v/3$ exceptions. The intersection graph is connected. A single preference contradicts balance even allowing both selectors for large $v$. Fix $e$ to the corresponding term, fix the other selector and all other payload bits outside two equal subsets of size $\lfloor v/3\rfloor$ on that half. The target now has bilinear rank $\Omega(v)$ up to local signs. By (8), any OR with log total rank $o(\sqrt r)$ on the common cut has error $1/2-o(1)$ or larger on this selector fiber, hence **at least $1/4-o(1)$** overall. Conversely keep one term, predicting zero on the other fiber. Each $Q_i$ is balanced to $o(1)$ by the same slice argument, so this attains $1/4+o(1)$. This separates classes of approximants. It does not use a high rank of the OR itself as a proxy for a termwise lower bound.

## Loop 5 · Incompatible cuts via higher differences

Fix $d\ge1$ independent of scale. There is a homogeneous squarefree binary form $F_d$ of degree $d+2$ with this simultaneous property. Choose disjoint sets $X,Y$ of size $h\ge C_d\log r$ and nonzero vectors $v_1,\ldots,v_d$ supported on disjoint additional sets $W_1,\ldots,W_d$ of size $h$ each. In $\Delta_{v_1}\cdots\Delta_{v_d}F_d$, with binary additive differences, the cross form on $X,Y$ has rank at least $h/2$, whatever the other bits.

Indeed each difference lowers degree by at least one. A contributing monomial for the coefficient of $x_i y_j$ must have exactly one further coordinate in each direction support. That coefficient is the XOR of the corresponding independent coefficients of $F_d$. These are nonempty disjoint lists across $(i,j)$. For fair random coefficients the same rank failure estimate as in Loop 4 applies. There are at most $r^{(d+2)h}2^{dh}$ choices per $h$. The union bound works for a sufficiently large fixed $C_d$. Evaluation needs $O_d(r^{d+2})$ gates.

### A sufficient condition without opposite cells

Fix the unused coordinates fairly. Suppose the residual OR can be grouped as
\[
                G\ \vee\ B_1\ \vee\cdots\vee\ B_d .
\]
For each fixed $w=(w_1,\ldots,w_d)$, $G$ is an OR across $X,Y$ with total rank at most $R$. For every $j$, the entire bucket $B_j$ can be computed from the other variables and **one message** $\sigma_j(w_j)$ with at most $2^{c_j}$ values. The map itself uses just $w_j$ and the previously fixed outside coordinates. Buckets can depend arbitrarily on both $X,Y$ and on all other auxiliary blocks. Each bucket can be a large list with many different underlying cuts. The bound below applies also if these descriptions become available only after fixing the outside. The live sets must be selected without inspecting their bits.

For $\chi=(-1)^{F_d}$ the result is
\[
 \left|\mathbb E\chi(1-G)\prod_{j=1}^d(1-B_j)\right|^{2^d}
 \le \sum_{j=1}^d2^{c_j-h}
             +O_d\left(\frac{\log(2+R)+\log r}{\sqrt h}\right).       \tag{10}
\]
The empty list gives the constant estimate as well, so convert to signs by doubling and subtracting the constant.

**Proof.** Condition on the vector of messages. Within this conditioning the $w_j$ are independent uniform points in their own cells, and $X,Y$ remain fair and independent. Each factor $1-B_j$ now misses $w_j$. Apply Cauchy–Schwarz to the outer average over all variables except $w_1$, dropping the bounded factor that misses $w_1$ and duplicating $w_1$ inside. Repeat for $w_2,\ldots,w_d$. At step $j$ every copy of its missing factor still misses $w_j$. The resulting bound is the average of the product of $\chi(1-G)$ over the $2^d$ corners, using two independent conditional draws per auxiliary block and the same $X,Y$ throughout. Jensen permits the message average outside this bound. The probability of equality in block $j$, averaged over its message, is the number of nonempty cells divided by $2^h$. Charge one on any collision.

On the remaining draws all $v_j=w_j^0+w_j^1$ are nonzero. The product of signs is the sign of the mixed difference. The product of avoidances is avoidance of the concatenated lists of rank sum at most $2^d R$. Apply (8) after the differences. No sum of absolute errors over the message alphabet is incurred.

**Three bisections.** Take the large complementary classes for the first two cuts. Within each take the larger half for the third cut, leaving at least $\lfloor r/8\rfloor$ positions each. Use $d=1$ and $h=\lfloor r/8\rfloor$. If the halves differ on cut three, all three lists can go into $G$, with an arbitrary disjoint $W_1$. Otherwise take $W_1$ in the opposite side of the third cut and use its list as $B_1$. This works whenever that list has a common summary of $W_1$ of length $\le h/2$. For example, if the sum of the **ranks** in the third list is at most $h/(2\log 3)$, send all right factor vectors from ternary rank factorizations, after fixing outside bits. Another case allows exponentially many terms of exponential rank with arbitrary use of a common $O(t)$-bit message, e.g. parity checks or outputs of subformulas on $W_1$. The factorization method charges rank itself. A log-rank bound on each term alone does not pay this bill.

The four signatures at pairwise Hamming distance two of Loop 4 illustrate the distinction. Put $X,Y$ in two classes separated by the first two cuts and together on the third. Terms on their common side of the third cut can compute arbitrary functions of both groups while varying with a short summary of the opposite class. The difference removes this whole bucket. Simply fixing all auxiliary bits before using a quadratic table leaves those terms free to compute the target on $X,Y$. Also, individual short messages need not give a common one. The family of coordinate projections on a whole $h$-bit block has $2^h$ distinct joint outputs. Only the information needed for the bucket OR must be sent, but that too can be large, as shown by indexing a requested projection with the other variables.

## Loop 6 · Many private formula trees, a signed overlay and the lift

### Sparse interactions with no restriction on the list of partitions

Use $F_0$. Each disjunct may combine local Boolean factors on arbitrary subsets of the $r$ variables. Its **interaction graph** has a clique on the scope of each factor. Factor scopes and graphs are private, selected after the table is fixed. Suppose each graph has at most $M\le C r^{1+\kappa}$ edges with fixed $0\le\kappa<1$. Permit a conjunction, parity, or any symmetric Boolean function of polynomially many factors. For conjunction and parity alone the number of factors is immaterial. This restriction is on a decomposition of each truth function, including guards. Counting only pairs at the bottom gates of an arbitrary binary formula would be unsound.

Take $K\le 2^{C' t}$ terms and put
\[
 h=\left\lfloor r^{4(1-\kappa)/7}/\log^3 r\right\rfloor,\qquad
 t=\left\lfloor r^{(1-\kappa)/7}/\log^2 r\right\rfloor.
\]
Choose two disjoint uniform size-$h$ sets $X,Y$. For $a=t$, the probability some term has a matching of $a$ crossing edges is at most
\[
 K\binom{M}{a}\frac{2^a(h)_a^2}{(r)_{2a}}
           \le K\left(\frac{8e_{\rm nat}M h^2}{a r^2}\right)^a=o(1). \tag{11}
\]
Here $(n)_j$ is the falling factorial. If $M<a$, the left side is zero. The exact fraction assigns two orientations to each disjoint edge. The ratio in parentheses is $O(1/\log^4 r)$ by the chosen powers. Hence some single pair works for the whole list. Its selection may depend on all the syntax, since the quadratic property holds on every such pair.

For each term take the endpoints of a maximal crossing matching, fewer than $2t$ coordinates. Every crossing edge meets those endpoints. Freeze the outside bits and enumerate the endpoint pins **per term**. No surviving factor then contains both colors since its scope was a clique. A conjunction is a rectangle, parity has bit rank at most two, and a symmetric combiner has rank at most one plus the number of factors by grouping rows by their left count. Multiplying by the pin rectangle and summing gives log rank $O(t+\log m)$ per term. Apply (9), which is $o(1/t)$ since $t^2/\sqrt h=O(\log^{-5/2} r)$ with $r$ a fixed power of $m$. Even the larger log rank $O(t\log m)$ works. One can consequently add arbitrary $O(t)$-equation affine systems to the list, or intersect a term with one, by rank submultiplicativity. Arbitrary literal guards on a term are rectangles.

A width-$w$ tree decomposition of a factor graph on the **variables with these scope cliques** implies at most $wr$ edges. Indeed remove redundant leaf bags contained in their neighbors. A vertex private to a remaining leaf occurs only there and has degree at most $w$. Delete and iterate, using any vertex in a final single bag. In particular each term may use its own bounded-treewidth graph, or even width $O(r^\kappa)$. The graph of binary formula gates alone is always a tree and supplies no such inference. The parity of any private matching of pair products fits this result, as do arbitrary selector pins on those parities. The finite replay includes seven incompatible matchings whose union is complete on eight bits.

**Planar test.** The [60X Loop 2 planarization](../seam_60x_syntax_past_table_log_and_uncapped_depth2_ac0p/SEAM_REPORT.md) puts $(R_aR_b)\vee(R_cR_d)$ at the crossing of $ab$ and $cd$. Whenever terminals are retained in the OR, the crossings are redundant pointwise. Thus all the terminal-list bounds apply to that planar enlargement regardless of the cuts at the crossing formulas. Even in a sublist, a crossing can be split into two pairwise conjunctions, for instance preserving the sparse scope bound up to a factor two for terminals which are conjunctions. This observation uses actual formulas. The `planar_log` countermodel allowed arbitrary terminal functions under small joint tests. Planarity of the hit graph alone still implies none of these hypotheses.

### Additional literal clauses without a count bound

For the two-cut or large complementary-cell case of Loop 4, take $h=\Omega(r)$, $a=\lfloor r^{1/5}\rfloor$, $t=\lfloor r^{1/5}/\log^2 r\rfloor$. Add an arbitrary OR of literal conjunctions of width at most $a$. Let $H$ denote its avoidance. Use [OpenAI family #112, *Beyond the Square-Root Exponent for Depth-Three Boolean Circuits*, Lemma 3.1, (3)–(5)](https://github.com/openai/math/blob/main/preprints/Beyond-the-Square-Root-Exponent-for-Depth-Three-Boolean-Circuits-September-23-2026/main.pdf). At independent live density $\rho=1/(16a)$ with fair fixings, reduction of this width-$a$ CNF to width one has a nonnegative weight of expectation $\le(1-\theta)^{-1}$, where
\[
       \theta=\sum_{i=2}^a \binom ai(2\rho/(1-\rho))^i
              \le e^{2/15}-1-2/15 <1/2 .
\]
For every real test on each restricted cube its absolute correlation with $H$ is at most the weight times the largest absolute correlation with a width-one CNF. The simultaneous quantifier allows $\chi(1-V)$ as the test for the other list $V$.

Except with probability $\exp(-\Omega(h\rho))$, both colors keep at least $\lfloor h\rho/2\rfloor$ bits. Trim to that many on each side by locations and freeze the rest fairly. A narrow CNF is a rectangle or zero. The bilinear rank now comes from the universal submatrix property, with no need to keep matched pairs. Bound the supremum uniformly by $O((t\log m+\log r)/\sqrt{h\rho})=o(1/t)$, since $t^2\log m/\sqrt{h\rho}=O(\log^{-3}r)$. Multiply by the mean weight. On bad restrictions charge one for the original product, without applying the weight. The constant estimate and $2H(1-V)-1$ give the sign result. This argument improves the surviving dimension from order $h\rho^2$ for a fixed matching to order $h\rho$.

### Quantifiers and isolation exponents

Fix $0<\epsilon<1$, $\delta=\epsilon/100$ and growing powers of two $m$. Take $r=2\lfloor m^\delta/2\rfloor$. Use $F_d$ for the chosen constant $d$ with $d\delta\le1$, allowing $d=0$. The gate cost is $O_d(mr^2)$. Use the balanced word $f(z,e)=e\oplus F_d(Az)$ with $m$ fair bits in $z$ and a full rank binary address map $A$ as in [64X (10)–(14)](../seam_64x_moonshot_unrestricted_ac0p_and_formula_isolation/SEAM_REPORT.md). The number of variables with padding is $\Theta(tmr^2)$. A raw affine address literal costs $O(m^2)$ De Morgan leaves or $O(m)$ full-basis leaves via parity trees.

Import the simultaneous restriction and replay lemma there, including [Tal, Theorem 1.2](https://eccc.weizmann.ac.il/report/2014/048/download/#page=3) for expected minimum De Morgan size $O(\lambda^2 S+\lambda\sqrt S)$ at density $\lambda$, and mere surviving occurrences for $B_2$. For $\gamma=2,1$ respectively, start with $\le n^{\gamma+1-\epsilon}$ leaves per reader. After fixing the other data and pad, replay on one common uniform address gives $\le 2^{O_\epsilon(t)}$ terms of size $\le\lceil m^{1-\epsilon/3}\rceil$ and joint error $o(1/t)$, including omitted branches and rank failure. The same proof applies at the smaller polynomial $t$ here. Its starting envelope only decreases, $t\gg\log m$ pays for the batches, and the last $2r$ columns miss rank with probability at most $2^{-r}$. Require the **resulting OR with all live guards** to satisfy the chosen sufficient condition on good comparisons, or have a replacement meeting it with additional joint error $o(1/t)$ on average. A list already expressed on the address can be used directly. No assertion is made that an arbitrary inverse basis change preserves a prescribed graph.

If $t=r^{\lambda+o(1)}$ with the stated logarithmic savings, (1) yields value $(2+o(1))/t$ on the indicated family and hence the upper bound $n^{-\lambda\epsilon/(100+(2+\lambda)\epsilon)+o(1)}$ for the minimum. The following choices summarize the bounds.

| Residual condition | Tag power $\lambda$ | Isolation exponent |
|---|---|---|
| Two arbitrary bisections or linear-size opposite cells | $1/4$ | $\epsilon/(400+9\epsilon)$ |
| Opposite cells of size $\Omega(r^{1-c})$, $0\le c<1$ | $(1-c)/4$ | $(1-c)\epsilon/(400+(9-c)\epsilon)$ |
| Loop 5 with $h=\Omega(r)$, $c_j\le h/2$ | $1/(2(1+2^d))$ | $\epsilon/(200(1+2^d)+(5+4\cdot2^d)\epsilon)$ |
| Three-cut example with one short message | $1/6$ | $\epsilon/(600+13\epsilon)$ |
| Sparse scopes as in (11) | $(1-\kappa)/7$ | $(1-\kappa)\epsilon/(700+(15-\kappa)\epsilon)$ |
| Additional unrestricted width-$r^{1/5}$ literal list | $1/5$ | $\epsilon/(500+11\epsilon)$ |

Use $t=\lfloor r^\lambda/\log^2 r\rfloor$ throughout. For (10), $t^{1+2^d}\log m/\sqrt h=o(1)$, which pays for all the square roots. For other fixed $d$ one can decrease $\delta$ to fit the evaluation cost and use $\lambda\delta/(1+(2+\lambda)\delta)$ directly. Padding between bounded-ratio scales or working on the displayed sequences leaves the exponents unchanged.

**Remaining question.** Three arbitrary bisections with all three buckets allowed unrestricted individual log ranks $O(t)$ still lack a proof here. The two-cut separation concerns approximation of the example by a common-cut OR. It gives no counterexample to isolation for a different hard table. None of the sparse graph, short message or opposite-cell assumptions follows from a general residual leaf bound.

### Replay and audit

Run from the repository root.

~~~sh
p=rhofloor/sketches/blueprints/seam_69x_general_ac0p_kernel_rep_and_arbsplit_wh_rigidity/probe_seam69x.py
taskset -c 4 python3 "$p"
taskset -c 4 python3 -O -W error -B "$p"
taskset -c 4 ./tools/mutate "$p" --data-checks --check-opt
taskset -c 4 ./tools/mutate "$p" --seed 69 --limit 16 --check-opt
~~~

* **Lookup.** With three 8-entry tables containing two hits each, the misses on the 512 inputs after reading zero through three blocks are 296, 168, 72, 0. A separate weighted posterior checks all 64 labelings and clipped mean $29/90$. Exhaustive graph recovery on spanning triples gives 42 of 64 binary and 624 of 729 ternary triples. This checks the fixed-read construction and bounded differences calculation, without extrapolating an optimal finite simulator.
* **Kernels.** The three first samples select ternary dictionaries of lengths 2, 3, 4 with different exact support histograms. The replay checks 390 consecutive-layer norms, all 512 binary three-by-three bases with a nonlinear edit, 5,950 spaced-layer deficits and 16,384 alternating four-by-four rank-one updates. The updated kernels have sizes 1, 2, 4, 8, 16 with counts 3,808, 8,400, 3,710, 435, 31. It counts lifts also on false zero-space declarations and checks the exponent margins $-13/450$ and $-2/1875$ exactly.
* **Star transfer.** The three lists of five path completions are checked on the vertices and overlaps. All 125 cross assignments and all eight binary one-center completions are counted. A separate regression for the 68X two-versus-one switch example derives the support from the actual outputs, checks strict dominance and rejects equality.
* **Cuts.** The eight-bit quadratic gives ranks two and three on 120 and 160 unordered disjoint three-set pairs, with 1,120 full slice rank checks over $\mathbb F_3$. The two-bisection selector test exhausts all 252 oriented five-five cuts with the best divided-half minority one on 32 cuts and two on 220. The seven-matching test additionally exhausts 924 cuts. The OR compression checks every ternary coefficient vector on four bits.
* **Differences.** For the six-bit cubic, the 135 mixed matrices have ranks one and two with frequencies 63 and 72. All 540 slices are checked. Two message cells have Cauchy squares $25/256,1/64$ and corner means $3/8,5/16$.
* **Sparse scopes.** On an eight-cycle the 280 unordered pairs of disjoint three-sets give matching sizes zero through three with counts 4, 56, 156, 64. Two specified independent edges both cross with probability $3/35$. For width three the full tails at densities $1/16,1/48$ are $188/3375$ and $572/103823$, including the cubic terms. The crossing gadget checks all 16 assignments.

The final probe SHA-256 is `384392c2da58334ef312e8a4f1e32f199421e3a92ee6db878aeab57107d1a49d`. Both baselines exited zero with empty stderr and identical 651-byte stdout of SHA-256 `c3d80d39b2d498b348f58fadcc698ab4eee6bb5dcf5e170d809ec82f273c1d09`. The 19 records bind the entire returned data, including all dictionary sizes and rational thresholds. Both modes rejected **365/365** scalar data changes at their designated first obligations and killed **16/16** source edits by exception from 2,299 candidates. Earlier samples exposed an unchecked Cauchy square, a loose inequality and equivalent union edits on disjoint sets. The final version checks the exact square and deficit, tests union cardinality on overlapping sets too, and counts oriented edge assignments by side. These are finite and sampled checks. They do not verify the asymptotic arguments, the named external inputs or a Lean formalization.
