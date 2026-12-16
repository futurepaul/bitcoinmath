# Seam 23B · Exact positive sums, ambiguity and trivalent cuts

## Decisions

| Attack | Verdict | Result |
|---|---|---|
| 1a | **ESCALATE** | Every length has a designated verifier with $\Theta(n+1)$ paths on each member and none otherwise. Even the order of the worst-case ambiguity is sharp relative to an oracle, with rational weights. |
| 1a | **KILL** relativizing Boolean closure | One oracle defeats every fixed Boolean operation except constants and conjunctions of projections. Even complement of UP can fail NP/poly. The two-sided part of $\mathcal N$ supports adaptive reductions and can strictly exceed P/poly. |
| 1b | **MUTATE** | One-sided SAT gives linear ambiguity, distinct-output counts as high bits of positive counts, and smart PromiseUP access for approximate counting and sampling. Two-sided SAT gives a uniform symmetric collapse with two parallel NP queries. Even uniform two-sided unambiguity can fail to give a sampler with access to the base oracle alone. |
| 2a | **ESCALATE** | Across arbitrary balanced cuts of a bounded-degree edge predicate, complex signed versus nonnegative treewidth separates logarithmic from linear on a promise. Even the OR of two unique hits has a superpolynomial volume separation at logarithmic treewidth. |
| 2b | **ESCALATE** | A total four-bit table has unrestricted complex volume 12 and nonnegative volume 17. The ratio is at least $23/18$ even for arbitrary joint networks on independent copies. |
| 3 | **ESCALATE** for joint laws, **KILL** for exterior prices alone | Normalization on double hits forces high cut entropy even sampling only single hits. A separate entropy bound charges every split equality bit under term-dependent partitions. Deterministic Fourier graphs still obstruct the exterior-price strategy. |

No unrestricted superlinear-in-input separation, unrelativized nonclosure, SAT lower bound or
one-sided uniform PH collapse is claimed. Results are proved below except for explicitly
identified comparison inputs. No priority claim.

### Conventions

Use [22C §§2.1–2.2][22], [21C §1][21c] and [21B §§1–2][21b].
Logs are binary except for $\ln$. A vertex has a table with at most three binary indices.
Each named exterior wire ends at one table. An internal wire pairs two indices.
Sum once over each internal bit the product of all entries. Charge every vertex and every wire,
including exterior wires. Allow arbitrary topology and constants. Write $v_+,v_{\mathbb C},v_2$
for the respective minima over nonnegative reals, complex numbers and the binary field. On a
promise only the specified assignments require exact Boolean values. A batch means the tensor
product on separate inputs with arbitrary joint implementation.

$\mathcal N$ requires polynomial $v_+$ for the characteristic bit on **all** inputs at each
length. A Boolean circuit has consistency tables, equality trees for multiple uses, unary ones
for unused inputs and an acceptance pin. Its trace before pinning is unique. This costs $O(S+n)$
for $S$ binary gates and $n$ inputs, over all three systems. The signed isolation identity
$1-\prod_j(1-c_j)$ of [21C][21c] works when the counts are all zero or at least one is one. Its
PH simulation uses subtraction. The positive sums here obey a different local restriction.

## 1. Structure

### 1.1 Precision and one thinning

Use the following path form, also our oracle convention.
\[
   T(x)=\sum_{y\in\{0,1\}^h} e(x,y)\prod_{i:b_i(x,y)=1}\lambda_i,
      \qquad \lambda_i\ge0.                                      \tag{1}
\]
The number of parameters, $h$ and Boolean circuit size are polynomial in input length. Allow
deterministic adaptive oracle gates in the Boolean part and charge query lengths. For a network
take internal bits as $y$ and select the entries used. Conversely implement the Boolean part by
unique traces, pin the enable bit and attach unary $(1,\lambda_i)$ tables to the selectors. Free
guesses are summed once. A zero parameter can be disabled in the enable test. All slash classes
here allow a **designated** polynomial advice string per length. No path bound or correctness is
demanded on other advice. Hardwiring gives the equivalent circuit convention, with unused
nondeterministic choices fixed canonically.

For unit weights (1) gives exactly UP/poly. Polynomial-bit rational entries give exactly counts
$0,D_n$ divided by a positive polynomial-bit advice integer $D_n$ (the positive length-target
convention of [22C][22]). Clear denominators entry by entry, multiplying unselected factors by
the corresponding denominator, then guess an integer below the product of selected numerators and
remaining denominators. The converse uses a scalar. This does not convert unrestricted reals to
exact rationals.

**Precision lemma.** For any inverse-polynomial $0<\eta\le 1/10$ we can advise polynomial-bit
dyadic path weights with total zero on NO and $1\pm\eta$ on YES. No new oracle queries are
needed.

Here are details of the Gram argument of [22C][22]. For each enabled path let $b$ be its
incidence vector and $\ell_i=\log\lambda_i$ after removing zeros. Then $b\ell\le0$. Choose
integer $H=h+\lceil\log(64/\eta)\rceil$ and power-of-two grid step $\gamma\in[\eta/256,\eta/128]$. For
each path with log above $-H$ constrain its reconstructed log to the closed grid cell containing
the old one (use the old value as lower endpoint at a tie). Otherwise impose only the upper bound
$-H$. This finite system is feasible. The minimum norm solution lies in the span of its tight
rows, since a sufficiently small step against an orthogonal component would preserve all
inequalities. For independent spanning tight rows
$A$ with right sides $d$ it is $A^T(AA^T)^{-1}d$, or zero for no rows. Determinant expansion
after clearing the grid denominator gives polynomial bit length independent of the number of
constraints. Store this solution. Drop reconstructed logs $\le-H$, round the remaining logs down
to the grid and use an advised table of powers rounded down to multiples of
$2^{-H}\gamma$. Dropped true mass is at most $2^{h-H+\gamma}$. Retained multiplicative error
before the final rounding lies between $2^{-2\gamma}$ and $2^{2\gamma}$, and final total loss is
at most $2^{h-H}\gamma$. These bounds suffice. The table and all rational calculations have
polynomial size.

**Exponential accuracy variant.** The same conclusion holds for $\eta=2^{-p(n)}$ with polynomial
$p\ge4$. Take $\gamma=2^{-p-8}$. The only large table above is the last exponentiation. Write
the rounded log as an integer plus a dyadic fraction of
$l=p+8$ places. For each place $j=1,\ldots,l$ store $2^{2^{-j}}$ rounded down to a multiple of
$2^{-l-\lceil\log l\rceil}$. Multiply the selected constants and shift by the integer part.
These are exact polynomial-bit dyadic operations, with additional relative loss at most
$l\,2^{-l-\lceil\log l\rceil}\le\gamma$ by the product inequality. Round the result down to
multiples of $2^{-H}$, with total additive loss at most $2^{h-H}$. All errors combined are below
$\eta$. Thus a single #P/poly count divided by $2^H$ achieves exponential accuracy **and**
preserves every zero. This construction does not make the numerator exact.

**Linear ambiguity theorem.** For inverse-polynomial $\eta$ as in the first lemma there is a
designated #P verifier of count zero on NO and $(1\pm\eta)D'$ on YES with $D'=O((n+1)/\eta^2)$
independent of the input of that length. For fixed accuracy this replaces the quadratic budget of
[22C][22] by a linear one.

Apply the lemma at $\eta/4$. Interpret the integer numerators over a common power-of-two
denominator $D$ as numbers of distinct tickets, each named by its path and a fixed-length smaller
integer. Scale $D$ up if necessary. Set $k=2(n+1)$ and let $D'$ be the next power of two above
$1024 k/\eta^2$, with $D\ge D'$. Use **one** $k$-wise independent selection with probability
$D'/D$ on the ticket universe. For each YES the count $X$ has mean $\mu=(1\pm\eta/4)D'$. Its
centered moment of order $k$ agrees with full independence by expansion. For the independent sum
$Y$, at $|u|\le1$,
\[
  \mathbb E e^{u(Y-\mu)}\le\exp(\mu(e^u-1-u))\le e^{\mu u^2}.
\]
Expand both signs together and take $u=\sqrt{k/(2\mu)}$. Thus
$\mathbb E(X-\mu)^k\le k! e^{k/2}(2\mu/k)^{k/2}\le(2e\mu k)^{k/2}$.
The chance of deviation $\ge\eta D'/2$ is at most
$(8e\mu k/(\eta D')^2)^{k/2}< 2^{-k}$.
Union bound fixes one selection for every input. Guess one ticket and check it.
For implementation embed the names in a binary field of degree at least both name length and
$\log D$, evaluate a random degree-$<k$ polynomial and test $\log(D/D')$ coordinates for zero.
Interpolation gives independence. The roots of $X^{2^j}-X$ in a splitting field form the field of
size $2^j$ by Frobenius and simplicity. Products on basis pairs and the polynomial coefficients
fit the advice. This is an existence proof throughout.

### 1.2 Closure and exact counting

The following arguments also work relative to every base oracle.

* Polynomial products and sums with disjoint YES supports are allowed when total description size
  is polynomial. Use independent guesses for a product, and a branch index with canonical private
  pins for a sum. Precomposition by polynomial-size deterministic maps works, including varying
  output lengths by dispatch to the selected length. This proves many-one closure.
* Put $\mathcal B=\mathcal N\cap\mathrm{co}\mathcal N$. A deterministic polynomial-time advised
  computation querying any fixed $L\in\mathcal B$ has both its bit and its complement in
  $\mathcal N$. Guess a transcript, simulate it, and multiply the appropriate YES or NO
  representations at each question. Only the true transcript can have positive mass and it has
  total one before the output test. Pin every unused choice. This uses polynomially many copies
  with descriptions at every needed length. Consequently complement closure of $\mathcal N$ is
  equivalent to deterministic Turing closure, and to binary XOR closure (XOR with one). It
  implies OR closure. OR closure alone would allow finite monotone combinations. We make no
  converse assertion for OR.
* FewP means polynomially bounded accepting count and membership by nonzero count. Few allows a
  polynomial-time predicate of the input and such a count. SPP requires a GapP difference of two
  #P counts equal to the bit. With designated advice,
\[
  \mathcal N\subseteq\mathrm{FewP/poly}\subseteq\mathrm{Few/poly}
                                  \subseteq\mathrm{SPP/poly}.
\]
For count $c\le b$ guess increasing lists of $j\le b$ accepting strings to realize $\binom cj$.
Existence equals $\sum_{j=1}^b(-1)^{j+1}\binom cj$. For predicate $g(x,c)$ use coefficients
$\sum_{i=0}^j(-1)^{j-i}\binom ji g(x,i)$ on $\binom cj$. Interchanging sums gives the identity by
$(1-1)^{c-i}$. Coefficients have polynomial bit length and signed multiplicities are implemented
by guessing smaller integers. This is the finite-difference argument behind
[the Few and gap inclusions](https://drops.dagstuhl.de/storage/00lipics/lipics-vol241-mfcs2022/LIPIcs.MFCS.2022.57/LIPIcs.MFCS.2022.57.pdf#page=6). Polynomial sums and products of gaps are gaps by signed path expansion, so the transcript
argument with $1-g$ works for SPP/poly as well. The SPP inclusion alone is weak here since
[21C][21c] already puts PH with advice in this signed class.
* Even a positive #P count that is a power of two on YES and zero otherwise is possible for
  FewP/poly. Recursively set $a_1=1$. At $j>1$ choose $a_j$ as the least nonnegative addition
  making $\sum_{i<j}a_i\binom ji$ a power of two. The new total is at most twice the old sum, so
  successive maxima of the coefficients grow by factors at most $2^{j+1}$. Implement
  $\sum_{i=1}^b a_i\binom ci$. This varying power does not give a fixed target.
* A **smart** reduction to PromiseUP asks only questions with at most one accepting guess on the
  actual computation. Given $c\le b$, ask for an increasing $j$-tuple of accepting guesses for
  $j=b,b-1,\dots,1$, stopping at the first yes. Every query has zero or one solution, and this
  finds $c$. The verifier circuit can be part of the query. Sending all questions in parallel
  would lose the promise. This gives smart access with advice, not a single unambiguous verifier.
  See the
  [distinction between smart and other access](https://epubs.siam.org/doi/abs/10.1137/07068196X).
* BPP/poly equals P/poly by amplifying each input's error below $2^{-n-1}$ and fixing the coins
  simultaneously. For error $1/3$ the majority failure bound $(2\sqrt2/3)^l$ follows by applying
  Markov to two raised to the number of errors in $l$ independent trials.

### 1.3 A single oracle and a matching lower bound on ambiguity

There is one oracle $O$ with all the following properties. Slashes below have the designated
convention.
\[
\begin{split}
 \mathrm P^O/\mathrm{poly}&\subsetneq\mathcal B^O\subsetneq\mathcal N^O
              \subsetneq\mathrm{FewP}^O/\mathrm{poly},\\
 \mathrm{coUP}^O&\not\subseteq\mathrm{NP}^O/\mathrm{poly},\\
 \mathrm{UP}^O/\mathrm{poly}&\subsetneq\mathcal N^O.
\end{split}                                                       \tag{2}
\]
A language in the rational submodel has no polynomial verifier with ambiguity at most $\lfloor n/100\rfloor$ eventually. Every fixed finite Boolean operation other than constants and
conjunctions of a subset of arguments fails on some tuple of $\mathcal N^O$ languages.

Use separately tagged rows indexed by $x\in\{0,1\}^n$, with $M=2^n$ cells and $D=2^{\lfloor n/3\rfloor}$. A row may have two banks. All local arguments fix the circuit, input and outside
data. A path after the guess is deterministic with at most $s=\mathrm{poly}(n)$ adaptive queries.
Take $s\ge1$. The following are distributions on one row.

**Empty versus marked.** Mix empty and a uniform $d$-set equally for $d=1$ or $D$. Nonempty is
in UP for $d=1$, and in (1) by division by $d$ in both cases. For emptiness, if the empty input
has no accepting path it fails immediately. Otherwise fix one accepting path there. With
probability at least $1-sd/M$ it persists on the marked input. Thus even NP has constant local
failure. In a separate test place a single uniform mark in a fair choice of two banks, always one
mark. Which bank is marked belongs to UP on both sides. A deterministic circuit follows the
all-empty transcript except with probability at most $s/M$, so has failure at least $1/2-s/M$.

**OR of two UP languages.** Independently mark each bank with probability $1/2$, by a single
uniform cell when marked. Test nonnegative total zero for no mark,
$[0.8,1.1]$ otherwise. If failure is below $1/40$, empty passes and each single-bank test passes
with probability at least $0.9$. Every positive path on a good singleton saw that cell, since
otherwise it would survive on empty. Adding the other independent mark loses expected old mass at
most $1.1s/M$ on such a singleton. By Markov and a union bound, with probability at least
$0.8-22s/M$ both singletons pass and each retains at least $0.7$. The retained transcripts are
disjoint on the pair, seeing different affirmative banks. This contradicts the pair test. OR
belongs to FewP with at most two paths. A nonmonotone operation restricts to NOT along some
descending cube edge. For a monotone operation with two distinct minimal true sets, fix their
intersection to one, the rest outside the union to zero, and duplicate each of two variables on
the respective differences. This gives OR. The remaining monotone operations are precisely the
allowed ones.

**Linear ambiguity obstruction.** Use the mixture of empty and uniform $D$-set. Test count zero
on empty and between one and $b=\lfloor n/100\rfloor$ on a marked row. Failure is at least
$\epsilon=2^{-n/25}$ for all sufficiently large $n$ for each polynomial $s$.

Suppose it were smaller. Empty passes. List every accepting transcript including its guess,
ignoring inconsistent transcripts. Its conditions in the row are disjoint positive and negative
sets $P,Q$ of at most $s$ cells in total, with $P\ne\varnothing$. Call containment of $P$ a
trigger. On a uniform $D$-set at least one trigger occurs except with probability $2\epsilon$ or
less.

Instead sample independent cells of probability $p=(1-\delta)D/M$, $\delta=2^{-n/12}$. Couple
this set $R$ and a uniform $D$-set $S$ by a uniform ordering and an independent binomial size for
$R$, both sets initial segments. Except with probability at most
$1/(\delta^2D)$ by Chebyshev, $R\subseteq S$ and $|R|\ge(1-2\delta)D$. A chosen trigger in $S$
then survives in $R$ except with probability at most $2s\delta$ by uniform deletion. Thus the
chance of no trigger in $R$ is
\[
    \le 2\epsilon+1/(\delta^2D)+2s\delta\le 3\epsilon
\]
eventually.

For independent bits, increasing events correlate nonnegatively, as do decreasing events.
Condition on the last bit and induct, using that the covariance of two conditional means is
$p(1-p)$ times the product of their increments. Opposite monotonicities reverse the inequality.
Greedily remove groups of transcripts, stopping each group when the chance of some trigger in it
first reaches $1/2$. This probability is at most $1/2+p\le 3/4$ since a single trigger has
probability at most $p$. After $j$ removals the no-trigger probability of the remainder is at
most $4^j 3\epsilon$ by positive correlation of the two no-trigger events. Thus we can form
$b+1$ groups. With probability at least $2^{-(b+1)}$ all groups have triggers, by positive
correlation again.

In each group choose the first triggered transcript in a fixed order when one exists. Given its
positive cells, absence of earlier triggers is decreasing in the remaining independent bits.
Hence, conditional on its selection, the probability of hitting any of its negative cells is at
most $sp$. This estimate is per group **without** conditioning on other groups succeeding. In
passing from $R$ to $S$ on $|R|\le D$, newly filled cells hit a chosen negative set with
probability at most $sD/(M-D)$ conditional on $R$ and its size. Union bounds show that $S$ has
more than $b$ actual accepting guesses with probability at least
\[
  2^{-(b+1)}-1/(\delta^2D)-(b+1)(sp+sD/(M-D))>2\epsilon.
\]
Indeed the good transcripts remain true in $S$ and two distinct true transcripts cannot have the
same guess. This contradicts the assumed failure. The product measure was only a coupling tool.
The final row has exactly the size needed for rational normalization.

**Simultaneous advice.** Use the cross-row restriction of [22C][22] with the smaller $\epsilon$
above for every test. For the OR test, successful real descriptions have binary rounded versions
with total $1\pm0.02$ on YES, zero otherwise. Enlarge $s$ to include all relevant size and guess
bounds. The number of possible rounded descriptions and ordinary circuits is at most
$2^{\mathrm{poly}(n+s)}$ by §1.1, regardless of dependence on the oracle.

Sample $M$ rows independently. Independently choose a uniform subset $I$ of $\ell=\lfloor M\epsilon/(1000s)\rfloor$ rows. On each selected input discard paths just before they read
another selected row. For the deterministic test treat such an abort as failure. Conditional on
$I$ and outside data the restricted tests are independent and each fails with probability at
least $\epsilon$. The probability of at most $\epsilon\ell/2$ failures is at most
$\exp(-\epsilon\ell/8)$ by Markov on $2^{-\#\text{failures}}$.

Conversely, conditional on any globally successful instance for that description, each specified
path on a selected row is lost with probability at most $s(\ell-1)/(M-1)$. For NP or bounded
counts keep one accepting path on each YES, as removal cannot violate an upper bound. For
deterministic keep the computation. For positive sums the expected lost weight per selected row
is at most $1.02s(\ell-1)/(M-1)$ and failure needs a loss of at least
$0.18$. Thus by Markov at least half the choices of $I$ have at most $\epsilon\ell/2$ failures.
Global success has probability at most $2\exp(-\epsilon\ell/8)$ for each description. Since
$\epsilon\ell$ is exponential, the union bound defeats all descriptions at once.

Cycle through tests and increasing polynomial bounds at fresh lengths, with current addresses
longer than everything frozen previously. Freeze every other answer up to the current query bound
consistently with its tag, using a canonical mark on mandatory rows. Fill remaining rows the same
way. Each fixed bound is defeated arbitrarily late. This proves (2), including BPP/poly failure
and both complement examples. The linear upper and lower have different constants. Neither yields
an ordinary separation.

In particular $\mathcal N^O\ne\mathrm{co}\mathcal N^O$, since the complement of the
one-mark existence language escapes even $\mathrm{NP}^O/\mathrm{poly}$. The same witness shows
$\mathrm{FewP}^O/\mathrm{poly}\subsetneq\mathrm{Few}^O/\mathrm{poly}$ by testing the UP
count for zero. The two-bank OR witness also rules out Turing closure without using a negative
query answer in the final Boolean operation.

### 1.4 What SAT membership would buy

**One side.** If SAT belongs to $\mathcal N$, then
\[
   \mathcal N=\mathrm{NP/poly}=\mathrm{FewP/poly}.
\]
Write the advised verifier as a padded formula of gate constraints with free witness bits and
apply many-one closure. In particular all NP/poly languages admit the common near-regular target
of §1.1 at their **original** lengths, with linear ambiguity for fixed accuracy. This conclusion
includes every polynomial existential projection of an exact bit in (1), and hence closure under
OR. Merely requiring $O(n+1)$ paths is weaker as a language test in the world of (2), where the
OR counterexample has at most two. In fact the OR test also defeats any common polynomial-bit
target with relative error $0.02$ and zero count on NO, since the count can be divided by its
advised target before testing. This comparison does not separate two global collapse hypotheses.

**Distinct outputs as high bits of a positive count.** Under one-sided SAT membership, let $S_x$
consist of the distinct $m(n)$-bit outputs of an arbitrary polynomial-time advised
nondeterministic computation on accepted paths. These are the functions counted by the advised
version of SpanP, with outputs padded injectively. For any polynomial $p\ge4$ there is a #P/poly
circuit with an output label on each accepting path and a common power of two $D_n$ of polynomial
bit length such that
\[
 D_n{\bf1}_{S_x}(y)\ \le\ \#\text{paths labeled }y
 \le (1+2^{-m-p})D_n{\bf1}_{S_x}(y).
\]
Indeed $[y\in S_x]$ is an NP/poly predicate. Apply the exponential variant to the pair with
$\eta=2^{-m-p-3}$, and multiply the dyadic weights by $1+2\eta$ before clearing the common power
of two. Then $(1+2\eta)(1-\eta)\ge1$ and $(1+2\eta)(1+\eta)\le 1+8\eta$. Guess the label once
and implement the integer multiplicity by tickets. Encode the pair with the original length
recoverable and increasing total length, so that the accuracy parameter can be chosen by length.
Thus for total count $C$,
\[
     \lfloor C(x)/D_n\rfloor=|S_x|,\qquad C(x)=0\iff S_x=\varnothing .
\]
Indeed the scaled excess is at most $2^{-p}$. Conditional on a uniformly random accepting path,
for $S_x\ne\varnothing$ the output law is within $2^{-m-p}$ in total variation of uniform on the
**distinct outputs**, by normalizing the interval bounds. Sampling an accepting path efficiently
remains a separate task. Even constant relative accuracy $0.02$ on singleton-output sets with
exact zeros would fail for some FewP computations relative to (2), by the OR test with the same
label on both accepting branches. Signed counts have different behavior, since applying
[21C][21c] to the label predicate and summing already gives the exact difference of two counts
with advice.

There is a deterministic advised smart PromiseUP simulation of every deterministic polynomial
computation with SAT queries. For each SAT query apply the descending census in §1.2, using the
designated verifier for its length. All lengths up to the polynomial time bound fit in the
advice. In particular SAT search is available by prefix queries. This can also implement
randomized approximate counting and almost uniform generation as follows. We give details since
there is a difference between sampling **with this oracle** and finding a positive path directly.

Let $K$ be the number of witnesses of length
$m$. Reject the empty case by SAT. For $0<\xi\le1/4$ take $a=\xi/16$. For each $j=0,\dots,m+\lceil\log(2/a)\rceil$ estimate the probability $p_j$
that some witness hashes to zero under a uniform binary affine map to
$j$ bits. Each trial is a SAT query. With $u_j=K2^{-j}$, pairwise independence gives
\[
    u_j-u_j^2/2\le p_j\le u_j,\qquad p_j\ge u_j/(1+u_j).
\]
Use the two-term union bound and Cauchy on the count and its support indicator. By Chebyshev and
union bound polynomially many independent trials per level achieve simultaneous additive error
$a\xi/16$ with probability at least $1-\beta$ in time polynomial in $m,1/\xi,1/\beta$ and formula
length. Take the first increasing $j$ with estimate $\widehat p_j\le a$. On this event it exists
and is positive, $u_j\le2a$ by the last inequality, and $u_j\ge a/4$ by the preceding estimate at
$j-1$ and $p_{j-1}\le2u_j$. Thus $2^j\widehat p_j$ has relative error at most $a+\xi/4<\xi$.

For sampling take $\beta=\xi/4$, choose that $j$, and on fresh trials keep a hash only if
exactly one witness passes. Ask SAT for existence and for two distinct passing witnesses, then
recover a singleton by prefix search. Each specific witness is isolated with probability between
$2^{-j}(1-u_j)$ and $2^{-j}$ by a union bound. Conditional on success the point probabilities are
between $(1-2a)/K$ and $1/((1-2a)K)$. Success has probability at least $(a/4)(1-2a)$. Cap
repetitions so the probability of exhaustion on good estimates is $\le\xi/4$, falling back to
any SAT witness on exhaustion or invalid estimates. Total variation from uniform is at most
$2a/(1-2a)+\xi/2<\xi$. Parameters may be supplied in unary resource bounds, or fixed inverse
polynomials. This is a smart-query consequence already from FewP/poly simulability. An existence
count for a different verifier is not a count of satisfying assignments.

The one-sided argument has no certificates for negative answers. An attempted proof of a uniform
collapse even from this hypothesis must in particular work when $\mathrm{NP}=\mathrm{UP}$, since
that implies the hypothesis. Obtaining one accepting computation of a SAT decider is also
different from an
[unambiguous choice of an original solution](https://epubs.siam.org/doi/abs/10.1137/S0097539794268315). We prove no impossibility of a one-sided collapse.

**Two sides.** If SAT is in $\mathcal B$, then
$\mathcal N=\mathcal B=\mathrm{NP/poly}=\mathrm{coNP/poly}=\mathrm{PH/poly}$, where PH/poly is
the union over fixed levels. Complement follows by reducing the underlying NP predicate to SAT
and using the other sign. Existential guesses merge with NP witnesses and the same advice works
for all guesses, so induction handles fixed alternation. In particular even the advised
lexicographically first satisfying assignment relation (including a failure symbol on empty) has
an exact positive characteristic tensor, normalized over the output. This is a representation,
with no fast sampling algorithm implied.

There is also a **uniform** consequence. In the symmetric game $S_2^{\mathrm{NP}}$, YES means
that some polynomial-length first message wins against every second message, and NO means some
second message wins against every first. The deterministic polynomial referee has NP access. In
the present case two nonadaptive NP questions suffice for every PH language. This is a form of
the [competing provers consequence of NP in coNP/poly](https://doi.org/10.1016/j.ic.2005.01.002)
of Cai, Chakaravarthy, Hemaspaandra and Ogihara. Here is the full argument.

For $\Sigma_3$ write $\exists u\,\forall v\,\exists w\,R(x,u,v,w)$ with polynomial fixed lengths.
The predicate $\forall w\,\neg R$ has a designated NP verifier $V(x,u,v,z;d)$ by coNP in NP/poly.
The first message is $u$, the second is **only** candidate advice $d$ common to all $u,v$. Ask
in parallel
\[
 \exists u',v,z,w\ (V(x,u',v,z;d)\land R(x,u',v,w)),\qquad
 \exists v,z\ V(x,u,v,z;d).
\]
Award the second player the win just for answers NO, YES. On a true input a winning $u$ makes the
second YES imply the first YES for every $d$. On a false input correct advice forces NO, YES for
every $u$. The game is closed under complement by exchanging players and flipping the decision
(with the referee circuit adjusted accordingly). More precisely the class with **arbitrary**
final Boolean postprocessing of two parallel answers is closed this way. It lies in
$\Sigma_3\cap\Pi_3$ since the referee is in both $\Sigma_2$ and $\Pi_2$ by guessing answer bits
and checking positive witnesses and all purported negative witnesses. Merge like quantifiers with
the outer game. Thus $\Sigma_3=\Pi_3$ and induction collapses PH to the stated game class. We
never ask the referee to use a FewP bound at a guessed advice string. Assuming a single NP and
coNP pair guaranteed complementary at *every* advice would strengthen the premise without
justification.

**Why even two sides need not supply a sampler by relativizing means.** There is another oracle
$A$ for which
\[
  \mathrm{NP}^A=\mathrm{UP}^A=\mathrm{coUP}^A=\mathrm{coNP}^A,
  \qquad \mathrm{NP}^A\not\subseteq\mathrm P^A/\mathrm{poly}.          \tag{3}
\]
Here and in this claim SAT means existential **oracle circuits**, with each query's length
charged. Give every $n$-bit input a free row with an independent fair label and one independent
uniform marked address of $n$ bits. A query specifies the row, address and proposed label and
gets one exactly for the correct pair. Also give every encoded oracle circuit of length $l$ a
code row with an independent uniform address of $l$ bits and label equal to its existential
answer. Pad circuit descriptions to cover every query length. Use distinct tags and fixed
parsing, with row queries of length $2l+O(1)>l$ for code rows. Labels are well-defined in order
of increasing description length, malformed descriptions getting label zero. Guessing the address
gives unambiguous verification of either label. Every NP oracle computation unrolls into a
polynomial-size oracle circuit by recording the choices and using query gates at the possible
lengths of each query, so the uniform equalities follow.

To prove hardness of the free labels, consider one deterministic circuit of polynomial size $s$
run in order on all $M=2^n$ inputs with at most $T=Ms$ total queries. Expose all rows of query
length below $2n+O(1)$, choosing the cutoff at the length of the target free rows and the same
fixed overhead for both tags. These data depend only on shorter rows and independent shorter free
labels. Every remaining marked address has at least $n$ independent uniform bits. Record the
times of the first **address** hits of distinct remaining rows, even if the proposed label was
wrong, and record their labels. Given this record, simulate deterministically, answering zero on
unknown addresses until a recorded hit and remembering the address and label from then on. Up to
$k=\lfloor M/n\rfloor$ hits, there are at most $\sum_{i\le k}\binom Ti2^i=2^{o(M)}$ possible
output vectors for fixed polynomial $s$. Probability of correct uniform free labels in this list
is at most $2^{-M+o(M)}$.

For at least $k$ hits use just the first $k$ records. Each fixed record determines $k$ specific
addresses of distinct rows by the same simulation, or is inconsistent. The probability all match
is at most $2^{-nk}$ by independence, ignoring every label constraint. Hence the tail is at most
$\binom Tk2^k2^{-nk}=2^{-\Omega(M)}$. This avoids assuming that the labels themselves are
independent of later transcripts. Union bound over circuit descriptions and summation over
lengths shows that almost surely every fixed polynomial bound fails eventually (the tail sum
tends to zero). Intersect over the countably many bounds. This proves (3).

A bounded-error multiplicative estimator with error below one including at zero, or an almost
uniform generator with constant success on nonempty sets and verifiable outputs, would decide
existential oracle circuits in BPP with the same advice. Apply this even to the free-row test
with at most one solution. By coin fixing this contradicts (3). An expected polynomial generator
on YES suffices by truncation and verification. This barrier concerns algorithms using only the
base oracle, while the smart simulation above has an additional promise oracle.

## 2. Positive factorizations and volume

### 2.1 Cut, query and communication tests

A cut of $k$ internal wires induces
\[
     T(x,y)=\sum_{z\in\{0,1\}^k} L_z(x)R_z(y).                     \tag{4}
\]
Contract either side at fixed boundary. In the nonnegative model every nonzero term is positive
on a rectangle avoiding all specified zeros. On specified ones these products sum to one. Thus
even the minimum nonnegative rank of a nonnegative completion is at most $2^k$. Either field
gives the analogous field rank bound, with no support control.

Some controls on the interpretation of (4) follow.

* For binary inner product on $m$ pairs the binary rank is $m$ by factorization and unit vectors.
  The ordinary rank is $2^m-1$ since subtracting twice the matrix from all ones gives an
  invertible Walsh matrix (orthogonal rows), and the zero row gives the upper bound. Nonnegative
  rank is the same by using separate nonzero rows. Disjointness has full rank over both fields by
  the tensor power of $\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)$. Parity has a
  two-state deterministic trace and MOD 3 a three-state one. Linear-space membership uses
  deterministic parity checks. A quadratic form with $s$ specified terms has a deterministic
  $O(s+n)$ trace. None of these flattening calculations alone forces an unrestricted superlinear
  bound.
* Take the cyclic four by four matrix with ones at $j=i,i+1\bmod4$. Rank over the reals is three
  by the alternating kernel and a triangular minor. Four diagonal ones force four positive
  rectangles because for any two at least one opposite corner is zero. Tensor powers preserve
  this diagonal argument. These are total Boolean examples of exact nonnegative rank $4^t$
  against real rank $3^t$.
* In the single-row query model, for OR on weights $0,1,2$ of $m\ge2$ cells the minimum maximum
  queries per nonnegative path is $\lceil(m+1)/2\rceil$. Every positive singleton path must see
  its mark and can lose weight to at most $q-1$ other marks for depth $q$. The sum of lower
  bounds on pair values is at least $m(m-q)$ by the disjoint surviving transcripts. Compare to
  $\binom m2$. For equality choose a mark $i$ and test it and a uniform $(q-1)$-subset of the
  others for one and zeros respectively. Give the alternatives for each $i$ total weight one.
  Each pair gets $2(m-q)/(m-1)\le1$. Fill the deficit by a two-positive-query path per pair. A
  signed depth-two sum uses the singletons minus the pairs (also exact modulo two). For the empty
  versus $D$ promise a positive path on empty must query at least $m-D+1$ cells to meet every $D$-set. Testing that many cells for zero suffices. Nonemptiness there costs one query per path
  with weights $1/D$.
* For the two-bank OR with at most one mark per bank of $m$ cells, the analogous positive depth
  is $1+\lceil m/2\rceil$. Each of $2m$ singletons must lose enough on average to fit
  $m^2$ pairs, so $2m(m-q+1)\le m^2$. The same construction uses the other bank only. All query
  sums allow arbitrary finite branching and leaf weights, including input-dependent transcripts.
  Single-cell factors fixed along a path give this lower bound even after unfolding adaptivity.
  The signed identities count hits and pairs of hits, with no step that extracts a unique
  witness.

**Unique disjointness.** Require one when $|x\cap y|=0$, zero when $|x\cap y|=1$, on $m$
coordinates. The signed completion $1-\sum_i x_i y_i$ has rank at most $m+1$. Every positive
completion needs at least $(3/2)^m$ terms. For completeness here is the
[Kaibel–Weltge argument](https://portal.fis.tum.de/en/publications/a-short-proof-that-the-extension-complexity-of-the-correlation-po/). A rectangle avoiding single intersections covers at most $2^m$ disjoint pairs. Split each
family $A,B$ according to its last bit, projecting to $A_i,B_i$. The two rectangles
$(A_0\cup A_1)\times B_0$ and $A_0\times(B_0\cup B_1)$ avoid single intersections on the smaller
universe. Their disjoint counts together dominate the original count. In fact the double counting
of the $00$ part pays for the two overlaps $(A_0\cap A_1)\times B_0$ and $A_0\times(B_0\cap B_1)$, which have no common disjoint pair since $A_1\times B_1$ has none. Induct from one at $m=0$ and
compare to $3^m$.

### 2.2 Two witnesses across a cut, with arbitrary off-promise weights

**Claim.** For the matrix requiring zero at zero hits and one at one or two hits, $m$
coordinates, every nonnegative completion has
\[
          \log\operatorname{rank}_+\ge\Omega(m^{1/13}\log m).       \tag{5}
\]
It suffices to specify at most one hit in each of two equal banks (ignore an odd coordinate).
Signed rank is at most $1+m+\binom m2$ by inclusion-exclusion through degree two, and $m$
rectangles cover the positive promise. Thus the large bound uses **normalization**, beyond mere
feasibility. No restriction is placed on magnitudes or precision outside the promise.

We give a direct proof for an indexing gadget. The method is related to the
[nonnegative junta and partial-matrix results of Göös, Lovett, Meka, Watson and Zuckerman, §§5–6](https://www.cs.utexas.edu/~diz/Sub%20Websites/Research/rectangles_are_nonnegative_juntas.pdf). The estimates below use independent table bits, and the truncation step needs only equality
tests on the promise.

Let $h$ tend to infinity, $d=2h$, $q=h^{12}$. Use $d$ blocks of $q$ coordinates, $h$ blocks per
bank. Alice has one marked position $X_i\in[q]$ in each block. Bob has arbitrary bits
$Y_{ij}$. Let $Z_i=Y_{i,X_i}$. Under independent uniform inputs, $Z$ is uniform. For masks $z$
with at most one set bit per bank the required values are OR. Write $A_R(z)=\Pr[(X,Y)\in R\mid Z=z]$
for a rectangle $R$.

**Rectangle estimate.** Uniformly for all $R$ there is a nonnegative sum $J_R$ of functions each
depending on $\le h/10$ coordinates such that for all $z$
\[
  (1-o(1))J_R(z)\le A_R(z)
       \le (1+o(1))J_R(z)+2^{d+1}2^{-L},
          \qquad L=\lfloor h\log h/4\rfloor .                     \tag{6}
\]

Partition the row set greedily. While remaining density in $[q]^d$ is at least $2^{-L}$, choose
a *largest cardinality* coordinate set $I$ with some value $a$ occurring in the remaining uniform
rows with probability $\ge q^{-|I|/2}$, allowing the empty set. Remove the slice
$X_I=a$ as a piece. The probability is at most $2^L q^{-|I|}$, so $|I|\le 2L/\log q\le h/10$. On
that piece every nonempty set $S$ of other coordinates has maximum atom at most $q^{-|S|/2}$, or
one could extend $I$. Refine the column set separately for each piece by the bits
$Y_{i,a_i}$ for $i\in I$. Discard column slices of relative density below $2^{-L}$ within their
fixed-bit subcube. The lost joint mass, including remaining rows, is at most $2\cdot 2^{-L}$.
Conditioning on any $Z=z$ costs at most $2^d$.

On each retained piece the fixed output coordinates are given. The free outputs are pointwise
within a $1\pm o(1)$ factor of uniform. To see this, take any nonempty $S$ of $s$ free
coordinates. Let $p_u$ be the row law of $X_S$ and $\varepsilon_{ij}=(-1)^{Y_{ij}}$. The relevant
sign expectation is the mean on the column slice of
\[
              P=\sum_u p_u\prod_{i\in S}\varepsilon_{i,u_i}.
\]
Before the slice, the free signs are independent. For integer $k\ge1$,
$\|P\|_{2k}\le(2k)^{s/2}(\sum p_u^2)^{1/2}$.
Indeed for one group expand the even moment, bounding by the sum over pairings of positions (each
even multiplicity has at least one pairing), at most $(2k)^k(\sum a_i^2)^k$ for coefficients
$a_i$. Condition on the other groups and use the triangle inequality in $L^k$ on the sum of
squared coefficient polynomials. Iterate. Hölder on the retained column slice, taking
$k=\max(1,L)$, bounds the bias by
$2^{L/(2k)}(2k)^{s/2} q^{-s/4}$.
The sum over nonempty $S$ is at most $\sqrt2((1+\sqrt{2k}\,q^{-1/4})^d-1)=o(1)$. Expanding the
product of the free bit indicators gives the claim. The contribution to
$J_R$ is piece probability times $2^{|I|}$ times the indicator of the fixed output pattern. This
proves (6).

**From rank to bounded rectangle mass.** Suppose $r$ nonnegative products $u(X)v(Y)$ sum to the
promised table. On promised pairs each product is
$\le1$. For a positive row value let $i=\lfloor\log_{1.01}u\rfloor$. For a positive column value
let $j=\lfloor\log_{1.01}v\rfloor$. Omit zero rows and columns of this product. Then $i+j\le0$
on promised pairs. Use a shared uniformly random coloring of the finite set of needed integer
indices by $K=\lceil 10^5 r\rceil$ colors, independently for different integers. For each
$t=0,\ldots,T$ compare colors of $i$ and $-j-t$ and award weight $1.01^{-t}$ on equality, with
$T$ large enough that $1.01^{-T}<1/(1000r)$.

For fixed coloring each comparison is a sum of $K$ rectangles. Average over colorings. The total
rectangle coefficient mass for all products is at most $101Kr$. A true match pays the rounded
product, at least $uv/1.01^2$ when retained. On omitted tails the rounded product is below
$1/(1000r)$. Spurious expected payments are at most $101/K$ per product. Zero products from a
zero factor stay zero. Hence the averaged sum is zero on promised zeros and between $0.97$ and
$1.01$ on promised ones. This avoids treating the maximum of a product on the promise as a bound
on its entire rectangle.

If $\log r\le L/4$, the additive losses of (6) summed with these coefficients are $o(1)$. Since
the promised values depend only on $z$, conditioning gives a nonnegative sum of functions on
$\le h/10$ coordinates, zero at $0$, between $0.96$ and $1.02$ at the specified nonzero masks
for all large $h$. Each summand vanishes at the zero pattern. For independent uniform locations
$i,j$ in opposite banks, a summand positive at $e_i$ must read $i$ and retains its value at
$e_i+e_j$ unless it reads $j$. The symmetric retained contributions cannot both occur for this
summand. Averaging and summing gives at least $2(0.9)(0.96)>1.02$ on pairs, impossible. Choose
the largest $h$ with $2h^{13}$ fitting the available even number of coordinates, pin unused bits
to zero, and obtain (5).

### 2.3 Forcing the cut despite free placement

Here is a family on $N$ vertices with a fully specified finite search construction. For all large
$N$, choose the lexicographically first list of 16 permutations such that every
$s$-set with $1\le s\le N/2$ has at least $s$ outgoing images outside it, counted with
multiplicity. Such a list exists by the permutation argument of [21B §2.2][21b]. For independent
permutations the chance that some such set of size $s$ fails is at most
\[
  \binom Ns\binom{16s}s(s/N)^{15s}\le(16e^2(s/N)^{14})^s .
\]
Prescribe $15s$ images inside, using sampling without replacement within each permutation. The
sum is below one. Forget directions, loops and multiplicities. Degree is at most 32 and every
partition with both sides at least $N/4$ has $\Omega(N)$ crossing edges. A greedy induced
matching has size $\Omega(N)$ by removing after each choice every crossing edge incident to
either endpoint or to a neighbor of either endpoint. This is an explicit computable family with
polynomial **nonuniform** descriptions. The search is not asserted efficient.

For a polynomial-time uniform version on $N=2^r$ vertices, connect binary words to each word
obtained by shifting left and appending one bit, again simplifying. Degree is at most four. For
each ordered pair append the destination bits successively. Each directed step edge at any fixed
step fixes $r+1$ bits of the ordered pair, hence has load $\le N$ at that step. A balanced cut
separates $\Omega(N^2)$ such pairs and therefore has an induced crossing matching of size
$\Omega(N/\log N)$. Below use $m=\Omega(N)$ in the first version and $m=\Omega(N/\log N)$ in this
one.

Use one exterior bit per vertex. A hit is an edge whose endpoints are both one. Consider three
predicates.

| Predicate | Cheap system | Nonnegative treewidth lower bound |
|---|---|---|
| No hit, promised at most one | signed integers | $\Omega(m)$ |
| Some hit, promised at most two | signed integers | $\Omega(m^{1/13}\log m)$ |
| Parity of hits, total | binary field | $\Omega(m)$ |

The same lower bounds hold for real signed networks in the last line by ordinary rank. To prove
the table attach one terminal leaf per exterior leg, increasing treewidth to at most $\max(1,w)$
for initial treewidth $w$. For a width-$w'$ decomposition choose a centroid bag with respect to
leaf weights assigned to containing bags. Removing it leaves components of at most half the
terminals by the connected-bags property. If $w'+1\ge N/4$ we are done. Otherwise take components
totalling between $N/4$ and $N/2$ leaves, choosing one large enough or accumulating smaller ones.
At most $3(w'+1)$ wires cross to the rest. Leaves are equality sites so (4) applies. Set every
input outside the induced matching to zero. The restricted table is exactly the respective
intersection problem of §§2.1–2.2. This also allows arbitrary values on the off-promise
assignments. The claimed lower bounds follow.

All cheap systems admit $O(\log N)$ pathwidth and $O(N\log N)$ volume. Enumerate edges by index.
Sum over one guessed edge or an increasing pair, using a signed constant branch when needed and
canonical inactive bits. Scan the fixed edge list to look up endpoints and scan the input once to
read the selected bits. Keep $O(\log N)$ bits of state and use $O(\log N)$ binary gates per
position for equality, copying and updates. Consecutive layers form bags of logarithmic size,
including the guess and pin tables in adjacent bags. The signed expressions are $1-c$, $c-\binom c2$ and $c\bmod2$ for hit count $c$. Unrestricted deterministic volume is $O(N)$
for **all** these tasks, using the list as wiring.

In the shift graph the cheap volume can be **linear**, still with logarithmic pathwidth. Guess
source word and appended bit. Reject loops and, if the reverse arc also exists, keep only the
smaller source. These conditions, shifts and ordering two guesses cost $O(r)$ gates. For a
constant number of endpoint addresses run simultaneous binary decoder trees in depth-first order.
Each tree node propagates a matching-prefix bit to its two children by testing the next address
bit, with a constant number of gates. Keep each original address bit available by an equality
chain in order of use. At each leaf read the exterior bit once, copying it a constant number of
times, and accumulate selected values by OR of gated bits. Only the address chains, accumulators
and one depth-first stack of pending child flags per decoder remain live. A bag of the live wire
endpoints plus the current constant-size operation gives width $O(r)$, and there are $O(N)$
operations. All auxiliary assignments are unique given branch and guesses.

The middle line holds even for an OR of **two individually unique** edge tests. Take a
second relabeled copy on the same vertices. Choose a permutation minimizing the overlap of
unordered edges. Uniform relabeling has expected overlap $|E|^2/\binom N2=O(1)$, so delete the
common edges from both banks. For the shift graph it suffices to minimize over XOR translations
of the vertex labels. For each nonzero XOR difference there are at most two directed arcs with
that difference, since fixing the first source bit determines the remaining bits and the appended
bit successively. A random translation of an edge therefore hits an edge with probability at most
$4/N$. Deleted edges can be listed by a constant number of hardwired exceptions. Both versions
retain the respective estimates for crossings. In the bounded-degree union, greedily select a
sufficiently small constant fraction of the guaranteed number of crossing edges from the first
bank, then as many from the second, always removing all conflicts in the union. Each selection
removes only a constant number, so this gives a joint induced matching of the required order in
both banks. Promise at most one hit per bank. Apply the two-bank form of (5). Each individual
test just sums its hit indicators and the same signed expression handles their OR.

In particular impose the same structural rule $w\le C\log(2+V)$ on both systems for a
sufficiently large fixed $C$, where $V$ is actual volume. The nonnegative volumes are at least
$2^{\Omega(m)}$, $2^{\Omega(m^{1/13}\log m)}$ and $2^{\Omega(m)}$ respectively. Such
representations exist, for example by full enumeration with an $O(N)$-bit streaming counter and
exponential size, or padding a linear circuit to exponential size with unit factors. The width
claims themselves are independent of padding. At width $O(\log N)$ the listed positive
representations are impossible at **any** volume. A large communication rank alone gives no
exponential unrestricted bit-wire volume.

### 2.4 An unrestricted total gap, including joint batches

Index bits $a,b,c,d$ from most to least significant. Define $f$ by bits of the integer
$0\mathrm{x}17\mathrm{A}9$, i.e.
\[
          f^{-1}(1)=\{0,3,5,7,8,9,10,12\}.
\]
For every $t\ge1$,
\[
  v_{\mathbb C}(f^{\otimes t})=12t,\quad
  12t+5\lceil 2t/3\rceil
       \ \le\ v_+(f^{\otimes t})\ \le 17t,\qquad v_+(f)=17.         \tag{7}
\]
In particular the ratio is at least $23/18$ even asymptotically. Both one and two copies have
ratio $17/12$, since (7) also forces $v_+(f^{\otimes2})=34$. A four-input Boolean lookup
circuit is constant size. This is a separation in the given vertex-plus-wire units.

**Constructions.** Represent a ternary table by two matrices, one per exterior bit. Write four
matrix entries in row-major order. The signed cycle is
$\sum_{ij}(A_a B_b)_{ij}(C_c D_d)_{ij}$ with
\[
\begin{array}{c|rr}
     &0&1\\\hline
 A&I&(0,-1,1,-1)\\
 B&I&(-1,-1,-1,0)\\
 C&(1,0,0,0)&(0,1,1/2,-1)\\
 D&(1,-1,0,-1/2)&(0,-1,1/2,-1)
\end{array}
\]
where $I$ is the identity. It has four vertices and eight wires.
For the positive construction encode a two-by-two 0/1 matrix by mask $\sum_{ij}2^{2i+j}M_{ij}$.
In order $00,01,10,11$ take
\[
      L_{ab}=(9,2,4,8),\quad K_{ij}=(8,12,2,1),\quad
      R_{dc}=(3,2,6,8)
\]
as lists of masks. Each list has the form $U_x V_y$ by ordinary matrix multiplication. The pairs
of masks $(U_0,U_1),(V_0,V_1)$ are respectively
$((9,4),(9,2)), ((12,1),(2,9)), ((3,9),(6,8))$.
Contract
\[
         \sum_{i,j,k,l}(L_{ab})_{ij}(K_{ij})_{kl}(R_{dc})_{kl}.
\]
This uses six vertices, seven internal wires and four exterior wires. Direct multiplication in
both formulas gives rows in $ab$ order and columns in $cd$ order
$1001,0101,1110,1000$. The $dc$ order in the second construction matters.

**Finite support lemma.** No nonnegative four-cycle with one bit per site, in any order, gives
the support of $f$. Here is a reproducible exhaustive proof using only small sets of integers.
Cutting opposite cycle edges leaves two halves. A half has four possible boundary masks, one for
each input pair. Its ternary tables can be replaced by their supports throughout. A choice of the
middle bit gives one rectangle on (first input, first boundary) versus (second input, second
boundary). The two choices give a union. Conversely all such unions are achievable. Label both
halves' boundary bits in matching order, reversing one half along the cycle if needed. The
following complete pseudocode uses inclusive integer ranges, zero-based bits, and all four
ordered pairs in lexicographic order.

~~~text
P = [(0,0),(0,1),(1,0),(1,1)]
R = empty set
for p,q in {0,...,15}^2:
    append to R the tuple over (x,y) in P of
        sum over (i,j) in P of 2^(2*i+j) * bit(p,2*x+i) * bit(q,2*y+j)
H = {componentwise_bitwise_OR(r,s) for r,s in R}
C = empty set
for l in H:
    for m from 0 to 15:
        B[m] = sum over i=0,...,3 of 2^(4*i) * [bitwise_AND(l[i],m) != 0]
    for (u,v,w,z) in H:
        insert B[u] + 2*B[v] + 4*B[w] + 8*B[z] into C
for each of the 24 permutations p:
    test sum over 4-bit strings x of 2^(integer(x)) * f(permuted(x,p)) in C
~~~

The counts are $|R|=226$, $|H|=8776$, $|C|=49680$, with zero positive tests. The test uses
addition on disjoint bit positions. The [probe](probe_seam23b.py) also enumerates the $256^2$
actual support-table pairs and checks equality of $H$, and independently tests every possible
right preimage of each target column against membership in $H$. The full image loop in the probe
saves work by flipping either boundary label on both halves, a bijection preserving all
intersections. This finite lemma concerns even Boolean-semiring feasibility, and so rules out
arbitrary nonnegative reals.

**Minimal topology.** In either model every one-versus-three flattening has rank two. The pair
ranks $ab,ac,ad$ against their complements are $4,4,3$ by elimination on the displayed truth
table. For different copies ranks multiply (reduce the factors to identity blocks), so any two
bits have cut rank at least three. Every nontrivial split of a single copy has rank greater than
one. Thus each copy is confined to one connected component.

In a minimum network delete scalar components, absorbing the nonzero scalar into a retained
table. Remove self-loops by tracing them. Absorb every table of total degree at most two with an
internal edge into its neighbor by contraction, never increasing arity above three. Parallel
edges can be contracted together. Isolated tables of only exterior bits cannot support a whole
copy. Hence all remaining vertices have degree three. No two exterior bits can meet at one
vertex, as a one-wire cut would have rank at most two. There are $4t$ exterior-bearing vertices
with two internal incidences each and some even number $b$ of other vertices with three
incidences. Volume is $12t+5b/2$. This proves the signed minimum.

In a positive realization three consecutive exterior-bearing vertices along a path have cut rank
at most four by (4). If from different copies, their rank is at least $3\cdot2$ or $2^3$,
impossible. If from the same copy, pin all other copies to accepting strings. Contract the entire
remainder, **leaving the fourth bit open**. The result is a nonnegative ternary table on that bit
and the two path ends. Together with the path this is precisely the forbidden four-cycle. A
component made solely of exterior-bearing vertices would be a cycle containing a whole copy, so
the same argument excludes it. Consequently the $3b$ incidences at other vertices are paired by
chains with at most two exterior-bearing vertices each (including chains of length zero in this
count). Thus $4t\le3b$. Evenness gives (7). A mixed four-set by itself could have rank four for
a three-plus-one split. The proof needs the triples.

**Why a cheaper tree example over the reals is elusive.** In fact if a nonzero nonnegative tensor
has a complex realization on a tree of binary edges, it has a nonnegative realization there. At
every rooted subtree take the real column span of its flattening on the subtree side, of
dimension at most two. The cone of coordinatewise nonnegative vectors in this span has a basis of
one or two generating rays, since it spans by the original columns and its section at coordinate
sum one is a point or a closed segment. Treat each exterior variable as a separate identity leaf,
using the full coordinate basis for it. The parent span lies in the tensor product of the child
spans by applying the projections onto those spans on disjoint factors to columns of the original
tensor. Each parent ray has nonnegative expansion in the product of the child bases. Indeed for
any child basis of two rays there is a coordinate zero on one and positive on the other, in each
direction, or the latter could be decreased by a small multiple of the former while remaining
nonnegative, contradicting extremality. Thus each coefficient is read at a private product
coordinate up to positive scaling. At the root apply this to the tensor itself. Pad unused states
by zeros and absorb the identity leaves. This proves the claim, including nonnegative conversion
for arbitrary complex tree entries. It does not justify retaining a cycle.

## 3. What the probability law buys

### 3.1 Conditional independence and a limitation of single cuts

For a fixed YES input the products of entries form a probability law $p_x$ on internal
assignments. There is no such conditional law on NO. To compare different exterior strings,
multiply the full contraction by a product prior on exterior bits and normalize, assuming
positive acceptance probability. More generally at a specified cut the prior may factor across
just that cut. For a promise the prior must avoid uncontrolled entries if the intended law is the
conditioned Boolean law. Write $X,Y$ for the two exterior sides under the resulting law and
$Z$ for the $k$ cut bits. Then
\[
  X\perp Y\mid Z,\qquad I(X;Y)\le I(X;Z)\le H(Z)\le\sum_e H(Z_e)\le k.
                                                                    \tag{8}
\]
The product factors on the two sides normalize separately at each positive-probability boundary.
The same argument works for all components jointly upon exposing a separating set of edges, even
for zero entries and cycles. The first inequality follows by expanding $I(X;Y,Z)$ in two orders.
Entropies use $0\log0=0$. Nonnegativity of conditional mutual information follows by averaging
relative entropies $D(P\|Q)=\sum p\log(p/q)$, nonnegative by Jensen, infinite at an uncovered
positive atom. The same log-sum inequality gives for supported $x,x'$
\[
     D(P_{Y|x}\|P_{Y|x'})\le D(P_{Z|x}\|P_{Z|x'}).
\]
Indeed both boundary laws pass through the same stochastic kernel $P_{Y|Z}$ and marginalization
cannot increase divergence (group terms by output and apply Jensen). This gives **no** upper
bound of $k$ on KL. Two different deterministic values of one wire already give infinity.
Conditioning on an arbitrary correlated exterior prior can also invalidate (8), e.g. the all-ones
tensor on two disconnected bits given identical fair bits. In a deterministic trace $H(p_x)=0$
even when many bits must be communicated under a random exterior input.

More strongly, on a supported rectangle term of (4) any common function of both sides is fixed.
Thus if $W=g(X)=h(Y)$ almost surely then $H(W|Z)=0$. In particular a permutation of independent
fair bits forces each split bit to be recoverable from the cut. Equality in $H(Z)\le k$ forces
the uniform law on cut assignments. These facts do not label simultaneous paths through an
arbitrary realization.

**A normalization-specific entropy lower bound.** Even when the exterior prior does **not**
factor, we can first draw a promised YES and then draw the boundary according to its exact
positive path weights. In this paragraph use $W$ for that random boundary, reserving $Z$ for the
indexing gadget of §2.2. Draw a uniform single-hit mask across the two banks and then uniform
gadget inputs given the mask. For any cut separating the two players in (5),
\[
                 H(W)=\Omega(m^{1/13}\log m).
\]
In fact no set of $\le 2^{L/4}$ boundary assignments can have probability above $0.6$ for all
sufficiently large $h$.

To prove the last claim fix any such nonempty set and sum **only** its terms of (4), obtaining
$G$ with $0\le G\le1$ on the promise and zero at zero hits. Write $p$ for its expected value
under the single-hit law. This is exactly the probability in question. Apply the color comparison
of §2.2 with $r$ the number of retained terms. Its rectangle sum lies between $G/1.01^2-0.001$
and $G+0.00101$ on promised inputs, and is still zero on promised zeros. Condition on each mask.
By (6) its approximating junta sum has mean at least $(p/1.01^2-0.001-o(1))/(1+o(1))$ over
singletons and at most $1.00101/(1-o(1))$ over one hit per bank. The second mean is at least
$1.8$ times the first by the same retention proof. These inequalities exclude $p>0.6$ uniformly.
At most $2^{L/4}$ atoms can have probability greater than $2^{-L/4}$, so the rest give entropy
at least $0.4 L/4$. This also bounds $\sum_e H(W_e)$ below. In the simpler unique-disjointness
example, uniform disjoint pairs give atom probabilities at most $(2/3)^m$ directly by the
rectangle induction.

These are statements about the actual boundary marginals after mixing YES inputs. They do not
require applying the conditional-independence assertion to a correlated prior. In the two-bank
example a support cover alone can name a hit in $\lceil\log m\rceil$ bits. It is the exact
simultaneous normalization on the double hits, outside the sampled singletons, that forces much
higher boundary entropy.

**Universal cut obstruction.** One graph of volume $O(n)$ with $n$ terminals passes all tests
which only demand cut capacity at least a number bounded by the smaller terminal side. This
covers log nonnegative rank (use one term per smaller-side assignment), mutual information under
any fixed law and minimal latent entropy for separate cuts (take the smaller side itself as
latent variable). It does not supply jointly compatible boundary laws.

Start with the 16-permutation multigraph of §2.3 with 32 sockets at each vertex, counting loops
twice, and one extra socket for a terminal. Each cluster of 33 sockets can be implemented by a
fixed trivalent graph which can join any disjoint pairs of sockets simultaneously by
edge-disjoint paths. For example, at each socket make a binary tree with one leaf per other
socket and connect corresponding leaves for every unordered pair. Each used tree carries just one
path. Attach the external intercluster edges and the single terminal wire at the roots. For any
partition of this whole graph, round each cluster to the majority side of its 33 roots. At least
the number of minority roots in the cluster were paid in internal crossing edges, by matching
them to distinct majority roots and using those paths. Rounding can increase the number of
crossing links including terminal links by at most that amount. If $a$ terminals and $s$ rounded
clusters are on the left, the rounded partition pays at least $\min(s,n-s)+|s-a|\ge\min(a,n-a)$.
Add terminal leaves when counting cuts. For the finitely many small orders one can use the socket
construction on the terminals themselves. Hence even simultaneous tests of all separate cut
**numbers** of this kind alone cannot force superlinear volume. A constraint making the hidden
distributions consistent across cuts could be stronger.

### 3.2 Simultaneous separators with nonnegative weights

Consider the symbolic equality tensor from [22C §1.5][22]. A graph has $N$ old positions and an
independent $B$-bit string at each end of each edge. Exterior assignments must agree at the two
ends. Put $m=B|E|$. Let $P$ be uniform on the $2^m$ valid assignments. Consider a representation
by a sum of nonnegative products. In each summand the pieces partition the exterior bits. Each
piece has an arbitrary nonnegative factor. The partition may depend arbitrarily on the summand.
Let $h_j$ count bit pairs split between different pieces in summand $j$.

**Exact bound.** Normalize the summands by their masses to write $P=\sum_j q_j Q_j$ with product
laws on their respective pieces, ignoring zero masses. For the random index $J$,
\[
     H(J)\ge I(J;\text{exterior})\ge\sum_j q_j h_j,\qquad
     q_j\le 2^{-h_j}.                                             \tag{9}
\]
Every $Q_j$ is supported on valid assignments. Each split equality is between independent bits
under $Q_j$, so both bits must be a common constant. Hence its support has at most $2^{m-h_j}$
points, giving the entropy and pointwise bounds. In particular $\sum_j 2^{-h_j}\ge1$. The
partition need not be chosen before exposing shared bits. A decision tree querying internal wires
adaptively and stopping when factors separate has the same conclusion if the leaf event is
exactly the stated wire assignments and the partition separates the residual factors. A binary
tree's leaf entropy is the expected sum of conditional answer entropies and is at most expected
queried bits, by the chain rule. No free global conditioning on validity is allowed inside a
factor.

**Robust bound.** Even for a normalized nonnegative mixture $Q=\sum q_j Q_j$ without the support
condition,
\[
   1-\|P-Q\|_{\rm TV}
    \le F(P,Q):=\sum_x\sqrt{P(x)Q(x)}
    \le\sum_j\sqrt{q_j}\,2^{-h_j/2}
    \le\sqrt{\sum_j 2^{-h_j}}.                                    \tag{10}
\]
The first inequality uses overlap by minima. For a single product, sum first over the unsplit
valid pairs within each piece. Cauchy bounds this sum of square roots by $2^{u/2}$ times the
square root of the marginal on the remaining half-bits in that piece, where $u$ is its number of
internal pairs. Over the split pairs, sum the product of these square roots with the two
endpoints identified. It is at most one. Eliminate each shared bit by Cauchy on its two incident
functions, replacing each by its pointwise $\ell_2$ norm on that bit. The final product is of the
original $\ell_2$ norms, all one. Including $2^{-m/2}$ gives $2^{-h_j/2}$. Now use subadditivity
of the square root and Cauchy over $j$. Also $D(P\|Q)\ge-2\log F(P,Q)$ by Jensen on $\sqrt{Q/P}$. These approximation statements use normalized laws. Small pointwise errors on exponentially
many zeros need not give small total variation.

**Forest consequence.** Use a cubic graph with at most $5|S|/4$ internal edges for every
$|S|\le M$. Such graphs, allowing parallel edges, exist at every sufficiently large even
$N=2r$ for $M=\lfloor\delta r\rfloor$ with some absolute $\delta>0$. As in [22C][22], use three
independent bipartite perfect matchings. The probability of any bad set of size $j\le\delta r$ is
bounded by
$\binom{2r}j 2^{3j}(j/r)^{\lceil5j/4\rceil}\le(16e(j/r)^{1/4})^j$
by prescribing that many distinct left incidences and sampling without replacement. Choose
$\delta$ so the geometric sum is below one.

For each term suppose old positions stay together in pieces of size at most $M$, except that the
half-strings of at most $b_0$ positions may move or split arbitrarily after the nominal
partition. Each piece has nominal boundary size at least half its size by cubicity. Thus
$h_j\ge B(N/4-3b_0)$. For at most $2^U$ public terms, each splitting into at most $2^Z$ products
after further bits are fixed, (10) yields
\[
           U+Z\ge B(N/4-3b_0)+2\log(1-\epsilon)                    \tag{11}
\]
at total variation $\epsilon<1$. In particular the exact case has no loss. Compare the field
argument of [22C §1.5][22], with a simultaneous orientation, a partition-count hypothesis and
$N/\sqrt M$ in the main term. Here every term carries its own charge. Subtraction prevents the
support proof and an uncontrolled sum of signed coefficients prevents the normalized mixture
proof.

Suppose after public choices each term is a bounded-degree forest with at most $G$ bits on any
edge, a bounded number of marks per node and one mark per old position. A position's half-strings
can instead lie in a connected subtree containing its mark, with bounded overlap on edges. For
$M$ as above, cut $O(N/M)$ edges to make pieces with at most $M$ marks. Root and detach a subtree
at the first bottom-up crossing of $\lfloor M/(2\Delta)\rfloor$ remaining marks, with
$\Delta\ge2$ a fixed degree bound. The remaining child counts and bounded marks at the node keep
the detached count at most $M$ and every cut removes $\Omega(M)$ marks. Each cut disrupts only
boundedly many subtrees. Hence $Z=O(GN/M)$, $b_0=O(N/M)$. For $U=O(N)$, fixed $\epsilon<1$,
$N,B\to\infty$, (11) forces
\[
                              G=\Omega(BN).
\]
This strengthens the symbolic forest obstruction specifically for positive products. It assumes
the equality kernel is represented before inserting arbitrary old tables. The actual signed
tree-parity identity, a solver for one closed scalar, and unrestricted fragments of a vertex
outside bounded-overlap connected ties need not obey these assumptions. Even the identity kernel
itself has linear unrestricted volume in its number of exterior bits.

### 3.3 Why the Fourier ceiling survives

For this comparison use the fixed-topology **deterministic circuit** Fourier upper input quoted
in [21B §1.1][21b], with its cited November source. We do not invoke a transfer of arbitrary
binary-field cancellations to nonnegative reals. For $r=9^h$ the forward transform over
$\mathbb F_4$ on $\mathbb F_3^{2h}$, translation-dependent diagonal and inverse implement each
regular translation on a common topology in $O_\tau(r(1+\log r)^{1/2+\tau})$ binary circuit
volume for each fixed $\tau>0$. The character multiplier shifts the inverse sum by change of
variable. Fix the spare input plane to zero and require zero on its output. Fixed-field
arithmetic gives deterministic bit gates. Their consistency tables therefore realize these
permutation tensors exactly over nonnegative reals, with unique traces.

Suppose any proposed price on such realizations charges binary wires by metric length, gives each
simultaneous wire permutation at least the sum of its paired distances, and bounds a tensor on
sites $x_i$ above by the cost of moving its bits to a single site, $\inf_z\sum_i d(x_i,z)$.
Suppose realization implies price at most total graph length. For every placement the common
translation graph then pays at least
\[
                  r^{-1}\sum_{i,j}d(x_i,y_j)
\]
by averaging the translations, where $y_j$ are output sites. Some output pays for that star.
Retain any $n\le r$ inputs with $r<9n$ (or handle small $n$ directly). Thus one graph passes the
exterior comparison for **every** $n$-bit tensor. Dummy leaves can be closed after the comparison
at the same sites. Nonnegative combinations and different placements remain valid on the same
graph. This is the [21B][21b] obstruction under exactly the indicated price axioms, independent
of whether the new prices are spectral points over a field. It rules out raising the universal
power above $1/2$ this way. It does not settle the endpoint or import a no-ports lower theorem
into a different spectrum.

In particular, recovery of split bits in (8) cannot imply bounded-congestion simultaneous
routing. A bounded-degree ball of radius $c\log r$ contains at most $r/2$ vertices for
sufficiently small $c$. Each input has uniform destination under the translations. The mean sum
of shortest-path lengths is therefore $\Omega(r\log r)$, contradicting constant congestion even
for fractional paths on these actual graphs for $\tau<1/2$. Probability identities on YES inputs
are genuine, but a deterministic local trace can encode several dependencies without routing
individual bits. The forest result instead uses the extra fact that a small shared transcript
decomposes the **entire** exterior law into products. Nothing here gives that decomposition at
low cost for all candidate SAT networks.

## 4. Reproduction, falsification and remaining questions

From the worktree root run [the standard-library probe](probe_seam23b.py) with assertions enabled.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B rhofloor/sketches/blueprints/seam_23b_nonneg_volume_n_closure_and_lower_bounds/probe_seam23b.py)
~~~

The script requires single-CPU affinity and an address-space cap of at most one GiB. It uses seed
230326 and separate deterministic seeds for the transcript examples. Selected checks follow.

| Test | Coverage |
|---|---|
| Boolean closure and queries | All 65,536 four-argument operations, with 65,368 NOT minors, 151 remaining OR minors and 17 allowed operations. All 8,192 empty-path tests through nine cells starting at two, and 404 pair payments. |
| Ambiguity | 240 product correlation comparisons, 1,800 first-trigger bounds, five limited-independence laws, 32 binomial moments and power-of-two targets through 100. |
| Advice and search | 80 dyadic product cases, 6,651 distinct-output endpoint patterns, all 256 two-choice three-quantifier matrices, 1,020 affine isolation laws and 3,072 hidden-address transcript reconstructions. |
| Exact trivalent volumes | All 16 entries by internal-bit sums with rational arithmetic, all single and pair ranks, mixed pairs and triples in two copies. Two methods to generate the 8,776 half supports and two tests excluding all cycle orders. |
| Communication and layouts | Cyclic matrix powers through two, inner product and disjointness through five, maximum disjoint pairs in single-hit-free rectangles $2,4,8,16$. Index-gadget sign expansions, extreme exponent buckets, 550 two-bank payments, shift-edge canonicalization and induced matching checks. |
| Probability | Four-site nonnegative contractions under a product prior, conditional factorization, KL data processing with strict examples and an infinite one-bit counterexample. 600 product terms in 100 varying-partition mixtures, plus a variable-length equality transcript of entropy 2.5. |

The entropy, fidelity, logarithm and divergence comparisons use floating point with tolerances.
Counts, ranks, support tests and the displayed small networks use integers or rational
arithmetic. The random cycle tables in the information test are normalized globally to test the
product law. They need not realize Boolean tensors. The exact equality control does. The first
version of the batch stress test required every mixed four-set to have rank above four. A
three-plus-one split has rank four, so that proposed strengthening failed. The proof of (7) uses
only smaller sets and leaves the last bit open.

Only the finite support lemma uses exhaustive computation as part of a proof. The other
experiments check local claims and possible failure modes. They supply neither an infinite oracle
nor evidence that SAT has or lacks polynomial positive volume. The most useful next test is
whether normalization forces a common low-cost decomposition on some larger family of **actual**
graphs. The small-cut obstruction in §3.1 excludes a proof based solely on individually
attainable boundary sizes.

[22]: ../seam_22c_nonquadratic_compressors_and_noncancellative_volume/SEAM_REPORT.md
[21c]: ../seam_21c_np_trivalent_escape_and_avoidable_selector/SEAM_REPORT.md
[21b]: ../seam_21b_breaking_sqrtlog_and_ports_clock_wall/SEAM_REPORT.md
