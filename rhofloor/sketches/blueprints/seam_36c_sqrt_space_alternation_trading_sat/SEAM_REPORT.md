# Seam 36C · Square-root space and SAT alternation trading

Stage 1 research report. All new claims below are provisional pending independent review.
The [certificate checker](probe_seam36c.py) uses integer and rational arithmetic.

## Result

**Theorem A (positive space).** For each row below, no uniform deterministic random-access
machine decides CNF-SAT on all inputs of bit length $T$ in simultaneous worst-case time
$T^{c+o(1)}$ and work space $T^{\delta+o(1)}$. The two little-oh terms can be different.
The claim is at each displayed rational $c$, with no need to subtract a constant from it.
This rules out simultaneous eventual upper bounds. It makes no almost-everywhere claim.

| $\delta$ | BW Yes | BW No | $c$ certified here | gain over Yes |
|---:|---:|---:|---:|---:|
| 0.01 | 1.79092 | 1.79093 | **1.790955** | 0.000035 |
| 0.1 | 1.69618 | 1.69619 | **1.696405** | 0.000225 |
| 0.25 | 1.55242 | 1.55243 | **1.552441** | 0.000021 |
| 0.5 | 1.34070 | 1.34071 | **1.340717** | 0.000017 |
| 0.75 | 1.15765 | 1.15766 | **1.157684** | 0.000034 |
| 0.9 | 1.06011 | 1.06012 | **1.060127** | 0.000017 |

The comparison uses Fig. 8.3 in the authors' full BW manuscript, pp. 58–59.
“Yes” means a refutation was found, “No” that the search reported none.
The latter is a claim about a proof system. Both columns concern lower-bound
proofs, neither gives a SAT algorithm. Every new row strictly exceeds even the
corresponding No entry. **No optimality claim** is made for the new points.

The gain comes from ordinary alternating checkpoint proofs. The search retained
intermediate triples even when their lines lay below an upper envelope. Section 3
gives an exact counterexample to the closure claim in BW Lemma 8.22. Sections 1–2
give positive certificates independent of that lemma and of the completeness of
the BW search. In particular, the much smaller example at $(c,\delta)=(1.6962,0.1)$
can be checked by expanding **every** inference.

**The subpolynomial-space exponent stays open here.** At $\delta=0$ the BW
optimality theorem for their original rules still applies. None of the new
positive-space points crosses $2\cos(\pi/7)$. The 2025 square-root space algorithm
does not supply the clock needed by those rules. The four direct simulation attempts
in §§4–7 also yield a SAT lower bound on writes used across time blocks (Theorem B)
and a tight black-box tradeoff for verifying an implicit chain (Theorem C).
They give no general impossibility result for different uses of tree evaluation.

## 1. The calculation that the certificates have to implement

### 1.1 Machines, scale and uniformity

Use the W08 §2.1 random-access Turing machine, with read-only indexed input,
a fixed finite control, and a fixed number of indexed read-write work tapes.
Count the writable storage, including indices. Equivalent exponent statements
hold for log-word RAMs with polynomial addresses, a constant number of operands
per instruction, and a fixed instruction set simulable on log-length words in
polylogarithmic time and space. A sparse memory can be represented by a
binary trie with a polylogarithmic factor for each occupied cell and operation.
Charge every cell that must survive. No unbounded-word operations, advice,
external oracle, free writable input or uncharged catalyst enter Theorem A.

Write $n$ for the length of a language used for diagonalization, which need
not be the SAT length $T$. A deterministic tail $D(d,e)$ has time and space
exponents $d,e$ in $n$, with $d\ge e$. Use the standard exponent convention
with polylogarithms and vanishing losses suppressed. A quantifier block of
width $b$ makes at most $n^{b+o(1)}$ bits of choices and leaves at most that
many read-only bits for the next stage. It can perform deterministic preparation
in that time. In particular it may copy a selected subarray from a longer input
using random access. Earlier hidden data are inaccessible thereafter.
At all times actual exponents for widths in the proof can be taken at least 1.

Here are the only machine operations used for Theorem A. The leftmost
unquantified input has width 1. $Q$ is either polarity, $\bar Q$ its opposite.
Previous quantifiers and their widths persist unchanged unless displayed.
The variable $x$ denotes the exponent for the **whole list**.

* **Push** applies when $e<x\le d$ and $e\le b$.
  \[
     Q^b D(d,e) \ \longrightarrow\
     Q^{\max(b,x)}\bar Q^b D(d-x+e,e).
     \tag{1}
  \]
  For existential $Q$, guess $n^{x-e}$ consecutive segment boundaries
  including the necessary full configurations. Universally select one
  adjacent pair, retain the old input and that pair, and replay. The selector
  itself takes $O(\log n)$ bits. Check endpoints including the initial
  configuration and the terminal decision. A halted computation stutters.
  The universal-first version follows by applying the construction to the
  complementary tail and negating. Merge the list guesses into $Q$.
  The output of $Q$ prior to merging can be formed first and retained.
  Copying and indexing use the stated widths. One may enlarge $d$ to $x$
  before the push when $d<x$.
* **Pop** uses the assumed SAT upper bound. Let $b_-$ be the input width
  to the last block.
  \[
    \cdots {}^{b_-}Q^b D(d,e) \ \longrightarrow\
    \cdots {}^{b_-}D(cM,\delta M),\qquad M=\max(b_-,b,d).
    \tag{2}
  \]
  The predicate or its complement is a nondeterministic RAM computation
  of time exponent $M$. Use the locally computable quasilinear Cook–Levin
  reduction (W13 Thm. 3.1 and Lemma 3.4). It includes memory consistency.
  An individual formula bit is computable in polylogarithmic time and
  logarithmic space, so the deterministic solver can access its input on
  demand. Materializing a formula of length $n^{M+o(1)}$ in work space
  would invalidate this step. Complement the solver's answer when required.
  In particular (2) pays for the parent width even when the selector has
  logarithmic length.

These are BW §6.1 with explicit upper bounds. One can insert an initial
dummy existential block carrying the input, merge the first push into it,
and use the ordinary initial speedup. A width bound can be enlarged and
unused choices ignored. All reductions here are uniform for a **fixed finite**
sequence of calls. No search or certificate is supplied as length-dependent advice.

To make clock conventions precise, one may first treat the displayed numbers
as ideal exponents, then increase clock and width bounds by sufficiently
small rational constants. For any finite expansion, use constructible
ceilings $n^r$ for rational $r$ and round block counts up. Each operation
uses finitely many maxima, sums, differences and fixed multipliers. Errors
in the exponents can therefore be made arbitrarily small over the entire
expansion by making the initial perturbations small enough. If space rises
past the old width, keep $\max(b,e)$ at the selector as in the full BW rule.
The strict gaps $x>e$ below and the final strict time gap survive. This
also handles unknown $o(1)$ terms by first majorizing the assumed solver
by exponents $c+\eta,\delta+\eta$ for arbitrarily small fixed $\eta>0$,
hardwiring bounded exceptions. This argument needs no uniform bound on
proof length as a function of a changing target exponent.

### 1.2 Why a strict contraction suffices

Suppose for all sufficiently large constant $K$ the rules take
$D(cK,\delta K)$ on input width 1 to $D(c\rho K,\delta\rho K)$ or better,
with the same $0<\rho<1$. It suffices here that $K\ge 1/\delta$.
Start with any deterministic time $n^H$ language for a sufficiently large
integer $H>2c/\delta$. Regard it as nondeterministic and apply (2)
with exponent $H$. Iterate the contraction while $K\ge H/c$, starting
at $K=H$. All applications are legal and the resulting deterministic
time exponent is strictly below $H$. Finitely many iterations suffice.
Leave some of this gap for clock perturbations. This contradicts
deterministic time hierarchy on the stated model. Equivalently, a
universal indexed machine can simulate and negate a smaller polynomial
clock with polylogarithmic overhead for a fixed simulated program, using
a routine time cutoff and padding. Here the larger class has no extra
space restriction. This avoids assuming a hierarchy for equal-space
deterministic classes.

## 2. A finite proof with two budget parameters

The discovery step was to work backwards from the pop cost. This keeps
the cap on the input width visible even after hundreds of compositions.
The parameters below are reciprocal BW coordinates, with a finite base
and explicit downward rounding for checking.

For a triple $P=(A,Y,k)$ set
\[
  D_k=c(c+k\delta),\qquad V(P)=D_kY.
\]
$D_k$ is a number, distinct from the tail notation $D(d,e)$.
A certificate for $P$ means that at every scale $L>0$ a balanced sequence
of pushes and pops can implement
\[
 \begin{array}{c}
 Q^b D(d,e),\quad e\le b\le AL,\quad e<AL,\quad d+ke\le V(P)L\\[2pt]
 \Downarrow\\[-2pt]
 Q^{\le L}D(cL,\delta L).
 \end{array} \tag{3}
\]
Use only scales where the actual input fits. The sequence leaves the
same outer prefix in place and never pops the displayed $Q$.
The boundary $b=AL$ is allowed. The strict space condition enables the
next push. The same statement works for either starting polarity.

### 2.1 Finite base

Take $A=k=1$. Let $v_1=2$ and $v_{j+1}=1+v_j/(c+\delta)$.
After $j$ push-pop pairs with list width $L$, (3) holds whenever
$d+e\le v_j L$. Indeed after one pair the multiplier in (2) is
\[
 M=\max(L,d+e-L)
\]
even if time was enlarged to $L$. At $j=1$ this is $L$. Otherwise,
from $d+e\le v_{j+1}L$ the next sum of exponents is
$(c+\delta)M\le v_j L$. The new space $\delta M$ is strictly below
$L$, since $v_j<(c+\delta)/(c+\delta-1)$ and $c>1$.
This proves the claim by induction. The probe uses **64** pairs and
sets $Y=\lfloor v_{64}/D_1\rfloor_g$ where
$\lfloor u\rfloor_g=\lfloor gu\rfloor/g$ and $g=10^{18}$.

### 2.2 Composition

Write $P_1=(A_1,Y_1,k_1)$ and $P_2=(A_2,Y_2,k_2)$, with positive
parameters, $A_i\le1$. In addition to the short-tail check below, require
\[
     c\delta Y_1 < A_1 \le cY_1.
     \tag{4}
\]
Form $P=P_1[P_2]$ with
\[
 k=k_2+1,\quad
 A=\left\lfloor\min(A_1,Y_1 A_2)\right\rfloor_g,\qquad
 Y=\left\lfloor\frac{A_1+Y_1 V(P_2)}{D_k}\right\rfloor_g .
 \tag{5}
\]
Only positive outputs are used.

**Proof of (3).** Push with $x=A_1 L$. The old top becomes $x$,
and the selector retains width $b$. Run the right proof on that
selector at scale $Y_1 L$. If $d\ge x$, its time-space test is
\[
 (d-x+e)+k_2 e=d+ke-x\le Y_1 V(P_2)L.
\]
The input and strict space tests follow from $A\le Y_1 A_2$.
For $d<x$, use the additional local check
$V(P_2)\ge(k_2+1)A_2$ enforced on every right child in the recipes.
Enlarge $d$ to $x$ before pushing. The new tail has time $e$, and
$(k_2+1)e\le(k_2+1)A_2Y_1 L\le V(P_2)Y_1 L$.
Thus the same right proof applies.

After the right proof, the pop costs at most
$\max(x,Y_1 L,cY_1 L)=cY_1 L$. Thus the surviving top has width
$x$, the space is at most $c\delta Y_1 L<x$, and
\[
 d'+k_1 e'\le (c+k_1\delta)cY_1 L= V(P_1)L.
\]
Run the left proof at scale $L$. This proves (3). No assumption about
space being small at an *unrelated* quantifier level is used.

### 2.3 Root and witnesses

Start with a dummy top of width $\delta K$ and the initial tail of §1.2.
The two strict tests are
\[
               A>c\delta,\qquad Y>1.                 \tag{6}
\]
Take $L=\lambda K$ with
\[
 \lambda=\tfrac12\left(\max\left\{\delta/A,\,
               (c+k\delta)/V(P)\right\}+1/c\right)<1/c .
\]
After (3), pop the top. Since $cL\ge L\ge1$, the final pair is
$(c^2 L,c\delta L)$, exactly the desired upper bound with
$\rho=c\lambda<1$. In every row the checker also tests $1-\rho>10^{-8}$.

The following integers are floors of the two root capacities times
$10^9$. The final column counts pushes plus pops including the last pop,
excluding initialization. The peak counts quantified blocks, including
the initial top. Each proof length is constant with respect to $n$.

| $\delta$ | $10^9 A$ floored | $10^9 Y$ floored | $k$ | peak | inferences |
|---:|---:|---:|---:|---:|---:|
| 0.01 | 298421013 | 1003748910 | 8 | 9 | 113596859 |
| 0.1 | 387379887 | 1006793795 | 8 | 9 | 572240348419 |
| 0.25 | 549233137 | 1000026371 | 7 | 8 | 815171833319 |
| 0.5 | 747696556 | 1001600697 | 7 | 8 | 102869490879 |
| 0.75 | 899100670 | 1000195976 | 6 | 7 | 82400781319 |
| 0.9 | 964553879 | 1000606143 | 6 | 7 | 13451359999 |

In `CASES` of the probe, node 0 is the base. Each $(i,j,r)$ appends
one named node by starting with node $i$ and replacing it $r$ times
by its product (5) with the **fixed** right child $j$. Every intermediate
product is checked. A tree with $N$ base occurrences uses $64N+N-1$
pushes and one more pop. The depth recurrence is
$h_0=1,\ h(P_1[P_2])=\max(h_1,1+h_2)$, with peak $h+1$.
The long certificates are checked by induction on this finite recipe,
without expanding repeated subtrees.

For an independently replayable example use $c=1.6962,\delta=0.1$ and
\[
 (0,0,1),(0,1,1),(1,1,1),(2,3,5),(4,3,5),(4,5,5),
 (4,2,1),(5,3,5),(7,8,5),(6,9,5),(6,10,3).
\]
The probe's `raw_replay` uses $K=10$, scales list choices to $10^{60}$
integer ticks per exponent unit, rounds costs up, and executes (1)–(2)
on a literal width stack. Every push checks $e<x\le d$ without time
padding and every active quantifier width covers the current space.
It uses the recipe to choose list sizes but
never resets an intermediate tail to the claimed result of (3).
It checks 394354 pushes, 394355 pops, peak 8, final time at most
$0.990892227$ times initial time, and strict space decrease.
Scaling the list schedule by $K/10$ for $K\ge10$ preserves the bounds.
Thus even a direct replay crosses the No value 1.69619.


## 3. An exact failure of the positive-space pruning test

Use the notation of the full BW manuscript, §§7–8, especially (7.24)–(7.26),
(7.29), (7.31), Definitions 8.10 and 8.21, and Lemma 8.22.
The change of coordinates is
\[
 A=1/\mu,\qquad Y=1/R,\qquad k=\ell,\qquad
 \nu=(c+\delta)/(D_kY).
\]
With **no rounding**, (5) is the BW composition using (B) when admissible
and (C) otherwise. The premise of (B) is $A_1\ge Y_1 A_2$.
At fixed $k$, decreasing $A$ or $Y$ is weakening (E) provided $\nu<1$.
BW's lines, multiplied by $c+\delta$ with variable rescaled, are
$A+zY$ for $z>0$. Multisubsumption requires domination by the upper
envelope, with the appropriate length condition.

**Counterexample.** Set $c=1.6964,\ \delta=0.1$ and use the exact rationals
\[
 u=0.19,\quad v=0.9963,\quad y=0.9965,\quad h=0.00001,\quad w=D_7 v.
\]
Put
\[
 Q=(u,v,7),\quad P=(uy,y,7),\quad
 P_1=(uy+hw,y-h,7),\quad P_3=(uy-hw,y+h,7).
\]
Let $\Gamma=\{P_1,P_3,Q\}$. All four triples satisfy
$0<\nu<1$, $1\le R$, $c\mu\delta<R$ and $\mu\ge1$.
$P$ is exactly the midpoint of $P_1,P_3$ in these coordinates. In
particular both coordinate order tests, the equal-length test and both
intersection inequalities of BW (8.11) hold. The set multisubsumes
$P$ and $Q$. The product $P[Q]$ is a valid (B) operation at equality.

Yet at $z=3$, writing $f_z(A,Y,k)=A+zY$, exact arithmetic gives
\[
 f_z(P[Q])-\max_{U\in\Gamma\ \cup\
          \{S[T]_{\max}:S,T\in\Gamma\}} f_z(U)
       =\frac{19}{10^7}>0 .                                  \tag{7}
\]
The maximum even allows all nine products with the max convention of
Lemma 7.23, including those inadmissible as (B). Every candidate length
is at most 8. This refutes the implication in Lemma 8.22 as stated,
also if only admissible (B) products are retained. All these products
still have $R>1$. The checker evaluates all twelve lines in (7).

The local issue is visible without rounding. For fixed right operand $Q$,
the affine output ordinate is $(A+Yw)/D_8$, equal for all three left
operands. The output abscissa is $\min(A,Yu)$. The middle point attains
$uy$, the first only $uy-hu$, and the last only $uy-hw$. BW Lemma 8.19
uses the linear formula $Yu$ on both ends. At $P_3$ the premise of (B)
fails. Enforcing it by weakening the right input gives the smaller
abscissa. Ignoring that premise admits a stronger point than the
composition warrants. Equation (7) also checks that unrelated products
in this finite set cannot repair the loss.

For an attainability check, `pruning_counterexample` constructs a
length-7 donor at the same $(c,\delta)$ using the following recipe,
stopping at **21** in the last instruction.
\[
 (0,0,1),(0,1,1),(1,1,1),(2,3,80),(4,3,54),(4,5,1),
 (4,6,1),(4,2,1),(8,5,80),(6,9,80),(7,10,21).
\]
It has $A>0.41$, $0.997<Y<1$ and every intermediate triple has $R>1$.
All four arguments are its coordinatewise weakenings at equal length.
The finite base is a weakening of (A). Rounding (5) down is also (E)
after (B) or (C), with $\nu<1$ checked throughout. Thus the example
does not require an unattainable starting point.

This identifies a failed pruning implication, without attributing a
particular run of the authors' implementation to a specific discard.
Theorem A is a separate check on the published numerical boundary.
Neither argument touches the different zero-space proof in BW §5.
One useful search heuristic is to repeatedly apply the same right operand.
Once $A$ stays fixed, the unrounded update is
$Y\mapsto(A+Y V(P_2))/D_{k_2+1}$. A point below the current envelope
can improve for many consecutive iterations. The recipes record the
successful choices. No completeness of this heuristic is assumed.

## 4. First attempt · put the square-root simulation into a slowdown

Start a proof as in §1, apply a slowdown of scale $M$, compress the
result, then guess $n^r$ boundary configurations and check a segment.
The uncompressed time and space exponents are $d=cM,\ e=\delta M$.
Ordinary checkpointing costs list exponent $r+e$, replay $d-r$.
Ignoring external widths for this local comparison, the exact minimum is
\[
 \min_{0\le r\le d-e}\max(r+e,d-r)=(d+e)/2
\]
by the fixed sum and $r=(d-e)/2$. A carried input exponent $b$ simply
adds the floor $b$ to the maximum. Replacing the space by $d/2$ at
unchanged time gives $3d/4$. For the four requested rows $\delta<c/2$,
so even this fictitious replacement makes the own-space term worse.
At $\delta=0$ it loses $d/4$ in this local comparison. For the last
two rows the inequality reverses. A clock-preserving simulation would
then be genuinely interesting. A tail reached after several pushes also
need not satisfy $e\le d/2$.

There are two independent obstacles.

1. W25 Thm. 1.1 is about deterministic **multitape TMs** with sequential
   tape movement. Its space bound is $O(\sqrt{t\log t})$ for $t\ge n$.
   HPV's older space simulation gives $O(t/\log t)$, and its block
   scheduling lemma is a separate ingredient. W25 Remark 1.6 discusses
   an oblivious extension when addresses can be generated in square-root
   space. A general adaptive RAM solver obtained by (2) has no such
   schedule. Scanning a log-cost RAM's memory and input per step gives
   a safe $\widetilde O(t^2)$ multitape clock for $t\ge n$, yielding
   only $\widetilde O(t)$ space by this route. This is an upper-bound
   calculation for that conversion. It asserts no quadratic necessity.
2. Even for a multitape solver there is no simultaneous polynomial clock
   in Thm. 1.1. The automatic configuration-count clock is $2^{O(S)}$
   for $S=\Theta(\sqrt{t\log t})$ including heads and logarithmic counters.
   Halting excludes a repeated configuration. With a fixed number $j$ of
   checkpoint levels, polynomial-length lists split a path into only
   $n^{O(j)}$ pieces in total along the successive choices. This does not
   turn the guaranteed exponential clock into a polynomial guarantee.
   Equivalently, with per-level list lengths $L_i$ in configurations
   and replay budget $B$, the ordinary construction covers at most
   $B\prod_i O(1+L_i)$ steps. Allowing arbitrary alternation gives
   recursive midpoint reachability in $O(S^2)$ alternating time by
   $O(S)$ levels of $O(S)$ work. At the W25 space bound this gives
   $O(t\log t)$ and a growing number of alternations. W25 §5 explicitly
   discusses the threshold below square-root space for this route.

Applying the simulation independently to each guessed segment has the
same clock issue when segment lengths are positive powers of $n$.
A preexisting existential witness for NTIME must stay consistent, either
as an explicit input or under a separate proof of consistency. A fixed
$\Sigma_a$ prefix can carry a deterministic suffix simulation, but does
not eliminate the work of that simulation. No improved unbounded-input
DTIME, NTIME, $\Sigma_a$ or general TISP trading rule follows this way.

## 5. Second attempt · alternate inside Cook–Mertz

**Guess the schedule first.** The HPV block-respecting construction used
by W25 Lemma 2.1 takes $O(t)$ time for constructible block length
$\log t\le b\le t$ with a fixed number of tapes. Put $H=\Theta(t/b)$.
A candidate movement schedule has $O(H)$ bits. W25 §3 guesses by
enumeration, checks local motion and propagates failure. Replace that
enumeration by one existential guess, with time indices and last-visit
pointers if needed. Pointers can be checked by a universal pair of
indices for endpoint consistency and a challenge to an intervening visit.
For a constant number of tapes, also storing each visited block number
and checking neighboring moves suffices. This costs $O(H\log t)$ bits.
For deterministic rejection use the dual. The schedule trick leaves
the block **values** to compute.

The unfolded instance has constant arity $d_0$, height $O(H)$ with
a chain through the time blocks, and $\Theta(b)$-bit labels.
CM24 Thm. 7 and W25 Thm. 2.2 give space
$O(d_0 b+H\log(d_0 b))$. For $b$ of order $\sqrt{t\log t}$ this is
the advertised space. The explicit table already has $2^{\Theta(b)}$
entries for a full gate. Polynomial time in an explicit tree size
would not suffice on this succinct input.

**Cut the ADD recursion instead.** In the literal algorithm of W25
Appendix A, writing $m$ for the number of interpolation samples, a
full gate makes $2d_0 m$ recursive calls, counting restoration.
On a full depth-$h$ tree the leaf count is $(2d_0m)^h$. Just following
one distinguished child at each level still repeats it $(2m)^h$
times under this schedule. In the W25 construction the previous-time
edge gives such a long chain. The displayed low-degree extension
implementation also sums over $2^{\Theta(b)}$ table inputs per
full gate evaluation. These are costs of the specified routines.
They are stronger evidence about this substitution than merely
observing an exponential upper bound on space-bounded time.

At polynomial $t=n^\alpha$, forcing both literal costs to be polynomial
would require $b=O(\log n)$ and $t/b=O(\log n)$ even if $m$ were constant.
Neither guessing just the motion nor restoring a shared register changes
these requirements. Restored storage can be arbitrarily initialized, but
its intermediate contents are read and modified. It cannot be identified
with a read-only witness by counting only fresh space.

**Try to verify one interpolation sample.** An identity
$z=\sum_i z_i$ can be checked by guessing the summands, checking their
sum, and universally challenging one. For exact deterministic soundness
it is insufficient to select one term and omit the binding list.
A fresh list after each challenge costs another alternation. Flattening
the literal recursion without sharing has the above multiplicative growth.
Sharing equal block outputs by guessing every node of the original
constant-tape computation DAG gives $\Theta(Hb)=\Theta(t)$ bits in
the full-record implementation. This loses the desired strict exponent.

There is a separate exact table-query obstruction. At a point with all
coordinates outside $\{0,1\}$, every Boolean Lagrange weight is nonzero.
An exact deterministic evaluator of an arbitrary $w$-bit-input Boolean
table's multilinear extension must query all $2^w$ entries. On the zero
table, flipping a missed entry changes the answer with the same transcript.
This works also in characteristic two over a field larger than two.
For structured gates one cannot freely flip an entry. Even there, a
generic extension evaluator accepting CNF evaluation as the gate would
give parity of the number of satisfying assignments with $w+1$ evaluations
over a characteristic-two field of size greater than $w$. The coefficient
of $z^w$ on the diagonal $(z,\ldots,z)$ is the sum of the truth table in
that field, by expanding $\prod_i z^{a_i}(1-z)^{1-a_i}$. Interpolate the
univariate polynomial. This leaves the complexity of structured gates open. W25 §5 also discusses CNF extensions and randomized
identity testing. No randomized test is used in (1)–(2).


## 6. Third attempt · sparse block inputs, then Cook–Levin

Discard the interpolation tree and keep its block interfaces. On an
adaptive RAM, incoming values can be much fewer than the storage ever
touched. It is necessary to verify that **no** intervening write has
been skipped. The following construction charges for incoming values
and permits many more local writes. It is related to BW §6.1's
alternate speedup, which pays for all cells touched in a block.

Partition a deterministic execution into $J$ time intervals of length
at most $B$. Halted steps do nothing. Put an address $a$ in $W_i$ if
the last write to $a$ in block $i$ reaches some read in a later
block before any subsequent write to $a$. Count the pair $(i,a)$
**once**, however many later reads it serves. Include writes of zero.
A read-modify-write reads first. Exclude the separate read-only input.
Keep a constant number of log-word registers, heads and the control
state separately. Put $U=\sum_i |W_i|$. This measures distinct
writes that supply later blocks. Reads of untouched zeros cost nothing.

**Block lemma.** Given an upper bound $U_*$ for true runs, there is a
uniform existential list of $\widetilde O(J+U_*)$ bits, followed by
$O(\log(J+U_*+2))$ universal bits, with deterministic replay in
$\widetilde O(B)$ time and space. Here machine and instance sizes are
polynomially bounded in the original parameter. Replay has random
read-only access to the list and original input. The claim also holds
with the polarities interchanged, by complementing the target decision.
A size bound for the list must be available to the simulator.

Guess all boundary control states and a single sorted array of at
most $U_*$ records $(a,i,v)$ giving claimed last writes, ordered
strictly by $(a,i)$. Check the length, bounds, adjacent keys and
endpoint control conditions by universal index challenges. For replay
in block $i$, keep a fresh dictionary of local writes. Before the first
local write to $a$, answer each read from the largest listed $l<i$
for that address, by binary search. If absent, take $l=0$ and value
zero, with real blocks numbered from 1. Track every such lookup,
including defaults. Check exit control and the requested decision.
The selector includes an individual replay test for each block.

For each ordered pair $j<i$, replay both blocks. For each incoming
lookup in $i$ with listed source $l$, enforce two conditions.

* When $j=l>0$, the last local write to that address in $j$ must
  exist and have the listed value.
* When $l<j<i$, forbid any write to that address in $j$. This also
  covers $l=0$.

A binary trie or sorting the two local logs supports all these checks
in $\widetilde O(B)$ time even if almost every step is a write. For
malformed lists all operations have time cutoffs. If every challenge
passes, the array is sorted and every used predecessor is genuine and
most recent. Induction on $i$ forces each adaptive execution to be the
true one. Unused extra records are harmless. Conversely list just the
pairs counted by $U$ with their values. Every incoming read with a
previous writer has its true latest writer present, so this list
passes. No sparsity assumption is needed on false guesses. A new SAT
slowdown must still pay for the entire retained list. The probe also
enumerates 46656 three-block program and record combinations on one
work bit. A block can choose whether and what to write based on a
read. Every passing replay matches the actual trace, and the smallest
passing record count equals $U$ in this test.

**Theorem B (writes supplying later blocks on SAT).** Suppose a uniform
deterministic RAM decides SAT in time $T^{c+o(1)}$, without a separate
space assumption. Fix rational $c>1$ and $c-1<r<1/c$ and use
consecutive intervals of $\lceil T^{c-r}\rceil$ machine steps.
For every $p<1/c$, there are arbitrarily large $T$ and inputs with
$U>T^p$. The interval condition is nonempty for
$c<(1+\sqrt5)/2$. In particular at $c=8/5$ and $r=61/100$, block
length is $\lceil T^{99/100}\rceil$ and the conclusion holds for
**every** $p<5/8$. This counts source writes, which may reuse
addresses and need not carry independent information.

**Proof.** Suppose the contrary and choose a rational $b$ with
$\max(p,r)<b<1/c$. Normalize exponents by a sufficiently large $K$,
so the original input costs at most $b$. Take a deterministic
time-$n^K$ language to a virtual SAT instance of exponent $z=1$
in these units, carried under a dummy existential of width $b$.
While $z>b$, use the block lemma on the SAT solver itself. It has
$J\le T^{r+o(1)}$ and, by assumption, $U\le T^p$ on the actual
formula. The list fits width $b$ since $z\le1$. Merge it into the
existential, keeping the old input. The universal pair and
verification have time exponent at most
$\max(b,(c-r)z)$ including their input. Eliminate that universal
by (2). Its new deterministic tail is again a SAT solver or its
complement on a virtual formula of exponent
\[
                  z'=\max\{b,(c-r)z\}.                         \tag{8}
\]
The block lemma works for the desired decision bit in both cases.
Partition the simulated SAT program's own steps. Each virtual input
read is served by the local reduction, including earlier virtual
reads if needed. Temporary reduction work is recomputed and cleared.
The hypothesized bound on source writes applies to the actual solver on that
bit string, with no assumption on the memory of the interpreter.
After each pop there is again a single solver call, and the old
list is part of its reduction input. A constant number of such
lists of the same exponent fits that width. The finite-clock
convention of §1 handles $o(1)$ extra blocks and the solver may
stutter without reading work memory.

Since $c-r<1$, after a fixed number of iterations $z=b$.
Pop the existential. Its input to Cook–Levin has exponent $cb$, so
the deterministic time exponent is at most $c^2 b<c$ in normalized
units. This first contraction alone need not reduce time below $K$.
Crucially the final computation consists of a SAT call on a virtual
instance of exponent $cb$ and local overhead. Restart the argument
at scale $K'=cbK$, using the original short input and the local
reduction for this new call. Repeat until the total deterministic
time exponent is strictly below $K$, as in §1.2, taking $K$ large
enough that all the external inputs fit. This is a contradiction.

For the numerical replay the checker takes $b=0.624$ and any $p<0.624$.
It obtains 47 rounds and
$cb=624/625$. Varying $b$ proves the full strict range.

**Why this does not give a general faster trade.** One has
$|W_i|\le O(\min(B,S))$ for space $S$ measured in work words
up to logarithmic factors. A loop reading and rewriting an array of order
$S$ words in every block attains order $JS$ for $J\ge2$ and $B\ge S$. When $B<S$ the total
can be order $JB$. Thus the worst-case list charge recovers ordinary
checkpointing or a full time-sized description. For a genuinely
sparse execution the list can instead be polynomially smaller.
For example, writing a fresh array and consuming it within each
block requires no incoming array values, even when the allocated
memory is large. Theorem B needs no hypothesis of obliviousness.

## 7. Fourth attempt · compress even a dense cut with a catalytic summary

Let each time block be an arbitrary lookup gate. Give the verifier
unrestricted local computation, and allow the existential proof to
encode the trajectory in **any** way. Could a short certificate,
one small universal challenge and adaptive evaluation of a few gates
beat the list exponent? The following bound includes arbitrary local
algebraic computation or restored scratch as long as the verifier
only accesses the gates through the charged queries.

**Theorem C (implicit chain).** Fix $M\ge3$, $s\ge1$ and
$1\le q\le(M-1)/2$. An oracle has $M$ layers. A query $(i,a)$,
$0\le i<M$ and $a\in\{0,1\}^s$, returns an $s$-bit string or
$\bot$. A yes instance is specified by arbitrary $x_1,\ldots,x_{M-1}$
of $s$ bits each and public fixed $x_0,x_M$. At layer $i$ only
$a=x_i$ succeeds, returning $x_{i+1}$. A no instance deletes one
successful entry of such a yes instance. Decide whether the path
from $x_0$ reaches $x_M$ without failure.

Consider any exact verifier accepting iff there exists a $P$-bit
string such that **all** $U$ deterministic tests accept, each using
at most $q$ adaptive oracle calls. The tests see the proof, their
index and public parameters, and have no other instance-dependent
information or communication. They may be nonuniform in the parameters.
Write $\ell(m)=\lceil\log_2 m\rceil$, $K=\lfloor(M-1)/(2q)\rfloor$
and $L=\lceil K/2\rceil$. Then
\[
 P\ \ge\ L\,\big(s-\ell(M)-\ell(Kq)\big)-K\ell(U).
 \tag{9}
\]
In particular if $\log(MU)=o(s)$, this is $\Omega(Ms/q)$ bits.
Guessing $s$-bit checkpoints at spacing $q$ and checking one
segment at a time uses $O(Ms/q)$ bits and $O(M/q)$ tests.

**Proof.** For any yes input fix a passing proof. Every successful
entry must be queried by some test, since deleting an unqueried one
would leave this same proof passing on a no input. For each of the
$K$ layers $2q,4q,\ldots,2qK$, choose one test that hits its successful
entry. Run just these tests in that order, even if indices repeat.
Let $H$ be the union of the layers of **successful** queries. It
contains the $K$ designated layers and has size at most $Kq$.

Break $H$ into maximal runs of consecutive integers. At least $L$
runs start at positive indices. Indeed a run containing $j$ designated
layers spends at least $2q(j-1)$ positions joining them. A run
starting at zero spends at least $2qj$ positions. If there are $a$
positive starts, this gives $Kq\ge |H|\ge 2q(K-a)$.

Omit from the encoding $L$ of the $x_i$ at positive run starts.
Send all other private labels, the $P$ proof bits, the $K$ test
indices, and for each omission its layer and the slot of its first
successful hit in the concatenated $Kq$ slots. Pad short tests with
idle slots. The decoder simulates the selected adaptive tests in order.
Before the designated slot, a query to a still unknown key is a miss.
At that slot the query itself supplies the missing key. A successful
answer never requires an omitted label, since a hit one layer before
an omitted start would join it to the preceding run. Known keys can
therefore be answered exactly. Induction reconstructs every query
and missing label, with no record of failed queries and no assumption
that tests probe adjacent layers.

This gives an injection of $2^{(M-1)s}$ inputs into fixed-length strings
of $(M-1-L)s+P+K\ell(U)+L(\ell(M)+\ell(Kq))$ bits. This proves (9).
The checker exhausts all 23619 eligible masks $H$ for $3\le M\le15$
as a small verification of the packing step.

**Translation and limits.** In a model charging $s$ per block query,
take $s=n^{e+o(1)}$, total time $Ms=n^{d+o(1)}$, and a polynomial
number of selector tests. Take $s=\lceil\log^2 n\rceil$ if $e=0$.
With verification time $qs=n^{v+o(1)}$ and $e\le v<d$, (9) forces
proof exponent at least $d+e-v$. This is exactly the cost in (1).
A black-box transformation of this form cannot strictly improve that
resource pair, even on a chain, including at subpolynomial space.
The statement for reversed polarity follows by complementing the
decision problem and the verifier.

This is an interface bound. The table may have $M2^s$ entries.
The argument does not embed it into a small ordinary SAT instance.
It does not restrict a simulator reading the code of a transition,
using more quantifier levels, or making a much longer universal
challenge. In particular the block lemma and the exact
BW certificates use ordinary uniform code. Theorem C does not turn
a relative lower bound into an unrelativized SAT lower bound.

## 8. Audit and sources

The zero-space constant is the largest real root of
$x^3-x^2-2x+1$. Divide the cyclotomic identity
$z^6-z^5+z^4-z^3+z^2-z+1=0$ by $z^3$ at $z=e^{i\pi/7}$
and substitute $x=z+z^{-1}$. The other two conjugate pairs give
smaller real roots. The cubic is increasing for $x\ge 1.8$.
The probe brackets the root strictly between $1.8019377358$
and $1.8019377359$. W08 gives the SAT lower bound for every fixed
smaller exponent. BW Theorems 1.1 and 5.5 give the limitation on
their zero-space rules. Theorem A does not improve those results.

Primary references are identified by DOI or report number. Theorem
and page references to BW use the authors' 68-page revised full
manuscript, `paper-journal.pdf`. The conference version has different
numbering.

* **W08.** R. Ryan Williams, *Time-Space Tradeoffs for Counting NP
  Solutions Modulo Integers*, Computational Complexity 17(2), 179–219
  (2008), DOI `10.1007/s00037-008-0248-y`. Theorem 1.2, §2.1,
  Theorems 2.1, 5.1 and 6.3.
* **BW.** Samuel R. Buss and Ryan Williams, *Limits on Alternation-Trading
  Proofs for Time-Space Lower Bounds*, CCC 2012, 181–191,
  DOI `10.1109/CCC.2012.30`, Fig. 1. Full version, Computational
  Complexity 24(3), 533–600 (2015), DOI `10.1007/s00037-015-0104-9`.
  In particular §§6–8, Figs. 8.2–8.3. The comparison here uses the
  numerical labels in the publicly available full manuscript.
* **W13.** Ryan Williams, *Alternation-Trading Proofs, Linear Programming,
  and Lower Bounds*, ACM Transactions on Computation Theory 5(2),
  article 6 (2013), DOI `10.1145/2493246.2493249`. Theorem 3.1 and
  Lemmas 3.3–3.4 in the author's full draft.
* **CM24.** James Cook and Ian Mertz, *Tree Evaluation Is in Space
  $O(\log n\cdot\log\log n)$*, STOC 2024, 1268–1278,
  DOI `10.1145/3618260.3649664`, Theorem 7. Its input size counts
  explicit tables.
* **W25.** Ryan Williams, *Simulating Time with Square-Root Space*,
  STOC 2025, 13–23, DOI `10.1145/3717823.3718225`. Full text
  arXiv `2502.17779`, Theorem 1.1, Remark 1.6, Lemma 2.1, Theorem 2.2,
  §§3 and 5, Appendix A.
* **HPV.** John Hopcroft, Wolfgang Paul and Leslie Valiant, *On Time
  versus Space*, JACM 24(2), 332–337 (1977), DOI `10.1145/322003.322015`.
  See also W25 Lemma 2.1 for the block-respecting formulation.

Run from this directory with the following command.

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B probe_seam36c.py)
```

The probe checks rational arithmetic, local induction obligations,
the short expanded derivation, the pruning counterexample and finite
sanity checks. It does not mechanize the uniform machine reductions
or prove optimality by an exhaustive search.
