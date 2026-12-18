# Seam 37C · SAT solvers must resist succinct proofs of their own runs

Stage 1. Provisional results for uniform deterministic random-access machines.
[Exact certificate checker](probe_seam37c.py).

## Outcome

I get a third rule with a **structural premise**, and a time versus
certificate-size lower bound for SAT. The premise concerns a single run
on each of a very sparse family of formulas. It is **open** whether it follows
from time and space alone. I do **not** obtain an unconditional improvement
of the unrestricted $2\cos(\pi/7)$ exponent.

The rule lets a short proof stand for a much longer list of checkpoints.
It can even describe **sets** of possible states at the cuts. A challenge
checks closure of those sets by replaying one segment. The proof interpreter
may use polynomial work space. Only the two challenged states and a short
description of the original input have to survive into the small-space replay.
This distinction is important for arbitrary circuits and for list decoding.

Here are three consequences. Set $C_*=2\cos(\pi/7)$ and $T=2^m$.

* **Theorem 1 (SAT tradeoff).** Suppose $A$ decides CNF-SAT in time
  $N^{c+o(1)}$ and work space $N^{o(1)}$ on inputs of bit length $N$.
  For each row below there is a fixed, locally computable family of
  **unsatisfiable** formulas $F_m$ of length $T^{1+o(1)}$ depending on $A$.
  At every sufficiently large $m$, its rejecting run has **no** inductive
  invariant of description length $T^p$ evaluable in $T^h$ time for
  $T^r$ segments of $T^d$ steps, in the precise model of §§1–2.
  This includes even per-instance descriptions. In particular there is
  no circuit of $T^p$ gates giving the bits of the actual checkpoint list.
  The same formulas defeat the verified batch simulations in §5.
* **Theorem 2 (consequence for general circuits).** Under the same SAT
  hypothesis there is a language computable deterministically on $k$ bits
  in time $2^{zk}$ and space $2^{o(k)}$ for which, at **every sufficiently
  large length**, every fan-in-two Boolean circuit of size at most
  $2^{\lambda k}$ has uniform-input agreement less than
  $1/2+2^{-k/10^{13}}$. For example $c=1.80194$ gives
  $\lambda=0.99993,\ z=3.247$. This is conditional hardness, including
  at the endpoint $c=C_*$ by using any larger rational clock.
* **Theorem 3 (oracle obstruction).** An exact deterministic algorithm
  using $q$ adaptive existential queries, each branch reading at most $b$
  arbitrary linear measurements of an MA acceptance table with $W$ rows
  and $R$ coin strings per row, requires $qb\ge W$ or
  $b\ge\lfloor R/3\rfloor$ for the perfect-row versus sparse-rows promise
  in §4. The measurements may mix rows. Individual entries and
  characteristic-two multilinear evaluations are special cases with the
  indicated field costs.

| $c$ | $p$ | $h$ | $d$ | $r$ | $\lambda$ | $z$ |
|---:|---:|---:|---:|---:|---:|---:|
|1.80194|.554956|.69|1.246958|.554983|.99993|3.247|
|1.802|.55492|.69|1.2464|.5557|.9984|3.243|
|1.81|.551|.68|1.18|.631|.8718|2.864|
|1.85|.539|.63|.94|.911|.591|2.029|

In particular these are unconditional exclusions of **joint** bounds
on solver time, space and the complexity of certifying rejection. For
example no $N^{1.81+o(1)}$-time, subpolynomial-space SAT solver has
$T^{.551}$-gate checkpoint circuits on all the indicated runs. Ordinary
width accounting would need exponent $.631$ for that list. The uniform
verifier never gets an advice string. It guesses and **checks** the
certificate. No optimality or priority is claimed for the refinements.

## 1. Model, local inputs and the new inference

Use a fixed program on a random-access Turing machine or a log-word RAM
with polynomial addresses, fixed instructions and constantly many operands.
Instructions on words must be simulable in polylogarithmic time and space.
Charge writable addresses, registers, pointers and all persistent scratch.
A trie with logarithmic overhead per access suffices for sparse work cells.
The separate indexed input is read only. No arbitrary integer operation,
random bits in the deciding machine, advice, writable input, or free
catalytic tape is used. Exponents below refer to $T$, unless stated otherwise.

Fix an input specified by a short seed and a local bit program. Both the
length and any indexed bit are accessible in $T^{o(1)}$ time and space.
The actual programs needed for the diagonal inputs take polynomial time
in $m$. No bound on the execution of $A$ on a **guessed** state is inferred
from its guarantees on real inputs.

For clarity take dyadic ceilings $B=2^{\lceil dm\rceil}$ and
$J=2^{\lceil rm\rceil}$, allowing the constant-factor extension of $J$
in §5. Write $S_0$ for the initial configuration. Represent configurations
canonically in $w=2^{\lceil\sigma m\rceil}$ bits with a length field and zero
padding, where $\sigma>0$ is sufficiently small and fixed. A sorted list
of occupied work cells with addresses, the control and the registers
suffices. Apply a space cap below the encoding capacity, with slack for
address lengths, for example at $\lfloor w/(m+1)^2\rfloor$ words.
Represent overflow by a separate absorbing failure state. Make malformed
encodings fail and both ordinary halts stutter. Define $G(s)$ by exactly
$B$ transitions of this capped machine. An external clock need not be
stored in the state. Replay on an arbitrary state takes $T^{d+o(1)}$
time and $T^{\sigma+o(1)}$ space, including unpacking, re-encoding and
comparison. One can check the cap after each operation with a counter
and ordered sparse memory. Since $d+r>c$, for all large $m$ the true run
halts before $JB$ and never overflows.

### Rule I. Inductive sets at the cuts

The certificate is a bit string $\pi$ of length at most $T^p$ and
a fixed interpreter for $I_\pi(i,s)$, for $0\le i\le J$ and $w$-bit $s$.
The interpreter may use the local input and random access to $\pi$.
It has a deterministic $T^h$ time budget and ordinary work space up to that
time. One may include a program in $\pi$ and use a clocked universal
interpreter with a defined default on timeout. For the numerical rows
implement both limits with an extra factor $2^{\lceil\sigma m\rceil}$.
This absorbs fixed polylog factors, gate numbering, universal interpretation
and even $T^{o(1)}$ factors in asymptotic applications. The two tiny
additions to $p,h$ are within the rounding reserve of §2.1.

A valid certificate satisfies
\[
 I_\pi(0,S_0),\qquad I_\pi(J,s)\Rightarrow\mathrm{Reject}(s),\qquad
 I_\pi(i,s)\land G(s)=t\Rightarrow I_\pi(i+1,t) \quad (i<J).
 \tag{1}
\]
The last two tests quantify over all indicated states. Failure is not
rejection. The sets can contain unreachable states. Induction forces the
actual run to reject. Conversely a decoder for all the actual states
gives (1) on a rejecting run by testing equality to its decoded state.
A bit circuit can be evaluated $w$ times per state since $p+\sigma<h$.
There is no restriction on the circuit depth.

More generally suppose a computation has a sound rejection proof
consisting of one such string and a universal test. Allow the test
$T^{h+o(1)}$ time with unrestricted ordinary work memory to prepare
either a decision or one signed replay of exponent $d$ on a short input.
Here the challenge and the short replay input each have at most
$O(w+\operatorname{poly}(m))$ bits, the replay has space exponent
at most $\sigma$ up to vanishing losses and its code is fixed.
For the reserve just specified, preparation can also absorb the
extra $\sigma$ in the descriptor and clock exponents.
For (1), guess $i,s,t$ universally, test membership on both sides,
and demand $G(s)\ne t$ only when the antecedent membership is true
and consequent membership false. Separate challenges handle the endpoints.
Bad challenge indices are vacuous. The signed replay sees only the seed,
states and requested bit, never the entire $\pi$ or the interpreter's
work memory. This gives the following uniform inference under the SAT
hypothesis, proved next.

> If $p<L,\ cL<1$ and (3) below holds, **existence of such a proof**
> can be decided in nondeterministic time of exponent strictly below 1
> for the parameters in §2.1 and sufficiently small $\sigma$.
> On a family where rejection always admits a proof, this simulates
> rejection. Without that completeness premise it decides only proof
> existence. Reversing the output convention gives the corresponding
> rule for acceptance.

A descriptor for the list is one special case. An invariant that never
outputs a state and a verified partial program that jumps over many
steps are two others. BW's two rules have no hypothesis or conclusion
involving the description complexity of a family of sets or jumps.
Replacing the descriptor by the full list loses the strict gap here.

## 2. Exact cost of the inference and the diagonal formula

Let $D(u)$ denote a tail of time exponent $u$ and initially ideal space
exponent zero. In this calculation a quantifier of width $b$ has up to
$T^{b+o(1)}$ bits of choices, preparation time and retained output.
Use the following ordinary steps, with $Q$ either polarity.

* Push a list of exponent $x$ on $Q^bD(u)$ to get
  $Q^{\max(b,x)}\bar Q^bD(\max(u,x)-x)$. A segment challenge
  keeps only the original input and adjacent states. Enlarge a short
  clock to $x$ if necessary. Stutter after halt and include the endpoint
  tests. The dual follows by complementation.
* Pop the last quantifier to get $D(cM)$ where $M$ is the maximum
  of the input, choice, preparation, retained output and tail time
  exponents at that quantifier. The predicate or its complement is
  nondeterministic time $T^{M+o(1)}$. Apply the uniform, quasilinear,
  locally computable Cook–Levin reduction for RAMs (W13, Theorem 3.1)
  including memory consistency. Serve each requested formula bit on
  demand with polylogarithmic overhead and complement when necessary.
  The resulting solver uses subpolynomial work space. Input or witness
  arrays remain indexed read-only data for the call. Charging for the
  full parent width is essential.

Only the last operation invokes the hypothesis. All descriptions and
simulation depths are fixed independently of $m$.

### 2.1 Finite capacity calculation

Set $j=40,\ l=35$ in the numerical proofs and define
\[
 v_1=2,\quad v_{i+1}=1+v_i/c,\qquad a=v_j/c^2,\qquad
 W_0=v_j,\quad W_{i+1}=1+aW_i.                         \tag{2}
\]
Here $1/c<a<1$. For a scale $X$, a flat sequence of $j$ push-pop
pairs with lists of width $X$ converts $Q^{\le X}D(v_j X)$ to
$Q^{\le X}D(cX)$. Indeed one pair gives $c\max(X,u-X)$
from tail time $u$, proving the recurrence for $v_i$.

For a starting top of negligible width, a nested sequence converts
$Q^{\rm tiny}D(W_i X)$ to $Q^{\le X}D(cX)$. At $i=0$ use the
flat sequence. Otherwise push $X$, recurse on the new tiny selector
at scale $aX$, pop it and run the flat sequence at $X$. The replay
fits since $W_i-1=aW_{i-1}$. The selector pop costs at most
$c\max(X,caX)=v_jX$. The negligible-width condition is needed only
along this descending recursion, whose smallest scale is positive.

The two tests for Rule I are
\[
                 d<W_l aL,\qquad h<caL .                       \tag{3}
\]
After universal preparation in §1, insert a dummy universal on the
short replay input and run the nested sequence at $X=aL$. Merge its
surviving universal with the preparation. More explicitly, to refute
the universal condition, guess the challenge, execute the expensive
guard once, then on the short output guess the refutation of the
remaining universal and complement the deterministic tail. This is
nondeterministic time at most $\max(p,h,aL,caL)=caL$ in exponents.
The preprocessing work tape is local to this computation. It never
becomes the starting width for the nested sequence. Pop by SAT to
get $D(c^2aL)=D(v_jL)$ under the original existential. Run the
flat sequence at $L$ and **leave** the existential in place. The
result is nondeterministic time exponent at most $cL<1$ in the
ideal calculation. In particular the final step needs no assumption
about a deterministic equal-space hierarchy.

| $c$ | $L$ | $W_l aL$ | $caL$ | $cL$ |
|---:|---:|---:|---:|---:|
|1.80194|.554957|1.2469595669|.6920181060|.9999992165|
|1.802|.55493|1.2464613265|.6919326683|.9999838600|
|1.81|.552|1.1842946913|.6814814814|.9991200000|
|1.85|.54|.9432314152|.6352941176|.9990000000|

Displayed capacities are rounded down. The checker also runs a literal
stack with $10^{2000}$ ticks per exponent unit, rounding list sizes
down, rounding charges up, allowing small positive work space and
increasing $c$ by a tick. It executes 1515 pushes and 1516 pops per
row, peak 38 blocks. The final exponent is below $cL+10^{-1000}$.
This is a feasibility certificate, with no floating-point optimizer.

For real clocks, take $\sigma$ sufficiently small, for example
$10^{-4000}$ for these schedules. At a push with space exponent $e$
and list width $x$, use $T^{x-e}$ segments, so replay costs
$\max(u,x)-x+e$ and the selector retains width $\max(b,e)$.
All list widths dominate the cap. At a pop the small-space solver
can be majorized by $c+\eta$ and space exponent $\eta$ for arbitrarily
small fixed rational $\eta$ and all sufficiently large lengths.
Take $\eta$ small compared to $\sigma$, allowing the polylog overhead
and fixed simulation depth. One can bound cutoffs using dyadic powers
and absorb bounded exceptions, or require the construction only for
all sufficiently large $m$. All inequalities needed for the strict
conclusion survive by continuity of this finite list of operations.
The integer replay reserves several ticks per move. It does not
purport to bound the first length at which the asymptotics hold.

### 2.2 One hard input at every large scale

The following diagonal construction is useful because the certificate
need only exist for **one** locally generated instance at a time. Fix
$A$, the row and a finite menu of the sound tests in this report.
Construct a nondeterministic RAM $V$ on virtual inputs of length
$T=2^m$ with a self-delimited program $e$ in a short prefix and zeros
elsewhere. On other input lengths it can reject. Give the interpreted
program access to its own prefix as data. It specifies a candidate CNF
by answering length and bit requests on $(e,m)$. Bound each invocation
by $2^{\lceil\sqrt m\rceil}$ steps, using harmless defaults for bad
programs, malformed replies or overlong lengths. A length bound
$T\,2^{\lceil\sqrt m\rceil}$ suffices. $V$ uses §2.1 to test whether
there exists a certificate in the menu that $A$ rejects this candidate.
The initial existential includes the choice of test. Impose a global
$T$-step cutoff on $V$. For the intended prefix and sufficiently large
$m$, the subunit exponent makes the cutoff inactive on every branch.

Now take the fixed local RAM Cook–Levin reduction of **this** clocked
machine $V$ on a length-$T$ input. Use a fixed-size layout for each
clock, with lengths and indexed bits computable locally, padding with
tautologies if necessary so the length is at least $T$. For example
one may use the regular padded computation tableau with a sorting
network for the memory log and a fixed input region. Variable addresses
and gate indices have logarithmic length. The local reduction in W13
permits polynomial time in $m$ per bit, and the padded layout has
length $T\operatorname{poly}(m)$. Simulate accesses to the input region
by the supplied prefix and zeros.

Let $e_*$ be the code of the resulting deterministic bit generator.
It takes **any** prefix $e$ as data and generates the reduction on the
virtual input with that prefix. Its code can contain the now fixed
description of $V$. In particular $V$ contains a universal interpreter,
not $e_*$. Set $F_m$ to the generator's output for $e=e_*$. The
generator writes bits of the syntax of a computation, without running
$V$ to find the accepting path. This order of construction prevents
circular execution. The prefix fits for all large $m$ and the local
clock suffices. Therefore
\[
 F_m\in{\rm SAT}\ \Longleftrightarrow\
 V(e_*,0\ldots0)\text{ accepts}\ \Longleftrightarrow\
 \exists\text{ a passing rejection certificate for }A(F_m).
\]
The last event implies $F_m\notin{\rm SAT}$ by soundness and solver
correctness. Both sides must be false. This proves Theorem 1, including
the quantifier over all large $m$. There is no uniformity requirement
on how a successful proof would have been found.

The construction does use the time-space hypothesis on the **other**
SAT instances in the verification. It gives no way to recognize a
valid family for an arbitrary purported solver. Hardwiring a rejection
for these inputs in another program changes the program being certified.

### 2.3 Where the improvement would have to enter

Let $j,l$ tend to infinity in this particular schedule for
$C_*\le c<2$. Then $a\to 1/(c(c-1))$ and $W_l\to 1/(1-a)$.
With $L<1/c$ the limiting replay capacity is at most
$D_*=1/[c(c(c-1)-1)]$. Literal lists require $r\le L$.
The dual certificate obtained by adding these two bounds is
\[
 c-\left(1/c+D_*\right)=
 \frac{c^3-c^2-2c+1}{c(c-1)-1}.                              \tag{4}
\]
It is positive at every displayed $c$. The numerator is increasing
above $1.8$ and the checker brackets its largest root strictly between
$1.8019377358$ and $1.8019377359$. Substituting
$x=z+1/z$ for $z=\exp(i\pi/7)$ in the seventh cyclotomic relation
for $-z$ identifies the root. BW Theorem 5.5 handles arbitrary proofs
in the original system. Equation (4) concerns the displayed schedule.

Rule I replaces $r\le L$ by a description of exponent $p<L$
and the separate guard constraint. The literal deficit at $1.81$ is
over $.07217$. Here $r-p=.08$ covers it with finite slack. More
generally it suffices to have $p<1/c$, $h<1/(c(c-1))$,
$d<D_*$, $r+d>c$ and $p<h$, by choosing $L$ close enough to
$1/c$ and finite $j,l$ large enough. There is no inference from
the short **source code** of a solver to a decoder within those
time bounds. The next sections give the successive attempts to
supply such an improvement.

## 3. Attempt 1 · exact elimination of MA coins by SAT

For an MA proof of perfect completeness and soundness at most $1/3$,
the exact test is $\exists\pi\,\forall z\ V(x,\pi,z)$. A proposed
shortcut is to search with SAT for a proof passing a few seeds and
accept as soon as one is found. Soundness is pointwise in $\pi$.
A proof can be tailored to a small fixed set of seeds. Checking that
a **given** proof has no bad seed is a co-SAT call, but finding a
proof with that property adds the outer existential.

For a concrete cost test, use the advertised Williams–Xi MA parameters
(WX, treated as a candidate, with no theorem here depending on it).
With tiny input and space, on a $T^c$ computation the common message
and verifier budget is $T^{3c/4+o(1)}$ in the ideal limit. Simulating a
small-space RAM work store on a sequential work tape costs at most a
scan of its $T^{o(1)}$ cells per step, and the indexed input remains
indexed. Charge Arthur's RAM workspace up to his time. The advertised
coin budget approaches $2c\log_2 T$ bits. At the full common budget,
even retaining only the message exceeds $L$ in all four rows.
Enumerating the full padded coin space would itself cost exponent
at least $2c$. These calculations concern the advertised bounds,
with arbitrarily small fixed losses, not lower bounds on that protocol.

More generally, at a tiny-input tail of exponent $u$, a rectangular
interface with proof exponent $y\le u$ and per-seed time $v\ge u-y$
cannot improve the simple two-block speedup by charging those budgets.
Ordinary checkpoints at width $y$ already give a universal test
with tiny retained input and tail $u-y$. They even avoid carrying
Arthur's polynomial workspace. This applies to the equal budgets
above. It also explains the cost of using a full-length PCP as an
indexed existential witness. Logarithmic challenge size does not
remove its length. A multiround sum-check can quantify over the
public coins under perfect completeness, but messages following
a challenge depend on that challenge. Moving them all before it
requires a binding strategy representation. An explicit response
tree charges for every prefix. Dropping that dependence can destroy
completeness, as in the game of echoing the preceding challenge.

For a **hypothetical** exact conversion to a single existential with
budget $3c/4$, the initial clock is still above 1. Thus a direct
conversion at the very top would also need a different schedule.
The next test allows adaptive existential queries and even algebraic
access instead of insisting on a single fixed seed set.

## 4. Attempt 2 · adaptive SAT queries on an arithmetized proof table

Let $X$ be a $W$ by $R$ matrix over a field, $K=\lfloor R/3\rfloor$
and $R\ge 6$. A yes table contains an all-ones row. A no table has at
most $K$ nonzeros per row. Over the binary field this is precisely
the full-table promise above. For the other fields use the indicated
field-valued promise. A query is the OR of any collection of deterministic
adaptive decision trees, each reading at most $b$ field-linear forms
in the **entire** table along any branch. It returns one bit. A
deterministic outer algorithm makes $q$ such queries adaptively and
must decide the promise exactly. Arbitrary computation independent
of $X$ is free. A direct yes/no bit read counts as a query.

**Theorem 3.** If $b<K$, then $qb\ge W$. One query of width $K+1$
suffices by guessing a row and testing its first $K+1$ positions.
For ordinary individual bit reads the lower bound extends to $b=K$.

**Proof.** Maintain possible inputs by freezing some rows to sparse
values and retaining an affine system $Ax=v$ on the active coordinates.
Delete dependencies and let $s$ be its rank. The columns of $A$ are
grouped by their proof rows. Maintain a basis of $s$ columns from
**distinct** active rows. Initially the system is empty.

Answer an existential query positively if any accepting branch is
compatible with the affine system and frozen rows, ignoring sparsity
on the active rows. In that case impose that branch's at most $b$
linear equations, using the actual answers along that path. Otherwise
answer negatively. Adaptive tests on the fixed path are preserved by
these equations. Negative answers hold on the entire then-current
affine set, hence on every later restriction.

After a positive answer there still exists a sparse solution. In the
augmented matrix the old basis is independent by projection. Extend
it by at most $b$ columns and solve using only these pivots. Each
active row uses at most $1+b\le K$ nonzero coordinates.

Restore the distinct-row basis as follows. For rank $s$ and $a_0$
active rows, if no such basis exists, there is a subset $J_0$ of rows
with
\[
       s-\operatorname{rank}(A_{\text{outside }J_0})>|J_0| .
\]
For $s>a_0$ take all rows. Otherwise append $a_0-s$ independent
dummy directions in a direct summand and offer the same dummies
to every row. An independent transversal would have to use exactly
$s$ real columns. Rado's theorem gives a nonempty deficient set of
rows, and taking its complement gives the displayed inequality.
Freeze the rows in $J_0$ to their values in a sparse solution and
substitute them. The remaining solution is still sparse and the
rank drops by more than the number frozen. Iterate until the basis
exists again.

The number frozen plus the active rank is at most $qb$ throughout.
If $qb<W$ there is a row outside both the frozen rows and the final
pivots. Setting all free coordinates to zero and solving on the pivots
gives a no table. Setting that one unused row to ones and solving
again gives a yes table with the same transcript. This proves the
linear version. For individual reads simply fix the at most $b$
queried positions of a compatible positive path **subject to**
the sparse cap. On the final no completion plant ones in an
untouched row. Any newly accepting earlier negative branch could
have been realized sparsely then, since it uses at most $K$ positions
of that row. This proves the endpoint assertion.

**Cost and limits.** Take $W=2^{T^{y+o(1)}}$ for a positive proof
exponent $y$ and $R=T^{s_0+o(1)}$ with $s_0>0$. Polynomially many
such SAT-style calls require branch measurement exponent at least
$s_0$. Multilinear extension at a field point is a linear form.
For binary entries one extension-field answer over
$\mathbb F_{2^v}$ costs at most $v$ binary linear reads, so
$v=T^{o(1)}$ leaves the exponent intact. At $s_0=2c$ this already
exceeds 1, even granting unit-cost linear reads. A literal batch of
that many separate $T^{3c/4}$-time verifications has still higher
cost. No claim of a direct-sum time lower bound for shared verification
is needed. The checker tests the rank alternative on every full-rank
binary $3$ by $6$ matrix grouped in pairs, and sparse extension for
8064 affine paths.

This is an oracle bound for existential access, including a SAT query
whose accepting verification is such a tree. It does not model a
counting oracle, a succinct verifier's source code, arbitrary nonlinear
measurements, or an extra quantifier alternation. A real SAT solver only
handles explicit or locally supplied CNFs. Giving existential queries
free linear measurements is generous in one respect and withholding
the code of the table is a real restriction in another. This motivated
using actual computation code next.

## 5. Attempt 3 · certify a reusable batch of RAM jumps

Guess an indexed data structure for a **partial** deterministic map $H_0$
on states. It must satisfy
\[
                  H_0(s)\ne\bot\ \Rightarrow\ H_0(s)=G(s)
                  \quad\text{for every }s.                      \tag{5}
\]
Undefined means the acceleration has no answer. The verifier must
never count $\bot$ as successful termination. Each lookup starts
with fresh scratch and can use the common descriptor and local input.
Put a clock on every lookup and return $\bot$ on timeout. No promise
is made about malformed guesses.

More generally use $b_0$ levels $H_0,\ldots,H_{b_0-1}$ with
$M=2^{\lceil rm/b_0\rceil}$ and set $J=M^{b_0}$. For $i>0$ require
every defined $H_i(s)$ to equal $M$ successive applications of
$H_{i-1}$ to $s$, all defined. Require $M$ applications of the top
map starting at $S_0$ to be defined and end in rejection. All levels
together have description exponent $p$. Each application costs at
most $T^{f+o(1)}$ time, including handling a state, with
\[
                     r/b_0+f<h.                               \tag{6}
\]
A universal challenge to (5) performs one lookup, then sends the
candidate state pair to a single equality replay. Higher-level
challenges run the expansion deterministically in the preparation
budget. The root check fits the same budget. The lookup program may
use workspace up to its running time. The data structure is shared
read only, and indexing the descriptor in place avoids scanning it
on every lookup. A standard universal log-word interpreter can fetch
a fixed-length encoded instruction by index. A fixed program plus
a random-access data array suffices as well.

Induction gives $H_i(s)=G^{M^i}(s)$ wherever defined. Thus the
batch is a sound rejection certificate under §1 even if the tables
cover very few states. For completeness it suffices to implement
each map exactly on the actual aligned starts at that level and
return $\bot$ everywhere else. A larger domain also works if
every defined higher jump has a fully defined lower expansion.
Include this test together with (1)
in the menu. Use the $J$ just defined for both tests.

| $c$ | levels | $f$ | $r/b_0+f$ | $h$ |
|---:|---:|---:|---:|---:|
|1.80194|1|.13|.684983|.69|
|1.802|1|.13|.6857|.69|
|1.81|1|.04|.671|.68|
|1.85|2|.16|.6155|.63|

A single sweep of $.911$ in the last row would already exceed $.63$.
The extra level lets the verifier check correctness of a shared
partial composition independently of how often it is used. This
gives another joint exclusion on the same $F_m$.

### A measurable special case with no program synthesis assumption

On a log-word RAM, divide the real trace into the aligned blocks of
each displayed level (length $B M^i$). Within a block record the entry
control, the ordered sequence of **first reads of work locations before
any local write to them**, with their addresses and incoming values,
the final values of all locally written locations, and exit control.
Include registers and address sources as work locations. Use an
ordinary zero-initialized memory semantics. If occupancy affects a
step, include the relevant metadata as data reads. Use the same
read-only input for all lookups. Implicit time is unavailable to the
program. Do not require the untouched work array in a record.

If the aggregate number of distinct such records over the constant
number of levels is at most $T^p$, they implement the maps.
Indeed for a fixed entry control and answers so far, the next
incoming address, or the absence of another incoming read, is
determined by simulation. All intermediate locally written values
are determined too. Thus there exists a trie on the answers with
the required next address at each node and a patch and exit control
at each leaf. Use bitwise branching on words. On a missing edge
return $\bot$. Otherwise apply the patch, leaving unmentioned
locations unchanged. There is no time charge for **finding** the
trie in an existential proof.

Here the space cap requires care. For real runs use a second, much
smaller bound, for example $T^{\sigma/4}$ occupied words, on all
recorded states and touched work locations in a block. For the
latter, count the union if the model permits deallocation. A run
that recycles many distinct addresses within one block must satisfy
this extra bound for the trie corollary. With a bounded work array
or space counting all addresses used, the bound is automatic.
Let $U=\lfloor T^{\sigma/4}\rfloor$. At level $i$ refuse malformed
states and inputs with more than $(b_0-i)U$ occupied words. On
any match the execution has the same local writes, so at most $U$
additional locations occur and the larger simulation cap is safe.
Moreover every subblock of a matched higher record follows the
same instruction and access trace as in the real block from which
the record came. Its lower-level trie has that path, even for
incoming reads of words written earlier in the higher block.
The next lower occupancy limit has an extra $U$ of slack, so
none of the required lower lookups refuses. This proves the
partial composition property also on matching off-path states.
Halts stutter. If at most $T^p$ records each touch $T^{o(1)}$
words, the trie including pointers occupies $T^{p+o(1)}$ bits and
fits the explicit reserve in §1. Keep all keys and patches sparse.
Lookup, including checking and applying a patch,
costs $T^{O(\sigma)+o(1)}$ time using direct scans and sorting.
This is below every $f$ above. The general verification (5)
protects against forged tries without performing a global syntax
scan per lookup. Thus in the bounded-array case the number of
distinct records must exceed $T^p$ on these inputs at all
sufficiently large scales.

This measure can be much smaller than the number of full states.
For example an inner counted loop can repeat the same $K$ blocks
while leaving an outer counter unread except at the last block of
each pass. Over $K$ passes there are at most $K-1$ interior record
types and $K$ end types even with $K^2$ distinct full boundary
states. Conversely a program reading and updating a fresh timestamp
value in every block can have $J$ distinct records with logarithmic
space. Counting configurations does not force repetition on this
scale. This is the obstruction to removing the batch premise.

## 6. Attempt 4 · circuit extraction, then inductive sets

One might first turn a SAT algorithm into small circuits. For a
fixed fan-in-two CircuitSAT input, local Tseitin clauses give
quasilinear length and indexed generation with polylog overhead
in a regular gate encoding. Applying the SAT solver still charges
exponent $c$ in that length. A literal existential computation record
for $T^c$ steps at the original scale has exponent $c$, larger than
$p$. Converting a computation of exponent $c$ to SAT at that scale
and calling the solver directly charges $c^2$. The conversion alone
does not implement a counting or acceptance-probability oracle.
For example existence of a satisfying assignment does not distinguish
a unique one from acceptance of every assignment. For
$\exists u\,\forall v\,P(u,v)$ one SAT call for a fixed $u$ only
handles the inner test. A different reduction could do better.

Instead extract one **per-input** circuit for an entire checkpoint
list. One can encode a $w$-bit state as the function of the block
index and a bit index, ignoring out-of-range queries. An ordinary
unrolling of the run on a tiny input can compute that function but
affords no $T^p$ bound. The literal lookup table also fails (4).
However, if a short circuit exists, evaluating two adjacent entries
in the universal phase suffices. One never has to put the array
of gate values through another push. Allowing inductive sets in
(1) removes even the demand that the circuit select a unique
boundary. The exact budget test is (3). The checker verifies that
$d+p<c<d+r$ and $rc>1$ for every row. Thus the saving is a real
resource difference from the full-list proof, and a hypothetical
uniform implication from the SAT hypothesis to these certificates
would strictly exceed the BW ceiling.

The diagonal argument reverses the hoped-for extraction. In fact
the same solver would have to generate a sequence hard even for
circuits that only predict a suitable encoding a little better than
chance. The next attempt tests whether such weak extraction suffices.

## 7. Attempt 5 · use noisy predictions instead of exact witnesses

We prove Theorem 2. This section uses the Reed–Muller and Hadamard
encoding approach of Sudan, Trevisan and Vadhan. The details give
explicit rates for the uniform machine and avoid assuming a
near-linear circuit simulation of a general RAM. Only the predictor
is included as gates in the proof. The reconstruction runs as a
RAM in the larger guard budget.

### 7.1 Encoding a run at every length

| $c$ | $\tau$ | $\lambda$ | $z$ |
|---:|---:|---:|---:|
|1.80194|.554991|.99993|3.247|
|1.802|.5558|.9984|3.243|
|1.81|.632|.8718|2.864|
|1.85|.912|.591|2.029|

Set $m=\lfloor k/\tau\rfloor$, $H=10^6$, $u=\lfloor k/(H+1)\rfloor$,
$q=2^u$, $a_0=\lfloor(1-10^{-5})u\rfloor$,
$b=\lceil k/10^{13}\rceil$ and $\epsilon=2^{-b}$.
Use the field of size $q$ in a polynomial basis. Find a canonical
irreducible monic polynomial by enumerating candidates and trial
dividing by all monic polynomials of positive degree at most $u/2$.
Finite fields exist in every such degree. This costs at most
$q^3\operatorname{poly}(k)$ time and polynomial space.
All choices for bounded exceptional lengths can be fixed arbitrarily.

Pack the $(J+1)w$ bits of the actual cut states of $A(F_m)$ into
a grid $S^H$ in lexicographic order with zeros to fill, where $S$
is the first $2^{a_0}$ field elements in bit order. Use $0,1$ in
the field. The checker verifies the strict rate inequalities
\[
 \frac{r}{\tau} < \frac{H(1-10^{-5})}{H+1},\quad
 \lambda\tau<p,\quad
 (\lambda+20/(H+1))\tau<h,\quad
 \frac{c}{\tau}<z,\quad \frac{r}{\tau}+\frac{1}{H+1}<z .       \tag{7}
\]
The first and last have ample room for $\sigma/\tau$ and rounding.
Let $P$ be the unique grid extension of individual degrees below
$2^{a_0}$. Use the first $(H+1)u$ input bits for
$(x,y)\in\mathbb F_q^H\times\mathbb F_2^u$ and output
$\langle P(x),y\rangle$ in the binary basis. Ignore leftover bits.

For a single output, run $A$ once and accumulate the tensor Lagrange
sum at $x$ over the checkpoint bits. For each grid position its
weight is a product of $H$ univariate weights, computable in
$q\operatorname{poly}(k)$ time by direct products, including when
$x$ is on the grid. Skip the unused zero suffix. An actual state
uses only $T^{o(1)}$ work bits. Its canonical serialization and zero
padding can be streamed, without storing the $w$-bit padded buffer.
After halt skip the remaining transitions, emitting repeated cut
states as needed. Local input access costs $\operatorname{poly}(m)$.
This gives time at most
\[
 T^{c+o(1)} + T^{r+\sigma+o(1)}q\operatorname{poly}(k)
             + q^3\operatorname{poly}(k)
\]
and space $2^{o(k)}$. By (7) this fits $2^{zk}$ for large $k$.
In particular we do **not** spend $JB$ time stuttering past the
real clock. The possibly enormous constants in the code parameters
are fixed, independent of $k$.

### 7.2 Deterministic recovery with guessed auxiliary data

Suppose a circuit of size $2^{\lambda k}$ has agreement at least
$1/2+2^{-k/10^{13}}$. Fix ignored bits to retain at least this
agreement. For each $x$ list all field values $v$ whose Hadamard
character on $y$ has correlation at least $\epsilon$ with the
sign of the circuit on $(x,y)$. Parseval bounds each list by
$\epsilon^{-2}$. Average correlation with the true character is
at least $2\epsilon$, so at least an $\epsilon$ fraction of $x$
have $P(x)$ on their list. All lists used below can be built by
enumeration, with exact integer arithmetic.

To decode at a prescribed grid point $x_0$, consider random curves
$\gamma(t)=x_0+A t+B' t^2$ with independent uniform field vectors
$A,B'$. Any two distinct nonzero parameters give independent uniform
points by the nonzero determinant $st(t-s)$. For
$U(t)=P(\gamma(t))$ use degree bound $D=2H\,2^{a_0}$.
Pairwise independence and Chebyshev give failure probability at
most $4/((q-1)\epsilon^2)$ for having fewer than
$\epsilon(q-1)/2$ correct lists among the nonzero $t$.

Set $W=\lfloor\epsilon(q-1)/4\rfloor$. Find a nonzero bivariate
$Q(t,Y)$ of weighted degree at most $W$ for weights $1,D$,
vanishing on all pairs $(t,v)$ from these lists. Use deterministic
Gaussian elimination with fixed tie breaking. The rectangle
$i\le\lfloor W/2\rfloor,\ j\le\lfloor W/(2D)\rfloor$
supplies more than $W^2/(4D)$ monomials, exceeding
$q\epsilon^{-2}$ for all large $k$ since
$10^{-5}/(H+1)>4/10^{13}$. On a good curve
$Q(t,U(t))=0$ identically by degree. Write
$Q=(Y-U)^e R$ with maximal $e\ge1$. The nonzero polynomial
$R(t,U(t))$ has degree at most $W$ by additivity of weighted
degree under products.

Choose a random nonzero anchor $t_*$ independently of the curve.
Supply the value $U(t_*)$. Except with probability at most
$W/(q-1)$, $R(t_*,U(t_*))\ne0$. Here is an elementary way to
recover the entire univariate polynomial at such an anchor.

1. Center $t=t_*+Z$. Start with the **supplied** constant
   coefficient of $U(t_*+Z)$. The original polynomial at the
   anchor can have multiple different roots.
2. After $j\ge1$ coefficients are known, substitute
   $Y=S_{<j}(Z)+Z^j Y'$ into the centered $Q$, where $S_{<j}$
   is that prefix. Divide out the largest common power of $Z$.
   At $Z=0$ the remaining polynomial is a nonzero constant
   times $(Y'-u_j)^e$, by the displayed factorization and the
   anchor condition. Enumerate field elements to find the unique
   root. This works even when the characteristic divides $e$.
3. Continue to degree $D$ and evaluate the result at $t=0$.
   On inconsistent inputs return a fixed default for any failed
   step. No promised behavior of a false predictor is necessary.

To share the auxiliary data across **all** requested positions,
sample $t_*$, a uniform vector $z_*$ and $B'$ independently. Store
these and $P(z_*)$. On input $x_0$, set
$A=(z_*-x_0-B't_*^2)/t_*$. For each fixed $x_0$ this has exactly
the joint distribution above, including independence of $t_*$
from the curve coefficients. Construct $Q$ without using the
anchor to choose among solutions. The failure probability per
trial is below $1/8$ for large $k$. For $8k+1$ independent
trials, the probability that at least half fail is at most
$2^{8k+1}(1/8)^{(8k+1)/2}<2^{-k}$. A union bound over the grid
of size at most $2^k$ fixes a single polynomial-length auxiliary
string giving a correct majority on every grid point.

### 7.3 Charging reconstruction and closing the implication

Use the circuit and this auxiliary string as part of $\pi$.
Their encoding costs $2^{\lambda k}\operatorname{poly}(k)$ bits.
The time per bit recovered is bounded by
$q^{20}(1+2^{\lambda k})\operatorname{poly}(k)$ on a log-word
RAM. Indeed there are fewer than $q$ lists per trial and one can
scan all $q$ characters against all $q$ inputs per list. The linear
system has at most $O(q^2)$ rows and columns for large lengths.
After substitution the degrees in $Z,Y'$ are at most $O(q^2),O(q)$.
Even recomputing every monomial by repeated dense multiplication
for every coefficient fits the stated power. All field operations
take polynomial time in $k$. The guard may use this much workspace.
Multiply by $w$ for a whole state. The strict inequalities in (7)
still hold with this extra $\sigma$ in the time exponent. Hence
equality to the reconstructed states implements a valid (1) within
$p,h$. There are no coins in the SAT reduction. The averaging
argument proves existence of data, and (1) checks **every** cut.

This contradicts Theorem 1 at that $m$ for every sufficiently
large $k$, proving Theorem 2. Even a predictor supplied only on
an infinite subsequence would suffice for the contradiction.
The conditions do not furnish the predictor. Conversely using
the hard table to derandomize the MA proposal would have to
pay for its construction. The direct construction above includes
running the very solver under study and has no subunit clock at
scale $T$. This closes neither direction of that proposed shortcut.

### 7.4 The endpoint implication

For every fixed $0<\xi<1$, if the SAT time exponent is $C_*$ with
subpolynomial space, there is such an average-case hard language
with $\lambda=1-\xi$, $z=C_*^2+\xi$ and **some**
positive constant bias exponent $\eta$ in place of $10^{-13}$.
Indeed use rational $c$ decreasing to $C_*$ from above. By (4)
choose $d$ approaching $D_*$ from below, $r>c-d$ approaching
$1/C_*$, and $p$ approaching $1/C_*$ from below. Fix $h$ strictly
between $1/C_*$ and $1/(C_*(C_*-1))$. The finite construction in
§2.3 applies, with just the invariant test if desired. Choose rational
$\tau>r$ sufficiently close to $1/C_*$ that
$(1-\xi)\tau<p$ and $c/\tau<C_*^2+\xi$. Next increase $H$ and
decrease the positive grid loss until all the strict inequalities
in (7) hold. Take $\eta$ less than the grid loss divided by
$4(H+1)$ and finally take the configuration exponent small enough
for the finite schedule. All these parameters are fixed before
running the language algorithm. This limiting statement does not
require a single algorithm working for a varying $\xi$.

## 8. Scope, sources and reproduction

The five tests have different failure conditions. A full-budget MA
witness costs too much when made explicit. Adaptive linear queries
cannot extract a perfect row cheaply in the oracle model. Repeated
partial RAM transitions suffice for the batch rule but need not
repeat. An exact invariant or a sufficiently correlated predictor
would suffice on a diagonal family, and the SAT hypothesis forces
both to be hard there. No argument here shows that the required
hardness is impossible. The endpoint exponent for unrestricted
uniform deterministic RAM SAT remains open in this work. No claim
is made for a nondeterministic or randomized solver.

The prior positive-space search is not needed. For the original
two-rule limit I use the zero-space result only. Bibliographic
identifiers are given in place of external file links.

* **BW.** S. Buss and R. Williams, *Limits on Alternation-Trading
  Proofs for Time-Space Lower Bounds*, Computational Complexity
  24 (2015), DOI `10.1007/s00037-015-0104-9`. Full manuscript
  §§2–5, particularly Theorem 5.5.
* **W13.** R. Williams, *Alternation-Trading Proofs, Linear Programming,
  and Lower Bounds*, ACM Transactions on Computation Theory 5(2),
  article 6 (2013), DOI `10.1145/2493246.2493249`. Journal draft
  Theorem 3.1 and Lemmas 3.3–3.4. The local completeness statement
  also appears as Theorem A.1 in the earlier draft.
* **MA and batching.** R. Williams, *Strong ETH Breaks With Merlin
  and Arthur*, CCC 2016, DOI `10.4230/LIPIcs.CCC.2016.2`.
  For the numerical candidate **WX**, I used the public Prove2Me
  statement of Theorem 3.1 for R. Williams and Z. Xi, *Short
  Non-Interactive Proofs for Time-Space Computations*, submission
  identified there by SHA-256
  `184c2f9522603d3000d830b74e947faca2587c65e827363ee8d4113befd9f230`.
  Only the proposed budgets enter §3.
* **Linear transversals.** R. Rado, *A theorem on independence
  relations*, Quarterly Journal of Mathematics 13 (1942), 83–89,
  DOI `10.1093/qmath/os-13.1.83`. The condition used in §4 is
  that every subfamily spans dimension at least its cardinality.
* **Hardness amplification.** M. Sudan, L. Trevisan and S. Vadhan,
  *Pseudorandom Generators without the XOR Lemma*, JCSS 62 (2001),
  236–266, DOI `10.1006/jcss.2000.1730`. For coefficient lifting
  see also R. Roth and G. Ruckenstein, *Efficient Decoding of
  Reed-Solomon Codes Beyond Half the Minimum Distance*, IEEE
  Transactions on Information Theory 46 (2000), 246–257.
  §7 supplies the reconstruction argument and time charges used here.

Run in this directory.

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B probe_seam37c.py)
```

The checker uses only integers and fractions for the bounds. Besides
the forward arithmetic, it checks the rank alternative on 234360
full-rank maps, 8064 affine path tests, 13824 finite invariant cases,
110592 partial-map cases and 768 centered lifts over the four-element
field including multiple roots. These are finite consistency checks.
They do not verify the unbounded machine constructions, prove the
oracle theorem by enumeration, or certify an unrestricted SAT lower
bound above $C_*$.
