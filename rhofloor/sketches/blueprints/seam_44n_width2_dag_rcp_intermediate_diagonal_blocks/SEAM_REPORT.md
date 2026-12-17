# Seam 44N · Which diagonals have to coexist in a short DAG?

Stage 1. Local base `ada3e3921c45f0387b31e65196559c6e8053cf0d`. Logs are binary. [Exact finite checks](probe_seam44n.py) accompany the proofs. No formal verification or priority is claimed.

## 1. Result and limits

On the explicit pointer–color 4-CNF of Seam 43N, a short width-two DAG would have to support **induced diagonals of thick rectangles at every scale** specified below. They must occur in order on one backwards path. For syntactic proofs they must occur even at reused lines, and separately at each scale the graph of all obstructing lines must have large treewidth. A large endpoint antichain or a large exact cover number alone does not imply this obstruction.

Here is an example of the strength of the result. Let $q$ be a sufficiently large power of two, $k=q+1$, $m=q^a$ for **any fixed integer** $a\ge16$. There are $N=\Theta(kmq)$ variables. At the largest scale, short proofs must exhibit a single line with more than
\[
             q^{(a-6)k-q/2}
\]
mutually isolated rectangles on the crossing below (take $u=q/4$). For any fixed $\epsilon>0$ this exceeds $|X|^{1-\epsilon}$ for sufficiently large fixed $a$, where $|X|=m^k$. At any scale bounded away from $k$ by a constant fraction, the required rectangles have exponentially many rows each. The path and treewidth conclusions hold simultaneously for all scales. For instance **if all reused lines fail to contain this many isolated rectangles, regardless of their thickness**, the syntactic proof costs $2^{\Omega(q)}$ and with the analogous condition throughout, a binary Boolean-semantic proof costs $2^{\Omega(q\log q)}$. Coefficient sizes are unrestricted. The semantic theorem even permits arbitrary real comparison labels on either side.

There is a second result for random logarithmic-width CNFs in §7. It gives a $2^{\Omega(n/\log n)}$ syntactic lower bound with exponentially many allowed pieces of low incidence and proves the corresponding necessary treewidth $\Omega(n/\log^2 n)$ on lines containing thick induced diagonals. All asymptotic conclusions here are proved below. The literature in §2 is context.

**What remains open.** I have no unconditional superpolynomial lower bound for unrestricted width-two DAG $R(\mathrm{CP})$. §8 gives actual syntactic derivations that can carry the requisite diagonal sizes and densities, a local obstruction to deleting their rows for free, and a small equality-DAG illustrating why a path of such labels by itself gives no contradiction. None is a short refutation of the hard instance. General DAG Stabbing Planes has an additional width issue.

### 1.1 Definitions

A triangle in a finite $X\times Y$ is $\{(x,y):a(x)>b(y)\}$ for arbitrary real labels. Equivalently there is one order of the rows in which all columns are prefixes. A search DAG starts with the full product, each internal set is covered by its children, and a terminal names one solution valid throughout its set. Empty terminals can be dropped. In games allowing errors we distinguish internal vertices with zero children, which must fit entirely in their error budget. Search edges point **towards premises**. Restricting all labels to a subproduct preserves the rules.

Encode a clause by the sum of its literal values being at least one. Allow Boolean boxes. A line is an OR of inequalities, its width their number. Binary semantic entailment means one or two premises imply the conclusion on the entire cube. An atom split into row and column contributions has a triangular falsifying set, so a width-two line has falsifying set $F$ the intersection of two triangles. Take these sets as search labels, with a contradiction as root and violated input clauses as answers. True axioms are empty. Written length $L$ counts lines, references and atom occurrences, including used axioms. The syntactic version in §5 uses integer atoms and contextual rules. A reused line has at least two uses with multiplicities. Theorems apply also when coefficient bits are charged.

A diagonal of order $J$ and thickness $(\rho,\kappa)$ in $F$ consists of $J$ nonempty rectangles $A_i\times B_i$ **inside** $F$, where $|A_i|\ge\rho|X|$, $|B_i|\ge\kappa|Y|$, and **both directions** of every off-diagonal rectangle are disjoint from $F$. Thus the $A_i$ are pairwise disjoint and so are the $B_i$. Thickness zero still requires nonempty sides. This is an induced matching with each endpoint replaced by a whole set. Write $\nu_{\rho,\kappa}(F)$ for its maximum order.

### 1.2 Crossing and scales

At each position $i\in[k]$ select at least one of $m$ cells, and at each cell supply at least one of $q$ colors. Use separate chains of prefix ORs with final output forced. A step $d=v\lor w$ uses $\neg v\vee d,\neg w\vee d,v\vee w\vee\neg d$. For two cells in different positions and each color forbid selecting both and giving both that color by a four-literal clause. Choosing any selected cell and one supplied color at each position contradicts pigeonhole. This gives the variable count above and polynomially many clauses.

On $X=[m]^k$ take the selected cells $K_x=\{(i,x_i):i\in[k]\}$, on $Y=[q]^{km}$ take one color per cell. Compute the auxiliary bits on their own side. Only collision clauses can fail, on rectangles naming two selected cells and their common color. Use the uniform independent laws on the two sides. Fractions always refer to these full universes.

Put
\[
 D=\lceil\log(2|X|+1)\rceil,\qquad g=D^2,\quad r=q^6.
\]
Choose any integer $\lceil\log q\rceil\le u\le k$. For each integer $u\le t\le k$ set
\[
 \gamma_t=(r/m)^t,\quad e_t=r m^{-t}/8,\quad
 M_t=\gamma_t^{-1}q^{-2u},\quad
 \rho_t=e_t/g,\qquad \kappa_t=\rho_t/(8g q^u).
 \tag{1}
\]
A width-two line **passes at $t$** if $\nu_{\rho_t,\kappa_t}(F)\le M_t$. Units, true axioms and the contradiction pass automatically. We will also allow a line to pass by a direct inside cover as specified in §3.

**Theorem 1 (adaptive scales).** Assign scales to all lines of a binary semantic width-two proof, nondecreasing on search edges. If each line passes at its assigned scale, its length exceeds $q^u$. For syntactic proofs it suffices to assign scales to reused lines with the same monotonicity under reachability, testing only there. Then $\log(L+2)=\Omega(u)$, even allowing arbitrary widths in private portions. Reused lines tested by the geometry are width at most two. Larger boundary widths with direct covers are allowed as specified in §5.

Equivalently, if the respective size bound fails there is a single search path with a choice of one failing line for **each** $t=u,\ldots,k$, in nondecreasing path order, repetitions allowed. In the syntactic version all the chosen lines are reused. Indeed, process the tested vertices from the root towards inputs, using the smallest passing scale at least the maximum incoming choice, starting at $u$. First trim to ancestors of the contradiction. Use edges to the next tested vertices through untested paths. A first failure traces back along a maximizing predecessor each time. Every skipped scale failed at the vertex that skipped it, and the last vertex fails at all remaining scales. Conversely along such a path no monotone assignment is possible, by induction on the skipped scales. Paths can be extended to inputs.

**Theorem 2 (fixed scale, syntax).** At any one $t$, delete all passing lines from a syntactic width-two proof, taking the induced undirected graph without shortcuts. If its treewidth is $\tau$ (use zero for empty), then
\[
            (\tau+1)\log(L+2)=\Omega(u).
 \tag{2}
\]
In particular take $u=q/4$. At **each** scale any polynomial proof must retain treewidth $\Omega(q/\log q)$. One may delete any chosen subset of passing lines. We prove a more general module bound below.

The diagonal in Seam 43N §8.2 with $m^{\lfloor q/8\rfloor}$ equally sized blocks passes at $t=k$ even for $a=16$. So does any mixture with much larger diagonals that can be omitted within the residue. At $t=u=q/4$ the required row thickness is $r m^{-q/4}/(8g)$, and even at $t=\lfloor k/2\rfloor$ it is still $r m^{k-\lfloor k/2\rfloor}/(8g)$ **rows**. Equal blocks of a single size cannot witness both extremes when $a\ge16$ and $q$ is large, since $M_k>1/\rho_u$. At $t=k$ even the minimum required row count $r/(8g)$ diverges. The theorem tests the geometry separately at different lines. It imposes no common coefficient subspace and no bound on path multiplicity.

## 2. Literature and model checks, December 2026

* [Beame, Fleming, Impagliazzo, Kolokolova, Pankratov, Pitassi and Robere, ECCC TR17-151, Definition 4.1 and Theorem 4.2](https://eccc.weizmann.ac.il/report/2017/151/download/) convert depth-$d$, size-$s$ ordinary SP trees over $m$ input rows to tree $R(\mathrm{CP})$ of width $d+1$ and size $O(s(d^2+dm))$. [Dadush–Tiwari, Theorems 1.1, 1.3, 1.4](https://arxiv.org/pdf/2006.04124) discuss recompilation of branching trees, quasipolynomial CP for Tseitin, and enumerative branching on compact convex sets. [Gläser–Pfetsch, Theorems 4–5 and Lemma 14](https://arxiv.org/pdf/2308.04320) give monotone real interpolation and size applications for branch-and-bound trees.
* [Fleming, Göös, Impagliazzo, Pitassi, Robere, Tan and Wigderson, Theory of Computing 2026, Theorems 1.3–1.5 and §6](https://theoryofcomputing.org/articles/v022a002/v022a002.pdf) give a quasipolynomial CP upper bound for CNFs encoding inconsistent prime-field linear systems, a low-weight SP size lower bound and a semantic CP depth lower bound. §6 discusses $R(\mathrm{CP})$ as the DAG analogue. [STACS 2025, Tropical Proof Systems, §2.2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol327-stacs2025/html/LIPIcs.STACS.2025.8/LIPIcs.STACS.2025.8.html) also separates the tree and DAG questions.
* [Garg–Göös–Kamath–Sokolov, Question 10.1](https://theoryofcomputing.org/articles/v016a013/v016a013.pdf) ask for lifting to intersections of $k\ge2$ triangles. [Folwarczný, Theorem 2 and Corollary 4, arXiv version](https://arxiv.org/pdf/2201.05662) show that a size-$s$, degree-$d$ protocol with $c$ inequalities for an $n$-bit partial monotone function has a degree-two equality protocol of size $O(sn^{2cd+c-1})$. Conversely equality is two comparisons. This is why the unrestricted equality-block case warrants care. The proof here works directly with the original matrices and does not assume a conversion preserves thickness.
* [de Rezende–Fleming–Janett–Nordström–Pang, STOC 2025, manuscript Theorem 2.11 and §7](https://arxiv.org/pdf/2411.14267) give a size–depth lifting theorem for single triangles over index gadgets. [ICALP 2026, Average-Case Hardness of Binary-Encoded Clique, Proposition 2.3 and Theorem 4.2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.151/LIPIcs.ICALP.2026.151.html) use triangle bottlenecks on almost-complete graphs. [Pang, 2026, Theorems 1.1 and 4.3](https://arxiv.org/pdf/2610.00837) use finite-field low-degree polynomial indicators and a common multiplier. An arbitrary real comparison on a whole side supplies no such low-degree hypothesis. I also checked the [ECCC 2026 reports](https://eccc.weizmann.ac.il/year/2026/) and arXiv searches on equality protocols, lifting and stabbing planes. I found no applicable unrestricted two-comparison DAG theorem. This is a search result, not a priority claim.

## 3. Two comparisons give a cover controlled by thick diagonals

Here is the geometric step. For **any** two-triangle intersection use $D,g$ as above. After discarding columns of total fraction at most $g\kappa/\rho$, there is an inside cover with

* at most $g\nu_{\rho,\kappa}(F)$ triangles,
* at most $g$ covering triangles incident with any given column and at most $g$ incident with any given row,
* at most $g\rho|X|$ missing entries per retained column.

We use $\rho>0$, and $\kappa\ge0$. The incidence bounds count nonempty slices, including pairs outside the distinguished diagonal blocks of the construction.

**Proof.** In each of the two prefix orders give row rank $i$ the integer $2i-1$ and column prefix length $j$ the integer $2j$. Comparison is strict $<$, including the cases $j=0,|X|$. In the complete binary tree on $D$-bit integers a true comparison has a unique first differing bit, with row in the left half and column in the right half of one dyadic interval. Use a layer for each pair of bit depths. For a pair of intervals in that layer take the rows in both left halves and columns in both right halves. This is a rectangle inside $F$. The rectangles over all layers partition $F$ and at fixed depths their row sets are disjoint and their column sets are disjoint.

Omit rectangles of row fraction below $\rho$. Then discard columns of the remaining rectangles of column fraction below $\kappa$. There were at most $1/\rho$ surviving rectangles per layer before the latter step. These operations cost the asserted residue and column loss. Use the original sizes for classification even when another layer also deletes columns.

In one layer order the remaining interval pairs coordinatewise by position. An antichain gives the required diagonal on the original product. In opposite coordinates the later row interval is wholly beyond the earlier column interval, killing the two cross directions. Partition into at most $\nu_{\rho,\kappa}(F)$ chains by sorting on the first coordinate then the second, and grouping by the length of the longest strictly decreasing subsequence of second coordinates ending there. Such subsequences give antichains, and each group is nondecreasing. On a chain take all pairs of row group $i$ and column group $j$ with $i\le j$. Even in a tied coordinate the two groups are in ordered halves. This triangular enlargement stays inside $F$, has the same row and column supports, and contains the chain rectangles. This proves all three bounds. Restricting further preserves them with absolute errors.

For (1) we can alternatively pass by exhibiting at most $gM_t$ inside triangles, column incidence $\le g$, residue $\le e_t$ and deleted column fraction $\le 1/(8q^u)$. The row incidence bound is unnecessary on the pointer instance. Use a single exact piece for each triangle when convenient. Over $L\le q^u$ lines the total column loss is at most $1/8$. The geometry is applied before any proof-dependent deletions.

## 4. Lifting with a scale at each vertex

The change to 43N §4 is to take a **prefix in each child**. The sum in a fixed column sees only incident children. Child witnesses can be almost as large as the whole input even when the parent has a much smaller allowance.

### 4.1 Completion after a rainbow restriction

An indexed random set $S$ is $R$-spread if $\Pr[Z\subseteq S]\le R^{-|Z|}$ for every fixed $Z$. Put
\[
 H=1+\log q,\quad R=q^3 H^6,\quad p=\lfloor R/(2^{18}q^2 H)\rfloor,\quad \delta=2^{-p}.
\]
Fix any $C$ of size at most $q$ with distinct colors. Suppose $|W_i|\le q$ and $S_i=W_i\setminus C$ are $R$-spread under a law on indices. With independent uniform colors elsewhere the probability that no positive-mass $W_i$ is rainbow is at most $\delta$.

Indeed normalize each rainbow indicator to a function $f_i$ of mean one. Success has probability at least $q^{-k}$, since only colors of $W_i\cap C$ have to be avoided. Requiring $W_i\cup C$ rainbow could have probability zero.

If any positive-mass residual is empty we are done. Otherwise group by $l\le |S_i|<2l$ for dyadic $l$ and keep one group of mass at least $1/H$. Its law is $R'=R/H$-spread on the residuals, by the same conditioning inequality as in §4.2. Average below only in this group. Given success the $S_i$ colors are a uniform injection from a palette of size $b_i=q-|C\cap W_i|\ge |S_i|\ge l$. For $j=|A|$ cells of $S_i$, the probability of any specified word is at most $1/(b_i)_j$ where the subscript denotes a falling factorial. For $j\ge1$ the geometric mean of the largest $j$ factors of $b_i!$ is at least $(b_i!)^{1/b_i}\ge b_i/3$, the last inequality following from $\exp(b_i)\ge b_i^{b_i}/b_i!$ and $\exp(1)<3$. Thus $\mathbf E[f_i\mid y_A]\le(3q/l)^j$ by dividing by the original word probability. Expand
\[
  f_i=\sum_{Z\subseteq S_i} f_{i,Z},\quad
  f_{i,Z}=\sum_{A\subseteq Z}(-1)^{|Z|-|A|}\mathbf E[f_i\mid y_A].
\]
Cancellation gives the formula, the empty term is one, and averaging any nonempty term over one of its coordinates gives zero. Its sup norm is at most $(4q/l)^{|Z|}$.

In the $2p$-th moment of $\mathbf E_i f_i-1$, take independent indices. Nonzero tuples of nonempty $Z_j$ have no cell occurring exactly once. For lengths $d_j$, total $s\ge2p$, at least $s/2$ occurrences repeat earlier cells. Specify repeat counts $h_j$. Conditional on the past choose $h_j$ old cells in at most $(4pl)^{h_j}$ ways with inclusion probability at most $(R')^{-h_j}$. The others have at most $(2l)^{d_j-h_j}$ choices once the index is known. Iterating gives expected count at most $(2l)^s(2p/R')^{s/2}$ since $2p/R'\le1$. There are at most $2^s$ length sequences and $\prod_j(d_j+1)\le2^s$ count sequences. Hence the moment is at most
\[
  \sum_{s\ge2p}(32q\sqrt{2p/R'})^s
       \le\sum_{s\ge2p}8^{-s}<2^{-p}.
\]
If all fail the centered quantity equals $-1$. This proves the estimate for any rainbow coloring of $C$.

### 4.2 The column argument

Write $E_C$ for the rainbow event. Start a triangle DAG on row and column densities at least $1/2$ and $2^{-p/4}$ respectively. At a vertex $v$ of scale $t_v\in[u,k]$, allow coverage by children to miss up to $2e_{t_v}|X|$ entries per column. Require only that in each column at most $b=2g+4$ children have nonempty slices. The scales in this lemma need not be ordered. Terminals solve the collision task or are empty. With $V$ vertices the following cannot both hold:
\[
             V\le q^{3ak},\qquad \sum_v\gamma_{t_v}\le1/8.
 \tag{3}
\]

Process from terminals to root, deleting rows and columns globally. At every processed triangle each surviving row $x$ has a witness $W_x\subseteq K_x$ of size at most $q$ such that on surviving columns $E_{W_x}$ excludes membership in that triangle. Terminals use the named selected pair if present and the empty set otherwise.

At a new triangle $T$ with scale $t$ let $B$ be the current columns. Say $C\subseteq K_x$, $|C|<t$, suffices if
\[
       \Pr_y[B\cap E_C\cap\{y:(x,y)\in T\}]\le V\delta .
 \tag{4}
\]
Use the original law. For each $C$ delete these offending columns for the first row in the prefix order having that sufficient set. This covers every such row's violations by nesting. There are at most $(km+1)^k$ choices by padded lists. Delete all rows lacking a sufficient set, testing against $B$ before these deletions.

If the latter rows have fraction greater than $\gamma_t$, maximize $r^{|C|}|A_C|$ where $A_C$ consists of those bad rows containing $C$. Comparing with the empty set and $|A_C|/|X|\le m^{-|C|}$ gives $|C|<t$ and
\[
             |A_C|/|X|>\gamma_t r^{-|C|}\ge r m^{-t}.
 \tag{5}
\]
Comparison with $C\cup Z$ shows the residuals on $A_C$ are $r$-spread.

For **each** child take the first $\lceil(R/r)|A_C|\rceil$ rows of $A_C$ in its order. On this prefix the old witnesses minus $C$ are $R$-spread, since conditioning costs at most $r/R$ and $(r/R)r^{-j}\le R^{-j}$ for $j\ge1$. By §4.1, on $B\cap E_C$ except for unconditional mass $\delta$, some row in this prefix has its old witness rainbow. It is outside the child. Thus the child contains strictly fewer than $(R/r)|A_C|$ rows of the class there, including the ceiling case. Union over distinct children costs at most $V\delta$. For each remaining such column only $b$ children are incident. Their total coverage is at most $bR/r<1/2$ of the class for large $q$. Exceptions cost less than $1/4$ by (5). At least one row is outside $T$, so its **last** row in the parent order is outside $T$. This fixed row has sufficient set $C$, a contradiction.

The resulting witnesses have size $<t\le k$, hence at most $q$. Total column loss is at most $V^2(km+1)^k\delta=o(2^{-p/4})$ since $p=\Omega(q\log^5 q)$ and $\log V=O_a(q\log q)$. At least $3/8$ of rows survive. At the full root their witnesses are $(3m/8)$-spread by comparison with the original uniform row law. Apply §4.1 with empty $C$ to find a surviving column completing one. This is impossible at the full root, proving the incompatibility in (3).

For the semantic proof make one vertex per covering piece, using exact root and inputs. Each conclusion piece takes all pieces of its premises as children, with at most $2g$ incident per column. Falsity forces falsity of a premise, and residue is at most $2e_t$ since premise scales are at least $t$. If $L\le q^u$, the sum in (3) is at most $L g q^{-2u}\le gq^{-u}<1/8$ and $V\le Lg m^k$. A line with zero pieces costs no vertex. This proves the semantic assertion. The same proof works whenever actual incoming residues fit the receiving allowance, even if some edge decreases scale.

## 5. What can be shared in a syntactic proof

Use disjunctions of integer atoms, complementary axioms, weakening, contraction, deleting false constants, positive integer scaling, division by a common divisor of the left coefficients rounding the right side up, positive integer combinations of two atoms, and complementary cuts. Binary rules keep the union of the contexts. Complements of $a\cdot z\ge c$ are $-a\cdot z\ge1-c$. The rules are sound by integrality. Allow $0\ge1$ or the empty disjunction at the end.

Select boundaries including the contradiction. Give each a passing scale nondecreasing towards earlier boundaries. Allow directly covered boundary widths $\le g$. In a module derive one boundary stopping at earlier boundaries as external leaves. Suppose each module can be written as a contextual tree of length $\le P$ with $P\ge2$. Then
\[
             \log(L+2)+\log(P+2)\log(N+2)=\Omega(u\log q).
 \tag{6}
\]
If all reused lines are selected take $P=O(L+2)$. Here are details of the parameter simulation adapted from 43N §6. A size factor polynomial in the **total** number of summaries or unguarded use of their outputs could destroy (3).

### 5.1 Comparisons and searches

A signal has a value on each row and column. Its triangle compares row output $>$ column output. A monotone gate gives a cover by its input triangles. More generally allow gates separately monotone in ordinary arguments on each side. Require that when ordinary row arguments are at most column arguments, so are outputs unless a designated triangle contains the pair or it belongs to a recorded error. The designated triangles are fixed independently of the arguments. This gives a search step with ordinary and designated children.

For a Boolean computation $D(z,i)$ separately monotone in parameters and $i=1,\ldots,h$, compute the negative first success index with sentinel $h+1$. Search for the greatest $j$ with $D(z,h+1-j)=1$, taking $0$ automatically successful. Starting at zero try adding descending powers $e$ of two from $2^{\lfloor\log h\rfloor}$ to one, accepting each addition when in range and successful. Reversed successes form a prefix, so this computes the maximum by binary digits. Subtract $h+1$.

To implement the decreasing trial argument, tag each copied trial gate by the old $j$, ordered lexicographically before its payload. Supply the trial index tagged likewise, clamping out-of-range indices. Use binary pairing for other parameters. At each gate tags agree within a run. A strict tag increase across sides orders the output, and at equal tags use the original gate condition with unchanged designated children and errors. The same reasoning gives separate monotonicity. A gate with no ordinary inputs takes the tag as input. Decode the tagged flag to $j$ or $j+e$ monotonically since distinct incoming tags are multiples of $2e$. Ignore a flag beyond range. Legal tuples suffice since all comparisons involve legal runs. Nested searches repeat this tagging. Only finitely many values occur, so ranks encode tuples. There are $O(1+\log h)$ copies, ordinary arity at most the previous bound or two, and no replication of designated producers.

### 5.2 Tree predicates

For an atom $A$ with parts $u_A(x)+v_A(y)\ge c_A$, put $\alpha_A=u_A$, $\beta_A=c_A-1-v_A$. Falsity of $U$ is $\alpha_U\le\beta_U$ coordinatewise. Construct a Boolean predicate separately monotone in integer parameters $\lambda$ with
\[
 D_U(x,\lambda)=1\ \text{if }\alpha_U(x)\le\lambda,\qquad
 D_U(y,\lambda)=0\ \text{if }\lambda\le\beta_U(y).
 \tag{7}
\]
An input or external leaf returns $[\alpha_U\le\lambda]$ on rows and $[\lambda\not\le\beta_U]$ on columns. At ordered parameters a reversed output implies actual falsity. Designate the input terminal or the inside triangles of the external leaf and charge its residue. Boxes need no terminal. A complementary axiom tests whether the parameters sum to at least zero, using endpoint sums $0,-1$. Ignore new parameters for weakening, replicate for contraction and feed zero for deletion of a false constant. For division by $d$ feed $d\lambda'$ since the new endpoints are $\alpha/d,\lfloor\beta/d\rfloor$. For scaling feed $\lfloor\lambda'/d\rfloor$ since they are $d\alpha,d\beta+d-1$.

For multipliers $s,v>0$ the new endpoints are $s\alpha_1+v\alpha_2,s\beta_1+v\beta_2+s+v-1$. Pass contexts through and compute
\[
 \bigvee_{z\in\{\alpha_1(x):x\in X\}}
           D_1(z)\land D_2(\lfloor(\lambda-sz)/v\rfloor).
\]
On a required row take $z=\alpha_1(x)$. On a required column either $z\le\beta_1$ or $z\ge\beta_1+1$, forcing the first or second test to fail. Cut uses $s=v=1,\lambda=0$ since pivot endpoints sum to $0,-1$. Choose operand one to have the smaller tree. Search its sorted candidates for the first successful $z$, maximizing the second parameter. Use a monotone lookup from the negative index to $-sz$ (assign the sentinel the last candidate), add $\lambda$, divide with floor and conjoin a flag excluding absence. Only the smaller operand is copied repeatedly. This proves (7), including separate monotonicity by the displayed expression.

### 5.3 Preserving incidence at reuse

For each inside triangle $T$ at boundary $U$, order all rows so $T_y$ is a prefix of length $j(y)$. Let $a_i$ be the coordinatewise maximum of $\alpha_U$ over the first $i$ rows. Use §5.1 to store the negative first $i$ with $D_U(a_i)=1$. A row at rank $i$ has signal at least $-i$. On a column, $a_i\le\beta_U(y)$ throughout the prefix, so its signal is at most $-j(y)-1$. The resulting comparison contains $T$.

**Add an exact vertex labelled $T$ with this comparison as its sole child.** Later gates designate only the exact vertex. The comparison itself could have extraneous pairs on every column. At the final output use the full triangle with the predicate at the empty vector or zero for $0\ge1$. Ordinary gates can be binary apart from external parameter comparisons of width at most $g$. Thus at most $2g+4$ children per column are active. All internal vertices of a module, including copies and exact vertices, have its output scale. The only residues come from external uses and meet §4.2. Input terminals can be local.

Each search has $h\le|X|\le2^N$. On a tree path at most $\log P$ smaller-operand steps occur by halving. Summing copies over the original tree and allowing the final storage search gives **per piece** at most
\[
           A=(LPN)^{O(1)}(C_0(N+1))^{1+\log P}
 \tag{8}
\]
vertices for an absolute constant $C_0$, including local lookups. Reference lists introduce no additional search vertices. Under a sufficiently small constant violation of (6), $LA\le q^u$. Therefore the sum in (3) is at most $LA g q^{-2u}$ and $V\le LA g m^k$. This proves (6) and the syntactic part of Theorem 1.

### 5.4 Separators

For width-two unselected lines let $\sigma=\tau+1$. Every induced subgraph has a balanced separator of at most $\sigma$ vertices. Restrict a tree decomposition to the subgraph, assign each vertex to one bag containing it and move toward a component containing more than half the assigned weight until none exists. One never immediately reverses an edge, so the walk terminates. Connectivity of bags for each vertex and coverage of every edge make the final bag a separator with component sizes at most half.

Build a tree for a target using its unselected ancestors, with external leaves free for copying. Remove the output boundary first and request its at most two premises. In a recursive call process a balanced separator in topological order excluding the target if present. Derive each separator clause under earlier choices, and branch on a choice of one true atom from this clause before proceeding. Finally derive the target. For a requested separator vertex use its inference, requesting at most two premises. An earlier separator premise follows by weakening its chosen atom. Any other request lies in a single component until reaching earlier separator premises. A target outside the separator uses just its component, and a target in the separator uses its inference in the same way. Later separators cannot be ancestors of earlier ones.

To discharge a choice of $A_i$ from $U=\bigvee_i A_i$, append its complement to every line deriving the requested $V$ under that choice, weakening leaves and replacing assumed leaves by complementary axioms. Contextual rules still apply, contracting extra copies as needed. Cut each resulting $V\vee\bar A_i$ against $U$ successively and contract. The derivation of $U$ occurs once. Empty $U$ gives $V$ by weakening. There are at most $2^{O(\sigma)}$ choice prefixes per level and two half-size requests per prefix. The recursion has $O(\log(L+2))$ levels. Discharge adds no leaves and at most $O(\sigma\log(L+2))$ disjuncts along any branch, with polynomial bookkeeping for weakening and contraction (keep a distinguished pivot copy). Thus $P\le(L+2)^{O(\sigma)}$. Substitution into (6) proves (2) since $\log N=\Theta_a(\log q)$. The converted private trees may be wider.

## 6. Additional freedoms and DAG Stabbing Planes

**Joint restriction.** In Theorems 1–2 one may additionally declare lines passing at all scales when one atom per such width-two line has column part affine in a common vector of dimension $s$, provided $s\log(1+8L^2)\le p/4-1$. First make the column deletions of §3. For each of $J\le L$ controlled atoms mark row ranks at multiples of $\max(1,\lfloor |X|/(4J)\rfloor)$ in its prefix order. Skip if $J=0$. At most $8J^2$ comparisons with the column thresholds determine inclusion of all marks. Perturb on the finite domain to avoid ties while preserving outcomes. There are at most $(1+8J^2)^s$ answer patterns. Indeed adding a hyperplane splits at most the number of old regions on it by convexity, so induction on the number $h$ and dimension gives $\sum_{i=0}^s\binom hi\le(1+h)^s$ by padded lists. Keep a most frequent pattern. Prefix lengths now vary by at most $|X|/(4J)$ per atom. Delete the varying rows for all these atoms. At least $3/4$ of rows and $2^{-p/4}$ of columns remain. Each such line has triangular falsity since its controlled test depends only on the row. Other covers restrict unchanged in absolute error. This dimension budget is tied to our moment parameters and need not improve the separate rank bound of 43N.

**Branching convention.** A reusable branching state stores a set $S$ of integer inequalities. Start empty, split on $A,\bar A$ and retain subsets of $S\cup\{A\}$ or $S\cup\{\bar A\}$ respectively. A leaf requires the input and stored assumptions alone real-infeasible. This gives one syntactic boundary $\bigvee_{B\in S}\bar B$ per merged state. Weaken child clauses and cut at a split. At a leaf eliminate variables in the real inequalities by pairing lower and upper bounds with positive integer multipliers cancelling the variable, retaining zero-coefficient rows. Pairwise comparisons characterize extendibility even for one-sided bounds. At zero variables trace a false constant back to a nonnegative integer combination of original rows. Flatten the combination, using each nonzero scaled row once. Carry the target context by weakening input rows and using complementary axioms for assumptions, combine and delete the false constant. This costs polynomially many occurrences in the branching description plus input when coefficients are free, without new shared nonunits.

Thus Theorem 1 applies when merged states store at most two inequalities and pass the adaptive test, or have appropriate direct covers. Private state sizes need no cap. Wider states produce correspondingly wider clauses. Ordinary SP is a tree, and identifying nodes while retaining unstored path information for free would change this model. A width-two lower bound alone would still require a width-reduction argument to reach full DAG SP.

## 7. A two-sided version on random CNFs

**Theorem 3.** On $2n$ variables split into equal halves take $M=4n2^K$ independent clauses of $K=512\ell$ distinct uniform variables with independent fair signs, $\ell=\lceil\log n\rceil$. Set $t=\lfloor2^{-48}n/\ell\rfloor$, $d=\ell t$. On the full half cubes take $D=\lceil\log(2^{n+1}+1)\rceil$, $g=D^2$. Pass a width-two line when
\[
        \nu_{\rho,\kappa}(F)\le2^{4d},\quad
        \rho=2^{-25d}/g,\qquad \kappa=\rho\,2^{-d}/(8g).
\]
With probability tending to one the formula is unsatisfiable and the following hold simultaneously. If all lines pass, binary semantic proofs have length greater than $2^d$. If all reused lines pass, syntactic proofs have $\log(L+2)=\Omega(n/\log n)$. If the induced undirected graph after deleting passing lines in a width-two syntactic proof has treewidth $\tau$, then
\[
           (\tau+1)\log(L+2)\log n=\Omega(n).
\]
Thus a polynomial proof must retain treewidth $\Omega(n/\log^2 n)$. Direct inside covers with §3's costs and **both** incidence bounds also pass. Every integer $t$ from $\lceil 2^{-50} n/\ell\rceil$ to the stated maximum works simultaneously.

**Random properties.** Expected satisfying assignments number at most $2^{2n}\exp(-4n)$. A mixed clause has at least $K/8$ variables on each side. For each other clause require its longer part satisfied on its own side. The resulting $X_0,Y_0$ have densities $1-o(1)$ with high probability. Indeed a particular side pattern costs at most $2^{-K}(1-K/(2n))^{-K}\le2^{1-K}$. The number with at most $K/8$ on a specified side is at most $2^{3K/5}$ by expanding $(1/8+7/8)^K$ and bounding the least weight in that tail ($8^8/7^7<2^{24/5}$). Thus expected deleted fraction per side is at most $2M2^{-2K/5-7K/8}=o(1)$. Use Markov.

Let $A(x),B(y)$ list mixed indices falsified on their respective sides. A shared index solves search. Each occurs on at most $2^{-64\ell}$ of either cube. With high probability any $t$ distinct mixed indices occur together on at most $2^{-32d}$ of either cube. Put $s=32d$. Conditional on the counts, each mixed clause contains a uniform $K/8$-subset on that side, independently over clauses. The chance some $t$ use at most $s$ variables there is bounded by
\[
 M^t\binom ns(s/n)^{2s}\le M^t(3s/n)^s=o(1).
\]
Here $\binom ns\le(3n/s)^s$ follows by expanding $(1+s/n)^n\le\exp(s)$, $\log M\le515\ell$ and $3s/n<2^{-41}$. This is exponentially small so all indicated scales work at once. Otherwise joint falsity is inconsistent or fixes at least $s$ bits.

**Search lemma.** No triangle DAG with at most $2^{7d}$ vertices works on subdomains of $X_0,Y_0$ of absolute densities at least $1/2$ allowing $2^{-24d}|X|$ errors per column and at most $n^3$ children with nonempty slice **at a row**. Maintain globally surviving rows and columns. At each processed triangle every surviving row has a witness of at most $t$ indices in $A(x)$ meeting $B(y)$ on every surviving pair of that triangle. Input terminals use their answer if in $A(x)$, empty otherwise. Combining just the children incident with a row gives a witness of at most $n^3t$ except on the prescribed errors.

To compress, build a tree for column witnesses. At a node with fewer than $t$ distinct chosen indices $J$, order current rows with $A(x)\cap J=\varnothing$ by the triangle prefix order. Reserve the first $P_0=2^{n-14d}$ rows, or all if fewer and then stop. With enough rows sample a uniform representative from the prefix and branch over its union witness indices, appending the index to $J$. Choices are fresh and reservations do not affect other nodes during construction. There are at most $(n^3t)^t\le2^{4d}$ depth-$t$ leaves and at most $2^{4d+1}$ nodes. Delete all reserved rows afterwards at cost at most $2^{1-10d}$.

For fixed $y$, stop if fewer than $P_0$ candidates remain or the last reserved row lies outside the triangle. Every surviving row inside then meets $J$. Otherwise the prefix is inside. Choose the first branch in $B(y)$ in a fixed order. If absent the representative is exceptional, of conditional probability at most $2^{n-24d}/P_0=2^{-10d}$. By averaging fix a tree losing at most $t2^{-10d}$ of columns to these failures. Delete those columns and all reaching depth $t$, the latter costing at most $2^{4d-32d}$ by distinctness. Surviving columns have exact witnesses of size at most $t$. Transpose the triangle (reverse signs and sides) and repeat with these witnesses, prefix size one and **no reservations deleted**. An outside first candidate excludes all later candidates, and an inside one always supplies a branch. Depth $t$ costs at most $t^t2^{-32d}\le2^{-31d}$ in row density. The new row witnesses are exact.

Summing losses over $2^{7d}$ vertices leaves more than $1/4$ of each side. At the full root stop after the first pass. A surviving column's $t$ indices cover at most $t2^{-64\ell}<1/4$ of rows, impossible.

**Conversion.** For $L\le2^d$ the §3 column deletions cost at most $1/8$ in addition to the nonmixed deletions. The semantic game uses at most $Lg2^{4d}$ vertices and $2g$ active children per row. In §5 the exact intermediate vertex preserves row incidence too, giving at most $2g+4\le n^3$ active children and at most $LAg2^{4d}$ vertices. Both satisfy the lemma if $LA\le2^d$ (take $A=1$ for semantics). Apply (8) with $N=2n$ and the separator or tree bound on $P$ to obtain Theorem 3.

**Adaptive random version.** One can use the path conclusion of Theorem 1 for the random formula too. Choose $\ell\le t_0\le t_{\max}=\lfloor 2^{-48}n/\ell\rfloor$ and set $d_0=\ell t_0$. Apply the pass condition with $d_v=\ell t_v$ at each tested line, $t_v\in[t_0,t_{\max}]$ nondecreasing towards premises. The resulting bounds are $L>2^{d_0}$ for semantic proofs and $\log(L+2)=\Omega(t_0)$ for syntax testing all reuse. Indeed the expansion bound above is at most $2^{-797\ell t}$ per side and scale, so it holds simultaneously even from $t=\ell$. Use child witnesses of length at most $t_{\max}$ in the union step. The branching bound $n^3t_{\max}\le n^4$ still gives $2^{4d_v}$ depth-$t_v$ leaves. Each triangle's total deleted fraction on either side is at most $2^{-9d_v}$ for large $n$ by the same estimates. Each module has at most $Ag2^{4d_v}$ vertices of that scale. Thus under $LA\le2^{d_0}$ total losses are at most $LAg2^{-5d_0}=o(1)$ plus initial column losses at most $L2^{-d_0}/8$. The residue bounds transfer by monotonicity and the root contradiction still uses at most $t_{\max}$ indices. This proves the extension by (8), and the greedy path argument applies verbatim.

## 8. Countermodels and the remaining gap

### 8.1 Diagonals with high treewidth really are derivable

Use $u=q/4$. For each scale $t$ put $h=t-3$. Fix a collision axiom with literal values $d_1,d_2,d_3,d_4$ forbidding selection of two specified cells in positions one and two with common color one. On the crossing let $a_0$ be the base-$m$ code of the next $h$ pointers from digit zero and $b_0$ an independent code using $ah$ base-$q$ color digits from other cells. These are integer linear forms in the one-hot bits. Choose $P_1$ greater than the sum of absolute coefficients and absolute constant of $a_0-b_0$. Write
\[
         Z=P_1(d_1+2d_2+4d_3-8d_4)+a_0-b_0,\qquad
         U=(Z\ge1)\vee(-Z\ge1).
\]
Derive this in width two. Under $d_4=0$ the axiom plus nonnegativity gives weighted positive digits at least one. Under $d_4=1$ they sum to at most seven. Thus $Z\ge1$ in the first case and $-Z\ge1$ in the second by combinations with boxes. More explicitly in the first case add nine copies of $-d_4\ge0$ and the required nonnegative digit multiples to the axiom, and in the second use eight copies of $d_4\ge1$ and upper boxes on positive digits. Scale by $P_1$, add the appropriate bound $\pm(a_0-b_0)\ge1-P_1$, weakening a constant by adding copies of $0\ge-1$ from boxes as needed. Discharge the two cases by §5.4 and cut.

Falsity requires all four digits zero and equal codes. The resulting $m^{t-3}$ blocks have row fraction $m^{1-t}$ and column fraction $q^{-2}m^{-(t-3)}$. These meet (1) and their number exceeds $gM_t$ by an unbounded factor, since the ratio is $q^{6t+2u-3a}/g$. An inside triangle touches at most one block by nesting. Even after allowed column deletion almost every block remains (the fraction lost is at most $q^2/(8q^u)$), and the residue cannot lose one whole surviving block. Thus even the direct cover fails at this scale. At the largest scale one can discard a singleton matching and at smaller scales one can store much coarser blocks exactly. At different cutoffs different grids obstruct the test.

To make an $s\times s$ grid, keep the negative disjunct as context and use multiples of the positive one. Start with $U$, scale by two on the two boundary axes and add the north and west positive atoms at interior vertices in the same context. This gives grid edges, equivalent falsifying sets and only $O(s)$ extra coefficient bits by induction on distance. Treewidth is at least $s-1$. Each union of a row and a column of the grid is connected and meets each other such union. Its bags in a tree decomposition form a subtree. Pairwise intersecting subtrees have a common node, since rooting the tree, a deepest of their nearest-to-root nodes lies on every path from another nearest node to a common descendant with that subtree. Thus one bag hits every cross, requiring at least $s$ vertices or else a row and column would both be missed.

One may connect these grids in decreasing scale **derivation** order even with genuine references. From the preceding output infer $0\ge-H$ for positive integer $H$ exceeding the absolute cube range of $Z$ plus two. Replace each atom separately by this same inequality by combining with a box consequence and contract. For a scaled atom first choose $H$ large enough for the scale as well. In the next positive-case derivation take $P_1$ larger by $H$ and spend that extra slack by adding the preceding unit. These links only transport slack. They show why a necessary path condition alone does not force useful progress. Grid origins with $s\ge2$ are reused and lie on the resulting search path in increasing scale order. Polynomial $s$ gives polynomial written size, even charging bits, since the new slack costs only an additive $O(s+ah\log q+\log N)$ bits per stage.

For an independent-direction check, repeat a grid at a fixed scale using disjoint sets of code cells. Each grid requires at most $ak$ cells so there is room for $\lfloor m/(2a)\rfloor$ grids. Either atom's column vector has a nonzero private coordinate and no other grid uses it. Thus controlling an atom on even one grid line per grid requires dimension at least the grid count, also above $m/q^8$ for large $q$. Even as functions on the crossing these directions are independent modulo constants, by varying a private color digit while holding all other cells fixed. These fragments can be built from just one axiom and boxes. They are redundant derivations, not refutations or lower bounds on the cost of normalizing proofs.

**Strict enlargement of the local tests.** Instead take $h=\lfloor q/8\rfloor$, independent grids as above, and fine row code $V$ of all pointers in base $m$. For $B$ greater than the sum of its absolute coefficients choose
\[
                  (2BZ+V\ge B)\ \lor\ (-2BZ-V\ge B).
\]
Scale the two old atoms and add the respective box consequences $\pm V\ge-B$. Falsity is unchanged even off the crossing, but the two row endpoints are opposite with distinct first coordinates on all of $X$ by integrality and the fine digits. Thus the endpoint chain count is $|X|$. The $m^h$ diagonal blocks need one triangle each at the 43N error $2^{-k-4}m^{-q/4}$ because the row fraction $m^{-h-2}$ exceeds it. The independent grids defeat the joint coefficient-rank test in the preceding sense and retain arbitrarily large polynomial treewidth. Yet every grid vertex passes at $t=k$ by (1). This separates local hypotheses, with no claim of separating optimal refutation sizes.

### 8.2 Why very thin cells still matter

Take a dyadic prefix equality on two independent binary strings of length $d_0$. At level $j$ its $2^j$ blocks each have fraction $2^{-j}$ on both sides. If the two children represent equal next bit (prefix equality of length $j+1$) and different next bit (the same equality with one column bit flipped), their union is exactly the parent. Both are equality matrices. In each active column the two child blocks partition the parent row block in halves. For a concrete small search DAG, let answers be equality of the first bit or its negation. Start at the full relation, split as above, continue just the equal-prefix branch through all levels, and stop on the other branch, which certifies first-bit equality for $j\ge1$ and inequality for $j=0$. The final equal branch certifies equality. This has $2d_0+1$ vertices. If rectangular answer sets are required, split each terminal further according to the first row bit and direct to the appropriate one of four common rectangles of first-bit pairs. This gives at most four additional vertices. This easy task realizes all intermediate scales by two comparisons per node.

Dropping both child blocks at a cutoff between the two sizes loses the **entire** parent sample. Also, hashing a $J$-code equality to $H<J$ buckets forces collisions on at least $(J^2/H-J)/2$ unordered pairs by summing squared bucket sizes. One-sided exactness in the other direction costs one inside triangle per retained block. Even the sign matrix of equality has sign-rank at most three via $1-2(i-j)^2$ and the column neighborhoods of a disjoint diagonal have VC dimension at most one (two rows in one block cannot be separated, and two in different blocks cannot occur together). Thus low sign-rank or VC dimension alone imposes no useful cap on this matching number.

### 8.3 Exact accounting wall

On the explicit instance the cost per triangle in (3) is $\gamma_t$. A generic dyadic truncation at $\rho_t$ permits order $1/\rho_t$ surviving rectangles in one layer. Their worst-case product with $\gamma_t$ is $8g r^{t-1}$, already greater than the entire budget. The grid construction realizes an actual cost $m^{t-3}\gamma_t=q^{6t-3a}$ if one charges one vertex per block at its failing scale. Its column blocks can be well above the deletion threshold. On the other hand the smallest classes supplied by (5) are only guaranteed to exceed $r m^{-t}|X|$, so replacing the error by a multiple of $\gamma_t$ is unjustified. The prefix equality split exhibits the precise local failure of paying only for the conditional size of discarded children. Failure of the budget test does not imply a small proof.

The new proof removes the dependence on total fan-out in the prefix step, extends the witness range through $q$, and replaces endpoint-chain complexity by induced thick diagonals. It still lacks a way to avoid cumulative row deletions for such diagonals in the **same** proof across all the scales, or a normalization deleting the redundant uses exemplified above while controlling useful ones. The unrestricted equality/intersection game, unrestricted width-two size bound and wider DAG SP remain unresolved here.

## 9. Reproduction

From the repository root I ran both commands, with no output files or generated tables.

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -W error -B rhofloor/sketches/blueprints/seam_44n_width2_dag_rcp_intermediate_diagonal_blocks/probe_seam44n.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -O -W error -B rhofloor/sketches/blueprints/seam_44n_width2_dag_rcp_intermediate_diagonal_blocks/probe_seam44n.py)
```

Both exited zero with identical output ending in `PASS seam 44N`. The probe enumerates 3,360 small two-order matrices, including tests of the two off-diagonal directions, and checks simultaneous positive row and column deletions using multiplicities. It verifies the moment expansion, exact prefix probabilities, all 4,096 pass-set assignments on a diamond, first-success tags, 11,550 combination trials, guard containment, arrangement cells, the two-sided greedy walk, and the countermodels. Large powers in the asymptotic budgets are compared by integer exponents. The finite checks exercise proof ingredients and are not a substitute for their proofs.
