# Seam 43N · Reused disjunctions with sparse exceptions

Stage 1, base `ada3e3921c45f0387b31e65196559c6e8053cf0d`. All logs are binary. The arguments below are research proofs, with finite checks in [the probe](probe_seam43n.py). I make no priority or formal-verification claim.

## 1. Results

The lower bound tolerates exponentially large diagonals at arbitrarily many shared disjunctions, even along exponentially many proof paths. The key is to pay for uncovered pairs locally in a search game. There is also a result imposing only a graph condition on the hard part of a syntactic proof. Coefficients may have arbitrary magnitude, bit length and diversity within each atom.

Here are sample consequences. Detailed parameters and more general tradeoffs follow below.

* On an explicit 4-CNF with $q+1$ pigeons choosing private pointers into $m=q^{16}$ cells each, every binary semantic DAG refutation satisfying the line condition below has at least $2^{\Omega(q\log q)}$ lines. The same test works on clique–coloring with padding as in 42N. On a random $256\lceil\log n\rceil$-CNF on $2n$ variables with $\lceil4n\,2^{256\lceil\log n\rceil}\rceil$ clauses the corresponding bound is $2^{\Omega(n)}$ with high probability. Both families have polynomial description size.
* The **line condition** allows the falsifying pairs of each line to be covered from inside by $H$ triangles except for a small fraction of rows **in each column**. A wholly sparse line can even use zero pieces. For binary inferences take per-line error at most $e_*/2$ from §§4–5, measured on the stated crossings. One can take $H=q$ on the explicit instance and $H=\lfloor n/2\rfloor$ on the random instance. A triangle has nested row neighborhoods. A matching, although requiring one exact triangle per edge, fits in the exceptions. All bounds hold simultaneously over proofs.
* For syntactic DAG $R(\mathrm{CP})$ one may test just selected shared lines, leaving private derivations completely free. On the explicit instance take $H+w\le q$ at tested lines of width $w$, and on the random instance take $H+w\le n$. With residue at most $e_*$ and all reused lines tested, the respective bounds on written size are $2^{\Omega(q)}$ and $2^{\Omega(n/\log n)}$. Unit lines are always admissible. Section 6 proves this by a search construction in which even the gates handling exceptional pairs have explicit soundness conditions.
* **Only a structural restriction.** Delete the tested lines, including all units. Suppose the remaining undirected proof graph has treewidth at most $\tau$. No condition at all on its labels is needed. If remaining widths are bounded by $W\ge2$, then
  \[
       (1+(\tau+1)\log(2W))\log(L+2)\log(N+2)=\Omega(D_*).       \tag{1}
  \]
  Here $N$ counts formula variables, $L$ counts written occurrences, $D_*=q\log q$ or $n$, respectively. One can use $W=L+2$. Thus even with arbitrary width, constant treewidth after deleting just the units gives $2^{\Omega(\sqrt q)}$ or $2^{\Omega(\sqrt{n/\log n})}$. At fixed width two the exponents improve to $\Omega(q/(\tau+1))$ and $\Omega(n/((\tau+1)\log n))$. This allows unbounded reuse depth. The proof uses case analysis at separators, so an exponential number of paths need never be unfolded.
* **Only a rank restriction at joins.** Alternatively leave the DAG unrestricted. On the explicit instance allow all but one atom per shared disjunction to have column coefficient vectors in a common subspace of dimension $q^8$ with completely arbitrary entries. The remaining atom can be different and unrestricted at each line. At width two this still costs $2^{\Omega(q)}$. More generally one may take rank $m/q^8$ for any fixed power $m=q^a$, $a\ge16$. This allows rank $N^{1-\epsilon}$ for any fixed $\epsilon>0$ by choosing $a$ sufficiently large. No common subspace on the row side is needed. A related random-formula tradeoff is in §7.

These are restricted results. In particular the per-column exception allowance is much smaller than inverse polynomial. A middle-sized diagonal of blocks defeats the cover condition even at width two. The general DAG size question at width two, unrestricted DAG $R(\mathrm{CP})$, and $\mathbf{NP}$ versus $\mathbf{coNP}$ remain open here.

## 2. Definitions and literature controls

Variables are Boolean. A CNF clause is one inequality, the sum of its literal values at least one. We include $0\le x_i\le1$. A proof line is a disjunction of atoms $a\cdot x\ge c$. Width counts atoms, independent of variable support and of the input clause length. One may write unit contradiction $0\ge1$ or the empty disjunction. Edges run from premises to conclusions, with uses counted with multiplicity. A tree has at most one use per occurrence. A DAG permits arbitrarily many. $L$ counts lines, references and atom occurrences including used axioms. The same lower bounds hold when coefficient bits are charged as well.

**Semantic** inferences require that every Boolean assignment satisfying all premises satisfies the conclusion. We allow arbitrary real atoms for these results, with no efficiency assumption on the verifier. **Syntactic** $R(\mathrm{CP})$ here uses integer atoms, complementary axioms $A\vee\bar A$ where $\overline{a\cdot x\ge c}$ is $-a\cdot x\ge1-c$, weakening by disjuncts, contraction, deletion of false constants, positive integer combinations of two distinguished atoms, division of the left coefficients by a common positive divisor rounding the right side up, and complementary cut. In binary rules retain the union of the contexts. These rules are Boolean sound, including division by integrality. Multiplication by a positive integer is allowed as unary scaling. One can keep repeated copies until contraction. The graph result uses this contextual syntax.

Ordinary SP branches in a **tree** by an integer split $A,\bar A$. The initial inequalities and the path constraints must have empty real relaxation at each leaf. For a precise DAG convention we use $R(\mathrm{CP})$ as the proof-theoretic DAG analogue. A more literal branching DAG can label a node by stored assumptions $S$, root empty, split on $A$, and send to two children retaining subsets of $S\cup\{A\}$ and $S\cup\{\bar A\}$. Leaves must already be infeasible with just the stored assumptions and the input. This gives a syntactic proof with one shared clause $\bigvee_{B\in S}\bar B$ per node. Weaken child clauses and cut at the parent. At a leaf take a nonnegative integer combination yielding $0\ge c>0$. Such a combination exists by pairing all lower and upper bounds to eliminate a variable, multiplying to cancel it, and retaining zero-coefficient rows. These comparisons characterize extendibility exactly even for one-sided bounds. Iterate to zero variables and trace a false constant back. Flatten the combination, weaken input rows by the target clause and use complementary axioms for assumption rows. Combine and delete the false constant. This costs polynomially many occurrences and no additional shared nonunits, using one copy of each scaled row with nonzero multiplier in each leaf derivation. Thus the tested-join result applies to those DAGs by testing only merged states. One can also allow semantic transitions with explicit local cover certificates as in §3. Merely identifying nodes of an SP tree while remembering path data for free gives no such proof definition. This conversion does not bound width by two.

I inspected the following sources directly.

* [Krajíček, 1998, author manuscript, Theorem 6.1 and Corollary 6.2](https://www2.karlin.mff.cuni.cz/~krajicek/modules.ps) gives Boolean monotone interpolation with cost $(k(\pi)+n)(MN)^{O(W\log n)}$ in the paper's notation. Both coefficient magnitude $M$ and width $W$ matter. [Kojevnikov, ECCC TR07-010, revision 1, Theorems 3–4](https://eccc.weizmann.ac.il/report/2007/010/revision/1/download/) gives a local-search simulation and a **tree** Hall lower bound $\exp(\Omega(\sqrt{n/(W\log n+\log^2 n)}))$. The earlier abstract's extra DAG claim is absent from the revision.
* [Beame et al., §5](https://noahrfleming.github.io/papers/StabbingPlanes.pdf) relate ordinary SP to tree $R(\mathrm{CP})$. [Fleming et al., CCC 2021, paper 6](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2021.6), [journal version, Theorems 1.1–1.5 and §6](https://theoryofcomputing.org/articles/v022a002/v022a002.pdf) prove the low-weight size result for **SP trees** and a semantic CP depth result for Tseitin. They discuss the DAG analogue separately. A general bounded-weight DAG size theorem cannot be inferred from their SP theorem. [Gläser–Pfetsch, Theorems 4–5 and Lemma 11](https://arxiv.org/pdf/2308.04320) obtain unrestricted tree lower bounds via quasi-feasible monotone real interpolation and oblivious search.
* [Hrubeš–Pudlák, Theorems 1–2, 7–8, 13 and §IV](https://users.math.cas.cz/~hrubes/PDFs/RandomCNF.pdf) use variable partitions, monotone real certificates and clause expansion for random logarithmic-width CNFs. [Garg–Göös–Kamath–Sokolov, STOC 2018, journal version §§3, 6, 10](https://theoryofcomputing.org/articles/v016a013/v016a013.pdf) prove index lifting for triangle DAGs and explicitly ask about intersections in Question 10.1. Their main lifting theorem and the random-CNF certificate theorem are different results. Section 5 gives an independent argument with errors. [Nistal, aiXiv 2612.06097, Theorem 2](https://aixiv.online/pdf/2612.06097) states a randomized monotone real bound with exponent proportional to $\min(\sqrt N,N/b)$ for binary span. It supplies no compression of a conjunction at a join. No result here relies on that preprint.
* **Tseitin check.** The short-proof control is essential. The [recent manuscript, Theorem 2.1 and discussion of Hirsch–Kojevnikov](https://hexagonmath.org/pdf/2612.00197v2) distinguishes width three from width two with an additional split-case rule in its stated construction. [Fleming et al., Theorem 1.3](https://theoryofcomputing.org/articles/v022a002/v022a002.pdf) give quasipolynomial CP upper bounds for prime-field systems. Below we also give a direct polynomial width-two *binary Boolean-semantic* treatment of ordinary bounded-degree mod-two Tseitin using a constant number of extra stages per value range as detailed in §8. We do not assume every fixed syntactic width simulates all SP trees. None of the arguments uses ordinary Tseitin as a hard formula.
* **Seam 42N**, §§3–5 of `seam_42n_stabbing_planes_and_large_fanin_monotone_real_proofs/SEAM_REPORT.md`, gives a strong growing-arity bound for clique–coloring, plus a syntactic simulation using chains of left contributions at joins. Its $b=N$ exponent is $\Omega(N^{1/3}/\log^{2/3}N)$ in vertices. The improvement sought here is in the allowed join structure. The explicit parameters below sacrifice exponent in the vertex count. Neither a chain partition nor an exact union of few triangles exists for the matching example in §8.

## 3. Loop 1 · Crossed games and the exact obstruction

Take a product $X\times Y$ of assignments on disjoint sides, possibly with variables set by functions of one side. A triangle is $T=\{(x,y):a(x)>b(y)\}$ with arbitrary real labels. In one fixed ordering of rows by decreasing $a$, every column is a prefix. Conversely prefixes give such labels by ranks. A disjunction $U$ is false on an intersection $F_U$ of triangles, since each atom compares its two contributions. On the Boolean cube strict and weak endpoints can be handled by tie-breaking the finite order. For syntactic atoms below use
\[
       \alpha_A(x)=u_A(x),\qquad \beta_A(y)=c_A-1-v_A(y)
\]
when $A$ is $u_A+v_A\ge c_A$. Then $F_U=[\alpha_U\le\beta_U]$ coordinatewise.

Equality of independent codes is falsity of $(a-b\ge1)\vee(b-a\ge1)$. On $J$ distinct matching codes a contained triangle covers at most one match, since any two matches force a cross pair. Randomizing an inside cover with success probability $2/3$ on every match still costs at least $2J/3$ triangles in expectation by summing. Allowing false positives is different. Hashing codes into a small alphabet gives equality rectangles with errors on off-diagonal pairs, but it invalidates the local premise implication exactly where those extra pairs occur. No distributional-to-pointwise inference is used below.

**Repair.** A search DAG starts at the full product and moves to premises. Each vertex has a triangle $T$, outdegree at most $b$, and
\[
             T\ \subseteq\ \bigcup_i T_i\ \cup\ E,\qquad
             |E_y|\le e|X| \quad\text{for every }y.             \tag{2}
\]
Here $T_i$ are its children. Terminals solve the stated search task or are empty. An internal vertex with no children may rely entirely on $E$. Terminal labels are fixed answers valid everywhere on their triangles. Fractions use the original full row universe even on a subdomain. There is no cost for representing $E$. A separate arbitrary exceptional set is allowed at each vertex. Completeness of the cover at every pair has genuinely been relaxed.

Say a line has an inside cover of cost $H$ and error $e$ if at most $H$ triangles contained in $F_U$ leave at most $e|X|$ entries of $F_U$ uncovered per column. For semantic proofs of fan-in $f$ with $H\ge1$ as a common upper bound, give each such triangle its own vertex. A falsified conclusion forces a falsified premise. Use the union of the premise covers, with at most $fH$ children and error $fe$. Take a single full triangle for the contradiction and single exact triangles for input axioms. Hence a proof of $s$ lines costs at most $(H+1)s+1$ vertices. This works also for arbitrary lines having these covers. With only some shared clauses tested, this argument would lose the other lines. Section 6 addresses that problem.

For the semantic reduction alone one may even approximate $F_U$ by a union of $H$ triangles with **symmetric difference** of at most $e|X|$ per column. Keep the input and root representations exact. At a represented conclusion a spurious pair costs one conclusion error, and a real pair missing from all premise pieces costs a premise error. Thus $(f+1)e$ suffices in (2). Section 6 uses containment to get its summaries and does not assume this two-sided extension there.

## 4. Loop 2 · An index lift that survives missing pairs

Let $q$ be a sufficiently large power of two, $k=q+1$, $t=q/4$, $m=q^a$ for a fixed integer $a\ge16$. There are $k$ positions and $m$ cells per position. Each position must select a cell and each cell must have a color from $[q]$. For every pair of cells in different positions and color $c$, forbid selecting both with color $c$ by a four-literal clause. The at-least-one requirements use a chain of Boolean prefix ORs, each $d=u\lor v$ written as $(\neg u\vee d),(\neg v\vee d),(u\vee v\vee\neg d)$, with the final output required. No uniqueness clauses are necessary. Choosing one selected cell per position and one supplied color on each contradicts pigeonhole. There are $N=\Theta(kmq)$ variables and polynomially many clauses.

Use row $x\in X=[m]^k$, with exactly the indicated selections $K_x=\{(i,x_i):i\in[k]\}$, and column $y\in Y=[q]^{km}$ with exactly the indicated colors. Set all prefix variables truthfully on their own side. A false input axiom names two selected cells of the same color. Its falsity is a rectangle. The search task asks for such a pair. The same crossing works for clique–coloring on $km$ vertices, grouping them into $k$ parts for the test alone. For target $h$ the inequalities are $\sum_i y_i\ge h$, $x_{ij}-y_i-y_j\ge-1$, $\sum_{c<h}z_{ic}\ge1$ and $-x_{ij}-z_{ic}-z_{jc}\ge-2$ with colors $1,\ldots,h-1$ and pairs $i<j$. Use $h=k$ before padding. Take all differently colored pairs as edges on the column side, membership on the row side. To reach half-clique on $2km$ vertices, add $km-k$ clique vertices completely joined to the original graph, each with its own new color, plus $k$ isolates. All these edges are fixed. Only an original pair can fail. In the position encoding order the selected vertices by position. This explains precisely which clique promise is used.

**Theorem A.** Set $r=m/q$ and take any $q^7\le R\le m/q^2$. Put
\[
 p=\left\lfloor R/(2^{16} k^3)\right\rfloor,\qquad
 b\le (t/16)(r/R)^2,\qquad e_*=2^{-k-4}m^{-t}.
\]
On any $X'\times Y'$ with $|X'|\ge |X|/2$ and $|Y'|\ge2^{-p/4}|Y|$, a search DAG (2) of error at most $e_*$ for this task has more than $q^{t/2}$ vertices. For binary semantic lines take $2H\le b$, $2e\le e_*$. In particular $R=m/q^2$ works for the introductory examples. The exponent counts positions. All constants below are independent of the proof.

### 4.1 Many completions

The tempting rule “some petal completes” can leave exactly the exceptional row of a column. We need a **fraction** of successful rows. Call sets $S_i$ of at most $k$ cells with a probability law on their indices $R$-spread if $\Pr_i[D\subseteq S_i]\le R^{-|D|}$ for every cell set $D$. Repetitions are allowed. Assume independent uniform colors outside a fixed core whose at most $t$ colors are distinct. For each $S_i$ disjoint from the core, require every cell to avoid its palette, and at most $t$ marked cells in $S_i$ to have distinct colors. Write $f_i$ for success divided by its probability. The probability is at least $2^{-k}$, since at every choice at least half the palette remains. Conditional on success, the color distribution on any $j$ cells has point probabilities at most $(2/q)^j$ by sampling the marks injectively and the other cells independently. Consequently
\[
    \Pr_y[\Pr_i[\text{success}]<2^{-k-1}]\le 2^{-p}=:\delta .    \tag{3}
\]

Here is a moment proof. Expand $f_i=\sum_{D\subseteq S_i} f_{i,D}$, where
\[
       f_{i,D}=\sum_{J\subseteq D}(-1)^{|D|-|J|}
                            \mathbf E[f_i\mid y_J].
\]
Cancellation gives the expansion and the empty term is one. Each nonempty term has mean zero upon averaging any one of its coordinates with all others fixed. Its sup norm is at most $3^{|D|}$ by the point probability bound. In the $2p$-th moment of $\mathbf E_i f_i-1$, use independent indices. A tuple of nonempty $D_j$ can contribute only if no cell occurs exactly once. Fix lengths $d_j$, sum $s=\sum d_j\ge2p$. At least $s/2$ of the occurrences repeat cells seen earlier. To count expected choices, prescribe counts $h_j$ of such repetitions, with $\sum h_j\ge s/2$. Conditional on the past, choose $h_j$ old cells in at most $(2pk)^{h_j}$ ways. Their joint presence costs $R^{-h_j}$ by independence and spread. The remaining choices in this sample number at most $k^{d_j-h_j}$. Multiplying these bounds is justified by iterating from the last sample. There are at most $2^s$ length sequences and $\prod_j(d_j+1)\le2^s$ choices of counts. Thus the moment is at most
\[
          \sum_{s\ge2p}(12 k\sqrt{2pk/R})^s
                  \le\sum_{s\ge2p} 8^{-s}.
\]
Multiplying by $2^{2p}$ bounds the probability of a deviation of at least $1/2$ by $\delta$. Success is at least $2^{-k}\mathbf E_i f_i$ as a fraction, proving (3).

We repeatedly use the following conditioning fact. For a nonempty indexed family on $A$ maximize $s^{|C|}|A_C|$ where $A_C=\{i\in A:C\subseteq S_i\}$, with $s>1$. The residuals $S_i\setminus C$ in $A_C$ are $s$-spread by comparison with $C\cup D$. If $S_i$ are subsets of an ambient $Q$-spread family on $I\supseteq A$, comparison with the empty core gives $|A|/|I|\le(s/Q)^{|C|}$. Uniform $K_x$ on $X$ are $m$-spread.

### 4.2 Induction with cumulative deletions

Process vertices from terminals toward the root. Retain rows and columns globally, beginning with $X',Y'$. At every processed triangle each retained row has a witness $S_x\subseteq K_x$ of size at most $t$ such that on retained columns, if $S_x$ is rainbow the pair is outside the triangle. Write $E_D$ for being rainbow on $D$. At a terminal use the named pair if selected and the empty set otherwise. Let $B$ be the currently retained columns. Probabilities of events intersected with $B$ are always measured in the **full** independent column law.

At a new vertex with labels $a(x),b_0(y)$ declare $C\subseteq K_x$, $|C|\le t$, sufficient for $x$ if
\[
 \Pr_y[y\in B,\ E_C,\ a(x)>b_0(y)]\le
           \eta=(1+b(km+1)^t)\delta .
\]
For each $C$ delete these offending columns for the largest sufficient $a$ if any. This costs at most $(km+1)^t\eta$ globally since sets can be encoded as padded lists. Delete rows with no sufficient set. We show their fraction in $X$ is at most $q^{-t}$.

Otherwise maximize on these rows' $K_x$ at scale $r$. The core $C$ has size at most $t$ by the conditioning fact. Its class $A_C$ has fraction greater than $q^{-t}r^{-|C|}\ge m^{-t}$ and the residuals there are $r$-spread.

For each child on this class choose a shortest request $T_x\subseteq K_x\setminus C$ for which
\[
       \Pr_y[y\in B,\ E_{C\cup T_x},\ (x,y)\text{ in child}]\le\delta .
\]
The old witness minus $C$ works. For $1\le j\le t$ the fraction needing length at least $j$ is at most $(R/r)^j$. Indeed on those indices maximize on the old witnesses minus $C$ at scale $R$. If the resulting core $D$ has size $<j$, condition on any rainbow coloring of $C\cup D$ and apply (3) marking all remaining witness cells. Except on probability $\delta$ some old witness is rainbow. On $B$ the child misses that row and therefore also the minimum child-label row in this class. Thus $D$ suffices for the minimum, a contradiction. Otherwise apply the conditioning fact with ambient residual spread $r$.

For $z=R/r\le1/4$, the mean length charged only for requests of length at least two is at most $2z^2+\sum_{j\ge3}z^j\le4z^2$. The total expected charge is at most $t/4$. Keep at least half the class with total at most $t$. Its residual sets are $(r/2)$-spread and hence $R$-spread. Mark the union of charged requests. Conditional on $E_C$, (3) gives a fraction at least $2^{-k-1}$ of these rows meeting **all** requests, except with probability $\delta$. Singletons only have to avoid the core palette. Since the retained class has mass $>m^{-t}/2$, more rows succeed than can belong to $E_y$ in (2).

For each child and each distinct request take the largest requesting child label. The event that a request is rainbow with $C$ on $B$ yet the corresponding child contains any requesting row costs at most $\delta$ for that request, in the unconditioned measure. A union bound costs $b(km+1)^t\delta$. Consequently on $B\cap E_C$ except on mass $\eta$ some row is outside every child and avoids the exceptions. It is outside the parent, so the minimum parent-label row of the retained class is outside too. This makes $C$ sufficient for that row. This contradiction proves the deletion bound $q^{-t}$.

With at most $q^{t/2}$ vertices the remaining row density is at least $1/3$ and the remaining column density is greater than $\delta$, since $p=\Omega(q^4)$ and $\log b+t\log(km+1)=O_a(q\log q)$. At the full root the witnesses themselves are $(m/3)$-spread, since they are subsets of selected cells on a set of row density at least $1/3$. Apply (3) with empty core and all witness cells marked. Some retained column completes a witness, impossible at the full root. This proves Theorem A.

## 5. Loop 3 · Random clauses and a robust two-sided game

Here a maximal-row greedy search fails if that one row is an exception. The repair samples from a short prefix and removes its entire support globally. The same sample tree must work for all later uses of this vertex.

**Theorem B.** Fix any integer $B\ge1$, set $h=B+1$, $\ell=\lceil\log n\rceil$, $K=128h\ell$, $M=\lceil4n2^K\rceil$. Sample $M$ independent uniform clauses on $K$ distinct variables from $2n$, with independent fair signs. Split the variables into two fixed equal halves. Put $t=\lfloor c n/(h\ell)\rfloor$, $d=h\ell t$ with $c=2^{-40}$. With high probability the formula is unsatisfiable and every search DAG (2) for a falsified clause has more than $2^d$ vertices, even with
\[
           b\le n^B,\qquad e_*=2^{-8d},
\]
on the subdomains described below. The event is independent of the proof. As before use $fe\le e_*$, $fH\le b$ for semantic proofs. In particular the statement for $B=1$ allows width-dependent covers at linear fan-in in the search game.

### 5.1 The subdomains

The probability of any satisfying assignment is at most $2^{2n}\exp(-4n)$ by the first moment. Call a clause mixed if it has at least $K/8$ variables in each half. For each other clause require the longer part to be satisfied on its own side. The sets of assignments obeying these requirements are $X_0,Y_0$. Both have density $1-o(1)$ with high probability. Indeed the probability of a given side pattern in sampling without replacement is at most $2^{-K}(1-K/(2n))^{-K}\le2^{1-K}$. The number of patterns with at most $K/8$ on one specified side is at most $2^{H_2(1/8)K}$ by expanding $(1/8+7/8)^K$ and bounding the least weight in the tail, where $H_2(u)=-u\log u-(1-u)\log(1-u)$. Since $H_2(1/8)< 3/5$, the expected deleted fraction on either side is at most $2M\,2^{-2K/5}2^{-7K/8}=o(1)$. Use Markov. We permit **any** further subdomain $X'\subseteq X_0$, $Y'\subseteq Y_0$ of absolute densities at least $1/3,2^{-d}$ respectively.

Write $A(x),D(y)$ for the sets of mixed clause indices falsified on the respective halves. Success is a shared index. Each index occurs on at most fraction $2^{-16h\ell}$ of either full cube. With high probability every $t$ distinct mixed indices occur together on fraction at most $2^{-8d}$ on either side. To see this, put $s=8d$, so $Kt/8=2s$. Conditional on the counts on each side, a mixed clause contains a uniform $K/8$-subset there, independently across indices. The probability that some $t$ mixed clauses use at most $s$ variables on that side is bounded by
\[
  M^t {n\choose s}(s/n)^{2s}\le M^t(3s/n)^s=o(1).
\]
Indeed $\log M\le131h\ell$ eventually and $3s/n\le24c$. Outside this event joint falsification either is inconsistent or fixes at least $s$ bits. These estimates prove all needed properties without assuming independence of the proof and the formula.

### 5.2 Passing from rows to columns and back

Maintain global good rows and columns inside $X',Y'$. At a processed triangle $T$ each good row has $S_x\subseteq A(x)$ of size at most $t$ such that
\[
                (x,y)\in T\ \Longrightarrow\ S_x\cap D(y)\ne\varnothing
                                                               \tag{4}
\]
on good columns. Terminals use their own index when in $A(x)$ and the empty set otherwise. Nonmixed clauses cannot fail. At an internal vertex take the union of child witnesses for each row, now of size at most $bt$. This proves (4) except on $E$. The next two searches compress these sets, paying once per vertex.

Order good rows by decreasing triangle label. At a tree node with fewer than $t$ distinct previously chosen indices $J$, consider all good rows with $A(x)\cap J=\varnothing$ in that order. Put $P=\lceil2^{n-4d}\rceil$. If there are fewer than $P$ candidates, reserve them all for deletion and stop. Otherwise reserve the first $P$, sample a uniform representative among them, and branch once for every index of its union witness. Append that index to $J$. Branches never repeat an index. The whole construction is independent of the column, using fresh randomness at every node. Reservation does not affect construction elsewhere. After construction delete all reserved rows. There are at most $(bt)^t\le2^d$ leaves at depth $t$ and at most $2^{d+1}$ nodes in total for large $n$ (the geometric bound uses $bt\ge2$). The row cost is at most $2^{2-3d}$ in absolute density.

Fix a good column $y$. Walk the tree. Stop successfully if fewer than $P$ candidates remain or the last row of the reserved prefix is outside $T_y$. In either case every surviving row of $T_y$ has $A(x)$ meeting $J$. Otherwise the whole prefix belongs to $T_y$. If the representative has a witness index in $D(y)$ take the first such branch in a fixed order. If none, declare failure. Conditional on the walk so far, failure costs at most $2^{n-8d}/P\le2^{-4d}$ because only exceptional representatives can fail. Thus some fixed tree has failing-column density at most $t2^{-4d}$ by averaging. Delete those columns and every column reaching depth $t$. For the fixed tree the latter density is at most $2^d2^{-8d}$ by distinctness and expansion. Each surviving column now has a witness $J_y\subseteq D(y)$ of size at most $t$ meeting $A(x)$ for **all** surviving rows of $T_y$.

Transpose the triangle (reverse the label signs) and apply the same greedy search with $P=1$ and no exceptions, using the $J_y$. There is no need to delete a representative here. When it is outside the triangle all later candidates are outside too, and when inside it always supplies a branch. Depth $t$ costs at most $t^t2^{-8d}\le2^{-7d}$ in row density. The resulting witnesses give (4) exactly with length at most $t$.

After $2^d$ vertices the remaining row density is at least $1/4$ and columns remain, by the sums of these deletions. At the full root stop after the first search. A single surviving column's $J_y$ must meet $A(x)$ on all surviving rows, although those $t$ indices cover at most fraction $t2^{-16h\ell}<1/4$. This proves Theorem B.

**Average error variant.** On B one can replace the per-column bound at every game vertex by normalized product mass $|E|/(|X||Y|)\le2^{-12d}$, taking $X,Y$ to be the full cubes. Before processing a vertex discard columns with exceptional fraction larger than $2^{-8d}$. This costs at most $2^{-4d}$ in column density by averaging, hence at most $2^{-3d}$ over the putative game, within the remaining budget. For example independent random choices of approximate covers with expected symmetric difference at most $2^{-12d}/(f+1)$ per line in product mass suffice for the semantic result. Fix each line's choice at no more than its own expectation, then use the preceding reduction. Constant-error pointwise hashing does not meet this cost.

The two-sided argument depends on expansion of *distinct* clause labels. In particular it cannot be applied to a bounded-degree Tseitin instance by merely declaring its parity constraints to be labels. There even the single-label rarity bound fails. For the index family many labels can share a few selected cells, which is why §4 paid for simultaneous completions instead.

## 6. Loop 4 · Private syntax and shared lines

Attempting to insert an arbitrary triangle cover into the chain lookup of 42N fails because the vectors on a single triangle need not be ordered. Two changes suffice. First take running coordinate maxima in the row order of that triangle. Second allow a local comparison at a use of a clause to lose exactly the uncovered pairs. We give the compilation in detail.

### 6.1 Signals and finite search

A signal has one real value on each row and one on each column. Its triangle is where its row value exceeds its column value. Ordinary monotone gates have their output triangles covered by the input triangles by contraposition. We also allow a local operation monotone in its ordinary arguments separately at each row and column. Outside its recorded $E$, if row arguments are at most column arguments and no designated earlier triangle contains the pair, its row answer must be at most its column answer. Thus this operation costs one vertex of (2), with the arguments and designated triangles as children. The latter are fixed signals independent of any current search parameters. Constants have empty triangles. The construction only needs finite ordered alphabets. A partially specified order-preserving table extends by the maximum of all specified outputs below the input, using a low default.

For a Boolean computation $D(z,i)$ monotone in $z$ and $1\le i\le u$ on either side, compute the negative of the first successful index, with $u+1$ for absence. Search instead for the greatest $j$ with $D(z,u+1-j)=1$, taking zero automatically successful. At descending powers of two $e$ from $2^{\lfloor\log u\rfloor}$, replace $j$ by $j+e$ if the trial is in range and successful. The current $j$ is a multiple of $2e$ before each step. To supply a decreasing trial index, tag the trial and **all** its descendants with $j$, encoding (tag, payload) by increasing lexicographic ranks. The trial payload may be clamped into range. At a gate the tagged predecessors agree on each side. If all predecessors are ordered across a pair, a strict increase of tag orders the output automatically. At equal tags apply the old gate property, with the same exceptional set and designated children. The identical argument proves separate monotonicity for each side, including variations of the other parameters. On unused inconsistent tuples one can extend separately by the lower-table maximum, or restrict to legal tuples throughout since every run has matching tags. Decode to $j$ or $j+e$ by the flag. This is ordered because distinct incoming tags differ by at least $2e$. If the trial is ignored, combine the old untagged result with $j$ in a binary update instead. Subtract $u+1$ at the end. Ordinary binary search proves the value by the binary expansion of the maximum. There are $O(1+\log u)$ copies, arity at most the old bound or two, and earlier stored signals are simply referenced. For a vector nondecreasing in the index use coordinate lookups. In nested searches lexicographic tags nest in order, and the same local argument applies at each compilation.

### 6.2 A predicate with a parameter per atom

For $U$ construct a monotone Boolean predicate of integer parameters $\lambda$ with separate answers
\[
      D_U(x,\lambda)=1\ \text{if }\alpha_U(x)\le\lambda,\qquad
      D_U(y,\lambda)=0\ \text{if }\lambda\le\beta_U(y).          \tag{5}
\]
One may clamp each argument to the span of all its left and right endpoints, preserving both conditions. Only finitely many trials occur. For an input unit take $[\alpha\le\lambda]$ on rows and $[\lambda>\beta]$ on columns, designating the input's falsification rectangle as an extra terminal child. For valid units no child is needed. A complementary axiom tests whether the two parameters sum to at least zero, since the left endpoints sum to zero and the right bounds to $-1$. Weakening discards parameters, contraction replicates a parameter, and deletion of a false constant supplies zero. On division by $d$ feed $d\lambda'$ to the old atom, since the new bounds are $\alpha/d,\lfloor\beta/d\rfloor$. Scaling by $d$ feeds $\lfloor\lambda'/d\rfloor$ since the new bounds are $d\alpha,d\beta+d-1$.

For a combination with positive multipliers $u,v$, suppress the retained context parameters, passing them unchanged to their corresponding occurrences. The new endpoints are $u\alpha_1+v\alpha_2$ and $u\beta_1+v\beta_2+u+v-1$. Use
\[
 \exists a\in\{\alpha_1(x):x\in X'\}\quad
         D_1(a)\wedge D_2(\lfloor(\lambda-ua)/v\rfloor).       \tag{6}
\]
On a required row take $a=\alpha_1(x)$. On a required column either $a\le\beta_1$ or $a\ge\beta_1+1$, forcing the first or second answer to zero, respectively. Complementary cut uses $u=v=1,\lambda=0$ by the same endpoint sums. In (6) choose the first operand to have the smaller private tree. Search its sorted left endpoints for the least success. This makes the second test as easy as possible. Use a monotone lookup on the negative index to obtain $-ua$ (give the sentinel the largest candidate), add $\lambda$, divide with floor, and conjoin a flag excluding the sentinel. Only the smaller operand is copied repeatedly.

### 6.3 Storing arbitrary inside triangles

At a selected boundary $U$ take a contained triangle $T$. Sort **all** rows in its order so that $T_y$ is the first $j(y)$ rows. Put $a_i$ equal to the vector maximum of $\alpha_U$ over the first $i$ rows. Store the negative first index where $D_U(a_i)$ accepts, using §6.1. On row of rank $i$ the signal is at least $-i$. On a column every $a_i$ for $i\le j(y)$ is at most $\beta_U(y)$ by containment, so the signal is at most $-j(y)-1$. Its comparison therefore covers $T$. We only need this direction. Its actual comparison may contain other pairs and is justified by the entire subderivation. This storage works for unrelated orders in different triangles.

At a later use of $U$ return
\[
      [\alpha_U(x)\le\lambda]\quad\text{on rows},\qquad
      [\lambda\not\le\beta_U(y)]\quad\text{on columns}.
\]
These satisfy (5) and are separately monotone. When $\lambda_x\le\lambda_y$ and the answers are one and zero, $\alpha_U(x)\le\beta_U(y)$. Thus some stored comparison covers the pair or it lies in the uncovered residue. This is precisely a legal gate of §6.1 of arity at most $w+H$, including its designated children. In particular an empty cover on a sparse join is valid. There is no multiplication of errors by the number of later paths. One cannot replace this gate by a globally monotone gate at zero cost. For a unit line one triangle always suffices.

For comparison, if the left vectors partition into $H$ chains, one can also use the exact storage of 42N. Search along each chain of distinct left vectors and store the negative first success. At use, add the last index whose vector is at most $\lambda$ (zero if absent) and test nonnegativity. Take the disjunction over chains. The last index is the minimum of coordinate lookups. On a required row its own chain works, and on a required column no eligible vector accepts. All extra gates can be binary, independent of $H,w$. This optional kind of boundary costs polynomially in $H,L$ per module before replication, with zero error. It is useful when chains are numerous but the permitted arity is small.

### 6.4 Loop 5 · Breaking paths at separators

Select any tested boundaries and the final contradiction. For each derive its predicate in a separate module stopping at earlier boundaries as external leaves. The conclusion gives a full comparison by (5) at the empty vector or parameter zero for $0\ge1$. If every reused line is selected the modules are trees. In general each module can include the same unselected nodes once before the following conversion. There are at most $L$ modules.

Use the underlying undirected graph on unselected lines. Suppose every induced subgraph admits a separator of at most $\sigma$ vertices leaving components of at most half the vertices. Treewidth $\tau$ implies this with $\sigma=\tau+1$. Indeed in a tree decomposition bags have size at most $\tau+1$, cover all edges, and the bags containing any vertex form a connected subtree. Restrict bags to the induced graph and assign each vertex to one containing bag. Move in the tree toward any component with more than half the assigned weight until none exists. No edge is traversed back. Removing the final bag works by connectivity and edge coverage.

We claim a target can be derived by a contextual tree of size at most
\[
             (L+2)^{O(1+\sigma\log(2W))}
                                                               \tag{7}
\]
with external clauses available as leaves, where $W\ge2$ bounds unselected widths. In proving this, a temporary hypothesis consisting of a single chosen atom from a separator clause can also be a leaf. Given a tree for $U=A_1\vee\cdots\vee A_w$ and trees for $V$ under each $A_i$, discharge that hypothesis throughout its tree by appending $\bar A_i$ to every line, weakening the ordinary leaves and replacing assumed leaves by complementary axioms. Contextual rules still hold, contracting extra copies as needed. Cut the resulting $V\vee\bar A_i$ successively against $U$ and contract, giving $V$. A false empty clause can give $V$ by weakening. The tree for $U$ occurs once.

For a recursive call on $l$ available internal vertices keep only ancestors of the target and take a balanced separator. Process the separator clauses in topological order, omitting the target from this list if present. Derive each under the earlier chosen atoms, branching on a choice for that clause before proceeding to the next one. At the end derive the target. A request for a separator clause or for a target in the separator uses its own inference and at most two recursively derived premises. Earlier separator premises come directly by weakening a chosen atom. Any other premise is obtained inside a single component, since going back stops upon encountering a separator. A target outside the separator likewise uses just its component. Later separator lines cannot be ancestors of the requested earlier one. The designated output of a module can first be removed and its at most two premises treated this way. This handles edges crossing from a component into several different separator vertices. Assemble the choice trees by the preceding discharge.

For explicit accounting, at a level there are at most $(2W)^{\sigma+1}$ choice prefixes, each making at most two half-size calls plus local work. Count leaves first. Discharge adds unary weakening to ordinary leaves and replaces assumed leaves one for one. Binary cuts add no leaves beyond the trees just counted. Starting with constant-size calls this gives $(2W)^{O((1+\sigma)\log(L+2))}$ leaves, or (7) for $\sigma\ge1$. Along one path at most $O((1+\sigma)\log(L+2))$ assumptions are discharged. Each adds one contextual disjunct to original lines, and cut intermediates and contractions have width at most a constant times $L$ plus the accumulated contexts. Unary bookkeeping can use one weakening per discharged assumption at a leaf and polynomially many contractions per inference. Equivalently carry contexts as sets with a separate distinguished copy for each pivot. This gives (7) for occurrences too. A module already a tree uses its original length. This argument would fail for a rule that cannot be carried under an extra disjunct. We use it only in the indicated syntax.

**Circuit size.** Put $P$ equal to the maximum private tree length after this transformation, at least two. Each search here has at most $2^N$ candidates, since the row encodings are injective, hence $O(N+1)$ rounds. On a path there are at most $\log P$ smaller-child edges by halving original tree size. Each costs a factor $C(N+1)$ on the copied gates of its operand. Local lookups at the rule are polynomial in $P,L,N$, as are output summaries for $H\le b\le N^{O(1)}$. The latter add one final search factor. Copies read earlier summary wires without replicating their producers. Summing over modules bounds total vertices by
\[
          (LPN)^{O(1)}(C(N+1))^{1+\log P}.
\]
Optional chain boundaries with larger $H$ multiply this by $(1+\max H)^{O(1)}$. Comparing logs with Theorem A or B proves (1) and the all-tested version with factor $1$ in place of $1+(\tau+1)\log(2W)$. For the polynomial-size width caps used here the specified arities and errors meet the hypotheses. In particular, whole trees of arbitrary disjunctions, including the SP conversion, cost only the private-tree factor. There is no product of successive use counts.

**Necessary condition on a short proof.** On the high-probability event of Theorem B with $B=1$, take any polynomial-size width-two syntactic proof. Delete every unit line and every line admitting at most $n-2$ inside triangles with per-column residue at most $2^{-8d}$ on $X_0\times Y_0$. The remaining graph must have treewidth $\Omega(n/\log^2 n)$ by (1). The same reasoning on A gives $\Omega(q/\log q)$ after deleting units and the lines with $H+2\le q$ and residue at most $e_*$. This is one way of stating the restriction without prescribing a proof topology in advance. The deletions here define induced graphs, without bypass edges.

## 7. Loop 6 · Column rank instead of counting sums

Counting values of a real linear form fails even for rank one. Rounding each atom separately can also consume the entire hardness budget if the errors are charged once for every piece. Instead choose one common cell in a low-dimensional arrangement and retain the entire restricted game there.

Fix occurrences of $J\le L$ controlled atoms across all tested lines. Suppose their column contributions are affine functions of a common vector $g(y)\in\mathbb R^s$. For example it suffices that the coefficients on all column-side variables span dimension at most $s$. No assumption concerns the left coefficients. On the initial row domain sort the left endpoints of each such atom. If there are $u$ rows, mark ranks at each multiple of $\max(1,\lfloor u/(4J)\rfloor)$, doing nothing for $J=0$. For each marked rank compare the right bound with that endpoint. There are at most $8J^2$ comparisons altogether. Two columns with identical answers give prefix lengths differing by at most $u/(4J)$ for each atom, including ties. This holds for real strict comparisons as well by the corresponding strict prefix convention.

On the finite column domain perturb thresholds infinitesimally in the appropriate direction to preserve ties and avoid equalities. Constant comparisons can be removed. At most $(1+8J^2)^s$ distinct answer patterns occur. Indeed adding one hyperplane only splits regions it meets, and those split regions give distinct regions of the earlier arrangement on that hyperplane. Induction on the number $h$ of hyperplanes and dimension gives at most $\sum_{i=0}^s {h\choose i}\le(1+h)^s$ (encode an increasing list of length at most $s$ by padding). Retain a most frequent column pattern. Delete rows in the varying part of any prefix across this cell, losing at most $1/4$ of the starting rows. Each controlled atom now has truth depending on the row alone. This is a simultaneous restriction chosen **after** seeing the whole proof.

With at most one uncontrolled atom per tested line, falsity on the retained product is a triangle, since we can exclude the rows satisfying any controlled atom. For semantic proofs tested throughout this gives a one-vertex representation per line. For syntactic joins of arbitrary width one can even avoid the $w+1$ arity of §6.3. For each controlled atom $i$ put $l_i=\min_y\beta_i(y)$, $u_i=\max_y\beta_i(y)$ on the retained domain. Every retained row has either $\alpha_i\le l_i$ or $\alpha_i>u_i$. Store the predicate with controlled parameters set to $l_i$, searching the remaining scalar parameter for its first successful left endpoint. At use, accept if any controlled input parameter exceeds $u_i$, or if the stored scalar search accepts by the supplied remaining parameter (use the last-index lookup of §6.3). When there is no remaining atom store just the Boolean answer. At a required row either the first test succeeds or every controlled endpoint is at most $l_i$. At a required column the first test fails and all the stored controlled parameters are safe. This proves (5) using only binary gates.

For A start with the whole product and require
\[
             s\log(1+8L^2)\le p/4 .
\]
For B start with $X_0,Y_0$ and require $s\log(1+8L^2)\le d-1$. The retained product has the required densities. If some boundaries instead use the sparse covers, just restrict those covers too, retaining the absolute error convention. Consequently on A with $R=m/q^2$ and $s\le m/q^8$ the rank condition holds whenever $\log(L+2)=O(q)$, since $p=\Omega(m/q^5)$. This proves the stated size bound even with **arbitrary width at these joins**. For B the all-rank-controlled joins give
\[
              (s+\log n+1)\log(L+2)=\Omega(n)
\]
without any topology bound, since violation of the cell budget itself implies this inequality. These bounds place no cap on the number of different directions within the subspace. The rank test is on the controlled occurrences jointly. Bounding the rank separately at each width-two line would be vacuous.

## 8. Adversarial checks and boundary

### 8.1 A legal shared diagonal and long paths

The sparse test on A tolerates a column containing $2^{-k-4}m^{k-t}$ exceptional rows. Here is a derived width-two line using only a collision axiom and boxes. Fix the first two pointer cells, both of color 1, in that axiom. Write $d_1,d_2,d_3,d_4$ for its four literal values, so $\sum d_i\ge1$. Let $a$ be the radix-$m$ code of pointers $3,\ldots,k$, using the one-hot selectors as linear indicators. Let $b$ be an independent code of the same range on the column side, reading $a_0=\log_q m$ designated cell colors per remaining position as radix-$q$ digits from zero. These cells are disjoint from the two fixed cells. On arbitrary Boolean inputs take an integer $P$ strictly larger than the sum of absolute coefficients and absolute constant of $a-b$. Define
\[
       D=P(d_1+2d_2+4d_3-8d_4)+a-b,\qquad
       U=(D\ge1)\vee(-D\ge1).
\]
If $d_4=0$, the axiom plus nonnegativity gives $d_1+2d_2+4d_3\ge1$, hence $D\ge1$ using boxes. If $d_4=1$, the sum of positive digits is at most seven, hence $-D\ge1$. Each is an integer combination with the case assumption, followed if necessary by relaxation using a nonnegative constant from complementary box bounds. Discharge the assumptions as in §6.4 and cut. This uses width at most two and both signs occur. On the crossing, falsity requires all four digits zero and $a=b$. Every column has at most one such row. There is a matching on $m^{k-2}$ rows obtained by fixing the first two choices. Thus no small exact cover exists. The opposite row endpoints give an antichain of that size too. The compressed error model and (independently) the common-rank model accommodate it.

For a simple stress graph, from $D\ge c$ in context $V$ derive its positive multiples by two and three on distinct branches, combine to the multiple by five in the same context and repeat. Starting at $U$, $V=(-D\ge1)$. After $j$ stages there are $2^j$ derivation paths with linear many nodes and $O(j)$ additional coefficient bits. A path decomposition uses the two bags containing each pair of branch vertices with the preceding and following endpoint in turn. Its width is two. This illustrates precisely the cost avoided by (7) versus multiplying use counts. It is a derivation fragment, not an asserted lower bound on the optimal rewriting of such a fragment. One can drop all but the first $u$ coded pointer digits in $a,b$ to vary the block size. For $u$ near $t/2$ the graph test still applies to this fragment even as the sparse test fails on the full product.

### 8.2 Why the full width-two problem survives

On $J$ equal row blocks let each column select one block, with all choices realized. The relation $[\mathrm{code}(x)=\mathrm{code}(y)]$ uses two opposite comparisons. Any contained triangle can touch only one nonempty block, by nested neighborhoods. For $H<J$ some column thus has uncovered fraction $1/J$. Taking $J=m^{\lfloor t/2\rfloor}$ on A (or $J=2^{\lfloor4d\rfloor}$ on the full cubes of B) exceeds the permitted error while requiring exponentially many pieces. On A this is just an initial segment of the independent digit codes, counting whole positions. On B even restricting to $X_0,Y_0$ leaves a positive fraction of blocks with at least half their rows and at least one column, since the removed densities are $o(1)$. The rank method can handle one such line, but independent directions at many joins need not share a small subspace. The separator method is silent on arbitrary dependency graphs. These are local obstructions to the respective hypotheses. They do not show that short refutations needing them exist. In particular the robust game proof does **not** settle GGKS Question 10.1 for intersections of two triangles.

### 8.3 Positive Tseitin control

For an ordinary loopless bounded-degree graph with edge bits and vertex charges summing to one modulo two, let $T_i$ be the sum at vertex $i$, $S_i=\sum_{j\le i}T_j$. Write an exclusion $Z\notin[l,h]$ as $Z\le l-1\vee Z\ge h+1$. It has width two. First obtain $T_i\ne v$ for every wrong local value. For each value $v$ encode the star assignment by a number $a$ from $0$ through $2^\Delta-1$ (use its actual degree in the exponent). In $Z=2^\Delta T_i+a$ exclude each singleton of the block for $v$ by a unary semantic inference from the forbidden assignment clause, or by Boolean validity for an impossible code. Two adjacent exclusions imply exclusion of the union, so merge the block and infer $T_i\ne v$. Here and below validity can be inferred from a box.

Inductively exclude every value $u$ of $S_i$ with parity different from the sum of charges so far. For $M=\deg(i)+1$ use $Z=MS_i+T_i$. For each $j\in[0,M-1]$ exclude $Z=Mu+j$ from $T_i\ne j$ if its parity is wrong, and otherwise from $S_{i-1}\ne u-j$. Out-of-range exclusions and the initial $S_0=0$ are valid directly. Merge adjacent exclusions and infer $S_i\ne u$. At the end $S_n$ is twice the total edge sum, so all odd values are impossible and the other values are excluded by induction. Merge the full range to refute. All inferences have fan-in at most two. The number of lines is $O(n^2)$ at fixed degree, with polynomial magnitudes. This verifies the width-two semantic control without silently adjoining split-case elimination to the syntactic rules. Nothing in §§4–7 would give a lower bound from base resolution width alone. Even Theorem A relies on its specific independent pointer and color variables.

## 9. Reproduction

From this directory the two runs are

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -W error -B probe_seam43n.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -W error -B -O probe_seam43n.py)
```

Both commands produced identical output ending in `PASS seam 43N`. The probe uses only integer and rational arithmetic with explicit exceptions. It checks the SP leaf combinations, 42 contextual cuts, a width-two path decomposition, 291 semantic steps on charged $K_4$, a small completion moment, both greedy searches, 153,664 ordered queries to a shared predicate, exceptional pairs, rank cells and the diagonal obstruction. These experiments do not establish the asymptotic proofs.
