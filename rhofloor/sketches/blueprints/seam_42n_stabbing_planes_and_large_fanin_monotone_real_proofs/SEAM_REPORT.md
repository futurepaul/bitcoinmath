# Seam 42N · Large semantic inferences and reuse of linear disjunctions

Stage 1. Base `ada3e3921c45f0387b31e65196559c6e8053cf0d`. Logs are binary. In (1) take $b\ge2$. A gate applies any nondecreasing function $\mathbb R^a\to\mathbb R$ for $a\le b$. Size $s$ counts operations, allowing arbitrary constants, reuse, and a final threshold. Randomness means a finite input-independent mixture under a common cap on size and arity. Proof size in (1) counts lines including the used axioms. The [probe](probe_seam42n.py) checks finite cases. The proofs below stand on their own. No priority claim or machine certification.

## Results and scope

* **Growing fan-in.** On $N$ vertices put $h=\lceil N/2\rceil$. Separating graphs with an $h$-clique from $(h-1)$-colorable graphs by arbitrary coordinatewise nondecreasing real gates of arity at most $b$ requires
  \[
  \log(s+2)=\Omega\left(\min\left\{\sqrt{N/\log N},
             (N^2/(b\log^2 N))^{1/3}\right\}\right).             \tag{1}
  \]
  This includes randomized circuits with worst-case error $1/3$. The same size bound holds for **DAG semantic Cutting Planes** with at most $b$ premises per inference, with arbitrary coefficients and depth, for the explicit inequalities in §4. At $b=N$ the exponent is $\Omega(N^{1/3}/\log^{2/3}N)$. For polynomial size some inference needs $\Omega(N^2/\log^5 N)$ premises. Here $N$ counts vertices. There are $\Theta(N^2)$ variables.
* **Reuse.** In syntactic resolution over Cutting Planes, $R(\mathrm{CP})$, allow the same $b$-premise semantic steps between single inequalities. On the clique side of our test, partition the vectors of left contributions at each **reused** disjunction into at most $H$ coordinatewise chains. If $L$ is the written proof length counting lines, references and atom occurrences, and $t$ is the scale on the right of (1), then
  \[
                 \log(H+1)+C\log(L+2)\log N\ge c t.        \tag{2}
  \]
  Here $C,c>0$ are absolute and $N$ is sufficiently large. Private tree portions may have arbitrary width and weights. Even at a reused line one atom can have completely unrestricted weights while the other clique-side sums have few joint values. Taking binary rules and $H=1$ gives the tree case, including ordinary Stabbing Planes (SP) via §5. General DAG $R(\mathrm{CP})$ remains unresolved here.
* **Obstructions.** The online half-CLIQUE calculation audited below survives inspection. Its negative promise alone is insufficient for the usual proof transfer. At a DAG join even two inequalities can have an exponential diagonal of falsifying pairs. One real comparison of mixed sign and failure of chain compression are distinct issues.

## 1. Literature controls

1. [Beame et al., Stabbing Planes, ITCS 2018, full version](https://www.cs.mun.ca/~nfleming/papers/StabbingPlanes.pdf), Theorems 1–3, 7, 15. Standard SP is a binary tree of integral splits with empty real relaxations at leaves. It simulates CP, is polynomially equivalent to **tree** $R(\mathrm{CP})$, and has quasipolynomial Tseitin proofs at bounded degree. The Res$(k)$ result takes tree Res$(k)$ into SP and general Res$(k)$ into $R(\mathrm{CP})$. The communication lower bound on depth cannot be exponentiated just because the branching is binary. A long comb has few leaves.
2. [Dadush–Tiwari, CCC 2020, Theorems 1.1, 1.3–1.4](https://homepages.cwi.nl/~dadush/papers/branching.pdf) control bit length and serialize enumerative branching into cuts. They give Tseitin CP length $2^\Delta(n\Delta)^{O(\log n)}$ for maximum degree $\Delta$. I found no basis in these results for a polynomial SP versus hard CP Tseitin separation.
3. [Fleming, Göös, Impagliazzo, Pitassi, Robere, Tan and Wigderson](https://theoryofcomputing.org/articles/v022a002/v022a002.pdf) appeared at **CCC 2021** and in **Theory of Computing 22 (2026)**. Theorems 1.1–1.5 give CP equivalence with facelike SP, a size $s(cn)^{\log s}$ conversion to facelike SP on the $n$-cube at coefficient magnitude $c$, quasipolynomial CP upper bounds for prime-field systems, size lower bounds for low-weight SP and semantic CP **depth** lower bounds for Tseitin. Section 6 identifies $R(\mathrm{CP})$ as the DAG analogue. A DAG made by merging paths and leaving all the path data implicit needs its own soundness and size definition.
4. The crucial later result is [Gläser–Pfetsch, SODA 2024](https://doi.org/10.1137/1.9781611977912.132), [full version, Theorems 4–5 and Lemma 11](https://arxiv.org/pdf/2308.04320). They already prove **quasi-feasible monotone real interpolation for unrestricted ordinary SP** and size lower bounds, using recompiled trees, quasi-certificates and monotone oblivious binary search. Polynomial overhead does not follow. Section 5 gives a discrete proof for our instances and uses the search idea at shared lines. A sign objection to a particular simulation cannot refute their result.
5. [Pudlák 1997](https://doi.org/10.2307/2275583) supplies the real-gate approach. [Filmus–Hrubeš–Lauria, Theorem 3 and §5](https://www.cs.toronto.edu/~yuvalf/SemCut.pdf) explicitly allow matching arity for semantic inference. [Hrubeš–Pudlák, Random Formulas, Monotone Circuits, and Interpolation, Theorems 7–8](https://users.math.cas.cz/~hrubes/PDFs/RandomCNF.pdf) relate the two-sided interpolant to unsatisfiability certificates for variable partitions. Their [separate 2018 note, Theorems 1 and 5](https://users.math.cas.cz/~hrubes/PDFs/MReal.pdf) gives binary simulation costing $O(sm^{b-2})$ on $m$ bits and a game characterization. At $b=N$ this simulation loses far too much. [Garg–Göös–Kamath–Sokolov, STOC 2018, §3.1 and Theorem 3.3](https://theoryofcomputing.org/articles/v016a013/v016a013.pdf) use triangle DAGs and lift search width through indexing. The local cover property in §4 is the relevant part here. [Fleming–Pankratov–Pitassi–Robere, Theorem 4.3](https://eccc.weizmann.ac.il/report/2017/045/revision/2/download/) identify single-round real-communication refutations with monotone real separation for a formula-dependent CSP problem. Their Corollary 5.14 concerns random CNFs. I could not identify a corresponding source by the suggested Fleming–Pich–Pitassi trio.
6. [de Rezende–Vinyals, CCC 2025, Lifting with Colourful Sunflowers](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2025.36) give strong binary clique–coloring bounds, including the square-root scale up to logs. [Jukna](https://eccc.weizmann.ac.il/report/1996/026/revision/1/) already considers growing real arity. A recent [Nistal manuscript, Theorem 2](https://aixiv.online/pdf/2612.06097) states a $\min(\sqrt m,m/b)$ exponent for a different target based on binary span. The argument here needs neither that statement nor a reduction from span. The question is how to pay for many real inputs **on the clique–coloring pair**.

## 2. Loop 1 · Audit the large-fan-in source

I read the [December 16 HTML](https://mkanat.github.io/axioms/complexity/clique/large_fan_in.html), [TeX](https://github.com/mkanat/axioms/blob/bf5f42a4ae04d5fef274c297d2937bc1fc66809a/complexity/clique/large_fan_in.tex) and [split-symbol projection](https://github.com/mkanat/axioms/blob/bf5f42a4ae04d5fef274c297d2937bc1fc66809a/complexity/clique/split_symbols.md). The source credits GPT-6 under Max Kanat-Alexander. I inspected the Lean statements and relevant definitions, without building Lean. In [LocalTransfer](https://github.com/mkanat/axioms/blob/bf5f42a4ae04d5fef274c297d2937bc1fc66809a/complexity/knowing/lean/Knowing/LocalTransfer.lean), `test` permits repeated input predicates, an operation budget, and a threshold. `solvesOn` chooses a draw before the pointwise guarantees. `onClique` uses simple graphs and the full clique predicate. [LocalClique.price](https://github.com/mkanat/axioms/blob/bf5f42a4ae04d5fef274c297d2937bc1fc66809a/complexity/knowing/lean/Knowing/LocalClique.lean) assumes $1\le3(p-q)$, with $(N+1)/2$ using natural division. [LocalSize](https://github.com/mkanat/axioms/blob/bf5f42a4ae04d5fef274c297d2937bc1fc66809a/complexity/knowing/lean/Knowing/LocalSize.lean), [CoreForce](https://github.com/mkanat/axioms/blob/bf5f42a4ae04d5fef274c297d2937bc1fc66809a/complexity/knowing/lean/Knowing/CoreForce.lean) and [RealBudget](https://github.com/mkanat/axioms/blob/bf5f42a4ae04d5fef274c297d2937bc1fc66809a/complexity/knowing/lean/Knowing/RealBudget.lean) expose the finite parameter and error inequalities used below. I give the derivation to make the audit independent of the build.

### 2.1 A hitting estimate used twice

Call a random set $S$ **$r$-spread** if $\Pr[D\subseteq S]\le r^{-|D|}$ for every $D$. A bound through size $a$ only requires this for $|D|\le a$. Uniform indices may repeat the same set. If $|S|\le w$, $w\ge1$, $M$ is a positive integer, and
\[
        p r\ \ge\ 4(1+\lfloor\log(wM)\rfloor),                 \tag{3}
\]
an independent Bernoulli-$p$ set contains a member of the support with probability $>1-1/M$.

Here is a proof using the cover argument in [Cslib's Rao encoding step](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Foundations/Combinatorics/SetFamily/RaoEncodingStep.lean) and the product trick of [SpreadLemma](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Circuit/Monotone/RealWPluck/SpreadLemma.lean). Price a set $D$ at $r^{-|D|}$. For a family $\mathcal F$ let $c(\mathcal F)$ be the cheapest collection of sets such that every member of $\mathcal F$ includes one of them. The width of a family is its maximum set size. For a spread law on $\mathcal F$, a union bound gives $c\ge1$.

For arbitrary $\mathcal F$ of width $w$ show $c\le(5/4)\Pr[\text{hit}]$ with $1+\lfloor\log w\rfloor$ independent layers of density $p_0=4/r$, taking zero layers at width zero. The width-zero case and $p_0=1$ are immediate. After first layer $Y$ take the inclusion-minimal remainders $D$ among $F\setminus Y$. Every original set contains such a remainder. Cover remainders of size $> w/2$ individually. Write $Z=Y\cup D$ and fix a canonical $F_Z\in\mathcal F$ contained in $Z$. Then $D\subseteq F_Z$ by minimality, and $Y=Z\setminus D$. For each $Z$ the expected cost contribution is bounded by its Bernoulli probability times
\[
   \sum_{j>w/2}\binom wj ((1-p_0)/(r p_0))^j
        \le 2^{w-1}4^{-(\lfloor w/2\rfloor+1)}\le 1/4 .
\]
Only hitting $Z$ occur. Thus the expected large-remainder cost is at most one quarter of the first-layer hit probability. If $Y$ already hits, the small remainder family costs one. Otherwise apply induction to the small remainders, since a hit on them completes a hit on the original. Thus the expected covering cost is at most $5/4$ times the total hit probability, as required. The union density is at most the sum of layer densities.

Take $M$ independent copies of the law on disjoint grounds and unite their sets. This preserves spread, has width at most $wM$, and a hit requires hits in every copy. If the original hit probability is $u$, then $u^M\ge4/5$, forcing $u>1-1/M$. This handles repetitions directly. The source instead tags many copies of each index by private elements, which also works since each private request occurs at most once and the enlarged width is one higher.

**Conditioning device.** For indexed sets $S_i$, write $A_C=\{i\in A:C\subseteq S_i\}$. For nonempty $A$ maximize $r^{|C|}|A_C|$. The class is nonempty. Its residual sets $S_i\setminus C$ are $r$-spread by comparison with $C\cup D$ for $D$ disjoint from $C$. With a cap $a$ on core size, this works through $a-|C|$. If $S_i\subseteq B_i$ and the original $B_i$ are $Q$-spread through the core size on index set $I$, comparison with the empty core gives
\[
                      |A|/|I|\le(r/Q)^{|C|}.                   \tag{4}
\]

### 2.2 Reconstructing the table bound

Write $d(z)=2+\lfloor\log z\rfloor$ for $z>0$, $d(0)=2$. For $\ell\ge10$ the source uses
\[
 h_0=14+\lfloor\log\ell\rfloor,\quad
 v=3+\lceil\log(24\ell(h_0+\lfloor\log h_0\rfloor))\rceil,\quad
 Q=2^v,\quad D=2\ell,\quad m=Dv.
\]
Here $2\ell v\le Q\le8192\ell d(\ell)$, directly from $192\ell h_0\le Q\le768\ell h_0$ and $v\le 2h_0$. Use a field of size $Q$ (the distinct roots of $X^Q-X$ in a splitting field in characteristic two are closed under field operations). Accept a subset of the $mQ$ cells if it contains the evaluation graph of some degree $<D$ polynomial at $m$ fixed distinct points. The uniform polynomial graph $P$ is $Q$-spread through $D$. Inconsistent row requests are impossible and any $j\le D$ distinct evaluations have full rank by interpolation. Independent density $1/4$ noise is accepted with probability at most $Q^D 4^{-m}=Q^{-D}$. Replace accepted noise by the empty set.

For arity $b$ and integer $u\ge1$ assume
\[
                        8192u(\ell+b)\le\ell^2.                \tag{5}
\]
A width-$u$ value is a nondecreasing set function $f$ equal at every input to its value on some subset of size at most $u$. Put $\rho=1/8$, $R=1024vu$, $\delta=2^{-16vu}$. By (3), density $\rho$ hits an $R$-spread support of width up to $D$ except with probability $\le\delta$, since $D+1\le2^v$. A trigger $T$ at level $y$ with parameters $(j,e)$ means $f(T\cup Y)\ge y$ except with probability $\le e$ for $Y$ the union of $j$ independent density-$\rho$ layers.

Suppose $B_i$ are $Q_0$-spread through $a\le D$ and $KR\le Q_0$, $K\ge2$. Consider indices having a $(j,e)$ trigger $W_i\subseteq B_i$ of size at most $a$ for their own level $y_i$ but no $(j+1,e+\delta)$ trigger there of size $\le l$. If nonempty maximize on their $W_i$ at scale $R$. A fresh layer completes the maximizing core to some $W_i$ except with probability $\delta$. Choose that index **before** sampling the $j$ remaining layers. The core is thus a new trigger for the minimum level in its class. Consequently it has size $\ge l+1$, and (4) bounds the exceptional fraction by $K^{-l-1}$. For a width-$u$ child and $u\le a$, start from exact witnesses at $y_i=f(B_i)$. Summing tails gives mean shortest one-layer trigger size $\le1/(K-1)\le2/K$.

Take $K=\lfloor\ell/(1024u)\rfloor$. Equation (5) gives $K\ge8$, $2KR\le Q$, $2b\le K\ell$. For $g=F(f_1,\ldots,f_b)$ on width-$u$ children, consider polynomial graphs having no one-layer trigger of size $\le D$ for $g(P)$ at error $b\delta$. If there are any, maximize on them at scale $KR$, capped at $D$. A core of size at least $\ell$ costs at most $2^{-\ell}$ by (4). Otherwise residual graphs are $KR$-spread through $\ell$. The functions $f_j(C\cup\,\cdot\,)$ retain width $u$ by deleting the free core from each witness. Apply the mean estimate **inside this same class**. Some graph needs total trigger length at most $2b/K\le\ell$. Union the triggers with $C$, using one common random layer and the union bound. Monotonicity gives the forbidden trigger, a contradiction.

Apply the tail estimate again on all graphs to $g$ at $a=D$, $K=2$, $l=u$. Except on mass $\le2^{-\ell}+2^{-u-1}$ there is a size-$u$ or smaller two-layer trigger at error $(b+1)\delta$. For every small $T$ choose the greatest triggered level in the finite range of $g$, always including its minimum, and return the maximum of these labels over $T$ contained in the input. This has width $u$. On positives it undershoots with probability at most $2\cdot2^{-u}$. On raw noise it overshoots only if some fixed $T$ fails on $T$ union noise. The density $15/64$ of two layers is at most $1/4$, so the overshoot probability is at most
\[
            (2Q^2)^u(b+1)\delta\le2^{-u}
\]
by encoding small sets as padded lists and using (5). This union over sets is necessary even though a maximizing set can depend on the noise.

Induct in circuit order. Outside the respective unions of local errors, the approximations dominate true values on positives and are bounded above by true values on raw noise. Each gate costs once. For the final threshold choose exact small witnesses of accepting positives. If any exist, maximize on them at scale $R$. Their positive mass is at most $(R/Q)^{|C|}\le4^{-|C|}$. On noise the core already occurs with probability $4^{-|C|}$ and fails to complete with it present with probability at most $\delta$ (force the core, then use (3)). This bounds the approximated advantage by $\delta$. Including repair, every $s$-gate test has advantage at most $(3s+2)2^{-u}$, also after mixing. A pointwise gap $\ge1/3$ implies
\[
                       \ell^2<2^{15}d(s)(\ell+b),              \tag{6}
\]
since otherwise $u=4d(s)$ is legal and $2^u>9s+6$.

### 2.3 Checking the graph projection and constants

Extend a proposed table witness to a word on the whole field. Each point gets two independent parts with at most $r=2^{\lceil v/2\rceil}$ vertices each, labeled by the two halves of its proposed symbol. Their joining edge reads just the corresponding cell at tested points, and is constant one elsewhere. The following pairwise consistency test certifies polynomial evaluation with $J=Q(1+v^2+v^3)$ auxiliary parts of at most four vertices each.

On an additive subgroup $S$ of size $s'>1$, take nonzero $a\in S$ and $g(X)=X(X-a)$. Its image is an additive subgroup of size $s'/2$ by the kernel. Polynomials of degree $<d$ are exactly $U(g)+XV(g)$ with degree bounds $\lceil d/2\rceil,\lfloor d/2\rfloor$ because the displayed monomials in $g$ and $Xg^i$ have distinct consecutive leading degrees. Guess both subwords on the image as bits in $s'v$ parts. For each point and output bit check $u_j+\sum_i L_x(j,i)w_i$ against the parent bit, where $L_x$ represents multiplication by fixed $x$ over $\mathbb F_2$. Use $v$ parts carrying pairs (incoming parity, $w_i$). Edges test the initial $u_j$, the supplied $w_i$, and the outgoing parity against the next incoming parity or final bit. Every test is pairwise. Recurse on the two words. At size one require zero for bound zero and allow every constant otherwise, using one extra part. This proves both directions by induction. Each level costs $Q(v+v^2)$ parts and there are $v$ levels plus $Q$ terminal parts.

With all other interpart edges allowed and no intrapart edges, a clique of size the part count uses every part. The vertex count is at most $A=2Qr+4J\le8194Qr$, since $1+v^2+v^3\le2048r$ (check $1\le v\le12$, then increasing $v$ by two less than doubles the left side). Thus $A^2\le2\cdot8194^2 Q^3$. If $\lfloor N/2\rfloor\ge A$, join enough universal clique vertices to bring the part count to $\lceil N/2\rceil$ and pad by isolates. This preserves existence of a full transversal. Substitution uses only input bits and constants.

Set $a=d(s)$ and $\ell=2^{16}(a+\lfloor\sqrt{ba}\rfloor+1)$. Then $\ell\ge2^{16}a$, $\ell^2\ge2^{16}ba$, contradicting (6) if the projection fits. Also $\ell^2\le2^{36}a(a+b)$. Hence $N<3A$, giving $N^2<2^{72}(\ell d(N))^3$ for $\ell\le N$ by the alphabet estimate, and trivially for $\ell>N$. Squaring gives precisely
\[
                    N^4<2^{252}(a(a+b))^3d(N)^6.
\]
At $b=N$ the claimed $2^{\Omega(N^{1/3}/\log^2 N)}$ follows by bounding $a(a+N)$ by twice its larger summand. The finite inequality and the worst-case randomized quantifiers check out.

### 2.4 The decreasing gate and the failed transfer

[OneDrop.complements](https://github.com/mkanat/axioms/blob/bf5f42a4ae04d5fef274c297d2937bc1fc66809a/complexity/knowing/lean/Knowing/OneDrop.lean) and [BothSigns.simulate](https://github.com/mkanat/axioms/blob/bf5f42a4ae04d5fef274c297d2937bc1fc66809a/complexity/knowing/lean/Knowing/BothSigns.lean) use two monotone stages. On $m$ bits compute prefixes $a_i$ from zero, decrease once to $z=1-a_m$, then descend in $i$, returning $z+a_{i-1}$ and updating $z\gets z+x_i$. The invariant before step $i$ is $z=1-a_i$. These $3m$ additions (including the unused update) recover all complements with magnitude at most $m+1$. Swap a pair for NOT and use min/max in opposite orders for AND/OR, two more gates per non-NOT operation. On an increasing chain of length $m+1$ all decrease outputs must differ to supply all complements, since equal outputs leave the remaining signals ordered. With free precision and descriptions, even $(c,1-c)$ for an injective positive binary encoding $c$ forms an antichain, so an upward closure of chosen points stores any truth table. Allowing a single arbitrary real reversal in the interpolant can therefore destroy the whole method.

**Attack fails on the promise.** The split projection gives a coloring by the parts even on yes inputs. On no inputs it guarantees no transversal. It supplies no proof of a coloring with one fewer color. Already $C_5$ has no triangle and is not bipartite (alternating colors fail at the last edge). For the general half threshold $h\ge3$, join $K_{h-3}$ to $C_5$ and pad to $2h$ by isolates. Clique number is $h-1$ and chromatic number $h$. This refutes the general promise implication, without asserting these graphs occur in the projection. Supplying all no-instances as a giant axiom list would change the proof problem. We rebuild the bound on certified negatives.

## 3. Loops 2–3 · A coloring argument for large real gates

**Loop 2, failed model.** With positive inputs uniform cliques and negative inputs complete multipartite graphs, treating edges as product bits would be invalid. For instance, with two colors every triangle loses an edge. Even conditioning a vertex set to have distinct colors changes the distribution. We use independent **vertex colors**, and a product estimate only after assigning colors to witnesses.

### 3.1 From spread sets to partial color assignments

Let $n$ be the unpadded vertex count, $t\ge2$ an integer, $q=4t$, $k=q+1\le n$. Write $K$ for a uniform $k$-set, identified with the graph having exactly the edges inside $K$. Let $\chi$ color the $n$ vertices independently uniformly in $[q]$, giving graph $G_\chi$ of all differently colored pairs. Use $E_C$ for the event of distinct colors on $C$ (rainbow). Set
\[
   d=\lceil\log n\rceil,\quad \delta=2^{-16td},\quad R=256td,
   \quad r=n/(2k).
\]
We require $2\le b\le n^2$ and
\[
                  r\ge 4R\max(1,\sqrt{b/t}).                   \tag{7}
\]
In particular a uniform $K$ is $2r$-spread since its inclusion probabilities are falling factorial ratios.

**Color lemma.** Fix colors on some vertices. Suppose remaining sets $S$ have size at most $k$ and an $R$-spread law. For each sample, attach random allowed labels to its vertices so that any $j$ prescribed distinct vertices in it take any prescribed colors with conditional probability at most $(2/q)^j$. Then, except with probability $\delta$, independent uniform colors on the unfixed vertices agree with some labeled set in the support.

Indeed the law of sets of vertex-color pairs is $(Rq/2)$-spread, since contradictory requests are impossible. At cell density $1/q$ condition (3) holds with $M=1/\delta$ since $R/2\ge4(1+\lfloor\log(kM)\rfloor)$. Change one vertex block at a time from independent cells to one uniformly chosen color. Fix all other blocks. If success is not already forced by a witness omitting the block, success requires one of some $j$ colors to be present. Its probability under independent cells is at most $j/q$ by the union bound, exactly $j/q$ under one color. No witness uses two colors of the block. Integrating and iterating proves the lemma.

We use this in two ways.

* To make a set of at most $t$ vertices rainbow outside at most $t$ fixed forbidden colors, label by a uniform injection from the remaining palette. Every successive choice has at least $q/2$ possibilities.
* For a set of size up to $k$, **mark** at most $t$ of its vertices. Give the marks distinct colors outside a forbidden palette of size at most $t$. Give all unmarked vertices independent colors outside that same forbidden palette, allowing repetitions with marks. Any specified subassignment has the required bound, including when different indices mark different vertices of the same set. Only the marks and the forbidden colors have to be mutually distinct.

### 3.2 Weighted witnesses and the cost of one input

A list of real weights $v_T$ on vertex subsets of size at most $t$, including the empty set, represents two values
\[
       P(K)=\max_{T\subseteq K}v_T,\qquad
       B(\chi)=\max_{T:E_T}v_T.
\]
Only listed sets participate. An edge is exact using its pair with weight one and the empty set with weight zero. Constants use just the empty set. These abstract values need only be defined on the two distributions.

Fix $C$ of size $\le t$ and an indexed family of $K_i\supseteq C$ with $K_i\setminus C$ $r$-spread. For a child list define $l_i$ as the minimum $|T|$ for $T\subseteq K_i\setminus C$, $|T|\le t$, with
\[
                \Pr[B(\chi)<P(K_i)\mid E_{C\cup T}]\le\delta.  \tag{8}
\]
A maximizing witness with $C$ deleted always qualifies. For $1\le j\le t$,
\[
                       \Pr_i[l_i\ge j]\le (R/r)^j.             \tag{9}
\]
To see this, among indices with $l_i\ge j$ take the maximizing witnesses minus $C$, and maximize at scale $R$ as in (4) with core $D$. If $|D|<j$, condition on any rainbow colors on $C\cup D$. There are at most $t-|D|$ residual vertices per witness. Label them injectively avoiding $C\cup D$. Even the last step has at least $q-|C|-t+1\ge q/2$ choices. The color lemma therefore completes some witness except with probability $\delta$. Its weight is at least the minimum $P(K_i)$ in this class. This proves (8) for that minimum index at $T=D$, a contradiction. Thus $|D|\ge j$ and (4) proves (9). This argument charges all levels, ties included, by one tail.

**Loop 3, failed budget and repair.** Summing the mean lengths from (9) would cost order $bR/r$. This wastes a factor $r/R$. Every request of length one is satisfied as soon as that vertex avoids the colors of $C$, even if many such vertices get the same color. Requiring the entire union to be rainbow could be impossible since $k>q$. Charge only the requests of length two or greater. For $x=R/r\le1/4$,
\[
        \mathbf E[l_i\,{\bf1}_{l_i\ge2}]
             \le 2x^2+\sum_{j\ge3}x^j\le 4x^2.                \tag{10}
\]

### 3.3 Replacing a gate

For a nondecreasing gate $F$ on at most $b$ child lists put $g(K)=F(P_1(K),\ldots)$ and $h(\chi)=F(B_1(\chi),\ldots)$. For every $|C|\le t$ set $v_C$ equal to the greatest level in the union of these two finite ranges satisfying
\[
                  \Pr[h<v_C\mid E_C]\le \eta,\qquad
                  \eta=\delta(1+b(n+1)^t).
\]
The minimum always works. Use these labels for the new list $P',B'$. A union bound over the at most $(n+1)^t$ possible $C$ gives
\[
           \Pr[B'>h]\le(n+1)^t\eta\le 2^{-t}.                  \tag{11}
\]
For the last estimate use $n+1\le2^{2d}$ and $b\le2^{2d}$.

Let $A$ be the exceptional $K$ with $P'(K)<g(K)$. If nonempty, maximize $r^{|C|}|A_C|$ over **all** cores of the $K$ in $A$. If $|C|>t$, (4) gives $\Pr[A]\le2^{-t-1}$. Otherwise the residual sets in $A_C$ are $r$-spread. For every child and index choose a shortest $T$ in (8). By (7) and (10) the mean total length charged across children is $\le4b(R/r)^2\le t/4$. Retain indices with total charged length at most $t$. At least half remain, by Markov. Their residual sets are $(r/2)$-spread, since doubling a nonempty request probability can be absorbed by halving the scale. Mark each retained index's union of charged requests. There are at most $t$ marks.

Condition on $E_C$. By the second use of the color lemma, since $r/2\ge R$, with failure probability $\le\delta$ there is a retained $K$ for which **every** chosen $C\cup T$ is rainbow. This also handles overlapping requests, zero lengths and singleton requests on marked vertices. The witness index may depend on the colors. To justify using (8), for every child and every fixed $T$ among these choices take the **largest** level of that child requested with this $T$. The probability, conditional on $E_C$, of $E_{C\cup T}$ and failure at that level is $\le\delta$ by (8) and event nesting. Union over children and distinct $T$ values. This costs at most $b(n+1)^t\delta$.

Consequently $h(\chi)$ reaches at least the minimum $g(K)$ of the retained class with conditional failure $\le\eta$. That minimum belongs to the range used for $v_C$. At a minimizing index we have $P'(K)\ge v_C\ge g(K)$, impossible. This proves $\Pr[P'<g]\le2^{-t-1}$.

### 3.4 Final test and padding

For a list and threshold, select maximizing witnesses of all accepting $K$. If any exist, maximize on them at scale $R$. By (4) positive acceptance is at most $(R/(2r))^{|C|}\le2^{-|C|}$. Yet $\Pr[E_C]\ge2^{-|C|}$ since $|C|\le t$. Given $E_C$, the injection version of the color lemma completes a selected witness with failure at most $\delta$. The list's acceptance advantage is thus at most $\delta$. Induction in gate order, as in §2, gives for each circuit
\[
 \Pr_K[\mathrm{accept}]-\Pr_\chi[\mathrm{accept}]
                  \le 2s\,2^{-t}+\delta.                       \tag{12}
\]
No independence of gates or of child errors was used. This also holds after taking a mixture. At advantage $1/3$, $s\ge 2^t/8$ under these parameters.

For $N$ vertices take $n=\lfloor N/2\rfloor$, join a clique of size $h-k$ completely to the $n$ vertices and add isolates up to $N$. Positives now have an $h$-clique. Negatives use $q+(h-k)=h-1$ colors. These are constant or single-edge substitutions. Choose
\[
        t=\left\lfloor c\min\{\sqrt{n/d},(n^2/(bd^2))^{1/3}\}\right\rfloor
\]
with a sufficiently small absolute $c>0$. Indeed $2k\le10t$, so $n\ge10240d\max(t^2,\sqrt b\,t^{3/2})$ suffices for (7). When $t<2$ or $b>n^2$ the right side of (1) is bounded and the result is immediate. Otherwise (12) proves (1). This strengthens the fan-in-$N$ application of §2 while supplying the negative witnesses missing there. The two exponents for small arity concern different promises.

## 4. Loop 4 · What transfers to semantic CP

A $b$-premise semantic inference between linear inequalities means that **every Boolean assignment** satisfying those premises satisfies the conclusion. This allows arbitrary DAG reuse and does not require an efficient way to verify the inference. There is no real oracle in this definition. The real gate appears in the simulation. Allowing all axioms as premises at once would refute any unsatisfiable instance in one step. Neither a strict hierarchy between consecutive arities nor a bound with unlimited arity follows here.

Use Boolean variables $x_{ij}$ for edges, $y_i$ for membership and $z_{ia}$ for a color, $1\le a<h$. Use the box bounds and
\[
 \sum_i y_i\ge h,\quad x_{ij}-y_i-y_j\ge-1,\qquad
 \sum_a z_{ia}\ge1,\quad -x_{ij}-z_{ia}-z_{ja}\ge-2.
\]
Pairs use $i<j$, and the last constraint is for every color. Members form a clique, and choosing any supplied color for each vertex gives a proper coloring, impossible together. This is a polynomial-size list of integer inequalities. One can instead use the usual position clauses requiring each of $h$ positions to choose a vertex, forbidding one vertex at two positions, and demanding each chosen pair have its edge, with the same color clauses. The argument below uses one chosen vertex per position then.

For each positive graph $P$ take a fixed clique witness $y(P)$. For each negative $B$ fix a coloring witness $z(B)$. Consider the **crossed Boolean assignment** $(x,y,z)=(B,y(P),z(B))$. An axiom can fail only at a clique edge clause and then $P_{ij}=1>B_{ij}=0$ at that clause's own edge. This is an edge-search game, even though $x$ itself is assigned entirely by the negative side.

For an atom $A$ written $u(y)+v(x,z)\ge c$ with integer coefficients, define
\[
        \alpha_A(P)=u(y(P)),\qquad \beta_A(B)=c-1-v(B,z(B)).
\]
Falsity is $\alpha_A(P)\le\beta_A(B)$. For real coefficients one can use the strict comparison $u(y(P))<c-v(B,z(B))$ and rank the two finite sets of values together, placing right endpoints before left endpoints at ties to get the same weak integer convention. No bounds on coefficients are needed for semantic lines.

**Triangle simulation.** Represent falsity by $p_A(P)>q_A(B)$ with $p_A=-\alpha_A$, $q_A=-\beta_A-1$. Produce one real signal $f_A$ with
\[
                f_A(P)\ge p_A(P),\qquad f_A(B)\le q_A(B).      \tag{13}
\]
For a leaf, use a unary nondecreasing function of its edge bit. When $P_{ij}\le B_{ij}$ we necessarily have $p_A(P)\le q_A(B)$. Thus take the maximum $p_A(P)$ over positive rows whose bit is at most the input, with a default below every endpoint. An always true axiom can use a constant.

For a derived line take the maximum $p_A(P)$ over positive rows for which the vector of premise lower labels is at most the gate's input vector, again with a low default. This gate is nondecreasing on the entire real domain. On $P$ that row qualifies. On $B$ every qualifying row has all premise lower labels at most their respective upper labels on $B$. Thus all premises hold on the crossed assignment and soundness gives $p_A(P)\le q_A(B)$. This is exactly coverage of a conclusion triangle by premise triangles, without any requirement to decide which premise fails using the shared edge bits. The contradiction $0\ge1$ has lower label zero and upper label $-1$. Threshold at zero.

Each line costs at most one gate. This proves (1) for semantic CP, at arbitrary rank in the sense of proof depth. If there are polynomially many lines, (1) implies the stated necessary fan-in. The same reasoning works for any system whose falsification sets at the chosen crossing are single triangles and whose steps have the cover property. For a disjunction the falsification set is instead an **intersection** of triangles.

## 5. Loop 5 · Slabs, trees and DAGs

### 5.1 Two incorrect shortcuts

The decision $[x_1-x_2\ge1]$ falls from one to zero between $10$ and $11$. Reversing the orientation fails between $00$ and $10$. Even $[x_1\ge1]$ has a decreasing opposite branch. Sending these two indicators through the circuit in §3 is invalid. On a crossed assignment, however, each branch separately is a triangle with its own ordering. A problem arises when one must keep several simultaneous requirements at a join.

For example let $a(P),b(B)$ be integer codes. Falsity of
\[
                  (a-b\ge 1)\ \vee\ (b-a\ge1)
\]
is equality. On matching distinct codes it is the identity matrix. A triangle contained in it covers at most one diagonal entry, since the row neighborhoods of a triangle are nested. Hence an exact union requires as many triangles as codes. This is possible even with coefficients of polynomial **bit length** on the game above. In the unpadded selector version let $a=\sum_i2^iy_i$ and $b=\sum_i2^iz_{i1}$. For each $K$ color its vertices 1 and all others 2. In this example choose those particular witnesses on the negative side. The smaller color class determines $K$ since (7) gives $k<n/2$. There are $\binom nk$ distinct matching codes. With padding restrict the sums to the original vertices and extend the two colors to a valid negative test by giving the added clique its own colors. Even weakening a clique edge axiom by these two disjuncts retains a diagonal of size $\binom{n-2}{k-2}$ on sets containing the two endpoints. The axiom is false everywhere in that submatrix. This is a local obstruction. Short refutations might avoid that line altogether.

### 5.2 A finite monotone search lemma

We give the version of Gläser–Pfetsch search needed below. Consider a monotone real circuit with Boolean answer $D(z,i)$ on finite wire alphabets, nondecreasing in inputs including the integer index $i=1,\ldots,m$. We can output the **negative** of the least accepted index, using $m+1$ for no success, by $O(\log(m+1))$ copies of the circuit with constant overhead per gate and per copy. The new arity is at most the larger of the original arity and two. The other inputs $z$ can themselves include parameters.

Indeed search for the greatest $j\in[0,m]$ with $D(z,m+1-j)=1$, making $0$ automatically successful and larger out-of-range trials unsuccessful. Use descending powers of two $e$ starting at $2^{\lfloor\log m\rfloor}$. At a step the current $j$ is divisible by $2e$. Test $j+e$ and keep the trial if successful, so the output is the best prefix by the usual binary expansion. The test argument decreases with $j$. To implement it, tag that argument with $j$ and pass the tag through every descendant. Encode pairs (tag, local value) in increasing lexicographic order by real ranks. When two tagged inputs meet, specify the gate only on matching tags. Comparable legal tuples either increase the tag, which dominates all payloads, or keep it fixed, in which case the old monotonicity applies. The input encoding of the trial is also ordered by tag. Decode at the output by returning $j$ or $j+e$ as appropriate, including the out-of-range convention. This is ordered because distinct legal tags are separated by at least $2e$. If the output ignores the trial, combine it with $j$ at a binary gate. Every finite order-preserving table extends by maximum over lower specified tuples with a low default. Finally subtract $m+1$. A constant circuit or a single wire also satisfies the cost bound. No actual decreasing operation on an untagged real was used.

### 5.3 A circuit with a threshold for each disjunct

Consider syntactic $R(\mathrm{CP})$ in the form of Beame et al. §5.1. Allow weakening, deletion of a false constant disjunct, complementary axioms, division, binary positive integer linear combinations and complementary cuts on distinguished atoms with the remaining context retained. Contexts may be united, and duplicate atoms identified. Use integer atoms throughout this mixed system. Allow in addition arbitrary sound $b$-premise steps **between unit lines**. Treat a contradiction as the empty disjunction or $0\ge1$. We count uses with multiplicity.

For a disjunction $U$ make a Boolean-valued monotone circuit $D_U(G,\lambda)$ where $G$ is a graph and there is an integer parameter per atom. It must satisfy
\[
 \begin{array}{ll}
 D_U(P,\lambda)=1 &\text{if }\alpha_U(P)\le\lambda,\\
 D_U(B,\lambda)=0 &\text{if }\lambda\le\beta_U(B).
 \end{array}                                                     \tag{14}
\]
All vector inequalities are coordinatewise. The inputs can be kept finite. For each parameter clamp below the smallest and above the largest of its left and right values to those endpoints. Clamping preserves the two implications. Internal arithmetic can be performed on the pre-clamp values before feeding a child. Arbitrary integer precision at an atom gives no extra search cost.

For an input axiom, (14) is realized by the upward closure of pairs $(P_{ij},\alpha_A(P))$ using the leaf property of §4, or just the parameter for a universally true atom. For a complementary axiom the two left contributions sum to zero and the two right bounds sum to $-1$. Test whether the parameter sum is nonnegative. Weakening drops the extra parameter when querying the premise. A deleted $0\ge c$, $c>0$, is assigned parameter zero. Division by $d>0$ of coefficients divisible by $d$, rounding the right-hand side up, gives $\alpha'=\alpha/d$, $\beta'=\lfloor\beta/d\rfloor$. Feed $d\lambda'$ to the premise. Repeated occurrences of a context atom can all use its same parameter.

For a combination of two atoms with positive integer multipliers $u,v$, let $\lambda$ be the parameter for the resulting sum atom. Then
\[
              \alpha'=u\alpha_1+v\alpha_2,\qquad
              \beta'=u\beta_1+v\beta_2+u+v-1.
\]
With inherited contexts suppressed, the needed predicate is
\[
 \exists a\in \{\alpha_1(P):P\text{ positive}\}\quad
       D_1(G,a)\ \land\ D_2(G,\lfloor(\lambda-ua)/v\rfloor).    \tag{15}
\]
On a required positive row take $a=\alpha_1(P)$. On a required negative column, if $a\le\beta_1$ the first predicate is zero. Otherwise $a\ge\beta_1+1$ and the second argument is at most $\beta_2$, making the second predicate zero. For complementary cut take $u=v=1,\lambda=0$, since the two left sides sum to zero and the two right bounds sum to $-1$. This also derives (15) for the cut. Contexts in each premise are subsets of the retained ones, which justifies the suppressed conditions.

Choose the smaller private subtree first, exchanging the two operands if necessary. Search its sorted left values for the least success. Because the second test becomes easier as $a$ decreases, this suffices. From the negative index obtain $-ua$ by monotone lookup and combine it with $\lambda$ by addition and floor division. A separate monotone flag excludes the sentinel case (assign the sentinel the largest candidate for the lookup). Thus only the smaller subtree incurs a logarithmic replication factor. This last choice matters on unbalanced trees.

### 5.4 Storing a line used more than once

Cut the proof at all reused lines, all unit lines and the root, leaving private trees with earlier outputs as external inputs. For each cut line $U$, partition the vectors $\alpha_U(P)$ into at most $H$ chains, using one for a unit line or the empty line. The partition may be nonuniform. Write the distinct vectors of each chain in increasing order $a_1,\ldots,a_m$. Store **one real per chain**, the negative of the first index where $D_U(G,a_i)=1$, or $-(m+1)$ if none. The search lemma works with the vector parameter, since each coordinate is a monotone lookup from the scalar index.

For a subsequent occurrence and supplied $\lambda$, compute the last index $j$ with $a_j\le\lambda$, using zero if absent. Take the minimum of the last indices for the individual coordinates, by binary minima (use $m$ for an empty vector). Test whether the stored value plus $j$ is nonnegative. OR over chains. On a required positive row the chain containing $\alpha_U(P)$ succeeds. On a required negative column every $a_i\le\lambda$ forces failure by (14). This proves the invariant for any number of uses. In particular a width-$w$ line needs at most $(2hW+1)^{w-1}$ chains if all but one atom have integer clique-witness coefficients bounded by $W$, by fixing those $w-1$ sums on a witness with $h$ ones. Bounds on the graph and coloring coefficients are unnecessary.

For a unit line reuse the stored value to output the negative of the first successful left contribution, with a sentinel selected below all $-\beta_A(B)-1$ and all $-\alpha_A(P)$. This gives (13) by integrality. Conversely from (13) output the predicate $[f_A(G)+\lambda\ge0]$ to obtain (14). Hence the unit semantic steps are exactly the gates in §4, with no tree replication of earlier subproofs. The empty conclusion gives the separating circuit immediately.

**Accounting.** There are at most $2^N$ distinct positive selector witnesses, so every search uses $O(N+1)$ rounds. For position clauses use a canonical ordering of the clique, with the same bound. A component of written size $l$ has local lookup, reconstruction and arithmetic cost polynomial in $L$ times $H+1$ before copying. A wire's contribution is replicated by a factor $O(N+1)$ only on smaller-child edges, at most $\lfloor\log l\rfloor$ such edges on its path in the original private tree (measure subtree size before copying). Constructing all output summaries adds one factor $O((N+1)H)$ per component. These last factors **add** across components after charging each component's own gates, since copies of queries read stored wires as external inputs. Thus total size is bounded by
\[
      (H+1)^2 (L+2)^{O(1)} (C(N+1))^{1+\log(L+2)}
\]
for an absolute $C$. All extra gates are at most binary. Comparing with (1) proves (2), after changing absolute constants. In particular even if each reused disjunction has one unrestricted atom and polynomially weighted other left contributions, width $o(t/\log N)$ at those lines precludes polynomial size when $t/\log^2 N\to\infty$. Indeed $\log H=o(t)$ and for polynomial $L$ the other term in (2) is $O(\log^2 N)$. For example at $b=N$ this applies to width $o(N^{1/3}/\log^{5/3}N)$ under the stated weight restriction.

One can unfold selected joins before applying the bound. If the product of the use counts of unfolded lines along any path is $\le D$, the unfolded length is at most $DL$. Starting at a copied node and following its uses toward the root branches only at unfolded lines until the first stored boundary, so the number of copies is at most that maximum path product. Apply (2) with this length.

### 5.5 Ordinary SP and the remaining boundary

For completeness convert an SP tree on these inequalities to tree $R(\mathrm{CP})$. At a leaf its path inequalities and axioms have a nonnegative integral combination giving $0\ge c$ with $c>0$. To see existence, eliminate one real variable at a time, keeping zero-coefficient rows and adding positive integral multiples of each lower/upper pair to cancel the variable. These comparisons exactly express extendibility, also when one side is missing. At zero variables infeasibility leaves a false constant, and tracing back gives the multipliers. Use the resulting flattened combination once per row with nonzero multiplier (a single false constant can be used directly). Weaken all rows by the disjunction of the complements of the path inequalities. For path rows use the complementary axiom and weakening instead. Combine, then delete the false constant. At a parent cut on the split to obtain the analogous clause for the shorter path. The root is empty. The number of occurrences is polynomial in the tree size and input size, regardless of multiplier magnitudes. Equivalently for the search accounting one can count occurrences alone, as no step reads coefficient bits in the real-gate model. Hence the binary case of (2) gives ordinary SP size $2^{\Omega(\sqrt{N/\log N}/\log N)}$ on the displayed family. In applying (2), the extra polynomial in the instance size costs $O(\log^2 N)$ in its left side, which is absorbed by the displayed scale. This is consistent with the existing unrestricted tree result.

At the equality example in §5.1 the left vectors $(a,-a)$ form an antichain. The same holds with the weakened edge atom on the indicated restriction. Thus neither storing exact triangle pieces nor storing the above threshold chains ensures polynomial cost at an unrestricted join. A decrease on the whole real range would be far too strong by §2.4. A method that transmits less information across joins could still exist. No unrestricted DAG $R(\mathrm{CP})$ size bound, coefficient-independent fixed-width-two DAG bound, polynomial interpolation for all SP, or separation of NP from coNP is claimed.

## 6. Reproduction and limits of the probe

From the directory of this report I get identical output, ending in `PASS seam 42N`, from

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -W error -B probe_seam42n.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -W error -B -O probe_seam42n.py)
```

The probe uses explicit exceptions and exact integer or rational arithmetic. It checks a large legal parameter choice, the field split, repeated sets, reversal, a block-by-block replacement, marked assignments and adaptive threshold failures. At relaxed small parameters it records both directions of gate error. It enumerates a crossed game, two LP leaf certificates, a 70-entry diagonal, the signed search recurrence, division and 6,400 queries to shared summaries. These finite checks cannot certify the asymptotic estimates or rule out other encodings of DAG joins.
