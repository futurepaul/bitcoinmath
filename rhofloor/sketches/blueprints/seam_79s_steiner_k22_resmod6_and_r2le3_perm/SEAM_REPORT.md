# Seam 79S · Exact terminal networks and permanent ranks

**Results.** Exact networks can require $\Theta(b(fg)^2)$ edges on cheap DAGs. This persists up to a logarithm for every good sample on a second family. Over $\mathbb F_3$ the three-base permanent conclusion holds in every dimension at $\min r_2\le3$. Mixed second derivatives and disjoint inverse columns give two new exponential estimates. A scalar relaxation incorporating even the exact quotient profile has optimal uniform exponential base $\varphi$. The carry verdict is **SPLIT PORT**.

## Loop 1 · A · A sharp obstruction to arbitrary Steiner networks

In a finite DAG of indegree at most two let $A_v$ be its set of names, $M_v=\bigcup_{u\to v}(A_u\setminus A_v)$. For a sample $P$, terminals $T$ have $M_v\cap P\ne\varnothing$ and poor vertices have $A_v\cap P=\varnothing$. The compressed relation consists of positive-length directed paths between terminals with terminal-free interiors. An exact network realizes this relation by reachability through auxiliary vertices, with no internal terminals on the witnessing paths. For a bipartite subrelation on specified disjoint inputs and outputs we can retain just edges starting at those inputs, ending at those outputs or internal to the auxiliary vertices, disallow incoming edges to inputs and outgoing edges from outputs, and prune unused edges.

Use $\ell=\log_2 b$, $g=\log_2(2\ell)$, $N=b^2f$, $\lambda=\lfloor b/36\rfloor$, $K=\lfloor b/9216\rfloor$, $\theta=\lambda+256K$, $p=144g/b$. The frozen tests here are width $>b/8$, edge loss $\le256$, $|M_v|\le512$, name frequency $\le32bf$ and terminal frequency $\le c=\lfloor32|T|/b\rfloor$ (all names live). The sample count tests are
$$|T|\le3N\cdot512p,\quad |\mathrm{poor}|\le3N(1-p)^{2\theta+1},\quad
K|C|\le3N\cdot512\cdot64bf\,p(1-p)^{\lambda+1}.$$
Confinement means that from a terminal, following edges avoiding $T\cup C$ after the start and taking one final edge loses at most $\theta$ start names. These are the counting hypotheses used here. Price $>b/4$ is a separate game hypothesis.

**Theorem 1.** Infinitely many frozen instances with a sample satisfying all these tests require exactly $\Theta(b(fg)^2)$ network edges, allowing arbitrary depth and fan-in. They have black pebbling price $O(1+\log(fg))$.

*Proof.* For each sufficiently large prime $q$ put $h=q+1$, $v=q^2+q+1$, $b=9216h\,2^{h^2}$, $f=\lceil h/g\rceil$. Thus $h\le fg<h+g$, $g=O(\log h)$. Use $b/h$ disjoint copies of the following incidence graph. The points are the pairs over the field modulo $q$ and one infinity point per slope including vertical. Each affine line is completed with its slope point, and one line contains all infinity points. There are $v$ points and $v$ lines, each incident with $h$ of the other kind. Distinct lines meet once by solving the two affine equations for different slopes, using the common infinity point for parallels, or taking the unique infinity point of a completed line. In particular there is no $K_{2,2}$.

Each point $i$ has a private source feeding its upper terminal. Give each line a fresh balanced binary merge tree with its incident upper terminals as leaves, then one child of the root as lower terminal. A copy uses $(h+2)v$ vertices. Pad each copy to $hbf$ vertices by isolates in $h$ groups of at most $bf$ each. All name pools are private to a copy. For each point use a disjoint core $D_i$ of $b/4$ names with marker $z_i$, plus fresh $s_i,t_i$. The source carries $D_i\cup\{s_i\}$ and the upper terminal $D_i\cup\{t_i\}$. Each internal tree vertex carries the union of the upper labels below it (on its input side) plus a common fresh $s$. The lower terminal drops $s$. Each isolate group has a fresh $b/4$-core with marker. Sample all markers, all $s_i$ and $s$.

Exactly the asserted terminals lose one sampled name, all other losses are empty. Poor and $C$ are empty, even loss along any path is at most two. Each nonpadding name occurs at most $(h+2)v<bf$ times and on at most $h+1$ terminals. Here $|T|=2bv/h\le2bh$, $c=\lfloor64v/h\rfloor\ge h+1$, so the tests hold. Sampling markers alone also works with no terminals.

For any exact network for these incidences, write $I(x),O(x)$ for the inputs reaching $x$ and the outputs reachable from $x$, allowing zero steps. Their product is a rectangle in the relation. On any witnessing path the first vertex with $|I|\ge2$ exists since outputs have degree $h$. Its predecessor has one input and this vertex has one output by the forbidden rectangle. The crossing edge therefore witnesses only one pair. This injects incidences into edges. Direct edges attain $bvh/h=bv$.

A black pebble may be put on a vertex when all its parents are pebbled, and erased freely. Price is the maximum over individual targets of minimum peak space starting empty. An input costs at most two. Computing the two subtrees sequentially, retaining the first result and clearing other temporaries, gives peak at most $\max(3,1+P_{j-1})$ at height $j$ from a bound $P_{j-1}$ at height $j-1$. Rounding halves gives height $\lceil\log_2 h\rceil$. The last child needs only its root. This proves the price bound. $\square$

A single merge and fan-out for a complete $h$ by $h$ relation instead gives $2h$ edges through one auxiliary vertex. Its fan-in $h$ need not be paid in the original DAG, where a binary tree admits the schedule above.

## Loop 2 · A · Choosing the sample cannot always remove the obstruction

**Theorem 2.** For all sufficiently large multiples $b$ of $9216$ and integers $h=f$ tending to infinity with $h\le\ell$, there are frozen DAGs with a good sample. For **every** sample satisfying just the poor count, even after buying up to $b/8$ names (deleting their carriers) and deleting up to $b/8$ additional vertices, the surviving fixed terminals require $\Omega(bh^2/\log h)$ exact network edges. Price is $O(1+\log h)$. The assertion concerns those deletions only. It gives no guarantee under further loss of liveness or visitation in a proof game.

*Proof.* There is a relation $D$ on $h+h$ ports with every output degree between $2$ and $h$ and network size $\Omega(h^2/\log h)$. Indeed there are $(2^h-h-1)^h\ge2^{h(h-1)}$ choices. With at most $m=\lfloor h^2/(32\log_2 h)\rfloor$ edges at most $2m$ auxiliary vertices matter, so the number of encodings is at most $(m+1)(2h+2m)^{2m}$, strictly smaller for large $h$ by taking binary logs. Take the lexicographically first missing relation.

Use $b$ copies with disjoint name pools. In each put $L=b/6$ and take three disjoint ordered sets $U,V,Z$ of size $L$. Each of $h$ inputs starts with a chain of $L$ vertices labelled $U$, then $L$ vertices replacing the names of $U$ by those of $V$ one at a time in order, then $L$ vertices labelled $V$. For each output merge its specified last input vertices by its own balanced tree with internal labels $V$. From its root run $L$ more vertices replacing $V$ by $Z$ in order. This costs at most $4Lh+h(h-1)\le bh$ vertices per copy. Pad to $bh$ with isolates labelled $V$. Width is $L$, loss at most one, frequency at most $bh$. The chain price is two and the tree argument in Theorem 1 applies, since advancing along a chain costs at most one additional pebble beside its current vertex.

For existence, in each copy sample the first, last and all indices $1+j\lfloor b/40\rfloor\le L$ ($j\ge0$) of both $U,V$, and the first of $Z$. Then each run has the same bounded number $a$ of samples, at most nine, gaps $\le\lfloor b/40\rfloor$, and consecutive runs meet through unchanged $V$. This gives confinement with $C=\varnothing$, $|T|=2abh$, $c=64ah$ and all tests. Each intermediate label contains a sampled name, since the new run introduces its first name immediately.

For any allowed sample, missing either $U$ or $V$ costs at least $Lh$ poor vertices per affected copy. Their number is at most $18b(1-p)^{2\theta+1}=o(b)$ since $p(2\theta+1)\to\infty$. Purchases and deletions touch at most $b/4$ other copies. In every untouched good copy take the **last** terminal on each input replacement and the **first** on each output replacement. They exist by the two hits. No intervening merge loses any name. The resulting subrelation is exactly $D$. In the restricted network no used auxiliary vertex can serve paths of two copies, since splicing would give a forbidden cross-copy pair. Costs add. $\square$

In particular for $h$ a fixed positive power of $\ell$ up to $\ell$, this defeats $O(b f^{2-\eta}g^C)$ edge counts for any fixed $\eta>0,C\ge0$. Neither theorem obstructs a price estimate exploiting recomputation, or an argument using the high-price hypothesis. In particular, the $m/\ell$ term of a price estimate using $m$ network edges can still cost order $b(fg)^2/\ell$ on Theorem 1. No improvement to the unrestricted syntactic $\mathrm{Res}(\mathrm{MOD}_6)$ bound is proved here.

## Loop 3 · B · Three bases at minimum defect at most three

Work over $F=\mathbb F_3$. In $A=F[x_1,\ldots,x_d]/(x_i^2)$ write $x_I=\prod_{i\in I}x_i$. Put $y=R^\top x$, $B=R^{-1}$, $P_k(R)=\langle y_I:|I|=k\rangle\subset A_k$, $p_k=\dim P_k(R)$, $Q(R)=A/(y_i^2)$, and $r_2(R)=\dim\langle y_i^2\rangle$. Matrices $R,S$ are invertible. Pairing $A_k,A_{d-k}$ by the coefficient of $x_{[d]}$ is perfect by complementation. Its matrix on products from $R,S$ is $\mathcal B_k$, with entries the permanents using $k$ distinct columns of $R$ and $d-k$ distinct columns of $S$, by expansion. Endpoints are allowed. The three-base normalization takes the first basis as coordinates and uses the other two as $R,S$.

**Theorem 3.** For all $d\ge1$, $\min(r_2(R),r_2(S))\le3$ implies $\sum_{k=0}^d\operatorname{rk}\mathcal B_k\ge1$.

*Proof.* Exchange the arms so $r_2(R)\le3$. A coordinate column of $R$ can be selected and its row and column removed. Project $S$ away from this row and take any basis of the image from its columns. The remaining $R$ is invertible by expansion, and the new defect cannot increase by projection. A success lifts by multiplying by the selected coordinate column. Repeat, with the empty product a success in dimension zero. Below, $d$ means the remaining dimension with no coordinate column of $R$.

**Reduction.** The kernel of $\lambda\mapsto\sum_a\lambda_a y_a^2$ in $A$ consists of $\lambda$ for which $R\operatorname{diag}(\lambda)R^\top=\operatorname{diag}(\mu)$, since off-diagonal coefficients are doubled. It has dimension $\delta=d-r_2$. For every such pair,
$$R_{ia}\lambda_a=\mu_i B_{ai}.$$
The columns in the support $J$ of $\lambda$ span exactly the coordinate space on the support $I$ of $\mu$ by taking images. In particular $|I|=|J|$. Split the nonzero entries on $I\times J$ into connected components of the row-column bipartite graph. Each gives a square invertible subblock since the whole block is invertible. Restricting the pair to any component still solves the diagonal equation, by the displayed identity and vanishing of $B_{ai}$ for $i\in I,a\notin J$. For any other solution its ratios $\lambda'_a/\lambda_a=\mu'_i/\mu_i$ agree across each edge, so subtracting the component solutions with these ratios clears all these positions. Repeating on the remaining kernel gives exactly $\delta$ disjoint blocks with column supports confined to their own rows. The $t$ other columns may have entries anywhere. With block sizes $s_i$,
$$d=t+\sum_i s_i,\qquad r_2=t+\sum_i(s_i-1).$$
Every $s_i\ge2$.

**Small dimensions.** For every basis
$$p_2(R)=\binom d2-d+\operatorname{rk}(B^{\circ2}).\tag{1}$$
In ordinary polynomials the kernel on squarefree $y$-quadratics of reduction to $A$ consists of $\sum u_i x_i^2$ whose $y_a^2$ coefficients $(B^{\circ2}u)_a$ vanish. This proves (1). Dimensions one and two use a full basis in degree one and the perfect pairing (dimension one uses the empty second product). In dimension three $p_2\ge1$ suffices against the other full degree one. In dimension four both degree-two dimensions are at least three. If either exceeds three, perfect pairing gives success.

Otherwise $B^{\circ2}$ has rank one, hence all entries are one since no row or column vanishes. Here $\delta\ge1$, so a nonzero diagonal solution has some $\mu_i\ne0$, forcing every $\lambda_a\ne0$ and then every $\mu_i\ne0$. Thus $R$ is dense. Normalize its first row and column to ones by signs. The weights $\lambda$ still give orthogonality and their sum is nonzero, excluding a two-two split. For each remaining row the set of minus signs is a subset of the last three positions whose weight is half the total. After an overall sign, in the mixed case the weights are three plus and one minus. If the minus is first only the three singleton subsets qualify. Otherwise the two positive singletons and the full last three qualify. In either case two required singleton rows have symmetric difference of weight two instead of one, contradicting orthogonality. With equal weights the rows use the three two-subsets. These sign normalizations preserve nonvanishing. The normalized matrix has permanent $8$ over the integers (expanding in the first row gives four minors of permanent $2$), a success modulo three.


**Residual cases.** The cost formula leaves only $2+3$, $2+2$ with one extra column, or $2+2+2$ for $d\ge5$. Use a second squarefree algebra $E=F[z_1,\ldots,z_d]/(z_j^2)$, putting $u_i=\sum_j S_{ij}z_j$. These row forms are independent. For a product of selected $R$ columns, replace each monomial $x_I$ by $\prod_{i\notin I}u_i$ linearly. Its coefficients are exactly the completions using distinct $S$ columns by permanent expansion. Linear combinations of allowed products in a fixed degree suffice.

For any nonzero linear $u$ in $E$, multiplication on degree one has kernel dimension at most one. A nonzero coefficient $u_i$ determines all $v_j$ for $j\ne i$ from $v_i$ by $u_i v_j+u_j v_i=0$. In a size-two block we can select either coordinate linearly, leaving a two-space of possible missing row forms.

* For $2+3$, take two columns from the three-block with nonzero product by (1) in dimension three. Their missing row form $w$ is nonzero. The possible completions include $w$ times a two-space, so some completion is nonzero.
* For $2+2$ with the extra column, normalize it to $x_5+\sum_{i=1}^4 a_i x_i$. Select it and one coordinate from each block. For omitted block indices $i,j$, the completion polynomial is
$$u_i u_j+a_i u_5u_j+a_j u_i u_5.$$
Take a nonzero linear combination in $i$ cancelling $a_i$. This gives a nonzero linear form times the two independent $u_j+a_j u_5$ as $j$ varies. Again some product survives.
* For three pairs the task is $UVW\ne0$ for their missing two-spaces in $E$, in direct sum. The common annihilator of $W$ in degree two has dimension at most one. By perfect pairing it is dual to $(E/(W))_{d-2}$, of dimension at most one since $d-2$ original variables span degree one there and square to zero. But $\dim UV\ge2$. If some $u\in U$ has at least three nonzero coefficients, the kernel equations above on three indices force $v_i=0$ since $2\ne0$, hence multiplication is injective. Otherwise $U$ is a coordinate plane. Indeed choose two pivot coordinates and a reduced basis with these pivots. If any other coordinate occurs, some combination with both pivot coefficients nonzero retains it (try the two signs). For a coordinate generator its multiplication kernel is its own line, meeting $V$ only at zero. This finishes the proof. $\square$

## Loop 4 · B · Beyond the pure-square estimate

In $C=F[x_1,\ldots,x_d]/(x_i^3)$ any invertible linear substitution is an automorphism by cubing. Differentiation descends because characteristic is three. Let $\mathcal D_m=\langle y_I:|I|=m\rangle\subset C_m$. Its dimension is $\binom dm$ and derivatives land in the preceding space. Write $\phi=(1+\sqrt5)/2$.

**Theorem 4 (mixed derivatives).** Fix in each $P_k(R)$ a set $\mathcal M_k$ of $p_k$ monomial coordinates determining its elements (independent columns in a row basis). For $M\subseteq[d]$ put
$$H_M(t)=\operatorname{Hilb}\left(F[w_i:i\in M]/(w_i^2,(\sum_{i\in M} B_{ai}w_i)^2\ (a\in[d])),t\right),$$
where the Hilbert series counts dimensions by degree. Then coefficientwise
$$(1+t)^d\ \preceq\ \sum_{k=0}^d\sum_{M\in\mathcal M_k}t^k H_M(t).\tag{2}$$

*Proof.* Filter $\mathcal D_m$ by requiring at least $p$ doubles in each monomial. For the layer with exactly $p$ doubles put $k=m-p$ and write coefficients $c_{M,J}$ on $x_M x_J$, $J\subseteq M$, $|M|=k$, $|J|=p$. For fixed $J$, differentiating once on $J$ and projecting to $A$ gives precisely $2^p\sum_M c_{M,J}x_M\in P_k(R)$, so data on the chosen $M$ determine the layer. For $p\ge2$, in $(\sum_i B_{ai}\partial_{x_i})^2G=\partial_{y_a}^2G=0$ take the coefficient on $x_M x_L$, $|L|=p-2$, $L\subseteq M$. Dropping two doubles requires differentiating distinct doubled positions. Thus
$$8\sum_{\{i,j\}\subseteq M\setminus L}B_{ai}B_{aj}c_{M,L\cup\{i,j\}}=0.$$
These conditions put the vector for $M$ in the dual of the indicated degree-$p$ quotient (the factor $8$ is a unit). For $p<2$ the quotient imposes no conditions. Summing layer dimensions proves (2). $\square$

Dropping all extra squares gives $H_M\preceq(1+t)^k$. At $t=1/\phi$, $t+t^2=1$ yields $\sum p_k\ge\phi^d$. Here is an explicit sufficient test for a stronger base. Suppose for every chosen $M$ of size $k>6d/25$ the ideal in the squarefree algebra has at least $d/100$ pairwise disjoint leading quadratic monomials under some lex order (which may depend on $M$). Then
$$\sum p_k\ \ge\ (161805/100000)^d>\phi^d.\tag{3}$$
Indeed every squarefree multiple of a leading pair remains leading by multiplying the polynomial by the complementary factor. Count monomials avoiding all pairs to get $H_M(t)\le(1+t)^k(1-(t/(1+t))^2)^{d/100}$ for $t>0$. Set $t=1237/2000$, $z=t+t^2=4004169/4000000$, $\gamma=161805/100000$. The exact comparisons
$$\gamma^2-\gamma-1=14321/400000000,\quad (1+t)^{25}>\gamma^{25}z^6,\quad z^{100}(1-(t/(1+t))^2)<1$$
follow by integer powering. Each large support contributes at most one in (2), each small support at most $z^{6d/25}$. This proves (3).

**Theorem 5 (disjoint inverse columns).** If the columns of $B$ indexed by $U$ have pairwise disjoint supports of sizes $s_i$, then at $\rho=1/\phi$,
$$\sum p_k\ge \phi^d\prod_{i\in U}\left(1+\frac{1-\rho}{(1+\rho)^{s_i}}\right).\tag{4}$$
In particular a positive fraction of such columns gives a uniform exponential improvement for that class, since $\sum s_i\le d$ and at least half have size at most $2d/|U|$ when $U\ne\varnothing$.

*Proof.* Order $x$ lexicographically with all variables outside $U$ first and take leading monomials of row echelon bases of $\mathcal D_m$. No leading exponent at $i\in U$ can be two. Choose a row $a$ of $B$ meeting this column. In $\partial_{y_a}^2$ the output after removing two $x_i$ from that leading term cannot cancel, since any other contributing input adds at least one earlier variable instead. For any leading monomial, differentiating once at every double and reducing to $A$ gives a leading monomial on its support in $P_k$. This follows from lex order preservation under subtracting a fixed exponent vector on surviving terms. Hence the weighted sum of all pivots $x^\alpha$ with weights $\rho^{|\alpha|}\rho^{-|\operatorname{supp}\alpha\cap U|}$ is at most $\sum p_k$. Per support the unrestricted sum gives a factor $\rho+\rho^2=1$ off $U$ and $\rho/\rho=1$ on $U$.

Expand the extra weight as a product of $1+(\rho^{-1}-1)\mathbf1_{i\in\operatorname{supp}\alpha}$. For $J\subseteq U$ the pivots containing $J$ have ordinary $\rho$-weight at least $\rho^{|J|}(1+\rho)^{d-\sum_{i\in J}s_i}$. Indeed multiply $x_J$ by all squarefree $y$ products avoiding the union of the corresponding column supports in $B$. These products belong to $\mathcal D$ and are independent, since $x_i=\sum_a B_{ai}y_a$ use disjoint sets of variables there. In $x$ coordinates all surviving terms contain $J$, and the leading positions of a subspace are among the ambient pivots by echelon elimination. Summing proves (4). $\square$

## Loop 5 · B · Sharp scalar barrier even with exact quotient data

Let $r=\operatorname{rk}(B^{\circ2})$. From (1) and $p_k\ge\dim Q_k$ (squarefree $y$ products span the quotient), $r\ge d-r_2$. Thus increasing $r_2$ weakens this lower bound. In fact $r=1,r_2=d$ are simultaneous for every $d\ge3$. Take $B$ with first row and column all ones and remaining entries one except $-1$ on the diagonal. Row subtraction proves invertibility. A nonzero solution of the diagonal equation for $B$ would make the first row orthogonal to every other row and all distinct other rows mutually orthogonal. Writing $s=\sum\lambda_i$ gives $s-2\lambda_j=0$ for $j>1$ and $s-2\lambda_i-2\lambda_j=0$ for distinct $i,j>1$, forcing zero. Swapping $\lambda,\mu$ interchanges a matrix and its inverse.

Consider these scalar tests.
* Candidate numbers $b_k$ count a down-set of squarefree supports, have $b_2=p_2$ and dominate $\dim Q_k$ degree by degree. This includes every positive-weight nilpotent lower bound
$$H_Q(t)\ge(1+t)^d((1+t)/(1+t+t^2))^{r_2}.$$
Indeed impose a basis of $r_2$ column squares successively. On a current quotient with Hilbert series $H$ the column multiplication $T$ has $T^3=0$. If $c_j=\dim T^2(V_j)$ for its degree-$j$ part $V_j$, then $\dim V_j\ge c_j+c_{j-1}+c_{j-2}$ by $TV_{j-1}\subseteq\ker T^2$ and $T^2V_{j-2}\subseteq TV_{j-1}\cap\ker T$. Imposing the square subtracts $t^2\sum c_jt^j$, proving the bound.
* In every degree $n\le d$ require
$$\binom dn\le\sum_{k+p=n,\ 0\le p<k}\binom kp b_k+
\mathbf1_{2\mid n} a_{n/2},\tag{5}$$
where the even term uses the **actual** dimension $a_p$ of $\mathcal D_{2p}\cap\langle x_J^2:|J|=p\rangle$ (including $a_0=1$), with $a_p\le\min(b_p,\binom{d-r}p)$ when relevant. The filtration in Theorem 4 gives (5) for true dimensions. The pure bound follows by applying $\partial_{y_a}^2$ and reading pure coefficients. For fixed $|W|=p-1$, the vector with entries $c_{W\cup\{i\}}$ outside $W$ and zero inside is in $\ker B^{\circ2}$. Fix $d-r$ determining coordinates of that kernel. Induction on the number of indices outside these coordinates recovers all coefficients from the $p$-subsets inside them. Differentiating each pure monomial once on its support gives the bound by $p_p$ via the layer coordinate argument. In particular $a_1=d-r$ by the quadratic kernel computation in (1).

**Theorem 6.** These tests alone have best uniform exponential base $\phi$, even on explicit block data with $r_2=d$, $r=d/5$. The actual matrices beat this base.

*Proof.* Let $d=5m$, $m\ge8$. Use $B^\top$ block diagonal with identical five-by-five blocks $D$ of signs, whose successive rows have minus sets
$$\varnothing,\ \{0\},\ \{0,1\},\ \{0,1,3\},\ \{2\}$$
on indices $0,\ldots,4$. The quotient for $R=B^{-1}$ equals that for $B$ after exchanging $x,y$. Here are elimination certificates for one block. In degrees $j=2,3$ form rows indexed by a row $v$ of $D$ and then a $(j-2)$-set $I$ in lex order. Column $J$ in lex order of $j$-sets has entry $\mathbf1_{I\subset J}\prod_{a\in J\setminus I}v_a$. These are the square multiples divided by two. Scan rows, clear previously used leading positions from left to right, and normalize each new pivot. The triples (zero-based row, leading column, value before normalization) are
~~~text
D   (0,0,1) (1,1,2) (2,2,2) (3,3,1) (4,4,2)
j=2 (0,0,1) (1,4,2) (2,1,1) (3,2,2) (4,3,2)
j=3 (0,0,1) (1,3,2) (2,1,2) (3,2,2) (6,6,2)
    (7,8,1) (8,7,1) (12,5,2) (13,4,2) (15,9,2)
~~~
Thus $D$ is invertible, all cubics die and by block independence $H_Q=(1+5t+5t^2)^m$, $r_2=d$, $r=m$. Pure products cannot double two positions of one block. In the mixed derivative equation for a pure input, fixing the other doubles and the two resulting single positions isolates a single coefficient with a nonzero multiplier. With one double per occupied block the remaining equations impose membership in the four-dimensional single-block pure kernel separately in each factor. Conversely products of these kernels belong to $\mathcal D$ by disjoint blocks. Hence $a_p=\binom mp4^p$.

Write $L_j(z)$ for the independence polynomial of a cycle of length $j\ge3$. It equals $\alpha^j+\beta^j$ for the roots of $X^2-X-z$, since the trace of the $j$th power of the transition matrix with rows $(1,z),(1,0)$ counts cyclic binary words by ones with adjacent ones forbidden. Extend by $L_0=2,L_1=1,L_2=1+2z$. Thus $L_5=1+5z+5z^2$, $L_{5m}\succeq L_5^m$ by $L_{n+5}=L_n L_5+z^5 L_{n-5}$ for $n\ge5$, and
$$L_d(t+t^2)=(1+t)^d+(-t)^d.$$

On a $d$-cycle forbid the first $4m$ consecutive edges as pairs. Take the family of all sets avoiding those pairs that either have size at most four or become cycle-independent by removing at most one element. It is downward closed, contains every stable set, and has size at most $(d+1)L_d(1)+\sum_{i=0}^4\binom di=O(d\phi^d)$. Its numbers $b_k$ dominate $H_Q$, have $b_2=\binom d2-4m$, and dominate $a_k$ since $L_5^m\succeq(1+4z)^m$.

To check (5), start with the expansion of $L_d(t+t^2)$. At degree $2k$ replace its pure contribution $l_k=[z^k]L_d$ by $a_k$. Degree zero is unchanged. At $k=1$ the extra $b_2-l_2=m$ offsets $d-a_1=m$. At $k=2$ there are at least $2(\binom{d-8}2-d)\ge\binom d2$ extra four-sets. Choose either of two disjoint free edges, then two nonadjacent vertices outside both edges and their neighbors (at most eight excluded vertices). Each such set has exactly one cycle edge.

For $3\le k\le d/2$ extend stable $k$-sets by the clockwise successor of one selected vertex whenever the successor lies inside the free arc with both edges free. Rotation gives exactly $k l_k(m-1)/d$ choices over all sets. A resulting nonstable set has at most two preimages since the deleted vertex must meet any fixed violated edge. Thus the extra $(k+1)$-sets contribute at degree $2k$ at least
$$\binom{k+1}{2}\frac{k(m-1)}{2d}l_k\ \ge\ l_k$$
using $m\ge8$. For odd $d$ the missing unit at degree $d$ is supplied by the same extra sets for $k=(d-1)/2$ with $p=k$. The separate coefficient checks do not consume each other. This proves feasibility. Conversely (5) and $a_k\le b_k$ imply the golden bound by evaluating at $1/\phi$.

For the **true** dimensions, every $M$ of size $k>6d/25$ meets at least $(k-m)/4>d/100$ blocks in two or more positions. Each such block yields a nonzero restricted row square, with leading pairs disjoint across blocks, proving (3). Direct elimination also gives the one-block $P$ profile $(1,5,6,10,1,1)$ in the probe. The scalar construction is a relaxation witness only. A better base uniform over all invertible matrices remains open here. $\square$

## Loop 6 · C · TRY 78W.markovcarry → 79S.resmod6

**Theorem 7 · SPLIT PORT.** A contractive transition works for one affine score and for path mass. Exact unrestricted frontier information already requires exponentially many states in a one-pass model.

**PORT.** For a fixed input, if a tier passes nonnegative mass by $M$ and takes signed decision $d$ with $|d_j|+\sum_i M_{ij}\le1$, the map $v\mapsto d+M^\top v$ preserves the unit sup ball and is nonexpansive there by the triangle inequality. Local sup errors therefore add by telescoping. For an affine mod-six score store the six residues, initialize at the constant, and shift by the tier contribution. These permutation transitions have $d=0$. Final readout is any residue table of magnitude at most one. Convex mixtures propagate distributions for independent random increments. Six fair bits give masses $(2,6,15,20,15,6)/64$ by folding binomial coefficients. A uniform walk from a binary fork similarly splits mass into halves. On a full binary tree of height $j$ a single marked leaf has mass $2^{-j}$ although reachable. Thus constant additive accuracy alone cannot certify existence. On recombining branches exact distinct reachability by sets requires union, where two singleton contributions can give size one or two.

**STOP.** Stream all prefixes before suffixes, with no rereading or other shared storage. Use $m$ disjoint scores, each summing five prefix bits and five suffix bits modulo six. Each residue vector is attainable. For the conjunction of the $m$ zero tests the prefix-suffix matrix on representatives is the permutation $y=-x$ of size $6^m$. The complementary disjunction of nonzero tests is a single residue-table line, and the conjunction is also a depth-at-most-three AND of modular gates. Exact deterministic states must separate every pair of prefixes with different residues. For a real linear state of width $w$ with accumulated scalar decision as above, each suffix value is linear in the boundary mass and added to the accumulated decision. Thus rank is at most $w+1$ (at most $w$ without accumulation). Both the permutation and its Boolean complement have full real rank, the latter by splitting off the constants. Even a single score rules out width three with accumulation. Sizes $6,36,216$ occur at $m=1,2,3$. This obstruction assumes the specified stream order and tier-local access. It yields no Frege lower bound or price lower bound.

## Reproduction

Run the accompanying probe with Python 3 under CPU affinity 5, once with `-B` and once with `-O -W error -B`. The plane tests omit padding and replace each private core by a single marker. The packet test uses sets of size three and checks all 49 hitting samples on a four-port relation. The capacity diagnostic checks (5) for $d=40,45,50,75$. On the free arc it matches occupied neighbors greedily from left to right. Two disjoint edges forbid repair by one deletion, and if there is only one matched edge all occupied edges share an endpoint (the right endpoint of the first edge). The five-dimensional and three-pair tests check (2) layer by layer for $p\ge2$. No dimension-seven matrix is used.
