# Seam 46N · Certificates on the rows a merge still needs

Stage 1, based on `eb09d003f27f4c4ce7af54f71755b7420e56284f`. All logarithms are binary. The starting point is Seam 45N, in particular its §§3, 6.4 and 7. The proofs below are self-contained. [Exact probe](probe_seam46n.py).

## 1. Results and limits

I get a stronger necessary condition for a short refutation and a counterexample to two ways of trying to finish the argument. I do not get the unrestricted superpolynomial size lower bound.

* **Theorem 1, useful edges.** One can cancel an edge locally using a valid partial certificate map on just the holes that edge would transmit. The map can depend on the entire column. Its index costs **zero bits in the record sent on to the next inference**. This includes tests using the actual other premise. On the collision problem, a short binary two-triangle DAG still has to transmit large sets of holes through a connected graph of $\Omega_a(m/(q^4H^2))$ distinct predicates. Each surviving edge has many holes left even after the sibling offer, a predictable erasure and any one of exponentially many prescribed maps. One greedy normalization works against **all** completion strategies. Even given both child offers, the exact residual set and selection of that edge in the cone, any fixed near-complete certificate map works on at most $2^{-4h}$ of the conditional columns, at all the typical data values specified below. In fact the original child DAG has to make many further ambiguous routing choices on just these holes (§7.2). At the first scale the residual itself contains a rainbow-core pool of at least $q^6m^{k-7q/16}$ rows. All vertices have large diagonals through the same column. Every block has a subrectangle with a **fixed pool and fixed core rainbow on its entire column side**. This rules out padding a cheap large block with a few difficult rows. For binary equality DAGs the count improves to $\Omega(m/(q^3H))$.
* **Theorem 2, a packing and copying barrier.** A polynomial binary two-triangle DAG on an explicit promise of the very same search problem has the simultaneous geometric conclusions of 45N, including starting thickness, high joint slice information and hard columns. Every split in its long chain needs both children on every successful column. Even optimizing over arbitrary mixtures of copying pairs and inferring spread cores *inside the promise*, a large prescribed menu of maps fails if required to serve a constant fraction of the difficult rows. The failure persists with polynomially many missed rows of any prescribed fixed degree by varying a constant in the construction. There is also an equality version. The difficult rows occupy too little volume to defeat the full overmark allowance. In fact one simple erasure disposes of them.

The gains in Theorem 1 come from bundling fixed offers before using the rainbow estimate, testing a rectangle for a rainbow obstruction **before** the chain decomposition, and separating the data needed to verify a cancellation from the data needed to reconstruct its output. The two theorems distinguish three conditions on a merge. The predicate may be hard to cover, its thick part may already be hard, and the *actual holes* routed through it may still be hard after using the sibling. The first condition alone admits Theorem 2.

## 2. Model and parameters

Take a sufficiently large power of two $q$, $k=q+1$, $m=q^a$ for fixed integer $a\ge16$, $H=1+\log q$. Write $[n]=\{1,\ldots,n\}$. The row set is $X=[m]^k$, $K_x=\{(i,x_i):i\in[k]\}$, and the column set $Y=[q]^{km}$ colors the cells independently uniformly. Fractions always use the original universes. An answer specifies two cells in different positions and their common color. The cells must both be selected and the color must be right. A **map** has a fixed row domain and labels each such row by $W_x\subseteq K_x$ of size at most $q$. It is valid at $y$ if every label has a repeated color. Write $E_C$ for the event that $C$ is rainbow. Answers give valid pair labels. For a list of answers, on columns on which all its color claims hold, take the union of their row domains, using the first applicable pair at each row. This is one fixed map. Discarding answers whose color claims are false is allowed before choosing the list.

For the corresponding Boolean contradiction, have selector bits at the cells and one bit per possible color per cell. Require some selection per position and some color per cell using prefix OR gates with final value one. A gate $d=v\lor w$ has clauses $\neg v\vee d,\neg w\vee d,v\vee w\vee\neg d$. Forbid the four bits of each answer from being one together. Choosing a selection and color at each position proves unsatisfiability. There are $N=\Theta(kmq)$ variables and polynomially many clauses of width at most four. Use the one-selection, one-color crossing above, evaluating the OR gates on their own sides. Only the collision clauses can fail.

A search DAG starts with $X\times Y$, has one valid answer at each terminal and at each other vertex has one or two children whose sets together cover the vertex. Arrows point from conclusions to premises. A triangle has prefix slices in a fixed row order, equivalently $a(x)>b(y)$ with arbitrary real labels on finite sets. A two-triangle predicate is an intersection of two such sets, including equality of arbitrary labels by using opposite weak comparisons and ranking ties. Write $A_v=A_v(y)$ for the row slice. There are at most $(|X|+1)^2$ slices per vertex. Use fixed orders and choose one representative pair of prefix lengths for each slice. Replacing every occurrence of a predicate by its first occurrence in children-first order preserves coverage and acyclicity, including if the first occurrence is a terminal. Keep the reachable part. This quotient is on the crossing only. Let $L$ bound the original vertex count.

Encode a clause by the sum of literal values being at least one, and include Boolean boxes. A semantic $R(\mathrm{CP})$ line is a disjunction of affine inequalities, implied by at most two earlier lines on the Boolean cube or an input or tautology. End with falsity. Each falsified atom is a triangle by separating the two contributions, so falsity gives the stated DAG for width at most two with arbitrary real coefficients. This also covers the integer contextual rules with complement of $a z\ge c$ given by $-a z\ge1-c$, complementary axioms, weakening, contraction, deleting false constants, positive scaling, positive integer combination, dividing the left side by a common divisor and rounding the right side up, and complementary cut. Binary rules retain the union of side contexts. Addition, integrality and cases prove Boolean soundness. We test **all** lines here, with no private-tree simulation assumed.

Use the following integers and fractions, with $g=1$ in the direct equality version and otherwise $D=\lceil\log(2|X|+1)\rceil,\ g=D^2$.
\[
\begin{gathered}
 r=m/q,\quad R=\lfloor r/64\rfloor,\quad
 p=\lfloor R/(2^{18}q^2H)\rfloor,\quad h=\lfloor p/1024\rfloor,\\
 s=\lfloor q/(8a)\rfloor,\quad j=3q/16,\quad
 M=\lfloor q^{s/2}\rfloor,\quad L\le q^{s/4},\\
 n_i=r m^{-i}|X|,\quad e_i=n_i/(8|X|),\quad
 \gamma_i=q^{-i},\quad \lambda=e_s/(4L),\\
 \rho_*=\lambda/(2g),\qquad \rho_i=e_i/g,\qquad
 \kappa(z)=z/(2gM),\qquad q/4\le t\le k .
\end{gathered}
\]
Thus $p,h=\Theta(m/(q^3H))$. Set $D_0=k^2m^2q$ and $h_0=\lfloor h/\lceil\log(D_0+1)\rceil\rfloor$. A column is hard at a predicate if its slice requires more than $h_0$ valid answers. This threshold is stronger asymptotically than the one in 45N. Include the maps from all lists of at most $h_0$ answers, padded with blanks, in a public library. In addition allow **any** $2^h$ fixed partial maps per vertex per slice, chosen in advance, and the empty map. Throughout one may use any of the maps in the union of these libraries. The total is $\le 2^{2h}$ for large $q$, since $\log L+\log |X|=o(h)$. If libraries vary across scales, use their union throughout, which is still within the displayed bound. A single entry can already be a fixed union of maps with arbitrary fixed tie breaking. We use no time bound on the choice among the entries.

Also prescribe **erasure menus** per edge and pair of endpoint slices. Each contains the empty set and at most $(|X|+1)^2$ sets in total, each of size at most $\lambda |X|/8$. In the sharper equality count use at most four sets instead. An entry can be an arbitrary function of the two displayed slices and its short index. These are predictions of the location of hard rows, with no certificate required there. The deterministic default menu is just the empty set.

## 3. Two elementary estimates

### 3.1 Rainbow estimate

A random set is $R$-spread when every nonempty fixed pattern $Z$ is contained with probability at most $R^{-|Z|}$. Fix a rainbow coloring of $C$, $|C|\le q$. For a finite law on labels $W_i$ of size at most $q$, suppose $S_i=W_i\setminus C$ is $R$-spread. The probability over the other colors that no positive-mass label is rainbow is at most $2^{-p}$.

Here is the moment proof to make explicit the uniformity needed later. An empty residual settles the claim. Otherwise condition the index on a group $\ell\le |S_i|<2\ell$ of probability at least $1/H$ for a power of two $\ell$. Spread becomes $R'=R/H$. Divide each rainbow indicator by its positive mean, obtaining $f_i$. Conditional on success the residual colors are an injection from $d=q-|W_i\cap C|\ge\ell$ colors. Any prescribed word on $u$ cells has probability at most $(3/\ell)^u$, since the largest $u$ factors of $d!$ have geometric mean at least $(d!)^{1/d}\ge d/3$ by the exponential series. Thus for $A\subseteq S_i$, $\mathbf E[f_i\mid y_A]\le(3q/\ell)^{|A|}$.

Expand $f_i$ as the sum over $Z\subseteq S_i$ of
\[
 f_{i,Z}=\sum_{A\subseteq Z}(-1)^{|Z|-|A|}\mathbf E[f_i\mid y_A].
\]
Cancellation gives the identity, empty term one, and zero average of each other term in any of its own coordinates. Its sup norm is at most $(4q/\ell)^{|Z|}$. In the $2p$-th moment of $\mathbf E_i f_i-1$, sample the indices independently. Surviving tuples of nonempty sets have no cell occurring just once. For lengths $d_u$ of sum $l$, at least $l/2$ occurrences repeat earlier ones. If $b_u$ repeat at step $u$, choose old cells in at most $(4p\ell)^{b_u}$ ways with inclusion probability at most $(R')^{-b_u}$, then new ones in at most $(2\ell)^{d_u-b_u}$ ways. Iteration bounds the expected count for fixed lengths and repetition counts by $(2\ell)^l(2p/R')^{l/2}$. There are at most $2^l$ length lists and $\prod_u(d_u+1)\le2^l$ count lists. The moment is at most
\[
 \sum_{l\ge2p}(32q\sqrt{2p/R'})^l
 \le\sum_{l\ge2p}8^{-l}<2^{-p}.
\]
If all fail the centered variable is $-1$. Averaging over rainbow colorings gives the same upper bound on the unconditional mass of failure together with $E_C$.

**Bundling.** A pool $(B,C)$ consists of rows containing $C$, with $|C|\le q$ and the residuals $K_x\setminus C$ of uniform $x\in B$ being $r$-spread. For a fixed partial map covering at least $|B|/64$ rows of $B$, condition on those rows. The labels minus $C$ are $R$-spread since $64r^{-u}\le R^{-u}$ for $u\ge1$. Consequently outside mass $2^{-p}$ the map cannot be valid at a rainbow $C$. A fixed collection of domains and labels can first be combined into **one map**, choosing the first applicable label. All constituent maps being valid suffices. This also works when they are selected after seeing $y$, by counting all possible combined maps in advance. A choice of one prefix per order costs its description length. No conditioning on the use of a map is involved.

### 3.2 Fixed row operation

For $A\subseteq X$ and scale $i$ propose for $x\in A$ the first core $C\subseteq K_x$, $|C|<i$, having a pool $B\subseteq A$ of size at least $n_i$ with that core. Use one fixed pool per core in a fixed enumeration. The row need not be in $B$. Call the map of proposed labels $P_i(A)$ and the unlabelled rows seeds. For a prefix order on available rows test at the prefix through each row, so the pool is contained in every active prefix containing that row.

In either version there are at most $\gamma_i|X|$ seeds, counted once over the whole order. Otherwise for the seed set $S$ maximize $r^{|C|}|S_C|$, where $S_C$ consists of its rows containing $C$. Comparison to the empty set and $|S_C|\le |X|m^{-|C|}$ imply $|C|<i$ and $|S_C|>\gamma_i|X|r^{-|C|}\ge n_i$. Comparison to $C\cup Z$ proves spread. The last such seed qualifies using $S_C$, a contradiction. This proof also works with $r$ replaced by any $1<r'<m$, $n_i$ by $r'm^{-i}|X|$ and $\gamma_i$ by $(r'/m)^i$. Write $P'_{i,r'}$ for the operation with the changed parameters. It can be checked for actual validity without a moment bound at the large value of $p$.

## 4. Theorem 1

Use one uniform column. Except on mass at most
\[
                      L/M+k\,2^{-p/2},
\]
the following hold simultaneously for all integer $q/4\le t\le k$. The graphs may differ. Use §5's fixed order processing and §6's cancellation rule. Stop at nonlocal vertices, including all easy vertices, when tracing the graph of transmitted records. The graph is in the predicate quotient of §2, reached from its root even when stopping at easy vertices. A quotient edge uses an actual inference of the chosen representative. A path in this quotient may switch representatives of an identical predicate.

1. There is a local vertex whose exact record escapes any prescribed $2^h$ records per vertex per slice, with a connected cone along live edges through local vertices containing more than
\[
 d_*=\left\lfloor h/(100\lceil\log(2+L(|X|+1)^2)\rceil)\right\rfloor
                  =\Omega_a(m/(q^4H^2))
\]
distinct predicates. For equalities use $d_*=\lfloor h/100\rfloor=\Omega(m/(q^3H))$. One may take the record lists to be the most likely ones conditional on the slice and local status. In particular the escaping record has conditional probability below $2^{-h}$ if all records of probability at least $2^{-h}$ were listed.
2. At **each** of these predicates, a diagonal of order $>M$ through $y$ has row and column fractions at least $(\rho_*,\kappa(\rho_*))$ in every block. Both cross directions are outside the original predicate for every two different blocks. The column sides consist entirely of hard columns. Each block contains a smaller block with a fixed $r$-spread residual pool of at least $n_j$ rows and a fixed core of size $<j$ rainbow throughout its column side. The smaller diagonal still goes through $y$ and meets $(\rho_t,\kappa(\rho_t))$. No valid public map covers even $1/64$ of any of these pools on that block's columns.
3. At every live edge of this cone, even after crediting the actual sibling offer, **any** one erasure from the edge menu and **any** valid public map, more than $n_t/16$ routed rows remain in the child's holes. For $t\le\lfloor k/2\rfloor$ these remaining holes, for each such choice, contain a pool of at least $q^6m^{k-\lfloor7t/4\rfloor}$ rows with $q^6$-spread residuals and a rainbow core of size $<\lfloor7t/4\rfloor$. This pool can depend on the column and map. It need not be the diagonal pool.

   Moreover **any preassigned list of $2^h$ completion maps given the local data, including the actual residual**, fails to cover it validly to $n_t/16$ misses on every live edge of the graph computed with these lists. There is a stronger simultaneous conclusion. Add the greedy entries of §7.1 and allow an additional exceptional mass $2^{-h}$ in choosing $y$. At every selected edge and every trial there, condition on selection of that edge and the observed local data. **Every** fixed partial map covering the residual to that accuracy is valid with conditional probability at most $2^{-4h}$. This holds for the same graph and conditional laws for all maps, even ones outside the lists. The event and conditioning are specified precisely in §7.1.

4. There is also a policy-independent list statement. On the same good columns no run of the lossy rule in §6 can keep every record in the prescribed lists. This assertion uses a fresh computation after each lossy choice. The cone count above uses the exact run.

The probability statement is for fixed public libraries, erasure menus, completion libraries and record lists, possibly different across scales, with one list family per scale. They can be chosen for the DAG. An equivalent size test follows by contraposition. For example, if the possible live local cones never exceed $d_*$ at some scale, a solving DAG in this regime cannot have $L\le q^{s/4}$. The size threshold is $N^{\Omega_a(q)}$. This is a restricted size bound. The forced vertex counts alone are polynomial in $N$.

## 5. Preparing the geometry

### 5.1 Hard masks inside blocks

Partition each predicate into rectangles in $g$ layers. In each of the two orders compare $2i-1$ for a row rank $i$ to $2l$ for a prefix length $l$. At their first differing bit the row is in the low half of a dyadic interval and the column in the high half. Group by the two depths and two intervals. Within each depth pair all row sides are disjoint and all column sides are disjoint. Empty rectangles are ignored. In the equality version take the matching blocks in one layer.

A rectangle with row set $A$ of fraction $<\rho_*$ is small. For any other rectangle compute $P_j(A)$. A column on its column side is soft if the whole map is valid. Otherwise take the first failing proposed core and its fixed pool. Except on a single set of mass $\le 2^{-3p/4}$, no valid public map covers even $1/64$ of the chosen pool. Indeed there are at most $Lg|X|$ rectangles and at most $|X|$ proposed cores per rectangle. Apply §3.1 to each pool and public map. Exclude those exceptional columns everywhere before forming the hard masks. An invalid proposal on a remaining column therefore witnesses hardness even on this rectangle, by the answer-list maps. Call these invalid columns the rectangle's hard mask. This is stronger than testing only the whole slice. Soft columns are still permitted at geometrically large rectangles.

Partition each hard mask by chosen core. There are at most
$T=\sum_{i<j}\binom{k}{i}m^i\le2^k m^j$
choices. Remove classes of column fraction below $\kappa(\rho_*)/T$, then remove the remainder if its total fraction is below $\kappa(\rho_*)$. Exclude all columns so removed from the final success event. This costs at most $2g\kappa(\rho_*)/\rho_*=1/M$ per predicate by disjointness of row sides. Use the remaining masks as column sides for the diagonal test. These data are fixed once. We do not need to iterate removals across predicates.

### 5.2 Retained chains and static marks

Within a layer of surviving rectangles order the interval pairs coordinatewise. Incomparable pairs are strictly reversed in the two coordinates. One comparison excludes each cross direction, so an antichain is an induced diagonal. For equalities use the discrete order. Retain precisely those rectangles in **no** antichain of size $>M$ among the surviving rectangles of their layer. The retained ones have width at most $M$. For the two orders, sort by first then second coordinate and group by the longest strictly decreasing subsequence of second coordinates ending at the given pair. Each group is a chain, and there are at most $M$ groups since a decreasing subsequence is an antichain. For equalities use singleton chains.

For each chain use a triangle with row group $i$ against column group $l$ whenever $i\le l$ in chain order. Here restore the **original unmasked** column sides of the retained rectangles. These enlargements stay inside the original predicate by the split halves in each order, also at ties. Restoring columns makes the active prefixes functions of the original slice. There are $\le gM$ triangles per line. Use a single exact global piece at the root.

Precompute common marks $Z$ starting empty in children-first order. For each triangle in fixed order apply the prefix operation at $s$ outside the then current $Z$, adding its seeds to $Z$. Compute these even for unused triangles. Write $Z_v$ for the marks after processing the vertex. The final fraction is at most $L(gM+1)q^{-s}=o(1)$. Prefix offers at a vertex cover every active triangle outside $Z_v$. Their validity when used will follow by induction. Inputs instead use their true terminal maps.

At a nonterminal other than the root call the vertex **local** if any incident large rectangle is in its surviving hard mask and was omitted by the antichain test. This witnesses the large diagonal. For each member keep one core class, the one containing $y$ for its member, and restrict the rows to its pool. The row fraction is at least $r m^{-j}>\rho_t$, and $\kappa(\rho_*)/T\ge\kappa(\rho_t)$ for large $q$. Indeed
\[
 \frac{\rho_*}{T\rho_t}\ge \frac{m^{t-s-j}}{8L\,2^k}\longrightarrow\infty
\]
by $t-j\ge q/16$, $as\le q/8$ and $L\le q^{s/4}$. Restriction preserves both cross exclusions. This proves the asserted diagonal conclusions as soon as the local graph is found.

At a **nonlocal** vertex use the retained triangles, omit all small rectangles and use $P_j$ on every large nonretained incident rectangle. Those last maps are valid at the column by the soft test on the success event. Bundle the domains by taking the first label present in a fixed order, clipping to $A_v\setminus Z_v$. Denote this offer by $O_v$ and define
\[
 D_v=(A_v\setminus Z_v)\setminus\operatorname{dom}O_v .
\]
It has size at most $(g\rho_*+g\gamma_j)|X|\le\lambda |X|$, since $gq^{-3q/16}=o(e_s/L)$. At terminals use the answer map with the same clipping and zero holes. At the root use its global triangle. At a local vertex ignore the prepared triangles and operate on the whole slice outside $Z_v$. Thus for an ordinary nonlocal vertex the status and the slice determine the entire output, without a pattern of hard bits for the incident rectangles.

**Reachability convention.** The root is always hard because a single answer covers at most $m^{-2}$ of the rows and $h_0<m^2$. For the following proof start at the root and stop the original search at any easy vertex, offering its whole slice outside $Z_v$ by the first valid padded list, with zero holes. Keep the precomputed marks. Such a vertex cannot be local on the success event. Treat this as a separate stopped status. One may compute all statuses and formulas even on disconnected vertices but only justify vertices reached before these stops. The list index is needed to verify the offer and never to reconstruct its empty holes. No stopping decision enters the precomputation of $Z$. On exceptional columns take a fixed default output if necessary for probabilistic definitions.

## 6. Cancelling a demand

At a local $v$ route $A_v\setminus Z_v$ to the two children using a fixed rule determined by the three slices. If one child contains the whole original slice give it priority, choosing the first in a tie. Otherwise give the first child priority on overlap. Write $R_i$ for the disjoint routed sets. A missing sibling means the empty offer. The candidate transmission is
\[
                         H_i=R_i\cap D_i.
\]
The rest of $R_i$ already has the designated child's offer because $Z_i\subseteq Z_v$. Credit the sibling's domain if its whole current offer is valid, and otherwise credit nothing. For each valid public map $F$ and each allowed erasure $B$ for this edge and slice pair form
\[
 J_i(F,B)=H_i\setminus(\text{credited sibling domain}\ \cup\operatorname{dom}F\ \cup B).
\]
For this trial the **local data** are the vertex and edge, parent and child slices, both child statuses, records (with a blank if absent), actual offers including their labels, the sibling credit bit, $F,B$ and $J=J_i(F,B)$. They do not include the column or a public map selection history. For every possible value of these data prescribe up to $2^h$ arbitrary partial maps on $J$, optionally adding up to $2^{8h}$ more. This is a second library, used **only here**. No bound on the number of possible data values is required in making the prescription.

Cancel the edge if for some trial any of these tests passes.

* $|J|\le n_t/16$.
* A prescribed completion is valid at $y$ and leaves at most $n_t/16$ rows of $J$ uncovered.
* For some integers $1\le u\le k$, $2\le r'<m$ with $(r'/m)^u|X|\le n_t/16$, the whole map $P'_{u,r'}(J)$ is valid.

In the last test the seeds fit by §3.2. Thus a canceled edge has a valid supplement covering its holes outside the chosen erasure up to $n_t/16$ rows. The child itself can still be used on the other rows. The supplement can include the selected completion or the checked spread map. Fix first choices. On a live edge every test fails for every trial. For $t\le\lfloor k/2\rfloor$ use $u=\lfloor7t/4\rfloor$ and $r'=q^6$. Indeed $(a-6)u-at\ge(3a/4-21/2)t-(a-6)>0$ eventually. Thus the last test applies and a failing proposed core gives the claimed pool inside $J$.

Now put
\[
 I_v=\bigcup_{i\ {\rm live}} H_i\ \cup\!
      \bigcup_{i\ {\rm canceled}}(B_i\cap R_i),\qquad
 M_v=I_v,\qquad O_v=P_t((A_v\setminus Z_v)\setminus M_v).
\]
Use $D_v$ as in §5.2. For the lossy variant allow any $M_v\subseteq A_v\setminus Z_v$ with
\[
       |I_v\setminus M_v|\le n_t/16,\qquad
       |M_v\setminus I_v|\le\lambda |X|.
\]
Here $B_i$ is the chosen erasure, empty by default. An offer is formally computed even before validity has been proved. A canceled edge contributes only its short erasure index, with no inherited holes needed to reconstruct it. A live edge contributes the original $H_i$, so the choice of sibling credit and public map is absent in both cases. This last convention is important. Subtracting an arbitrary chosen domain from a live transmission would require communicating that choice.

At a column the union of all holes has fraction at most
\[
                         L(5\lambda/4+\gamma_t)\le e_s .
\]
Indeed every new hole comes from a nonlocal omission, a local overmark, a chosen erasure, a seed or an inherited hole. Nonlocal omissions and local overmarks together cost at most $L\lambda$. The two erasures cost at most $\lambda/4$ per vertex in fractions. The estimate uses $t\ge q/4$, $as\le q/8$. Taking unions avoids path multiplicities. Each global prefix pool at the instant of processing has at most $e_s|X|=n_s/8$ rows missing from the two child offers together, since it avoids all earlier common marks. At a local step at most $3n_t/16$ rows in the available set are missed by the children and supplements, including misses in the lossy variant. The terminal and stopped cases need no inference.

## 7. The information count

Call an exact local record compact if it is in its prescribed list, is empty, or is reconstructed by a small cone as follows. Follow precisely live edges to local children, including the starting vertex in the cone. If it has at most $d_*$ vertices, encode for each such vertex its index and slice, both child slices and statuses, the two live bits and the two erasure indices. For absent children use blanks. Nonlocal holes are determined by slice and status. A live local child is in the table. Hence the table computes $I_v$, $M_v$ and all needed holes bottom-up. No validity check or public-map choice is needed by this decoder. Padding to $d_*$ entries costs at most $h$ bits by the definition of $d_*$, since even $10\lceil\log(2+L(|X|+1)^2)\rceil$ bits per entry suffice. The graph is connected and the quotient makes its predicates distinct.

For equality there is a shorter encoding. Given a nonempty parent row block $A$, each child has disjoint possible nonempty blocks. If a single child contains $A$, that child's block is unique given its index and $A$. Otherwise fix $x_0\in A$ and specify one child covering $x_0$. That determines its block. The first row of $A$ outside this block determines the other child's block. These are at most **four modes** in total, two for containment and two for the second case. The unused child in containment receives no routed rows. Its slice plays no role in reconstructing the record even if used to cancel. Starting with the given vertex and slice, traverse live local children in fixed depth-first order, skipping already visited vertices. Two mode bits, both live bits, both status codes and two two-bit erasure indices fit within 16 bits per visited vertex. The graph itself gives child indices. This decodes the same table on the needed edges and proves the equality count.

Here are full uniformity details. For each vertex and slice include candidate local records from its lists, the empty record and all decoded small tables for that starting slice. Discard malformed candidates. In the lossy proof only lists are needed. All nonlocal offers including stopped lists, all local offers for these candidates and all individual prepared prefix offers and their proposed pools can be enumerated before sampling the column. There are at most $2^{4h}$ such maps and pools together for large $q$. Indeed the factors for vertex, slice, triangle, prefix length and proposed row have logs $O(\log L+\log |X|+\log(gM+1))=o(h)$, and lists or tables cost at most $h$ bits each. A nonlocal bundle is determined by the slice and status apart from a stopped list.

Include also maps combining the two child offers and both supplements, always with a fixed priority on overlaps. For each such candidate use the two child descriptions, the parent vertex and slice, two public choices, both erasure indices and a constant number of bits for credit and cancellation modes. These descriptions include the child records even when multiple records give identical output maps. They determine $J_i(F,B)$ and the entire index into the second library, since the holes are recovered from the child domains and $Z_i$. For each edge append at most $8h+1$ bits to name a completion or $O(\log(km))$ bits for the auxiliary spread parameters and a mode flag. Every such supplement is used only when checked valid. We never union bound over the unrestricted set of data values. Only those produced by **compact child descriptions** enter this enumeration. The count uses at most $2(4h)+2(2h)+2(8h+1)+o(h)$ bits, where erasure indices, flags and parent data are in the last term. Thus $2^{32h}$ bounds the entire enlarged collection of maps and pools. These are bounds on the number of alternatives, independent of the number used in a run.

Apply §3.1 to every candidate pool and map in this collection. With the earlier public exceptions the exceptional mass is at most $2^{-p/2}$ for sufficiently large $q$, by $64h\le p/16$. Off this set every justified bundle misses more than $63/64$ of a pool whose core is rainbow. Induct in children-first order as long as the records are compact. At a global proposal the child bundle is valid and covers at least $7/8$ of its pool. At a local proposal the combined bundle is valid and covers at least $13/16$ of its pool. Hence no proposed core can be rainbow. The soft, stopped and terminal maps are already valid. The root would give a valid map on at least half of $X$, impossible by the same estimate for the uniform pool $(X,\varnothing)$, which we include as one extra pool.

Consequently a first noncompact reachable local record exists. All its reachable descendants below it have justified offers, in particular every sibling at every edge in its live local cone. This gives the private-hole assertion even though validity of the first noncompact output was never needed. In particular, for any prescribed erasure menu the live holes cannot be confined to any one of its predicted sets, even modulo the sibling and a public map. Its cone must exceed the count and it escapes its list. The exact rule is independent of the record lists, allowing the conditional-probability choice. For any lossy run staying in the lists the entire induction would go through, which proves part 4. The geometric discard is common to all scales. Union bounding the other exceptions proves Theorem 1.

### 7.1 A single normalization against all completion strategies

Here the additional entries are important. Use **one** family of menus independent of the solver whose information cost will be measured. Fix the public maps, erasures, processing order, base completion entries and scale first. Construct the extra entries in children-first order. When treating $v$, all earlier choices have been fixed. Simulate the exact rule up to its children on the whole finite column space. For an edge $e$ and each **fixed** trial $F,B$, compute the local data $D$ of §6 *before* canceling either edge at $v$. Include eligibility of the trial (in particular validity of $F$), with a separate dummy outcome if skipped or ineligible. One more flag fits the count. On columns excluded in §5 use fixed defaults. Elsewhere run the formal computation without testing membership in any later success event. No compactness or moment success test is used to define these data.

Fix an eligible value $D=z$ of positive mass. The set $J$ is now fixed. In this fiber consider every partial certificate map on $J$ leaving at most $n_t/16$ rows out. Its success set consists of the columns on which it is valid. Greedily select a map covering the greatest as yet uncovered conditional mass, add it to the library at $z$, and remove its success set. Repeat at most $2^{8h}$ times, or until no mass is left to cover. These are finite choices with fixed tie breaking. The greatest remaining gain never increases and all gains sum to at most one. Thus for **every** such map $f$, including unchosen ones,
\[
 \Pr[f\text{ valid and }e\text{ live}\mid D=z]\le 2^{-8h}.        \tag{1}
\]
Indeed live columns are outside every removed set, and after the last choice the greatest possible additional gain is at most $2^{-8h}$. This works for all trials at $v$ simultaneously since the data are defined before either current decision. No statistical independence is being used. Proceed to the next vertex. Choose record lists only after these menus are fixed.

To condition on actual selection, let $\mathcal G$ be the common success event of §§5–7, before the extra discard in this subsection. Use the first reachable noncompact vertex at each scale, with its entire live local cone. Let $S_e$ be the event that $\mathcal G$ holds and $e$ belongs to this cone at its specified scale. Thus $S_e$ implies the edge was live. For a fixed edge and fixed trial,
\[
 \Pr[S_e,\ D\text{ eligible},\ \Pr(S_e\mid D)<2^{-4h}]\le 2^{-4h}
\]
by summing over data values. There are at most $2^{2h+o(h)}$ edge, scale and trial choices, using the public library bound and counting all possible erasure indices and endpoint slice pairs. Their total exceptional mass is below $2^{-h}$. For a column outside this additional exception, every selected edge and eligible trial there has data $z$ satisfying
\[
 \sup_f\Pr[f\text{ valid}\mid D=z,S_e]\le
           2^{-8h}/\Pr(S_e\mid D=z)\le2^{-4h} .                 \tag{2}
\]
The supremum is over the same near-complete maps on $J$. The conditioning uses $S_e$ as just defined, without further conditioning on the extra discard or the identities of the other selected edges.

In particular even with empty $F,B$, the conditioning reveals both children's proposed maps, the exact private holes and selection of this edge. Any solver returning a valid near-complete map on these rows has maximum conditional output probability at most $2^{-4h}$, since returning a particular map requires its validity. A map on a larger set may first be clipped to $J$. A list of $2^{2h}$ maps chosen after learning the data and selection can succeed on at most $2^{-2h}$ of this conditional law. This applies to arbitrary optimized mixtures of copies and spread certificates, and even to solvers chosen after the normalization. Full maps always exist by choosing a collision pair separately at every row.

This conclusion charges the **output map**, without charging how it was found. It says nothing additive about different edges. One source of column information could determine many outputs. Also, a protocol that never tries to certify these rows can still transmit their locations as holes. Free row-by-row choice among map entries would leave the output map unspecified.

### 7.2 Ambiguity in the proof below each live edge

There is a consequence for the search DAG itself. Use (2) with empty public map and empty erasure. The column determines an actual traversal of the quotient **starting at the child** on just $J$, continuing all the way to the original answer terminals of the quotient, ignoring the artificial stops. Process in parents-first order, collecting all arrivals at a vertex before routing it, and visit it only when some row arrives. Use §6's priority rule on the full vertex slice and restrict that routing to the arriving rows. Each row goes to one answer. This defines a full pair map on $J$.

Fix the observed data and the selection event as in (2). The proof, $J$ and the initial child slice are known. In a traversal transcript reveal at each visited internal vertex **only the identities and full slices of the children actually used by arriving rows**. If both are used, priority to the first on overlaps then determines the routing. If only one is used, all arrivals go to it. This suffices also at a vertex with multiple incoming paths because its slice is the same at every arrival. A report is ambiguous if more than one report is possible among columns with those data and selection and all previous reports. Singleton possibilities need no bits. All sets are finite and can be enumerated by a decoder with no time bound.

For width $w$ use $b_w=2\lceil\log(1+(|X|+1)^w)\rceil$ bits per ambiguous vertex, allowing an unused symbol. For equality use two bits. Indeed the four modes in §7 determine the used blocks and routing even on restricted arrivals, so there are at most four reports. In either case use an agreed enumeration. A correct transcript of length at most $2h$ bits therefore gives one of fewer than $2^{2h+1}$ possible full maps. By (2), its conditional event has probability at most $2^{1-2h}$. Summing over data with the stated selection probability bound and then over $k$ scales and at most $2L$ edges costs at most $2^{-h}$ more in total mass. No union over trial maps is needed for this corollary.

Thus, with the two additional discards totaling at most $2^{1-h}$, at **every** selected edge on the same column, this traversal of its private residual visits more than $2h/b_w$ ambiguous vertices, or more than $h$ for equality. Ambiguity here is measured after earlier reports and the conditioning in (2). The traversals for different edges may use the same descendants. In particular these counts cannot simply be multiplied by the cone size.

## 8. Theorem 2. A polynomial promised search with hard merges

### 8.1 Promise and answer complexity

Fix any constant integer $b\ge1$. For large $q$ let
\[
 d=\lfloor3s/4\rfloor,\qquad c=2q\log q,\qquad
 n=2^{\lfloor\log(m/(16c^2))\rfloor}.
\]
In particular $n=\Theta(m/(q^2H^2))$, $n/p\longrightarrow\infty$ and $d+3+b<k$. For $i=1,\ldots,d$ find the first cell of color $i$ among the first $c$ cells of position $i$. In positions $d+1,d+2$ find the first color 1 in the same manner. Success defines a code $z\in[c]^{d+2}$ of the indices. Failure has probability at most $(d+2)\exp(-c/q)=o(1)$. On failure with $y(1,1)=y(2,1)$ use the all-ones code. On other failures allow no rows. This fallback ensures that the whole-slice hard mask genuinely removes nonempty columns, for example a constant coloring. Successful columns will be called good in this section, independently of the exceptions in Theorem 1.

Split the pointer alphabet into low and high halves. For a fixed code use the following disjoint bands $i\in[n]$, all sharing the first $d$ pointers $z_{1:d}$.

* The bulk in band $i$ has the next two pointers $z_{d+1},z_{d+2}$, position $d+3$ fixed to $i$ and all other pointers from the low half.
* In the tag part of band $i$, position $d+1$ is a high value encoding $(z_{d+1},z_{d+2},i)$ injectively, possible since $c^2 n\le m/16$. Positions $d+2$ through $k-b$ are all $m/2+i$. Each of the last $b$ pointers independently ranges over $m/2+[n]$.

The row determines its code and band, including on tags. The starting predicate is equality with the column code, using disjoint sentinels for unmatched inputs. This is a restriction of the actual collision relation. It does **not** have a full-product root.

On a good column the prefix colors are distinct and the bulk has the designated collision in positions $d+1,d+2$. Each answer on a tag must use a tail cell (position $>d$). Taking one tag per band with all final digits $m/2+i$ makes the tail cell sets disjoint across bands. Hence any union of $u$ bands needs at least $u$ answers. All nonempty fallback slices need only one. In particular the hard masks on large unions are exactly the good columns there. Each tag is a genuine collision instance by $k=q+1$.

### 8.2 A chain with fresh choices

Use $n/4$ independent fair bits $\epsilon_l$ of the column from unused cells of the first position beyond $c$, by testing membership in the first half of the colors. They are independent of the searches and all tag tail colors. Start stage $l=1,\ldots,n/4$ with the suffix of bands starting at $i_l=3l-2$. Retire the first $1+\epsilon_l$ bands to one child and continue on the rest. At the next split retire the remaining $2-\epsilon_l$ of the triple and continue at $i_l+3$. After all stages dispatch the final suffix. A band interval for the matched code is two comparisons on the lexicographic row pair (code, band) against two column endpoints. Use a never-matched row sentinel outside all ranges and empty intervals for unmatched columns. Each split is an exact partition at every column, and on every good column both sides have private rows. The successive suffixes are distinct predicates with strictly shrinking slices.

For completeness here is a polynomial continuation inside the promise. Split a retiring interval by a binary tree on fixed band ranges intersected with its endpoints (use maximum and minimum). At a single band split the equality by row type and then by the $n^b$ possible final tag words, restricting the row label to fixed sets. For either a bulk band or a single tag word, the column knows a valid answer. In the bulk use the designated pair on success and the prefix pair on fallback. For the tag the column knows the whole row, so take the first collision. Partition by these choices in a binary tree on the at most $D_0$ answers using column restrictions on the equality. Such restrictions simply disable a label by a sentinel. This costs polynomial size, even with separate copies, since $b$ is fixed. Each descendant's slice is inside the starting slice.

Every chain suffix has at least $n/4$ bands, well above $h_0$. Fix a chain predicate and group all good columns by code. Take on the row side the last $n/4$ bands of that code, common to both choices of every bit. These give $c^{d+2}>M$ mutually isolated blocks in both directions. Each row fraction is at least $m^{-(d+3)}2^{-k}$ from a single bulk band. This exceeds $\rho_*$ since $(s-d-3)\log m-k-\log r\to+\infty$. Each column fraction is at least
\[
          (q^{-1}(1-1/q)^c)^{d+2}\ge q^{-7(d+2)}>\kappa(\rho_*).
\]
Indeed $q\ln(1-1/q)\ge-2$ by integration, so $(1-1/q)^q>1/8$. For the last comparison use $d\le3s/4$ and $a\ge16$. Thus all the large and ordinary geometric thresholds of 45N hold simultaneously on the same good column throughout a chain of $\Omega(n)$ distinct predicates. The joint slice tuple of these fixed predicates reveals all $n/4$ bits from the intermediate suffix lengths. Conditional on any good starting code, any list of $2^h$ such tuples succeeds with probability at most $2^{h-n/4}$. This is true even though the slices at every fixed column really are disjoint across different matched codes.

For a pure equality variant keep two channels, say odd and even bands. Start by splitting by channel. At stage $l\le n/4$ in each channel retire its first remaining band. To introduce fresh bits, let the two vertices before the retirement be indexed by $u=0,1$ and carry channel $u\mathbin{\mathrm{xor}}\epsilon_l$. A vertex after retirement keeps its old channel and has both next-stage vertices as children. Exactly one continues its channel at the given column. At the first split use the two first-stage vertices. Every test is equality with a channel digit, excluding retired bands on the row side. At the end dispatch by band as above. Each channel initially has $n/2$ bands and retains at least $n/4$. In forming the diagonals at a channel vertex use (code, channel) classes on the column side, losing only a factor two there. Each vertex reveals the current bit by its channel. Both channels occur in the connected graph from the first split. The switching edges here are necessary over the column universe but only one is used per switching vertex at a given column. The two-comparison chain above avoids this qualification.

### 8.3 An optimized copy lower bound, with its loss threshold

Work inside the promise at a fixed good column. Start with arbitrary valid answer pairs. Allow any number of restrictions, any valid copying from prior offers with arbitrary row-by-row source choices, and spread inferences assigning a core to a row from a pool **inside the starting slice** with residual spread at least $r$. Allow arbitrary pool sizes, any core of size $\le q$ contained in the receiving row, and even arbitrary derivation graphs. Require validity of inferred labels. This includes the $P_t$ operations at every scale, plus copying. Even replacing $r$ by any number $>n$ works.

No tag can receive an inferred core. Such a core would have to contain a tail cell, because the prefix is rainbow. All rows of its pool are tags, since the tail values of the bulk are low. Some position is outside the core. At that position the pool has at most $n$ possible values (one for a prefix position), so a singleton has probability at least $1/n$. This contradicts spread. Thus every offered tag must still have a pair. Copying from anywhere in the promise cannot change this conclusion.

There are $n^{b+1}$ tags at the starting slice. Partition them into $n^b$ matchings of size $n$ by the vector of final digit offsets modulo $n$ from the band number, using zero-based residues. Every matching has disjoint tail cell sets. For any **fixed map** serving at least half the tags, one matching contains at least $n/2$ served rows. It can only be realized by this policy if all these labels are pairs. Conditional on goodness and code, each necessary equality has probability at most $1/q$, since it uses at least one fresh tail cell, and these events are independent across the matching. Prefix-prefix pairs are impossible. Thus for any preselected $2^h$ maps per starting slice, the probability some map is realizable and serves half the tags is at most
\[
                         2^h q^{-n/2}=o(1).
\]
The same argument works after fixing the stage bits, and at a suffix with $u\ge n/4$ bands with $u$ replacing $n$. This lower bound concerns the transmitted **whole map**, even if the policy and its copy sources are chosen with full knowledge of the column. The number of omitted rows at the start can be as high as $n^{b+1}/2$. For any fixed polynomial miss budget choose $b$ large enough since $n\ge q^{a-3}$ eventually. In particular $b=2$ suffices for $n_{k-1}/4=r m/4$.

**Where it breaks.** The entire tag set is determined by the starting slice and has polynomial size, below $\gamma_k|X|=r^k$ for fixed $b$. Erase it and copy the designated bulk pair, or the fallback pair. The erasure is predictable even down the chain. More generally at a fixed code every tag lies in the seeds of $P_k$ on a good column whenever all its proposed labels are valid, by the same spread argument. There is no obstruction here to a policy paying the full seed allowance. Nor does the argument allow extra spread sources from outside the promise. This explains both the sharp distinction between pair transmission and erasure on this family and why Theorem 2 cannot realize the fixed rainbow pools of Theorem 1 on its thick parts. Indeed the bulk pair covers all but polynomially many rows, whereas $n_j$ is superpolynomial.

### 8.4 What incidence alone counts

An induced diagonal only excludes crosses with its **selected row sets**. It need not bound whole slice sizes. Adding a common row set outside those blocks is possible even with two comparisons, by putting those rows first in both orders and ordering the block labels oppositely. Even for pure equality, where whole blocks are disjoint, the bound on their average row fraction is not a bound on the number of vertices using them. The chain uses compatible codes at all its stages. The promise and the hard-mask restriction are both essential qualifications. The example addresses deductions from the local packing and edge constraints, and gives no small DAG for the unrestricted root.

## 9. More comparisons and branching states

Theorem 1 extends to intersections of $2\le w\le \lfloor s/16\rfloor$ triangles. Replace $g$ by $D^w$, the slice count and maximum erasure menu size by $(|X|+1)^w$, and the exponent 2 on $|X|+1$ in $d_*$ by $w$. The new count is $\Omega_a(m/(wq^4H^2))$. The two-comparison result uses the same formulas. Here are the details.

Take tuples of depths and intervals. At fixed depths distinct tuples are disjoint on each side. Incomparable tuples are strictly reversed in some two coordinates and give the same two cross exclusions. A chain stays within every comparison after the same enlargement. To see that $M$ chains suffice on the retained set of $u$ elements, take a bipartite graph with two copies of the set and edges from the left to strictly larger right elements. A maximum matching of size $f$ gives $u-f$ chains by linking matched elements. Each has at most one predecessor and one successor and strict order excludes cycles. From unmatched left elements follow unmatched edges to the right and matched ones back. No unmatched right element is reached, since flipping a shortest such path increases the matching. Every edge is covered by the unreached left and reached right elements. Indeed any reached matched left element came from its matched partner, and every unmatched edge from a reached left element is traversable. Exactly one endpoint of each matched pair is in this cover, and no unmatched endpoint is in it. At least $u-f$ original elements have neither copy in the cover, forming an antichain. Thus $u-f\le M$.

Since $D\le q^2$ eventually for fixed $a$, $g\le q^{s/8}$. Hence $L(gM+1)q^{-s}=o(1)$ and $g\gamma_j=o(e_s/L)$ still hold, using $s\le q/(8a)$. The logarithms of the slice count and all geometry factors are $O_a(q^2H)=o(h)$. In the enumeration of §7 a nonlocal bundle is determined by the original slice and status, irrespective of the number of rectangles in it. The stated replacements therefore preserve the bounds there. This argument uses binary inferences, including for the wider lines.

For DAG Stabbing Planes use the following convention. A state stores a set $S$ of integer inequalities. Start empty, split on $A,\bar A$ and keep subsets of $S\cup\{A\}$ and $S\cup\{\bar A\}$ on the respective edges. At leaves require real infeasibility of the input and stored inequalities alone, with no unstored path assumptions. If every state stores at most $w-1$ inequalities, a binary semantic proof of width at most $w$ suffices. Use the clause $C_S=\bigvee_{B\in S}\bar B$ as its boundary. The two child clauses imply it by the split. At leaves a nonnegative combination of input and stored inequalities gives a false constant. To verify existence, eliminate a real variable by combining every lower with every upper bound using positive integer multiples canceling that variable, retaining independent rows. The remaining system describes exactly the projection, since the maximum lower bound must be at most the minimum upper bound, and a missing side imposes no such condition. Induct until a false constant occurs and expand the combination, collecting coefficients per original inequality. This uses integer input rows or rational rows after clearing denominators.

Carry $C_S$ on each working row, using tautologies for stored rows and weakening inputs. Add the scaled rows one by one in this context and remove the false constant. This needs one extra inequality per line and polynomially many lines in input and branching size ignoring bit cost. Theorem 1 applies to this resulting DAG within its size threshold. It does not lower-bound unrestricted storage or imply that an original branching state has to correspond to every vertex of the cone.

## 10. Status

[GGKS Question 10.1, p. 23](https://theoryofcomputing.org/articles/v016a013/v016a013.pdf) asks for lifting for intersections of triangles. The argument here is a necessary condition for a particular collision lift. The equality refinement is direct, with no claim that an equality simulation preserves holes, live edges or the original DAG. Neither a general lifting theorem nor an unconditional superpolynomial lower bound for unrestricted-coefficient width-two DAG $R(\mathrm{CP})$ follows.

The remaining problem can be stated quite narrowly for this method. For the full root, either rule out the simultaneous graph of private residual pools in Theorem 1, or construct small public libraries and predictable erasures that allow the **recomputed** records to stay inside their lists on more than the exceptional mass of columns. A small union of holes in a single run does not give a short description of where they are across runs. Theorem 2 proves a real price for copying before erasure, and also shows why that price cannot simply be charged after erasure. Full DAG Stabbing Planes additionally needs control over arbitrarily wide stored contexts, for example a reduction bounding storage or a different bound on the number and geometry of their slices.

## 11. Reproduction

From the repository root run

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -W error -B rhofloor/sketches/blueprints/seam_46n_merge_certificate_control_width2_dag_rcp/probe_seam46n.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -O -W error -B rhofloor/sketches/blueprints/seam_46n_merge_certificate_control_width2_dag_rcp/probe_seam46n.py)
```

Both runs exited zero with identical output ending in `PASS seam 46N`. The probe counts 1,024 small set operations and 725,760 prefix orders by subset dynamic programming. It exercises 212 mixed permutations with 300 genuinely retained comparable pairs, checks restored soft columns and both cross directions for hard columns, and exhausts the four routing modes on five parent rows. The cancellation test uses actual pair domains and a scaled one-row tolerance, separately checking the auxiliary seed count. The greedy test considers all 648 potentially valid near-complete maps on five disjoint binary-color rows up to one omission, with both retained and discarded selection fibers. There are 4,096 tests of decoding on a diamond with erasures. The promised model uses 64 good columns and a nonempty easy fallback, 256 private splits and 3,840 directed off-code tests. The 81 exponent cases use $q=2^{64},2^{96},2^{128}$ with three choices each of $a$, width regime and scale. They check inequalities by integer bounds on exponents. Small finite examples test individual operations and need not meet the asymptotic hypotheses. The proofs supply the asymptotic claims.
