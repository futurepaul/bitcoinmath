# Seam 58N · Common decisions on rainbow pools and ternary replay

Stage 1 · Lane N · base `6a6a292` · [Exact probe](probe_seam58n.py). All logarithms are binary. I use [56N, loops 1–3 and 5–6](../seam_56n_multibranch_matching_trees_and_closed_entrance_vc_rcp/SEAM_REPORT.md) for the crossing, spread estimate, order lemma and prior controls.

## Results

* **A necessary condition for closure.** In a short proof there is one spread pool and one large family of columns on which **no** fixed row decision, even one omitting a $1/(16H)$ fraction of the pool, serves as much as a $2^{-z}$ fraction of the columns. On each column we allow **any** balanced split respecting the edges, optional choices and common collision shortcuts. The interval itself can depend on the column. This is a restriction on the best agreement after choosing the splits, including reordering separately on each column. There is also a fixed-interval version. See (4).
* **Arbitrary-width stored SP.** A bound on the information needed along a path replaces the per-split shattering cap. A budget of $q^{\eta+o(1)}$ bits of advice on every descent gives $L>q^{(a-1-\max(1,\eta)-\epsilon)k}$ under the conventions below. For partial decisions one can pay for the logarithm of the sum of the shattered-set counts along whole paths, times $O(A)$. The old per-split hypothesis implies this test at its old exponent. A joint path dimension $q^\beta$ costs **3** instead of 4 in that exponent, even for exponentially many vertices. No bound on the number of signs in a leaf certificate is used.
* **Distinct width-two vertices.** Protect all vertices of global price at most $T$. In one state almost every remaining column requires many distinct high-price entrances under **every** allowed bisection. Across different columns one can force **fresh** high-price slots alongside successive shattered row sets by conditioning on rounded cuts, excluding a small common set of rows. The charge is quantitative but still polynomial without an extra hypothesis. The codebook transfer alone separates membership traces, with no injectivity on vertex identities.
* **Exactly seven live signs** are necessary and sufficient for a closed saturated width-three stall under pair trials with a binary solver and a ternary table on each triple, exporting forced letters on that triple. The 123-line example has 26 residual words. Exporting off the triple kills it. **Even an exact solver for the whole residual ternary system** under every pair stalls on a separate 21-sign, 179-line proof. More generally there are $O(d^2)$ live signs sufficing for this stronger stall at width $d$ under all trials through $d-1$. The minimum for the stronger oracle at width three lies between 7 and 21.

The unconditional superpolynomial bounds for width-two Boolean-semantic DAG $R(\mathrm{CP})$ and unrestricted stored DAG SP are unresolved here. The replay examples use different inputs. No width-three exponential bound or class separation follows.

## Loop 1 · Following one rainbow subpool

### Model and one imported estimate

Let $q$ be a large power of two, $k=q+1$, $a\ge16$ fixed integral, $m=q^a$, $H=1+\log q$, $A=akH$, $U=m^k$. Use the pointer–color formula of 56N. Each position selects at least one of its $m$ cells. Each cell indicates at least one of $q$ colors. Use prefix OR gates with the three clauses for each equivalence and a final unit. Forbid two selectors at different positions together with both indicators of the same color. The one-hot crossing has rows $X=[m]^k$ and uniform columns $Y=[q]^{km}$. Evaluate gates on their own side. Only collisions can fail. Write $K_x$ for the selected cells.

Work with $V\le U^2$ ordered slots, counting polynomial overhead. The root is full. Edges point to earlier slots. Each nonterminal ambient slice routes **every** row to a containing child, at most five children per nonterminal. Terminals are direct exits, excluded from the bisected index set. Fix routes at each column. A terminal gives a specified failed input or has empty slice. For binary semantic proofs use the falsity sets of the disjunctions and coverage by premise falsities. Each oriented affine sign takes a prefix of one fixed row order since its two scores separate on the crossing. Use exact tie breaking. For stored SP start empty, split on Boolean complements and keep any subset of the old store plus the chosen answer. Use truth of the store. At a leaf eliminate real variables in the common infeasibility certificate by pairing lower and upper bounds. Expand the negative constant as a nonnegative combination $I+S$ of input and box slacks and stored slacks respectively. The true store implies $I<0$. Widen to that comparison and bisect the collected sum down to a negative input. This costs polynomially many slots per leaf and works at arbitrary store width. Use the actual real inequalities. A path-specific certificate without common justification at the leaf would invalidate this simulation.

Take an integer information budget $B\ge1$ and set
\[
 r=2^{30}qH(A+B)<m,\quad R=r/(64H),\quad p=R/(2048q)=8192(A+B),
 \quad c=1+1/(8H),\quad \tau=1/(16H).                             \tag{1}
\]
A pool $(P,Q)$ has $Q\subseteq K_x$ throughout, $|Q|\le q$, and each nonempty $J$ occurs in $K_x\setminus Q$ on at most an $r^{-|J|}$ fraction of the rows. A partial map labels rows by subsets of $K_x$ of size at most $q$. A column validates it if each issued label contains a collision. For **any one fixed** such map on a fixed pool with coverage at least $1/(64H)$,
\[
 \Pr_Y[Q\text{ rainbow and map valid}]\le 2^{-p}.                    \tag{2}
\]
This is precisely 56N (2). Its fragment argument uses $R,p$ as in (1), $p\ge H$ and $(4p+H)256/R\le1/q$, independent of how $r$ was chosen. It prescribes an injection on the unpinned members of each issued label avoiding its pinned colors, conditional on rainbow pins. A single realized prescription refutes validity. In particular (2) requires the entire map to be fixed on the tested column family.

### States and splits

Take $D=\max(1,\lceil\log V\rceil)\le3A$ or an upper bound through $3A$. At first use the whole graph, $P=X$, $Q=\varnothing$, and all columns. In a more general start allow a fixed pool, columns $C$ of absolute mass at least $2^{-4A}$ with $Q$ rainbow, and at most $V$ slots per column. Allow protected exits to earlier maps valid on the pool wherever needed, with at most $2^{6A}$ possible individual exit maps including the terminals. At an admissible singleton a bundle of at most five of these maps must cover the current pool. The maps used then must be valid on their **entire** issued domains inside that pool. Loop 4 supplies such a start.

The current set $I_y$ of slots has size $s$, with the same size at each column in $C$. Pad by empty slots if necessary. An entrance is the start if present or a slot with an incoming edge from the original interval outside the current set. Let $E_I$ be the union of entrance ambients. A row is admissible if it belongs to $E_I$ and no full-slice route from any slot inside $I$ at that row goes outside $I$ within the original interval. Protected and terminal exits are exempt. Require admissibility of **all** of $P$ at each $y\in C$.

Split $I_y$ into an earlier half $J$ of size $\lfloor s/2\rfloor$ and the rest $K$, with no edges from $J$ to $K$. A row can go left if in $E_J$, and right if in $E_K$ with no route there from $K$ to $J$ on the row. An inherited entrance persists and any such crossing route enters $J$. Thus at least one choice works and each allowed child is admissible. At a singleton only exits can be used. All statements hold if only the original ordered halves are allowed, or if all balanced down-sets are allowed and the choice varies with $y$.

Maintain, at depth $i$,
\[
                 |P|>c^{D-i}s\,r^{k-|Q|}.                            \tag{3}
\]
For the full start require $c^D V<(m/r)^k$. The proof can also multiply the right of (3) by any common factor $F\ge1$ if the initial inequality still holds.

### One decision on many columns

A decision fixes a domain $D_0\subseteq P$ of size at least $(1-\tau)|P|$ and for every row there a left bit, a right bit or a specific label. It serves $y$ when the labels all collide and **one** allowed split at $y$ works for all the bits there. The holes and every label are common. The split and even its entire vertex membership need never be transmitted. Fix a decision serving a fraction at least $2^{-b}$ of $C$, retaining any served subfamily of at least that mass and choosing a witnessing split at each of its columns. Charge $b$ bits.

For each bit class separately partition its rows with child weight $u=c^{D-i-1}s_{\rm child}$ (times $F$ if used). While the remainder $S$ exceeds $ur^{k-|Q|}$, choose free pins $J'$ maximizing $r^{|J'|}|S_{J'}|$, where the subscript requires containment. Remove the entire slice, with fixed ties. The empty extension beats full pinning, and comparing to further extensions proves spread. Each slice satisfies (3) for the child. No pin extension is used twice in a class.

Issue the new pins on those slices, together with the decision's labels. This one fixed map has coverage greater than $1-\tau-1/c>1/(64H)$. By (2), except on absolute mass $2^{-p}$, at least one removed slice has rainbow pins on each served column. Retain a single such slice and the subfamily where its pins are rainbow. To see the cost precisely, at most half the served mass is lost to (2) under the ledger below. Encode a candidate slice by one side bit, the sorted new cells with one continuation bit and $\lceil\log(km)\rceil$ bits each, then one stop bit. These are prefix-free. Assign each surviving column a witnessing code. Some code of length $l$ takes at least $2^{-l}$ of the survivors by Kraft's inequality. Select it. The entire slice is admissible on the selected columns, regardless of how the individual splits were chosen.

Over the descent, new pins are disjoint, so the total loss in log mass, including exceptional halves, is at most
\[
             4A+\sum b+3D+k(1+\lceil\log(km)\rceil).
\]
For $\sum b\le B$ this is below $p/2-40A$ for large $q$, even at intermediate steps. At a singleton freeze the at most five exit maps by pigeonhole, losing at most $30A$ more (include an empty choice). Their first-available union is valid and covers the entire pool, contradicting (2).

**Self-attack.** Picking one surviving row would not preserve (3), and picking the most popular *entrance* can lose a whole row class. The selection pays for new pins only after forming a fixed map on both bit classes. If the omitted rows varied with the column, the map tested in (2) would vary too. This is why the holes must be part of the common decision.

## Loop 2 · Agreement, entropy and flexible order

Set $B=Dz$ with $z$ a positive integer. Under (1) and the initial (3), some reachable nontrivial state of loop 1 has
\[
 \boxed{\quad \max_{\text{common decisions }d}
        \Pr_{y\in C}[\exists\ \text{allowed split serving }d]<2^{-z}.\quad}        \tag{4}
\]
Here and below probabilities on $C$ are relative unless specified. Otherwise choose a decision of cost $z$ and continue through every level. In fact the state has absolute column mass at least $2^{-p/2+40A}$, all current pins rainbow and all current rows admissible. At any state the earlier choices can depend on the full remaining family. If the graph and edges are fixed and only fixed halves used, this yields one fixed interval. If the stronger freedom of all balanced down-sets is allowed, $I_y$ may vary. The argument does not give both conclusions at once.

Equation (4) holds simultaneously against arbitrary dictionaries of decisions. A list of $M'$ common decisions helps on less than $M'2^{-z}$ of $C$. In particular every random variable encoding a valid decision on the current columns has maximum atom below $2^{-z}$ and Shannon entropy above $z$. This remains true if the encoder can pick a different split or use a different continuation on each column. For example, a set of columns of relative mass $\ge2^{-z}$ cannot even agree on the required choices outside a common $\tau$ fraction of the rows. With fixed splits and no labels, more than $\tau |P|$ rows must have **both** forced polarities somewhere in that set. Otherwise omit those rows and choose the unique forced polarity where one exists.

### Advice for arbitrary stores

More generally let a procedure at each split send a prefix-free message, possibly dependent on the preceding common history, from which the decision is determined. For each column there must be a working message and split. For every possible descent by the procedure, charge the sum of the message lengths on that one path. If it is at most $B$, then at each step some message reaches relative mass $\ge2^{-\text{length}}$. Use that message in loop 1. This proves the impossibility of (3) at the full start. The procedure must continue to apply on the resulting admissible subpools. It can be specified on all rows in advance, with arbitrary decisions off the admissible rows.

One concrete fingerprint is the vector of active store truth sets at the entrances of the earlier child. Send their union, or any total completion of the forced bits. For a fixed binary decomposition with a deterministic choice of decisions at each node for each column, let $f_\pi(y)$ be the sequence of fingerprints along path $\pi$ (each fingerprint includes any holes or shortcuts needed for decoding, and the hole budget must hold on each reached subpool). For instance one may send just the changes in active stores, with the decoder retaining all older values. Put
\[
 I(y)=\max_\pi -\log\Pr_{Y'}[f_\pi(Y')=f_\pi(y)] .
\]
Use codes of rounded-up negative log conditional probability under the original column law at each node given its ancestor sequence. Existence follows by assigning successive dyadic intervals in nondecreasing length order, since the Kraft sum is at most one. Costs telescope to at most $I(y)+D$. No independence of fingerprints is needed. Restricting the initial columns to any set of mass at least $2^{-4A}$ is allowed. Consequently under $c^DV<(m/r)^k$,
\[
                   \Pr[I(Y)\le B-D]<2^{-4A}.                         \tag{5}
\]
This controls even the expected maximum description cost. A small entropy **separately on each fixed path** need not control this expectation. In particular a bound of $2^b$ on the number of sequences for **each** path gives a useful sufficient condition with $B=b+2D+2$, by removing the union of the fibers of absolute mass below $2^{-b-D-2}$ over at most $2^D$ paths. Fingerprints may use arbitrary-width stores. If a single global fingerprint determines every decision, one can just condition on a heavy value once and pay its log cost once.

For a procedure as above with $B\le q^{\eta+o(1)}$ and fixed $\epsilon>0$ with positive exponent, the bound for the full graph is
\[
               L>q^{(a-1-\max(1,\eta)-\epsilon)k}.                  \tag{6}
\]
Indeed $\log_q r\le1+\max(1,\eta)+o(1)$, $c^D=q^{o(k)}$, and $V\le(L+1)\operatorname{poly}(q)$ for the actual conversion. Use strict slack. For learned-ban graphs one must bound the actual expanded search size $V$. The conversion factor to $L$ here applies to the two direct models.

**Self-attack.** If each of two binary fingerprints partitions four equiprobable columns into pairs, their joint price can be one bit for coincident partitions or two for crossing partitions. Repeated occurrences of the same fingerprint need no new information. Merely adding marginal entropies can overcharge, and treating all levels as one marginal can undercharge. Also, shattering many rows on an exceptional set of columns is consistent with very high agreement elsewhere. Even a uniformly full cube on $d$ rows, extended by constant rows to a pool of size $\ge d/\tau$, admits one common decision after omitting those $d$ rows. This last illustration concerns traces on that domain only. A global proof needs the procedure on all reached subpools.

## Loop 3 · A single potential over all paths

Here use a fixed decomposition, with a fixed partial column at each split. Index coordinates by **(split, row)**. On admissible rows write 1 for left only, 0 for right only, and a star for both choices. Put stars also on inadmissible rows. Use no shortcuts in the following count, or send their exact data separately and put stars where they solve a row. For a root-to-leaf path $\pi$ let $\Phi_\pi(C)$ count the subsets of its coordinates shattered by $C$, with every pattern required without stars. Count the empty set once when $C$ is nonempty. At a node $v$ use
\[
      M_v(C)=\sum_{\pi\ni v}\Phi_\pi(C),\qquad
      J=\left\lceil\log M_{\rm root}(Y)\right\rceil .
\]
The sufficient budget in (1), before any additional shortcut charge, is
\[
                         B=D+(1+\lceil\log U\rceil)J+1 .             \tag{7}
\]
In particular the old separate caps can be replaced by this **one** logarithmic potential bound.

At a current coordinate $x$ let $C_b$ force $b$ there. For each path through this node, sets shattered on either side omit $x$ and are shattered in $C$. Every set on both sides contributes a second set with $x$ adjoined. Therefore $M_v(C_0)+M_v(C_1)\le M_v(C)$. Predict the larger side, ties to zero. For a target column, whenever a forced bit disagrees, record its row and restrict to columns forcing the opposite of the prediction there. Recompute the **whole** prediction after each mistake. At termination the final prediction fits both forced polarities of the target. Use one continuation bit per recorded row and an end bit. This is a prefix-free code within the current state.

Keep the subfamily corresponding to the selected message, and then the rainbow child subfamily of loop 1. It is contained in the successive mistake restrictions used by the decoder. On moving to either child, paths are dropped and the remaining summands cannot increase. Thus there are at most $J$ mistakes **in total** along the actual descent. The decoder can use the surviving family at a new level since it is common history. In particular there is no need for two independently decoded path completions to agree at their common prefix. This proves (7).

* A path has at most $DU$ coordinates. If its partial dimension is at most $h$, then $J\le D+1+h\log(1+DU)$. For $h=\lfloor q^\beta\rfloor$, (6) gives $L>q^{(a-3-\beta-\epsilon)k}$.
* If just each split has dimension at most $h$, every shattered set on a path projects into the shattered families at its splits. Hence $J\le D+1+hD\log(1+U)$, recovering $a-4-\beta-\epsilon$ at exponential size. The direct bound $J=O(hA D)$ suffices even with much larger dimension at selected splits. For example, a single unrestricted block of $hD$ binary row choices and constants at all other levels has $J\le D+hD$ despite dimension $hD$ there.
* At a state satisfying (4), fix any witnessing split per column in advance and any common row subset of size at least $(1-\tau)|P|$. Even there a family $C'$ of relative mass $\ge2^{-z/2}$ shatters $d$ rows whenever
\[
           2+(1+\lceil\log U\rceil)\lceil(d-1)\log(1+U)\rceil
                     \le z/2 .                                     \tag{8}
\]
Indeed the one-node code under dimension $<d$ costs less than the left side, giving a decision on at least a $2^{-z}$ fraction of $C$. This contradicts (4). In this application the bits refer to the already chosen split, while service in (4) allows any split.

**Self-attack.** Stars cannot be included on *both* sides in the potential recurrence. On `00*,10*,11*`, the stars in the third position force neither bit. Counting the entire family twice would double the potential. Also the data in (7) consist of actual row indices. Replacing their costs by one bit each without a decoding argument loses a factor of order $A$. No such saving is assumed.

## Loop 4 · Price protection, row codes and fresh slots

Use width two, a fixed proof and fixed routes. For a slot take all demands from the full slices of its parents, with the full root demanded. Its price is the maximum number of demands for which **both** crossed pairs of every two demands fail the original ambient. Fix $1\le T\le U$. Protect the root and all slots of price $\le T$. Use the two-sign order lemma of 56N (6) with $d=2$. At a protected slot at most $T$ fixed orders have maximal prefixes inside the ambient covering all demands. The two exact comparison cuts specify the entire prefix vector. Empty demands need no orders. Use one full order at the root.

### Locating a genuinely failed public proposal

For this application it suffices that
\[
                         4c^D V^2 T < (m/r)^k .                     \tag{9}
\]
Count terminals separately as exits. Use the public sweep of 56N loop 1 with weight $c^D V$ per order. For clarity, delete marks from earlier orders, and at each remaining row $x$ propose pins in $K_x$ having a pool above that weight in the available prefix through $x$. They need not be witnessed by a pool containing $x$. Mark failures only after the order. More than $c^D V r^k$ failures there would give a maximizing slice as in loop 1, whose last row qualified. Process all orders when marking. By (9) at most a quarter of $X$ is marked. Use proposals only inside the actual prefixes.

The fixed full root map has coverage at least $3/4$, so off mass $2^{-p}$ it has a rainbow proposal. Choose the first active rainbow proposal in sweep order. There are at most $U^2$ possibilities since (9) bounds the number of orders by $U$. One start and one proposing pool work on mass $\ge 1/(2U^2)$. All strictly earlier protected exits have valid maps wherever needed on this pool. Indeed the pool excludes their earlier marks and none of their active proposals failed. Take their first available label. Each exit is described by its index and at most two exact cuts or by a terminal, fitting the $2^{6A}$ allowance. The interval consists of the start and private descendants before protected exits. Its size is at most $V$, and the start pool satisfies (3). Its start is last in any fixed topological ordering of this reachable interval, so use that ordering, or require the start in the later half whenever present. This ensures every earlier entrance counted below is private. The allowed balanced choices always include an ordinary topological bisection.

Now (4) applies with $B=Dz$. For example $V\le q^{\lambda k}$, $T=\lfloor q^{\gamma k}\rfloor$, $z=q^{\theta+o(1)}$, $D\le q^{\delta+o(1)}$ suffice if
\[
               2\lambda+\gamma+1+\max(1,\theta+\delta)<a .            \tag{10}
\]
Here $\delta=1$ always works and $\delta=0$ is available at polynomial size. A protected-only interval cannot support the hard state. Neither can an interval solved on the pool by one common collision label. These observations exclude using the cheap clean entries or the four-bit core of 56N loop 5 alone to witness (4) under this sweep. The latter branch has a common collision shortcut. Grafting an independent proof elsewhere does not protect that other proof from (9).

### Many entrances at once

On $N=|P|$ rows, round a prefix length $t$ down to a multiple $l$ of $\max(1,\lfloor N/b\rfloor)$ and omit the possible ranks strictly above $l$ through $\min(N,l+\mathrm{step}-1)$. The omitted set is determined by the bin, has size at most $N/b$, and there are at most $2b+1$ bins. Off it the cut is exact, including when $t=0,N$.

Fix $S\ge1$, $b=\lceil 4S/\tau\rceil$, and
\[
 u=\lceil\log(2(2b+1)^2)\rceil,\qquad
 v=\lceil\log(1+V(2b+1)^2)\rceil .
\]
An entrance contributes its ambient on exactly the rows where it is an earlier entrance and its two signs pass. This union avoids all forced-right rows. If $g\le S$ entrances suffice to cover all forced-left rows for *some* split, use their rounded union and default right, omitting at most $\tau N/2$ rows. By (4), the fraction of columns admitting even one such split is less than $2^{gv-z}$. The $g$ indices and bins include padding. In particular this rules out all such splits **simultaneously** on almost every column when $gv\le z/4$. The indices can vary from column to column. With $w$ signs replace 2 by $w$ in the bin exponent and take $b\ge2wS/\tau$. The statement prices the actual number of signs used for decoding.

### Multiple incompatible choices and disjoint charges

Here is a version where the same vertices cannot collect the charge twice. Fix **any** allowed split at each column of the hard state for the rest of the argument. Let $j,g,d\ge1$ satisfy (8) and
\[
 S=jg,\qquad gv\le z/4,\qquad j(gu+A+4)\le z/4,\qquad
 jd\le\tau N/2,\qquad z\ge 16.                                     \tag{11}
\]
There exist $j$ pairwise incompatible columns, each with $g$ newly charged earlier entrances of price $>T$. At each step the forced-left rows **remaining after all earlier charged entrances are allowed free** need more than $g$ additional entrances on the retained domain. Each step also has a fresh shattered $d$-set of rows. The incompatible columns need not be consecutive nodes of a matching tree.

Start with $C$ and the whole domain. After a step condition the remaining columns on the earlier-entrance indicator and the two rounded cuts for each newly charged index. Take a heaviest class, losing at most $gu$ bits. Remove the common uncertain bands and the current $d$-set. For previous indices the union of contributions on the retained rows is now fixed. Total holes never exceed $\tau N$ by (11). At the beginning of any step at most $\tau N/2$ holes are due to previously charged cuts, and rounding another $g$ still fits that half of the hole allowance.

In the current family, the columns coverable on the retained domain by the old union plus $\le g$ further earlier entrances have mass less than $2^{gv-z}$ **relative to the original $C$**, by the same dictionary argument with the old union fixed. The current family has relative mass at least $2^{-z/4}$. Also remove, temporarily, all fibers of individual forced bits at individual rows with relative mass below $2^{-A-4}$ **in the current family**. Their union costs at most $2U\,2^{-A-4}$. More than half the family remains. By (8) it shatters $d$ rows in the retained domain.

Choose the all-ones witness there. Its forced-left rows require more than $g$ new entrances besides the free ones. Take a minimum such cover and charge $g$ of its new indices. Every charged member has a private witness relative to this cover by minimality. No previously frozen contribution can cover a row of the shattered set, because that row also has a forced zero. Keep **all** columns of the pre-removal current family forcing zero at the first of these rows. This costs at most $A+4$ bits by the pruning step. Apply the conditioning and deletion above. Every future chosen column disagrees forcibly with this witness on that row. This proves the claim under (11), including disjointness of the charged index sets.

For instance at polynomial $V$, choose $z=\lfloor q^\theta\rfloor$, $2<\theta<a-1-\gamma$ and $j=\lfloor q^{(\theta-1)/2}\rfloor$. Taking $g=\lfloor z/(1000j\log z)\rfloor$ and $d=2$ gives (11) for large $q$ ($u=O(\log z)$, $v=O(\log q)$, $N>r$). Thus $\Omega(z/\log z)$ **different** private vertices can be charged over $j$ incompatible choices. In particular, if the number of vertices above the specified price is subpolynomial in proof size, no polynomial proof is possible. A common set of $O(j)$ such vertices is insufficient for these parameters. Nothing here excludes an unrestricted polynomial supply of entrances.

### Codebook attack

The [56F code step](../seam_56f_beyond_halfk_universal_comp_and_unrestricted_b2_formulas/SEAM_REPORT.md) does transfer to the shattered rows. Pick $\lceil\log d\rceil$ columns coding the row indices. Forced 1 implies earlier entrance membership, forced 0 excludes it. No two rows have identical **membership vectors** over all earlier slots at those columns, since even their ORs differ. More strongly, over all the patterns on those rows, using at most $l$ arbitrary two-sign entrances per pattern would require
\[
                         2^d\le(1+V(d+1)^2)^l .
\]
Here each order has at most $d+1$ cuts on the rows. The code step alone does not separate **names**. A single moving prefix already distinguishes two rows. In the tag construction of 56N the same equality slots serve different symbol fibers. Conditioning and a *fresh* forced zero in the argument above are what bar recharging.

**Self-attack.** The $g$ chosen slots are necessary relative to a selected minimum cover. They need not occur in every minimum cover, and the conclusion does not assign a separate vertex to each of the $2^d$ patterns. Even (4) on an isolated fixed cut can be mimicked by independent column bits, one per row block, with only linearly many slots. For $n$ equal blocks and a fixed assignment on $n-h$ entire blocks the agreement mass is $2^{h-n}$. Closure is used to produce (4) on an admissible rainbow pool *after* the protected sweep, with shortcuts and freedom of splitting. The restriction $jgu\le z/4$ is still a real loss.

## Loop 5 · An exact next minimum with a ternary table

Use separate finite inputs. A word is a conjunction of true signed letters. A ban forbids it. Use the saturation and permanent outer rules of 56N loop 6. Specifically, for a width-$d$ conclusion take its falsity and one true literal of each of its at most two premises in all possible ways. Include input failures and, **before** fixing paid names, every impossible or individually input-failing word through arity $d+2$ on actual line names. Erase true permanent letters and discard words with false letters. Keep all binary consequences and directed substitutions through $d+2$ justified by inconsistency of an antecedent with the binary theory or forcing all letters of a ban under that theory. Restart on new facts or learned bans. Try all consistent signed seeds of length through $d-1$ not already containing a ban. Failure bans the seed, which can be reused indefinitely. Count live names before identifying equivalents. A model avoiding all extracted bans would make every line true by induction, impossible at the empty conclusion.

### The two strengthened rules

After each restriction let $B_2$ be all residual bans of length at most two.

1. **Support rule.** Check consistency and import every backbone literal of $B_2$. For every triple $S$ of names, adjoin to $B_2$ all residual ternaries with support exactly $S$, freshly for each triple. Detect inconsistency and import all backbone literals **on $S$** of this enlarged theory. Merge the imports, fail on a clash and repeat to stability. It suffices to try the at most eight assignments on $S$ against a binary solver. There is no export of new pairs by these tables inside a trial.
2. **Full rule.** Use all residual bans of length at most three together, detecting inconsistency and importing every backbone literal on any name. Iterate. This can require a general SAT solver. It is an upper test of the power of ternary import.

The full rule dominates the support rule by inclusion of theories. Both dominate binary import. At width three the support rule already kills **every one of the 60 pair trials** on the old six-sign example. For instance two equal guard pins force the third opposite, so the whole three-bit payload is banned on one support. Learning all pairs certainly closes.

**Lower bound $d+4$ for either stall, $d\ge3$.** Take the first proof line having neither a permanent witness nor a complementary pair. Earlier premises have a permanent witness or are tautological and can be omitted in testing impossibility. Saturating its falsity with at most two witnesses before erasure gives a residual ban of length at most $d$. For an input use its actual failure. This step is why closure on real proof lines matters.

Take a shortest remaining ban, of length $s$ between two and $d$. Seed its first $s-1$ letters, forcing the opposite of the last. Extend the seed, avoiding the last name, until it has $d-1$ letters or no other name remains. At each stage the seed contains no ban. A failed trial would contradict stalling. Choose the next value from a model of its immediately residual binary theory. A newly contained ban would have been empty or unary there. Thus extension is possible. On at most $d+3$ live names the forced letter leaves at most three names. One table now sees **every** residual ban, or the binary solver already does. A formal model is impossible. This proves the lower bound without assuming that a SAT solver on ternaries is cheap.

### Seven signs suffice for the support rule

Take independent guard bits $G=(1,2,3)$ and payload bits $4,5,6,7$. Write $-G$ for coordinatewise negation, $Z_i$ for the following signed triples and $G_i$ for the indicated choice of $G$ or $-G$.

~~~text
 i       Z_i     G_i
 0     4  5  6    +
 1    -4  5  7    -
 2    -5  6  7    -
 3     4 -6  7    +
 4    -4 -5 -6    +
 5    -4  6 -7    +
 6     4 -5 -7    -
 7     5 -6 -7    -
~~~

Ban the two constant guard strings and each $(u,Z_i)$ for $u\in G_i$. The eight edges $Z_i$ partition the 16 payload valuations. Their supports vary. Any nonconstant guard string activates at least one ban at every edge. Distinct supports keep the contradictions from fitting in one local table even after the repeated imports.

**Realization used in both loops.** For each initial OR $G'$ use two flags $\neg h,\ h\vee\bigvee G'$ on a fresh switch. For each guarded conclusion $D_Z=\bigvee_{t\in Z}\neg t$ use flags $\neg u\vee D_Z$ for all $u$ of the source OR. Realize each flag $A'\vee B'$ as a single clause-sum inequality inferred from inputs $A'\vee v$, $B'\vee\neg v$ on a private bit $v$, with the first two letters in $A'$ or all if shorter. A single half is satisfiable independently, and both halves project precisely to the flag. For longer flags split recursively with fresh bits until the inputs have length at most four. Every flag satisfying its logical clause extends to all its internal clauses and inputs by choosing the split bits toward satisfied parts.

From each switch pair infer its OR as a line of separate signs. Combine the first $l$ guard flags for $Z$ cumulatively into one sign for $l=2,\ldots,|G'|$,
\[
             l\sum_{t\in Z}[\neg t]\ \ge\ \sum_{i=1}^l[u_i] .
\]
On the cube this is exactly their conjunction. From the joint sign and the source OR infer $D_Z$ as a line of at most $d$ literals. The source may itself be a previously derived OR. All the inputs, internal clauses, flags and joints are forced even by the unsaturated extraction, successively. The OR steps and guarded steps give the stated bans.

For the seven-sign example derive lines 0–7 for $D_{Z_i}$ and append lines 8–20 by resolving the following pairs in order.
~~~text
(6,4) (6,5) (4,3) (3,1) (1,0) (5,0) (7,8)
(10,11) (2,12) (9,13) (16,15) (17,14) (19,18)
~~~
Each has one pivot, gives width at most three and contributes no consistent extracted word. The last is empty. There are 56 inputs, 28 flags, 16 joints, two ORs, eight edge lines and 13 resolutions, hence 123 lines and 107 sign names on 37 raw bits. Every line is used.

**Saturation audit.** A surviving compatible candidate uses signed live letters and positive paid facts. To test failure of one specified input require that input also. Strengthen each touched split tree to its flag, charging at most one condition to a named resource in it. A specified input alone in an otherwise untouched tree is free by its private bit. Strengthen each guard flag or partial joint to the full joint of its target. The upper test therefore needs just the four switch flags and eight full joints. Strengthening is in the direction of creating more impossibilities. The probe intersects their exact masks on the seven bits and two switches with every signed live subword within budget five. For $i=0,\ldots,5$ live letters, the numbers of empty intersections are respectively
\[
                 (0,0,0,2,24,0).
\]
The projections are exactly the stated antichain. The test evaluates all $\sum_{i=0}^5 2^i\binom7i\sum_{j=0}^{5-i}\binom{12}j=67{,}890$ compressed candidates. The corresponding count before strengthening with 100 paid names is $152{,}085{,}756$, not enumerated. Redundant supersets cannot improve a trial. If a superset becomes ternary its subword is either on that same support or already binary.

**Trial audit.** The outer binary theory is empty, so directed substitutions add only supersets or inconsistent antecedents. For each seed form a bit mask of extending valuations satisfying every currently binary ban. For each ternary support intersect that mask with the complements of the forbidden cubes on that support. On its three coordinates record a force just when one polarity has zero surviving valuations. Also test the unmodified binary mask on all coordinates. Repeat on the union of these forces. A second implementation enumerates explicit assignments to the free names after each restriction. Both give the following complete support-rule counts, including every imported sign.

| Live signs | Empty seed stable | Singleton stable | Pairs stable at once | Pairs stable after an import | Failed pairs |
|---|---:|---:|---:|---:|---:|
| 6 | 1 | 12 | 0 | 0 | 60 |
| 7 | 1 | 14 | 78 | 6 | 0 |

The six second-pass pairs at seven signs are the same-polarity guard pairs. Thus nothing new is learned. This proves attainment of **seven**, with finite exhaustive truth tables for the two stated checks.

**Self-attack.** Keeping a single ternary support at a time but exporting all consequences outside that support too kills all 24 payload pairs of the new example. With these bans the binary theory alone is inconsistent. The full oracle kills 60 pairs in the first round. This is a substantive distinction even when the background binary solver is exact. It motivated the next construction.

## Loop 6 · Even the full ternary residual can stall

### Two independent initial triples

Use 21 live signs. On bits $1,2,3$ and $4,5,6$ require nonconstant strings by the four ORs
\[
       A_0=(1,2,3),\quad A_1=-A_0,\quad A_2=(4,5,6),\quad A_3=-A_2.
\]
Let $B_i$ be the positive triple starting at $7+3i$, $0\le i<4$. Each $u\in A_i$ guards the OR of $B_i$, giving the word $(u,-B_i)$. Partition the eight corners $e$ of the payload $19,20,21$ by
\[
             i(e)=2[e_1\ne e_2]+[e_1\ne e_3].
\]
Each class is an antipodal pair. For every $u\in B_{i(e)}$ ban $(u,Z_e)$, where $Z_e$ fixes the corner. The initial four bans, twelve transition words and 24 terminal words are all the restrictions needed. Both initial strings must be nonconstant, forcing every intermediate OR, which rules out every corner.

Apply the flag construction of loop 5 to the four initial ORs, then the four intermediate ORs and eight payload conclusions. Resolve adjacent corners in three stages. The 88 inputs, 44 flags, 24 joints, eight ORs, eight payload clauses and seven resolutions give **179 lines**, 177 sign names, 196 extracted words and 40 minimal residual words. The raw variables consist of the 21 live bits, four switches and 44 private split bits.

### Saturation including the general construction

For $d\ge4$ use **one** initial block of $d$ bits with both opposite ORs. Use $d$ payload bits. Color a corner by its parity and the bitwise XOR of the distinct binary indices $0,\ldots,d-1$ where the corner has a one. Within one class distinct corners have distance at least four. Indeed a nonzero even difference of weight two has nonzero index XOR. Use one disjoint positive $d$-block $B_i$ per nonempty class, guarded by the initial OR of that parity. Use its positive letters to forbid each payload corner of the class. There are at most $2\cdot2^{\lceil\log d\rceil}\le4d$ groups and at most $4d^2+2d$ live signs. Resolve neighboring payload clauses down to empty. This is a binary closed width-$d$ semantic proof. For both constructions neighbors always have different classes.

Apply the resource strengthening from loop 5 through arity $d+2$, allowing all initial switch flags, one full transition joint per group and one terminal joint per corner. Suppose no displayed ban is already contained in the live pins. Let $j$ payload bits be free. The number of pinned guards **plus** charged resources is at most $j+2$. A single switch flag in a pair can always be met, and a complete pair imposes its OR.

* Unless a requested transition goes to a fully pinned false group, extend the initial strings to nonconstant values. This is possible because no initial ban is present. Activate an intermediate group only if a positive pin or a requested transition requires it. Each such group costs at least one guard pin or resource. Unrequested groups without positive pins can be all off.
* A requested transition to a fully negative group already costs $d+1$ of the original $d+2$ budget. No letter of its source is pinned true, or a displayed ban occurs. Disable its source by a uniform string. One spare condition cannot require the opposite choice, fully pin another group, or use up all remaining payload corners. Other initial strings and groups can be completed.
* For $j\ge3$ at least $2^j>j+2$ terminal joints would be required to exclude all payload completions. At $j=2$ the four joints would leave no activated group. At $j=1$ the two neighboring corners require two separate active groups besides the two joints, exceeding three. At $j=0$ the single matching joint leaves only one further condition. A positive pin in that group is already a ban. If the remaining condition is its transition, set the source uniform to disable it. There is no initial switch pair or guard pin to prevent this.

Thus every compatible candidate missing the stated bans extends under the charged conditions, including a test of one further input. Flags from a recursively split input tree can be charged to its root because a satisfied root extends to **all** its positive nodes and inputs simultaneously. An isolated extra input in an untouched tree can still be satisfied by its own split literal. This proves the saturation claim on the actual sign names, before propagation.

### All full-oracle trials

As before the outer binary theory is empty. Take any seed through $d-1$ letters, with $j\ge1$ payload bits free and at most $j-1$ guard pins. Only residual bans of length at most three are visible on a pass.

* For $j\ge4$ no terminal word can participate. The initial nonconstant strings and all intermediate ORs can simultaneously be satisfied under the guard pins. These assignments witness consistency even after any imports on guards, and every payload completion is still possible in this subsystem. No payload bit can be imported.
* For $j=3$, a terminal can exclude a corner only via a fixed **positive** intermediate guard. At $d\ge4$, two pins cannot fix any new guard in the subfamily of assignments satisfying all initial nonconstant and intermediate active conditions. Each free guard can be varied there. Exclude at most two corners on this three-face since each group meets it at most once. The rest have both values of every free bit. At $d=3$, two pins can fix a last guard in the stronger subfamily, but only in their own block. Thus the possible positive intermediate pins or further such forces occupy at most two groups. Even forbidding both entire antipodal pairs leaves a nonempty antipodally closed set. To make the iteration explicit, use all completions satisfying the initial and intermediate conditions and exclude the groups with a positive intermediate pin or a third bit required positive by two negative pins. These models survive every pass. The only possible newly visible terminal constraints then come from those same groups.
* For $j=2$ there is at most one guard pin. At $d\ge4$ all transition words remain longer than three. Switch off intermediate groups except for a required positive pin. At most one of four corners is excluded. Any one other intermediate bit can separately be turned on, excluding at most one more corner. Initial bits can be varied, even if one pin shortens an initial OR. Hence no free bit is forced. At $d=3$, one initial pin can make **one** transition OR compulsory. One intermediate pin can require its own group active or shorten a transition on that group. Keep at most that one group active, satisfying its OR if necessary. Each antipodal pair meets this two-face in one point. Every payload bit takes both values among the remaining corners. To vary another intermediate bit, activate its group as well, still leaving at least two corners. Within a required group a single pin leaves both values available on every other bit. Extend the initial bits to nonconstant strings, freely varying any unpinned bit. An untouched transition is still quaternary. These witnesses rule out further imports.
* For $j=1$ no guard is pinned. The two corners have different groups. For either value turn off its group, leaving all other groups arbitrary. The transitions are invisible and the initial strings can be nonconstant. Each individual free letter has both values somewhere.

This is permanent stalling even when the solver can see **all** ternary clauses together and export consequences on arbitrary names. For $d=3$ the independent full-cube computation tests all $1+42+840=883$ seeds. Exactly 24 pairs require a second pass. Twelve in the initial blocks fix the third bit by two equal pins and twelve in intermediate blocks force the remaining bit positive by two negative pins.

**Self-attack and discarded construction.** With only one initial nonconstant triple I first tried four groups indexed by parity $p$ and bit $e_{p+1}$ of a three-bit corner, each guarded by the OR of polarity $p$. An initial pin can then require both groups of one parity. Fixing the partition bit of the other parity makes one opposite group impossible on every remaining allowed corner. All its letters are imported false, exposing a contradiction with the nonconstant initial triple. The probe retains all twelve failures among the 36 initial-bit/payload-bit trials. The second independent triple prevents that simultaneous activation.

There is an inexpensive **logical** repair if one allows learned bans through width $d$. In proof order fix the falsity of a line with earlier premise bans available. For each surviving witness literal of the first premise, try it privately. Every true witness of the other premise is then individually excluded by the original premise-selection words, contradicting that premise. With one premise just exclude its witnesses directly. Complementary tautologies can be dropped using saturation, or use the same selection on their two choices. Empty or fixed premises simplify immediately. These private unit-propagation trials discharge all witnesses, so learn the conclusion ban. Each step uses at most $O(d^2)$ selections. This explains why the stall is about the arity of learned seeds. The price of replaying all the resulting shared citations remains the separate global issue in loops 1–4.

## Reproduction and audit

Discovery used `gauge briefing N`, `recall lane N`, `join bridges N`, both codebook cards, and the 56N report. `peel` reproduced the empty binary SCC theory, the two opposite components after payload pins 4 and 5 in the old example, 72 stable nonempty binary trials, and 152 failures in the first three-seed batch. Its VC query on `00*,10*,11*` reported missing pattern `01`. `margins multi` gave zero separating error on opposite three-bit parity classes with matching coordinate marginals, another reason to retain entire patterns. `echelon.rank` and `peak.peak` were used for elementary rank and exponent checks only. The archived probe uses Python standard library integers and rational arithmetic.

From this directory run

~~~sh
taskset -c 7 python3 probe_seam58n.py
taskset -c 7 python3 -O probe_seam58n.py
taskset -c 7 python3 -OO -W error probe_seam58n.py
~~~

All three exited zero with empty stderr and byte-identical **983-byte stdout**, SHA-256 `f583159efe2ca5ee0e31ddbfadd80b5f176c87c331a6e2a9dcd817c45dd2379c`. Source SHA-256 `14cd677f8a56e1fbcc230e8be020ca6f1ff539b91ff27d7d6835339962e25cdf`.

The pre-commit `tools/mutate` run on Core 7, seed 58, limit 8, with `--check-opt` killed **8/8** by exception in each mode. An earlier run exposed a survivor dropping one factor of $A$ in $z=q^\beta A^2$. Recomputing $z$ independently from the elementary parameters now kills that exact mutation. Other runs exposed replacing the union in a clash check by intersection or symmetric difference and replacing the initial union of positive and negative truth masks by intersection. Symmetric difference was equivalent in the old clash predicate with consistent permanent facts. The new merge checks the actual resulting set, including repeated letters, on all 1,728 three-name input pairs. The proof check now pins the complete initial mask set and its size, and the final signed mask count. No survivor remains in the final sampled gate.

* The small grid checks 1,040 slice cases and a separate overlapping two-core removal. The eight-slot check compares all 64 reached (set, row) pairs against a separate traversal of 73 compatible linear orders. Left only, right only and both valid occur 80, 22 and 21 times. Nonentrance membership, all terminal indices, actual crossings and inherited coverage are checked separately.
* An equality control tests each of the two penalized signs on 5,184 core and rank combinations. In each of three tags, 24 columns give six distinct pairs of cuts, each with four columns. The clique prices are 6, 6, 6. An asymmetric interval control gives price 2 in all 720 arrival orders and counts both directions of one-sided crossing.
* The four-slot control checks all subsets of eight rows for shattering, encodes every shattered set, and compares agreement with and without columnwise swaps on all 28 six-row domains. The path check exercises 52 targets with specified destinations, checking every predicted forced zero and one and the potential before and after dropping paths. There are 4,095 rounded-cut checks and 36 integer and rational ledgers.
* At seven signs the probe evaluates the actual live and switch truth tables. At 21 it uses a union of subcubes exhaustive on every inference support for checking proof lines and distinct names. Private split bits are checked by both cofactors. The separate 21-sign trial test uses all $2^{21}$ live valuations as bit masks. At six and seven signs the second trial solver uses explicit model lists. The general saturation and stall arguments are analytic. The distance-code test checks widths 4 through 9. None of the finite checks searches all proof DAGs or certifies a new unconditional proof-size bound.
