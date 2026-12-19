# Seam 59N · Forced cuts, affine cancellation and a smaller ternary stall

Stage 1 · Lane N · base `3fd5abf` · [Exact probe](probe_seam59n.py). Logarithms are binary.

* **Width two.** A closed Boolean-semantic DAG on auxiliary inputs has a unique balanced down-set, agreement below $2^{-n/2}$ even with common holes and shortcuts, and only $6n$ private vertices. Every one has exponential global price. Every edge between interval vertices occurs in a root run. A variant puts the price witnesses in the very column family tested for agreement. This separates the rounded-cut and fresh-zero argument from a superpolynomial count. The auxiliary exits are crucial.
* **Arbitrary stored width.** I obtain a different test from actual LP multipliers. On a short proof an adaptive procedure looking only for failures of scalar cancellation has to branch deeply. A tree with $N$ leaves and depth at most $3A$ costs a factor $N$ in the lower bound (9), with **no hypothesis on the original path information or shattering dimension**. One integral side at every cancellation suffices for $N=1$. Even minimal leaf certificates can coexist with a full decision cube. There is no general upper bound here on the new tree cost.
* **Full ternary import.** The minimum at width three is now in **$[7,11]$**. The 11-sign closed saturated proof has 163 lines. On the 21-sign example the least number of additional residual quaternaries per query, with all such queries exporting backbones together, is **three**. On the new example it is **one**. In a different extension, permanently learning just one particular ternary by a failed triple suffices on either instance.

Neither unrestricted superpolynomial lower bound nor a complexity class separation follows. Loops 1–2 use a different input system for the countermodel, loops 3–4 prove a tradeoff on the original crossing, and loops 5–6 concern logical replay on separate finite formulas.

## Loop 1 · Force the order as well as the bits

Use [58N, loops 1 and 4](../seam_58n_global_closure_past_branch_count_and_width3_replay_rcp/SEAM_REPORT.md). For clarity, $q$ is a large power of two, $k=q+1$, $m=q^a$ with fixed integral $a\ge16$, $H=1+\log q$, $U=m^k$, $A=akH$. Each of $k$ positions selects at least one of $m$ cells and each cell indicates at least one of $q$ colors. Prefix ORs use the three equivalence clauses per gate and a final unit. Forbid two selections at different positions with the same indicated color. On the one-hot crossing $X=[m]^k$, $Y=[q]^{km}$ evaluate the gates on their respective sides. Write $K_x$ for the selected cells. Use uniform columns.

An ambient is a line's falsity set, here the intersection of at most two affine tests. Every point of a parent must route to some premise ambient on the entire Boolean cube. Edges point earlier. Demands include arrivals from full parent slices. A price witness is a set of demanded pairs such that, for every two, **both** crosses miss the original ambient. Price is the largest cardinality. Protect the root and all vertices of price at most $T$. In an interval, entrances are incoming-edge targets from outside that part of the interval, including the start when present. At a balanced split, the earlier part is a down-set of floor half size. Left is allowed on its entrance union. Right requires membership in the later entrance union and no route from any later ambient into the earlier part on that row. Exits are exempt. **Fix a split at each column. Two columns are split-incompatible when some common row is left only at one and right only at the other.** A star forces neither bit. Changing the split after selecting witnesses would change this relation.

### Auxiliary inputs

Take $n=q^{a-2}$, $M=U/n$ and $J=U/(8n)$. Add free raw bits for a row integer $R\in[0,U)$, a mode $h$, an integer $u\in[0,J)$, and bits $b_0,\ldots,b_{n-1}$. On the crossing take $R$ to be the binary row rank and use distinct uniform column bits for the other fields. This is possible by reading the binary color digits of disjoint cells or disjoint digits within a cell. These copies are unconstrained away from the crossing.

Require $h=0$ and every bit of $u$ zero by units. For each $i,e$ forbid the prefix of $R$ coding $i$ together with $b_i=e$ by a clause on $\log n+1$ bits. These clauses alone are inconsistent. They can be used as single literal-sum signs. We retain the original crossing and allow its collision shortcuts. The auxiliary clauses change the formula. There is a linear-size implementation with auxiliary input arity at most three. For every address prefix $s$ introduce a bit $p_s$. Require $p_{\varnothing}$ and, for each next bit value $f$, use the clause $\neg p_s\vee [\text{next bit}\ne f]\vee p_{sf}$. With $d_s$ counting prefix mismatches, derive the one-sign lines $d_s+p_s\ge1$ in order from the empty prefix, by adding the next clause slack. For each address use $\neg p_i\vee[b_i\ne e]$ to derive the long clause in the same fashion. All these added vertices have price at most one. On the crossing set the prefix bits to exact matches. Thus only the last binary clauses can fail among these new clauses, with exactly the same bit guess as before. The proof below can use either implementation.

Define
\[
    X'=R-8nu,\qquad L=M+(1-M)h,\qquad
    I_i=[iL,(i+1)L),\qquad i(t)=(t-1)\bmod n.                        \tag{1}
\]
All intervals below test $X'$. To require a bit in a two-sided interval add $U$ times the mismatch to the lower endpoint and subtract it from the upper endpoint. The resulting interval is empty on a mismatch. All endpoints are affine.

Split the full root into $X'<0$ and the public start $X'\ge0$. The start points to $X'\ge nL$ and a balanced binary interval tree for $[0,nL)$ ending in the $n$ tags $I_i$. Both exterior rays imply the mode fault $h+u>0$. Its public sign can be closed by bisecting the sum of the nonnegative bit contributions until a failed unit. The following are all the additional private vertices.
\[
\begin{array}{c|l|l}
 \text{vertex}&\text{ambient}&\text{private children}\\\hline
 I_i&[iL,(i+1)L)&P_{2n+i+1}, Z_i\\
 Z_i&I_i,\ b_i=0&P_*\\
 P_* &[0,hn)& P_{3n}\\
 P_t,\ 1\le t\le3n&
 [iM(1-h),(i+1)M(1-h)+(4n-t)h),\ b_i=1,\ i=i(t)&
 P_{t-1}\text{ if }t>1
\end{array}                                                        \tag{2}
\]
The $I_i$ row describes the already counted tree leaves. Let $d_{ie}$ count mismatches to prefix $i$ and bit $e$. Use these public exits as the other children, with $D_{ie}$ the comparison $d_{ie}\le (1+\log n)(h+u)$.

* For $Z_i$ take $D_{i0}$ and $h=0$ together.
* For $P_*$ take $h=1$ and $b_{n-1}=0$ together.
* For $P_t$ take $D_{i1}$ and, when $t>1$, $h+b_{i(t-1)}\le1$ together.

Each exit has price at most one. The additional column-only condition merely switches a single order off. Each $D$ exit is covered by the mode fault and its own prefix clause failure. The head exit implies the mode fault. This specifies a binary width-two semantic proof by complementing the displayed ambients.

For $h=0$ consecutive copies in the chain concern disjoint intervals. The direct exits work even for $u>0$. At $h=1$ a tag goes to the indicated copy if its bit is one and to $Z_i$ otherwise. The latter goes to $P_*$. Each enabled predecessor in the chain contains the current interval, and the exit works exactly when it is disabled or absent. These checks are Boolean identities even for inconsistent original selector or indicator bits. Inside (2) and at the tree and start, routes are unique.

### Adversarial checks on closure

Set $h=1$. For each $u$, choosing all bits one and $X'=n-1$ visits the last tag and the **entire** chain. All bits zero and $X'=i$ visits tag $i$, $Z_i$ and the head. Every private vertex therefore receives an actual arrival for each $u$. All such ambients lie in $0\le X'<4n$. The bands for different $u$ are disjoint, giving price at least $J$ at every private vertex. The two bit choices at $X'=i$ use both tag edges. With $X'=0$, $b_0=0$ and $b_{n-1}=1$, the head goes to the last copy. Thus every edge between interval vertices is used in a full-root run. Direct exits from lower copies need only be used under **full-slice** coverage. At $h=u=0$ their own prefix and bit force those exits even if the copy is unreachable on that run.

For $1\le T<J$, the interval before the next protected exits consists of the start, $2n-1$ tree vertices, $n$ zeros, one head and $3n$ copies, hence $6n+1$ vertices. Every nonchain vertex depends on the entire chain via the head. Its unique balanced earlier half is exactly the chain. Omitting the head link from the zeros would leave many possible reorderings. Omitting the thin mode would make the copy links disposable and the prices small. Neither omission works in this graph.

## Loop 2 · What rounded conditioning can still see

Use the whole row pool and $C_0=\{h=u=0\}$, of absolute mass $1/(2J)$. All rows are admissible. At prefix $i$ the earlier entrance $P_{2n+i+1}$ is active exactly when $b_i=1$. In that case the tag necessarily crosses. The head is empty and there are no other crossings. Thus
\[
    f_y(x)=b_{\lfloor R/M\rfloor},\qquad
    \Pr_{C_0}[f_y|_S=w]=2^{-\#\{\lfloor R/M\rfloor:R\in S\}}
                 \quad\text{for each consistent pattern }w.          \tag{3}
\]
Every two distinct bit strings give split-incompatible columns. The only earlier entrances contributing on these columns are the same $n$ vertices. All $2^n$ patterns, and every subcube after fixing any subset of the bits, use these same names. An individual copy's presence and both exact cuts on $C_0$ depend only on its own bit. This holds for rounded cuts as well. Freezing copies and retaining any forced zeros still leaves the product on untouched bits, provided conditioning uses just those coordinates. More general conditioning can only decrease the available names. The number of vertices is linear even if all copies, tags and exits are counted, since $\log U=O(n)$.

Here and below, for a budget $B$ use the estimate [56N, loop 1](../seam_56n_multibranch_matching_trees_and_closed_entrance_vc_rcp/SEAM_REPORT.md) with the parameters of 58N,
\[
 \begin{gathered}
 r=2^{30}qH(A+B)<m,\quad p=8192(A+B),\quad
 c=1+1/(8H),\quad \tau=1/(16H),\\
 \Pr_Y[Q\text{ rainbow and a fixed map valid}]\le 2^{-p}.
 \end{gathered}                                                       \tag{4}
\]
A pool $(P,Q)$ has $Q\subseteq K_x$ throughout, $|Q|\le q$, and each nonempty $J'$ occurs inside $K_x\setminus Q$ with frequency at most $r^{-|J'|}$. The fixed map gives a subset of $K_x$ of size at most $q$ on at least $1/(64H)$ of the rows. Valid means each issued subset has a collision. The estimate applies to these labels only.

Allow a decision with at most $\tau U$ common holes, with either a bit, an individual auxiliary input failure, or a collision label at every other row. Put $z=n/2$, $D=\lceil\log(6n+1)\rceil$, $B=Dz$. Then $r<m$ and $4c^D V^2T<(m/r)^k$ for the $V=O(n)$ proof vertices and, for example, $T=\lfloor q^{k/2}\rfloor$. Indeed $r=q^{a-1+o(1)}$. The full pool is spread with empty pins. If collision labels cover at least $1/(64H)$, (4) bounds service on $C_0$ by $2J\,2^{-p}$. Otherwise at least $(1-\tau-1/(64H))n$ tags have some row prescribing their bit, since any valid auxiliary failure there must also guess that bit. By (3) either way the best service fraction is strictly below $2^{-z}$. One can even fix up to $n/4$ of the $b_i$ bits in advance and retain the strict bound, charging at most $n/4$ further bits of mass.

**Price inside the test family.** For a variant replace both ray splits by a full start pointing to the tree and the mode fault. Favor the tree whenever possible. The same count and unique down-set apply. Enlarge $C_0$ by adding $h=1$ columns with $2n$ additional independent column digits fixed to zero, leaving $u,b$ free. They cost at most $J2^{-2n}$ in relative mass compared with $C_0$. Thus service is still below $2^{-z}$. The start now admits every row on the enlarged family. All the price witnesses occur within that family on the very same pool. Here the root routing on thin columns is a choice. Dropping the thin subfamily destroys this particular price witness.

**Limit of the countermodel.** The original protected sweep in 58N requires collision maps valid on all earlier protected exits. Here the prefix clauses are additional exits with a different validity test. A fixed auxiliary map on a small positive fraction of tags has only a linear exponent in the number of tags and does not obey (4). Consequently this is a closed counterexample to deducing superpolynomially many names from the hard-cut data, rounded conditioning and global Boolean coverage alone. It is not a short proof for the original inputs, nor does it reproduce the first failed public proposal with collision-only exits. An argument maintaining such exits across recursive descents could still succeed.

## Loop 3 · Eliminate a split in the dual

Return to the original inputs, with integer split slacks $t,-1-t$ and exact real inequalities retained in stores. Start empty. A child keeps a subset of the parent store plus its answer. Arbitrary width and DAG reuse are allowed. Require a real infeasibility certificate from each leaf store with the input inequalities and boxes. Boolean renaming without tracking the actual retained inequalities is insufficient for the calculation below.

Fix a domain $D'$ of crossing pairs. Work backwards, keeping at each successful vertex a **single** affine form $E_v$, a nonnegative combination of its stored slacks. The desired search covers all of $D'\cap\{E_v\ge0\}$, including points violating individual stored tests. At a leaf take a Farkas certificate
\[
       I_v+E_v=-\delta_v<0,\qquad I_v=\sum_j \alpha_j s_j,
       \quad \alpha_j\ge0,\quad \delta_v>0.                         \tag{5}
\]
Here $s_j$ are the input and box slacks. Existence follows by eliminating real variables by pairing lower with upper bounds, retaining independent inequalities and expanding the final constant contradiction. On $E_v\ge0$, $I_v<0$. Recursively bisect the collected sum and route to a negative summand. Boxes have no negative points on the crossing. This costs at most polynomially many single comparisons per leaf independently of the store width.

When one branch answer is constant true on $D'$, use that child alone. Delete its answer term from its form, leaving a parent form whose nonnegative slice inside $D'$ is covered by that child. For a nonconstant split write the two child forms as $F_0+\alpha t$ and $F_1+\beta(-1-t)$ with $F_i$ nonnegative combinations of parent slacks. If a coefficient vanishes just use that child's form and search. Otherwise normalize and propose
\[
   e_0=F_0/\alpha+t,\qquad e_1=F_1/\beta-1-t,\qquad
   E_v=F_0/\alpha+F_1/\beta=1+e_0+e_1.                               \tag{6}
\]
There is exactly one obstruction to this proposed step. It is a point of $D'$ satisfying
\[
                  e_0<0,\qquad e_1<0,\qquad e_0+e_1\ge-1 .            \tag{7}
\]
Both normalized forms must then lie strictly between $-1$ and zero. If either $F_0/\alpha$ or $F_1/\beta$ is integer-valued throughout $D'$, (7) is impossible. More generally it suffices that their integrality sets jointly cover $D'$. No hypothesis on the number, rank or relative order of the remaining signed slacks is used. If no obstruction occurs, keep (6) and both child edges. At a shared child use one already constructed form for all its parents, permitting positive rescaling. The root form is zero.

This gives a branching procedure. At an obstruction query **that pivot** on the entire current domain, and restart on the two restrictions. Each answer is now constant in the corresponding branch. Recompute all coefficients there, choosing any certificates and ties before testing that domain. Each branch is nonempty, and a pivot fixed on a path can never be queried again. Finite termination follows even by fixing every split. Stop a path on successful scalar compilation. The procedure describes a geometric tree on the crossing and has no claimed efficient implementation. Different leaves can have different compilations. All choices are fixed on each domain, independently of which point will be routed there.

**Attack by a genuine certificate.** Retain $a-1,b+c-1$, split on $t-1,-t$ for four Boolean bits $a,b,c,t$. The two forms
\[
           a-1+2(t-1),\qquad b+c-1-2t
\]
have certificates to $-1$ by adding respectively the clause slack for $\neg a\vee\neg t$ and the box $1-t$, or the two clause slacks for $\neg b\vee t,\neg c\vee t$. Add the input clauses $a,b\vee c$ so that splitting on these earlier closes both opposite branches. At $(0,1,1,1)$ both normalized forms equal $-1/2$ and the proposed parent is zero. The point violates the original store, which is precisely why checking only store points would give a false compilation. This refutes automatic success for given certificates. Alternative multipliers can matter.

## Loop 4 · Charge the branching procedure without fingerprints of the proof

Let the proof have $L_0$ vertices. Write $S\le (L_0+1)\operatorname{poly}(q)$ for a common upper bound on the number of scalar slots per successful compilation, using (5) and a full root. Let the tree of loop 3 have $N$ leaves and depth bounded by $1\le D\le3A$. This includes depth zero by using $D=1$. Put $b=16H$, $B=D\lceil\log(2b+1)\rceil$ in (4). Then
\[
                          c^{D+1}NS\ \ge\ (m/r)^k.                   \tag{8}
\]
Consequently for any fixed $0<\epsilon<a-2$ and large $q$,
\[
              \boxed{\ (L_0+1)N> q^{(a-2-\epsilon)k}\ }.             \tag{9}
\]
Indeed $\log_q r=2+o(1)$ and $c^{D+1}=q^{o(k)}$. In particular if the compilation succeeds with one integral side throughout on the full crossing, the original arbitrary-width proof alone pays this bound. A proof with $L_0\le q^{\lambda k}$, $\lambda<a-2$, forces some path of at least $(a-2-\lambda-o(1))k\log q$ distinct obstructing pivots in **every** such procedure. Trees deeper than $3A$ already have such a path. This counts successive obstructions on nested domains. It does not require those vertices to lie on one directed proof path.

### Restricted searches really do suffice

Suppose (8) fails. In a tree node at depth $i$ with $l$ descendant leaves maintain a pool $(P,Q)$ of size greater than $w r^{k-|Q|}$, where $w=c^{D-i+1}l S$, and columns $C$ such that $P\times C$ is inside the current domain and $Q$ is rainbow there. Start with $X,Y$ and empty pins. Under the contrary assumption $S<U$.

Each pivot is a single comparison on $P$, taking a prefix in one fixed order because the row and column contributions separate. For $s=|P|$, round its cut down to a multiple of $\max(1,\lfloor s/b\rfloor)$ and omit the ranks after this lower endpoint through the largest possible cut in its bin. At most $s/b$ rows are omitted, and there are at most $2b+1$ bins. Retain the heaviest bin. This fixes the two row classes and the holes, and every retained pair in each class goes to its indicated child.

Within each class use that child's weight $w'$. While the remaining rows $F$ exceed $w'r^{k-|Q|}$, take the whole slice $F_J$ maximizing $r^{|J|}|F_J|$ over extensions by unpinned cells, with fixed ties. The empty extension beats full pinning. Comparison to further extensions gives spread, and comparing to the empty extension gives the required strict size. Remove the whole slice. **Issue and carry $Q'=Q\cup J$**, including all old pins, and retain the selected slice, never just its proposing row. Both classes together issue labels on more than $(1-\tau-1/c)|P|>|P|/(64H)$ rows since child weights sum to $w/c$. By (4), outside absolute mass $2^{-p}$ at least one slice has rainbow updated pins.

The exceptional mass costs at most half the surviving columns by the ledger below. Assign each remaining column a witnessing slice. Encode it by a side bit, one continuation bit and $\lceil\log(km)\rceil$ bits for each new cell in sorted order, and one stop bit. There is only one slice per given extension in a class. By the prefix-code inequality some code of length $d$ retains fraction at least $2^{-d}$. Pass to it. At every intermediate stage, including the loss of an exceptional half, the log loss of absolute mass is bounded by
\[
             B+3D+k(1+\lceil\log(km)\rceil)<p/2-40A.                \tag{10}
\]
The cell alphabet consists of the $km$ position-address pairs. The bound follows from disjoint additions, two overhead bits per code and one bit per halving. Thus the assumed half-loss bound is valid inductively. No advice is charged for the original proof's entrance unions.

At a tree leaf, **all** scalar coverage statements hold on $P\times C$. Sweep the scalar orders on this pool in children-first order with unit weights as in 56N loop 1. Explicitly, remove earlier marks before each order. At each remaining row propose updated pins contained in that row if some pool with those pins in the available prefix through it exceeds the unit threshold. Mark failures only after this order. More than $r^{k-|Q|}$ failures would yield a maximizing slice of them as above whose last row qualified. Use the proposals only in the actual active prefix. For each active proposal its pool avoids earlier marks and is covered by at most two child maps or actual terminal maps. Inductively the chosen maps are valid on their issued domains. Their first-available union on the pool is fixed given the two child cuts and must be valid throughout. Hence (4) forces the proposed pins to collide off the exceptional event. For a direct terminal use its specified collision pair. All needed maps are fixed by the slot, proposing row and two cuts or terminal identities. Even allowing $U$ slots, $U$ rows and $U+1$ cuts per order, fewer than $2^{40A}$ tests suffice, including the final full-root map. This enumeration is for the **one** fixed pool and compilation reached above. The root map covers more than $1-1/c$ of that pool since at most $S r^{k-|Q|}$ rows were marked. Equation (4) and (10) contradict its validity. The restriction to a product throughout this last sweep is essential.

### High information with integral cancellation

As a separate control use $d$ address bits, $n=2^d$ data bits, and a clause $D_{ie}$ forbidding address $i$ with data bit $i$ equal to $e$. Replace each by $D_{ie}\vee v_{ie}$ and $D_{ie}\vee\neg v_{ie}$ on its own private bit. Query the address, then its data bit, retaining every answer. At a leaf with mismatch sum $u'$ the input slacks total $2u'-1$ and twice the sum of the stored slacks is $-2u'$. Every proper substore is LP-feasible. Set an omitted bit to $1/2$, the other tested bits as prescribed, and all untested bits and private bits to $1/2$. Every mismatch sum is at least $1/2$. The initial leaf forms have uniform coefficient two. At a data split the normalized parent has coefficient two on each old answer, and this repeats up to the root. No cancellation fails.

Order the $2n$ leaves first, grouped by data answer, and the internal vertices after them. Pad the $4n-1$ vertices by an empty last slot. Treat leaf certificates as exits from the stored vertices. At the balanced cut of the first half into its two equal groups, its inherited entrances are all leaves. On each address row the single matching leaf forces its answer. The earlier split sends every row into the first half. Thus a fixed path has $n$ shattered coordinates and $2^n$ equiprobable forced strings. This rules out bounding that path's information merely by minimality and integral LP cancellation on general inputs. It also illustrates why (9) can use a different parameter. It does not force hardness against reordering or shortcuts.

**Remaining gap.** A local witness to (7) can be lost, or another created, when the multipliers are recomputed after restriction. I cannot charge all adaptive branches to disjoint proof vertices. Retaining a different real inequality with merely the same Boolean truth table at a merge would also need a separate justification of (6).

## Loop 5 · An eleven-sign closed saturated stall

Use the width-three rules of [58N, loops 5–6](../seam_58n_global_closure_past_branch_count_and_width3_replay_rcp/SEAM_REPORT.md). A word lists true signed letters. A ban forbids a word. Extract conclusion falsity with one witness from each of at most two premises, and input failures for axioms. Saturate **before** erasure by every impossible or individually input-failing word through arity five on actual line names. Propagate units, erase permanent truths, discard false words, keep binary consequences and allow directed substitutions through arity five when the binary theory with the proposed antecedent is inconsistent or forces an existing ban. Try every consistent seed of at most two signed live letters avoiding the bans. Restrict, solve the whole theory of bans of residual length at most three, import all forced letters anywhere and repeat. On failure learn the seed permanently and restart. Count live names before equivalence identifications. The lower bound seven from 58N applies here. Briefly, the first line without a permanent witness or complementary pair yields a residual ban of length at most three by saturation. Seed all but the last letter of a shortest ban and extend to two without using that last name if possible, using a model of the residual binary theory at each extension. Any newly contained ban would have been unary or empty. If no trial fails, the last letter is forced opposite. At most six live names then leave at most three free and the full residual is inconsistent by the original proof induction.

### Share signs on the six edges of a tetrahedron

Use live bits $1,\ldots,11$. Read the following triples as ordered ORs. Every middle block shares exactly one signed literal with its own source, so only two nontrivial guards are required. Each edge name appears with opposite signs in its two incident blocks.
\[
\begin{array}{c|r|r}
 i&A_i&B_i\\\hline
0&(1,2,4)&(3,4,5)\\
1&(1,-2,7)&(-3,6,7)\\
2&(-1,-2,-4)&(-4,-6,8)\\
3&(-1,2,-7)&(-5,-7,-8)
\end{array}                                                         \tag{11}
\]
For a signed corner $Z$ of $(9,10,11)$ let $j(Z)=2[Z_1 Z_2<0]+[Z_1 Z_3<0]$. The four classes are antipodal pairs. With $-$ on a word denoting termwise negation, the entire residual antichain is
\[
  -A_i,\qquad (u,-B_i)\ (u\in A_i\setminus B_i),\qquad
  (u,Z)\ (u\in B_{j(Z)}).                                            \tag{12}
\]
These are $4+8+24=36$ bans. Each $A_i$ must hold, hence each $B_i$ holds by its shared witness or a transition. Every payload corner is then forbidden. This last argument concerns formal inconsistency and does not justify adding any intermediate ternary to the trial oracle.

### Proof and actual signs

For each initial $A_i$ use two flags $\neg h_i$ and $h_i\vee\bigvee A_i$ on a private switch. Infer $A_i$ as a line of three signs. For a step from $G$ to $D$ use a flag $\neg u\vee\bigvee D$ for every $u\in G\setminus D$. Take the four steps from $A_i$ to $B_i$ and eight from $B_{j(Z)}$ to $-Z$. Each flag $C$ is a single sign inferred from two input inequalities. In the given order let $C_L$ be the first two letters or all if shorter, $C_R$ the rest. Use the actual clauses $C_L\vee v$ and $C_R\vee\neg v$ with a new private bit. Each has length at most three. At $v=0,1$ their truth cofactors are exactly $(C_L,1)$ and $(1,C_R)$ respectively, with empty OR false. Use clause literal sums at least one. Both inputs project to the flag and either input alone extends freely.

For the ordered nonshared guards combine the first $s$ flags successively, $2\le s\le |G\setminus D|$, as a single sign
\[
              s\sum_{d\in D}[d]\ \ge\ \sum_{j=1}^s [u_j].             \tag{13}
\]
On the Boolean cube this is their exact conjunction. Infer $D$ from the final joint and $G$. A witness shared with $D$ makes the extracted word inconsistent. Resolve neighboring payload clauses, eliminating the last coordinate each time, to empty. The resolution steps contribute no consistent words. The 80 input lines, 40 flags, 20 joints, four source lines, four middle lines, eight terminal clauses and seven resolutions give **163** lines on 55 raw bits. There are 151 sign names. All lines are used. The probe evaluates the affine identities on complete local supports and the inferences after eliminating the private bits on the full 15-bit live-plus-switch cube. The private inputs are distinct even up to complementation by essential private dependence, opposite directions and the two cofactors. The other signed masks are compared including complements.

### Saturation before erasure

The 176 consistent extracted words alone force precisely the 140 paid names by unit propagation, leaving (12). For a compatible saturation candidate it suffices to consider signed live letters and positive paid facts. To test a specified input failure try imposing that input too. A touched split pair can be strengthened to its flag at the cost of one named resource, even if the other half is the specified input. A specified input in an untouched pair can be satisfied freely by its private bit. Strengthen any partial joint or guard flag to its step's full joint. This can only create more impossible candidates. The two switch flags for one source project onto its OR at cost two, a lone switch flag costs no restriction. Thus the strengthened test needs only four source clauses of cost two and twelve joint masks of cost one. On the 11-bit cube the latter mask is exactly $\bigvee D\vee\bigwedge_{u\in G}\neg u$, since a shared witness already satisfies $D$.

For $i$ signed live pins enumerate all resource subsets of weight at most $5-i$, intersecting masks. The total and the empty-intersection counts in order $i=0,\ldots,5$ are
\[
 \sum_{i=0}^5 2^i {11\choose i}
       \sum_{2j+l\le5-i}{4\choose j}{12\choose l}
     =297616,\qquad (0,0,0,4,32,0).                                  \tag{14}
\]
The probe compares the full set of minimal projections to (12). Since (12) already occurs and the strengthened test bounds all possible new projections, this proves the saturation claim by finite enumeration. The outer binary theory is empty. Its substitutions add at most supersets or inconsistent antecedents. Whenever a surviving superset becomes visible, its subword is visible too. This also holds for the bounded queries in loop 6, replacing each additional visible superset by at most one subword.

**Attack on further compression.** An attempted ten-name version kept the same six edges and used just one external bit $a$. Its sources in order were $(4,5,a),(6,7,a),(-4,-6,-a),(-5,-7,-a)$ in the edge numbering of (11). With $a$ true and one payload pin, both first blocks must be active by the shortened transitions. The last two sources now require $(-4,-6)$ and $(-5,-7)$ as ORs, so both last blocks are active too. Every terminal is visible and no corner remains. This failure is specific to these sources. No exclusion of all ten-name constructions is claimed.

## Loop 6 · Exact number of hidden quaternaries per query

Define an extension $W_b$ of the full oracle for this loop. At every pass form the visible theory $V$ as above and the surviving residual length-four bans $H_4$. For **every** subset $J\subseteq H_4$ of size at most $b$, solve $V\cup J$, fail on inconsistency and export the full backbone. Merge the exports from the separate queries, fail on opposite imports, then restrict and repeat. Only failed seeds through size two are permanently learned. Subsets of size $\min(b,|H_4|)$ suffice by monotonicity. A pass may make many queries, but no query sees more than $b$ extra bans. In particular this extension need not perform general width-four closure.

For the old 21-sign instance use source ORs $(1,2,3)$ and its negative, then $(4,5,6)$ and its negative. Use disjoint positive triples starting at $7,10,13,16$ as the respective middle blocks. Apply (12) on payload $(19,20,21)$ without any shared letters. These are exactly the 40 minimal words of 58N. Retain its closed saturation proof. Here are the exhaustive results. The empty seed and all singletons are stable immediately in every row.

| Live signs | Extra bans $b$ | Pairs stable in one pass | Pairs stable in two passes | Failed pairs |
|---|---:|---:|---:|---:|
| 11 | 0 | 128 | 92 | 0 |
| 11 | 1 | 88 | 28 | 104 |
| 21 | 0 | 816 | 24 | 0 |
| 21 | 1 | 816 | 24 | 0 |
| 21 | 2 | 768 | 72 | 0 |

Here is the finite check supporting the negative claims. With payload fixed, each surviving word either disappears or forbids a guard subcube. At 21 signs the remaining constraints separate into the two nine-bit blocks $\{1,2,3,7,\ldots,12\}$ and $\{4,5,6,13,\ldots,18\}$. At eleven signs take the eight guards together. For each query enumerate the eight payload corners and keep those respecting the pins with nonempty masks in every block. On those corners take the union of each block's masks. These are the exact projections since any surviving block model can be combined with an arbitrary surviving model of the other block at the same corner. Test both values of every letter against the projections. Recompute visibility after every import. At 21, adjacent swaps within each of the six separate triples are checked to preserve the word set before folding the 883 seeds into 181 representatives. At eleven, every pass trace of all 243 seeds is compared with a separate solver on the entire $2^{11}$ cube. At $b=1$ every mixed guard/payload pair fails, along with the eight signed pairs on supports $\{9,10\},\{10,11\}$. The four bans on even one such support suffice for binary inconsistency.

At 21 fix any two payload signs. Let $Z$ be either completing corner. In one query include all **three** transitions to $B_{j(Z)}$. Its source OR is visible and forces that block active. The terminal constraints are already visible, so the query forces the remaining payload bit away from $Z$. The other corner's three transitions force the opposite. Thus all twelve signed payload pairs fail and binary closure finishes. In particular
\[
   \min\{b: W_b\text{ closes}\}
     =\begin{cases}1&\text{on (11)},\\3&\text{on 58N's 21-sign instance}.\end{cases} \tag{15}
\]
Two extra clauses do change the 21-sign imports, so simply treating them as invisible would give the wrong table even though the stall verdict agrees.

**An alternative single permanent citation.** In either instance take just one $B_i$. Privately suppose all three letters false. The nonshared guards are forced false by (12), and any shared literal is already false, contradicting $A_i$. Permanently ban $-B_i$ using this one failed triple. With two payload pins all terminals are visible, and either corner of class $i$ is impossible. Whenever the two pins project from such a corner the third bit is forced away from it, or the query already fails. With the entire payload pinned, its own block is forced false and the transitions contradict its source. The six signed pairs obtained by projecting the two antipodes cover the cube, because every word is within distance one of one of them. This proves closure with **one** promoted ternary, while zero promotions under the original full rule stall. The probe checks all eight choices of instance and block. This is a minimum for these presentations and these two specified extensions. The exact minimum in $[7,11]$ and the global cost of replaying shared citations remain open.

## Reproduction and pre-commit audit

The discovery run used `gauge briefing N`, `recall lane N`, `join bridges N`, the 58N referee ledger, the earlier reports and probe, and small `peel`, `margins`, `peak` and `echelon` checks. In particular `peel` gave dimension one and potential three on `00*,10*,11*` and potential two on `0*,01,1*`. The archived probe imports only the Python standard library.

~~~sh
taskset -c 7 python3 probe_seam59n.py
taskset -c 7 python3 -O probe_seam59n.py
taskset -c 7 python3 -OO -W error probe_seam59n.py
~~~

All three exited zero with empty stderr and identical 676-byte stdout. SHA-256 of stdout is `74774f154d8ba136611b72b18c2cdd8a7f09178c672f1e05e9e00a874d403a75`. SHA-256 of the probe is `2365c820d26e661910b697630630fdf3c80fb6d963b922f98e34610f11c80733`.

* All 511 nonempty families of two-coordinate partial columns are checked against independent nonstar counts. The mass checks cover twelve ledgers, 4,095 rounded cuts and a two-slice update with a common nonempty pin.
* At two tags the control enumerates all 2,048 rank, mode, shift and bit combinations. It checks the sole balanced down-set, both forced polarities, all 25 edge or exit choices on full slices and 48 private vertex and band witnesses. The two forms of root coverage are checked separately. The optional prefix-clause derivation follows algebraically by slack addition.
* The dual checks include the true clause and box coefficients, a half-grid calculation and LP witnesses for each single deletion in the four-address control. The trial checks use (14) and the exact tables above. A separate pre-commit run without orbit folding also obtained the three stated 21-sign rows over all 883 seeds.
* From the repository root, `taskset -c 7 ./tools/mutate` on the probe with each of `--seed 59`, `--seed 159`, `--seed 259` killed 4/4 by exception per seed. Extending those runs with `--limit 8 --check-opt` killed **24/24** sampled cases by exception in each mode, including the default cases. A separate set of **34/34** hand-edited variants failed in each mode. These include stars as zero or one, changed private clauses, sign and cofactor corruption, a repeated switch, altered joint thresholds, a wrong retained address, loss of old pins, smaller cell alphabets, shortened mass debits, changed crossing and band tests, and weakened window queries.
* Earlier samples exposed a retained-bit check accepting the wrong address, weakened validation predicates and a singleton index interchangeable with its negative. The final probe checks the actual retained values, both valid and invalid boundary cases, and unpacks the singleton. A disjoint symmetric difference was equivalent on the original pin updates. The union operation is now tested also on repeated pins. The mutation results are sampled checks of the implementation, not a mechanical verification of the asymptotic arguments.
