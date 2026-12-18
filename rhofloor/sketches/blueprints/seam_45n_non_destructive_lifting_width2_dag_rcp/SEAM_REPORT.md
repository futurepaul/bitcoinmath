# Seam 45N · What must pass through a merge?

Stage 1, on base `ada3e3921c45f0387b31e65196559c6e8053cf0d`. All logs are binary. The [finite probe](probe_seam45n.py) uses only integers and rational numbers. This is a mathematical sketch with proofs, without a formalization or a priority claim.

## 1. Result

I get a non-destructive lifting theorem with a remaining **description length** condition. On the same explicit 4-CNF as 44N, the direct argument at a fixed column pays for just **one** row set per line, even with exponentially many diagonal blocks. A row for which one premise has no certificate can come back through the other premise. No row of the product needs to be dropped. There is a cost to proving this simultaneous assertion. One has to count the different sets of rows still needing certificates, even when the current line has *exactly the same* column slice.

Here is one quantitative version. Let $q$ be a large power of two, $k=q+1$, $m=q^a$ for fixed integer $a\ge16$, $H=1+\log q$. Put $X=[m]^k$. For a vertex $v$ and column $y$, let $A_v(y)$ be its actual row slice. Start with all rows of terminal slices certified. At a binary inference take
\[
 I_v=A_v\setminus(G_1\cup G_2),
 \qquad G_v=P(A_v\setminus M_v)
\]
where $G_i$ are the certified child slices. $P$ is a fixed operation on row sets only, defined in §3. It loses at most $2^{-k}|X|$ rows in this version. The record $M_v$ can simply be $I_v$. One may also **miss** up to $m/8$ rows of $I_v$ at each step and **overmark** up to $2^{-k}|X|$ additional rows per step. Records are subsets of $A_v$.

**Theorem A.** In any binary two-comparison search DAG of size $\le 2^{q/4}$ solving the collision search below, for every such policy, on all but $2^{-\Omega(m/(q^2H))}$ of the columns there is a vertex at which the record has conditional probability
\[
             \Pr[M_v(Y)=M_v(y)\mid A_v(Y)=A_v(y)]
                 < 2^{-\Omega(m/(q^2 H))}.
\]
In fact, arbitrary preselected lists of $2^{c m/(q^2H)}$ records per vertex **per slice**, for small absolute $c>0$, must miss somewhere on that many typical columns. Even the choice among the lists can be adversarial, depending on the whole column. The same record lower bound holds for binary Boolean-semantic $R(\mathrm{CP})$ with unrestricted coefficients. It works for intersections of up to $c' m/(q^3H^2)$ comparisons for sufficiently small $c'$ depending on $a$.

For contextual syntactic proofs, testing only **reused outputs and the final contradiction** suffices, with a private tree version of the record (§5). Here the size bound is $2^{c_a q/\log q}$ with these parameters, or $2^{c_a q}$ with $r=q^6$ and a smaller information bound. We also get a hybrid with the adaptive 44N tests, and an unconditional lower bound on the number of different row-slice patterns that must occur **jointly in a connected part left after removing the passing lines** (§6). This last test involves only the original proof, with no record choices. **Theorem D (§6.4)** goes further. For polynomial proofs, on one typical column at each scale from $q/4$ to $k$, a connected part with $\Omega_a(m/(q^6 H^4))$ distinct predicates must survive even after stopping at all slices covered by at most $h_0=\Theta_a(m/(q^5 H^4))$ collision answers. At every such predicate that very column lies in a thick induced diagonal of order $q^{\Omega_a(q)}$ made entirely of hard columns. These statements also apply to specified regimes of DAG Stabbing Planes.

This does **not** settle [GGKS, Question 10.1](https://theoryofcomputing.org/articles/v016a013/v016a013.pdf) or give the unconditional unrestricted width-two size lower bound. §7 separates the test from the grid obstruction and exhibits a new obstruction. A polynomial fragment with a *constant output slice on a large column event* can transmit more than the permitted information through the exact record rule. It resists even the allowed lossy choices at every intermediate step of the direct rule. The fragment is redundant. A simple additional certificate rule bypasses it. No short refutation follows. §8 gives a spectral test and an explicit parity-preserving diagonal on a low-discrepancy gadget.

## 2. Problem, rules and parameters

Use one selector bit per cell $(i,j)\in[k]\times[m]$ and one bit per color in $[q]$ at each cell. Require at least one selection at each position and at least one color per cell, by prefix OR chains with the last bit forced. For $d=v\lor w$ use $\neg v\vee d,\neg w\vee d,v\vee w\vee\neg d$. For any two cells of different positions and any color, forbid the four bits selecting them and giving them that color from all being one. Picking one selected cell and one supplied color per position proves unsatisfiability. There are $N=\Theta(kmq)$ variables and polynomially many clauses.

Use $X$ above and $Y=[q]^{km}$, uniform and independent, selecting just $K_x=\{(i,x_i):i\in[k]\}$ and giving each cell just its table color. Compute each auxiliary on its own side. Only collision clauses can fail. Answers name two selected cells of different positions with a specified common color. Let $E_C$ mean distinct colors on $C$. A certificate for a row on a set of columns is a fixed $W_x\subseteq K_x$, $|W_x|\le q$, with $E_{W_x}$ **false** on those columns. The ability to certify depends on the column set. All counts and probabilities below refer to the original universes.

A search DAG starts at the full product. Each internal set is covered by the union of its children, and every terminal has one valid answer on its set. Empty sets are harmless. Edges go from conclusions to premises. A triangle has the form $a(x)>b(y)$ with arbitrary real labels, or equivalently all its columns are prefixes of one row order. An intersection of $w$ triangles has at most $(|X|+1)^w$ distinct slices. An equality of arbitrary labels is two comparisons by ranking the finitely many values and allowing ties in the two weak inequalities. [Folwarczný, Theorem 2 and Corollary 4](https://arxiv.org/pdf/2201.05662) give simulations by binary equality protocols for bounded degree and bounded numbers of comparisons in the partial monotone function model. No preservation of our records under that conversion is assumed. We use no external lifting or simulation theorem.

Encode a clause by the sum of its literal values being at least one. Include Boolean boxes. A line is a disjunction of inequalities and width counts disjuncts. In the semantic system one or two premises imply the conclusion on the Boolean cube. On the crossing each falsified atom is a triangle by separating the two contributions. Thus falsity sets satisfy the search rule, with contradiction as root, for any real coefficients. Syntactic rules are given in §5. Length $L$ counts lines, references and atom occurrences including used inputs. Charging bits as well preserves the lower bounds.

The following common parameters will be useful. For integer $b\ge2$ bounding the number of incident children, take
\[
 R=\lfloor r/(4b)\rfloor,\qquad p=\lfloor R/(2^{18}q^2H)\rfloor,\qquad
 \delta=2^{-p},\qquad
 \gamma_t=(r/m)^t,\quad n_t=r m^{-t}|X|,\qquad 1\le t\le k .
\]
Use integer $1<r\le m/2$ and $R\ge q^3H^6$ unless indicated. We will arrange $\log |X|=o(p)$. The main settings are $r=m/2,b=2$ and $r=q^6$ with $b$ up to $O_a(q^2 H^2)$. In particular $n_k=r$. The ratio $\gamma_t |X|/n_t=r^{t-1}$ can be enormous.

## 3. The non-destructive step

### 3.1 Simultaneous rainbow completion

A random set $S$ is $R$-spread if every nonempty fixed $Z$ is contained with probability at most $R^{-|Z|}$. We need the following moment estimate, included to specify its conditioning and constants (compare 44N §4.1).

Fix any rainbow coloring of $C$, $|C|\le q$. Suppose a finite law on $i$ has $|W_i|\le q$ and $S_i=W_i\setminus C$ is $R$-spread. With independent uniform colors on the other cells the probability that **none** of the positive-mass $W_i$ is rainbow is at most $\delta$. Only the colors of $W_i\cap C$ must be avoided, even if $W_i\cup C$ cannot be rainbow.

If one residual is empty this is immediate. Group by $\ell\le |S_i|<2\ell$ for powers of two and retain one group of probability $\ge1/H$. The conditional law is $R'=R/H$-spread, since conditioning costs at most $H$ for every nonempty pattern. In this group normalize each success indicator $f_i$ to have mean one. Success has positive probability. Given success the colors on $S_i$ are an injection from $q-|C\cap W_i|\ge\ell$ colors. For $d=q-|C\cap W_i|$ the probability of any specified word on $j$ cells is at most $(3/\ell)^j$, since the geometric mean of the largest $j$ factors in $d!$ is at least $(d!)^{1/d}\ge d/3$ by $\exp(d)\ge d^d/d!$. Hence $\mathbf E[f_i\mid y_A]\le(3q/\ell)^{|A|}$ for $A\subseteq S_i$.

Use
\[
 f_i=\sum_{Z\subseteq S_i} f_{i,Z},\qquad
 f_{i,Z}=\sum_{A\subseteq Z}(-1)^{|Z|-|A|}\mathbf E[f_i\mid y_A].
\]
Cancellation proves the identity and the empty term is one. Each nonempty term averages to zero in any one of its own coordinates and has sup norm $\le(4q/\ell)^{|Z|}$. In the $2p$-th moment of $\mathbf E_i f_i-1$ take independent indices. Surviving tuples of nonempty $Z_j$ have no singleton occurrence of a cell. For lengths $d_j$ of sum $s\ge2p$, at least $s/2$ occurrences repeat earlier cells. Given the previous sets, to realize $h_j$ repeats we can choose the old cells in at most $(4p\ell)^{h_j}$ ways, with inclusion probability at most $(R')^{-h_j}$, and then the new cells in at most $(2\ell)^{d_j-h_j}$ ways. Iterating bounds the expected number for given lengths and repeat counts by $(2\ell)^s(2p/R')^{s/2}$. There are at most $2^s$ choices of lengths and at most $\prod_j(d_j+1)\le2^s$ choices of counts. The moment is at most
\[
 \sum_{s\ge2p}(32q\sqrt{2p/R'})^s
 \le\sum_{s\ge2p}8^{-s}<\delta.
\]
If all fail, the centered value is $-1$. The estimate follows and bounds the unconditional mass of failure together with $E_C$ as well.

### 3.2 A row operation independent of the column colors

For $A\subseteq X$, a row $x\in A$ qualifies if some $C\subseteq K_x$, $|C|<t$, admits a **pool** $B$ of at least $n_t$ rows of $A$ containing $C$, with the residuals $K_z\setminus C$ of uniform $z\in B$ being $r$-spread. The pool need not contain $x$. Let $P_t(A)$ consist of all qualifying rows. Fix the first eligible core and pool in any fixed enumeration for each such row. They depend solely on $A$ and the public parameters. For a whole triangle on a fixed available row set use the same operation at $x$ with $A$ the available prefix through $x$. Thus a chosen pool is inside every active slice containing $x$. On a rectangle with fixed row set use the whole set, even for its first row.

**Seed bound.** In either version at most $\gamma_t|X|$ available rows fail, counting the failures for a triangle **once for its whole order**. Indeed if the set $D$ of failing rows were larger, maximize $r^{|C|}|D_C|$ with $D_C=\{x\in D:C\subseteq K_x\}$. Comparison with the empty set and $|D_C|\le |X|m^{-|C|}$ imply $|C|<t$ and
\[
           |D_C|>\gamma_t |X|r^{-|C|}\ge n_t .
\]
Comparison with $C\cup Z$ for residual patterns proves $r$-spread. The last row of $D_C$ qualifies using this very pool. This is a contradiction. Call the failures seeds. We never need to enumerate pools efficiently. The rectangle operation is monotone under inclusion, and $P_t(P_t(A))=P_t(A)$ since every row of a witnessing pool qualifies by that same pool.

### 3.3 Fixed descriptions, arbitrary column choices

Here is the uniformity lemma used throughout. A description specifies a triangle or rectangle, a fixed set of available rows, and its operation above. Its **offered** rows in a column are its available, qualifying rows inside the slice. They are a prefix of a fixed order on the qualifying rows. Their proposed certificates are the chosen cores. A terminal description instead offers its available slice with fixed valid certificates (use the selected pair at a collision terminal). It suffices for terminal validity to hold when used. Additional restrictions of an offer to a fixed row set or to a subprefix are allowed. A description may be used on arbitrary columns, including choices made after seeing the whole table.

For a column, use a finite acyclic derivation of offers from these descriptions. At every nonterminal use, at most $b$ already justified offers together must cover the available slice **including seeds**, with at most $n_t/4$ missed rows. In fact it suffices to miss at most $n_t/4$ in each proposed pool. Then except on a set of columns of mass at most
\[
                   (J^2 |X|+J)\delta,                         \tag{1}
\]
where $J$ counts all distinct descriptions including restricted offers, every proposed certificate in every such derivation is valid. Moreover no resulting single offer covers at least half of $X$.

To prove this, fix a proposed core $C$ and its pool, and any possible child description. Among pool rows in its fixed offering order take the first $\lceil |B|/(4b)\rceil$, skipping if too few. Their fixed proposed child certificates minus $C$ are $R$-spread by conditioning the pool law at cost at most $4b$, since $4b r^{-j}\le R^{-j}$ for $j\ge1$. By §3.1 except on mass $\delta$, if $E_C$ holds, one of these child certificates is rainbow. Thus a valid child offer then contains strictly fewer than $|B|/(4b)$ pool rows. Taking all possible pairs and proposed rows accounts for $J^2|X|\delta$. If $E_C$ holds, even $b$ valid children and the allowed misses cannot account for the pool. Induction proves validity. For the last assertion take the first $\lceil |X|/2\rceil$ rows in each offering order when available. Their certificates are $(m/2)$-spread by conditioning the uniform row law. Use §3.1 with empty core and another $J\delta$. The proof never conditions the moment estimate on the chosen description being used.

Each description fixes the order and certificate map once for all active prefix lengths. Any uses of restrictions counted as new descriptions below have their fixed data included. For $J\le2^{p/8}$ and $\log |X|\le p/8$, (1) is at most $2^{-p/2}$ for sufficiently large $q$.

## 4. Lifting by records carried at a column

Use the algorithm of §1 with $P=P_t$ and the same $t$ at every vertex for now. Require $|I_v\setminus M_v|\le n_t/4$ and $|M_v\setminus I_v|\le \lambda_v|X|$. It is enough that on the column in question
\[
              L\gamma_t+\sum_v\lambda_v\le 1/2 .             \tag{2}
\]
Only one set of seeds is charged per vertex at that column. Indeed put $D_v=A_v\setminus G_v$. At a terminal it is empty. By coverage of $A_v$, $I_v$ is contained in the union of the children's $D$ sets. Consequently $D_v$ is contained in the union of all actual seed sets and overmarks in its descendant DAG including itself. This uses set union, with no multiplication by the number of paths. At the root at least half of $X$ is offered. In the opposite direction, the current available slice $A_v\setminus M_v$ is covered by child offers except for $I_v\setminus M_v$. This justifies the use of §3.3.

If each vertex has a menu of at most $2^h$ possible records per slice, we need at most
\[
             J \le L(|X|+1)^w(1+2^h)                         \tag{3}
\]
descriptions. Use the actual slice as a rectangle row set, with columns enabled when that slice and record are chosen. This argument does not require a low-complexity rule for enabling the descriptions. It also works for any shapes with the indicated bound on the number of slices. By (1) the columns on which **some** policy using just the menus achieves (2) have mass at most $2^{-p/2}$ when $J\le2^{p/8}$.

For Theorem A take $r=m/2$, $t=k$, $b=2$, $h=\lfloor p/32\rfloor$. Then $p=\Theta(m/(q^2 H))$, $2L\gamma_k\le2^{1+q/4-k}$ and (3) is within the limit for the stated widths. Taking every record of conditional probability at least $2^{-h}$ on each slice gives the probability assertion for any fixed policy. Conditional probabilities here are with respect to the uniform column law. The exact policy is covered when its actual records lie in the menus. One must recompute the next $I$ after a lossy choice.

**Simultaneous scales.** For $r=q^6$ and $b=2$, take $L\le q^u$ and $\lceil\log q\rceil\le u\le k$. At *every* $u\le t\le k$ run the rule from scratch with its own $P_t$, misses $n_t/4$ and overmarks $\gamma_t|X|$ per line. Then $2L\gamma_t\le2q^{-(a-7)u}$. For width two, (3) still fits with $h=\lfloor p/32\rfloor$, $p=\Theta(q^4/H)$. A union bound loses only $k2^{-p/2}$ for fixed menus at all scales. The offending vertices may differ. No monotone path of rare records is asserted by this argument.

There is a useful unconditional consequence for the exact rule. A slice contained in the union of its children’s offers has empty exact record. For $t=k$ an entire cylinder fixing any at most $k-1$ positions is unchanged by $P_k$ if a free coordinate ranges over at least $r$ choices with the others held fixed. Use the other $k-1$ cells as core. Likewise any union of such fibers is unchanged. An exponentially thin equality testing $k-1$ pointer digits with one whole position left free can therefore cost zero seeds. At the opposite extreme a singleton test can cost one row at the active column, regardless of how many other columns have unrelated singletons.

**Why arbitrary cover by terminals is insufficient.** In (1) the degree bound applies to the offers actually called at a step. Allowing all collision terminals at the root would make the fixed-prefix argument inapplicable at these parameters. Counting only the entropy of the original line slice would also be insufficient. The proof needs the fixed child certificate map on the chosen prefix.

## 5. Where syntax helps

For this section use integer atoms $a\cdot z\ge c$, complement $-a\cdot z\ge 1-c$, complementary axioms, weakening, contraction, deletion of false constants, positive integer scaling, division by a common divisor of left coefficients with ceiling of the right side, positive integer combinations of two atoms, and cuts between complementary atoms. Binary rules retain the union of the side contexts. These rules are sound on integer points by addition, integrality and cases. End with the empty disjunction or $0\ge1$.

Select boundary lines including the contradiction. Each boundary has a contextual tree derivation of length $\le P$, $P\ge2$, using earlier boundaries as external leaves. If all reused lines (at least two uses with multiplicities) are selected, $P=O(L+2)$ by stopping at the first such lines. External widths are at most $w$. Private widths are unrestricted. We give the simulation since simply unfolding every column slice as an independent *global* tree would reinstate the loss in 44N.

### 5.1 A private triangle computation

The following construction, in the style of 44N §5, has at most
\[
             B=(LPN)^{O(1)}(C_0(N+1))^{1+\log P}              \tag{4}
\]
vertices **per output description**, for an absolute $C_0$. It starts with any specified triangle $T$ inside boundary falsity and ends at true input terminals or demands for falsity of external leaves. A comparison at a gate is its row value $>$ its column value. Ordinary monotone gates give a cover by comparisons of their arguments. More generally allow separate monotonicity on each side with the following property. At ordered ordinary arguments the outputs are ordered unless a designated input or external demand is true. Thus a reversed output can be covered by ordinary comparisons and the designated demand. All values have finite ranges on the runs used.

For each atom split $a\cdot z=u(x)+v(y)$, and set $\alpha=u,\ \beta=c-1-v$. For a disjunction $U$ use vectors. Construct a Boolean computation $D_U$ separately nondecreasing in integer parameters $\lambda$ with
\[
 D_U(x,\lambda)=1\text{ if }\alpha_U(x)\le\lambda,\qquad
 D_U(y,\lambda)=0\text{ if }\lambda\le\beta_U(y).
\]
At an input or external leaf return $[\alpha\le\lambda]$ on rows and $[\lambda\not\le\beta]$ on columns. A reversal at ordered parameters demands actual falsity. A box never needs this demand. At a complementary axiom test that the parameter sum is at least zero, since the endpoint sums are $0,-1$. For weakening ignore added parameters, for contraction duplicate, for deletion of a false constant insert zero. For division by $d$ feed $d\lambda'$ since the endpoints become $\alpha/d,\lfloor\beta/d\rfloor$. For scaling by $d$ feed $\lfloor\lambda'/d\rfloor$ since they become $d\alpha,d\beta+d-1$.

For positive multipliers $s,v$ the new endpoints are $s\alpha_1+v\alpha_2,s\beta_1+v\beta_2+s+v-1$. Keep the contexts and compute
\[
       \bigvee_{z\in\{\alpha_1(x):x\in X\}}
       D_1(z)\land D_2(\lfloor(\lambda-sz)/v\rfloor).
\]
On a required row use $z=\alpha_1(x)$. On a required column either $z\le\beta_1$ or $z\ge\beta_1+1$, forcing one test to fail. For cut use $s=v=1,\lambda=0$ by the complementary endpoints. The expression is separately monotone. Use the smaller subtree first. Find the first success of $D_1$ in its sorted list, since this maximizes the remaining parameter. A lookup from the negative first index to $-sz$ is monotone, assigning the last candidate to the no-success sentinel. Conjoin a success flag and use just one copy of $D_2$.

Here are details ensuring small size and the comparison property in this search. For $h$ ordered trials find the largest successful reversed index $j$ with $0$ automatically successful. Try increasing $j$ by descending powers $e$ of two starting at $2^{\lfloor\log h\rfloor}$, accepting if in range and successful. Successes are a prefix in reversed order, so binary digits give the maximum. Subtract $h+1$ to get the negative first index, including sentinel. Tag every copied test gate by the old $j$ before its payload in lexicographic order. Supply the trial index $h+1-j-e$ similarly tagged and clamped to range, pairing other parameters with the tag. Increasing the tag orders the resulting tagged argument even though the trial index decreases. With equal tags the original gate property applies, with the same designated demand. Tags agree within a run, and gates without ordinary arguments also take the tag. The decoder from tagged answer to $j$ or $j+e$ is monotone on legal values because distinct old indices are multiples of $2e$. Ignore out-of-range trials. This also proves separate monotonicity on legal runs. Nested searches repeat the tags. The number of copies is $O(1+\log h)$ and pairing uses binary gates.

For a fixed output rectangle $A$ take the coordinatewise maximum of $\alpha_U$ on $A$ as constant parameter. For a triangle order the rows and take the maxima on prefixes $i$, computing the negative first successful $i$ as above. A row at rank $i$ has value at least $-i$, while on a column of prefix length $j$ the value is at most $-j-1$. Thus the comparison covers $T$. Include a final **exact** vertex $T$ with that comparison as child. Empty rectangles can be omitted. This step prevents extraneous comparisons at later uses. All ordinary gates are binary except for leaf parameter tests with at most $w$ parameters (and complementary tests with two). A gate has at most one designated demand. Each search uses $h\le|X|\le2^N$. Along a tree path at most $\log P$ smaller-operand choices occur by halving. Summing the replication bound over tree nodes and allowing the output search proves (4), including local input terminals. Lists and functions here are finite arbitrary labels, not algorithms for computing the labels.

### 5.2 One active computation per boundary and column

At a boundary $v$ set $A=A_v(y)$ and
\[
          I_v=A\cap\bigcup_{w\ {\rm external\ leaf}}D_w(y),
          \qquad D_w=A_w\setminus G_w .
\]
This conservative union also covers external needs of intermediate gates because the **entire private computation is restricted to $A$**. Choose $M_v\subseteq A$ with $|I_v\setminus M_v|\le n_t/4$ and $|M_v\setminus I_v|\le\lambda_v|X|$. For each possible $(A,M_v)$ run §5.1 on the rectangle slice $A$, restricting all orders to $A\setminus M_v$. At each internal vertex in a fixed bottom-up order also exclude the union of the seeds previously made **in this copy**. All seed sets are determined by $(A,M_v)$ alone, by §3.2, with no look at the colors or child records. Terminals use their input certificates. At the exact output offer the remaining rows after all local seeds. The profile controls the *use* of this computation, so it is only invoked when $A$ really is the output slice.

On the available rows every ordinary child covers its claimed slice, since all its seeds have been accounted for. An external demand can miss only rows in $I_v\setminus M_v$. This gives the local rule of §3.3 with $b=\max(2,w+1)$, allowing an extra terminal as needed at an input leaf. At a tagged gate the designated demand is unchanged. The exclusions internal to a copy need not be communicated separately. Consequently each column incurs at most $B\gamma_t |X|$ seeds per boundary and at most the overmarks specified above. The union proof of (2) works with $LB$ replacing $L$, since $I_v$ is contained in the union of earlier deficits. The total number of descriptions in (3) similarly gains only a factor $B$.

**Theorem B.** For width-two boundaries take $b=3$. For $r=m/2,t=k$ the assertion of Theorem A holds on the boundary records when $\log(L+2)+\log(P+2)\log(N+2)\le c q$ for sufficiently small absolute $c$, since $LB\le2^{q/4}$. For $r=q^6$, $\lceil\log q\rceil\le u\le t\le k$ and $LB\le q^u$ it holds with $h=\lfloor p/32\rfloor=\Omega(q^4/H)$, overmarks $\gamma_t |X|$ per boundary, and misses $n_t/4$. These claims follow from (1)–(4). In particular for $u=q/4$ the latter applies when $\log(L+2)+\log(P+2)\log(N+2)\le c q\log q$. This proves the reused-line bounds in §1 since $\log N=\Theta_a(\log q)$. Larger boundary widths can be used with the displayed $b$, $p$ and (3) whenever their budgets fit.

## 6. Combining this with the 44N scales

Here we show explicitly how to retain the older tests while permitting a new class of arbitrary diagonal lines. The relevant information can be localized to components. Take $r=q^6$, $D=\lceil\log(2|X|+1)\rceil$, $g=D^2$, $b=2g+4$, $u=q/4$. Here $p=\Omega_a(q^2/H^3)$ so $\log |X|=o(p)$. Use $L\le q^u$ for semantic proofs or $LB\le q^u$ for the syntactic modules, writing $B=1$ in the semantic case. Consider widths two on tested lines.

### 6.1 The geometric option

At scale $s\in[u,k]$ put $e_s=n_s/(8|X|)$ and $M_s^*=\gamma_s^{-1}q^{-2u}$. A **global** option for a tested line is a cover inside falsity by at most $gM_s^*$ triangles, at most $g$ incident per column, with residue $\le e_s |X|$ per column outside a column set of mass $\le 1/(8q^u)$. Use exact single pieces for the contradiction and inputs when global. As in 44N, this option holds if no induced diagonal of more than $M_s^*$ rectangles has row fraction $\ge\rho=e_s/g$ and column fraction $\ge\kappa=\rho/(8gq^u)$. An induced diagonal requires every block inside and **both** off-diagonal directions outside.

Indeed assign rank $i$ the integer $2i-1$ and prefix length $j$ the integer $2j$ in each order. Partition strict comparisons by first differing bit of the $D$-bit integers, using the two halves of the corresponding dyadic interval. Each depth pair gives disjoint row sets and disjoint column sets for the rectangles indexed by interval pairs. Omit light row sets, then exclude columns of the remaining rectangles with light column sets. The row loss per column is at most $g\rho$ in fractions and the column loss at most $g\kappa/\rho$ by disjointness. In one layer sort interval pairs by first and then second coordinate. A strictly decreasing subsequence of second coordinates gives a diagonal because each later interval in one order lies wholly beyond the earlier column interval, in opposite directions for the two orders. Group by longest decreasing subsequence length ending at each pair. Each group is a chain. Include in it also row group $i$ against column group $j$ for $i\le j$, which stays inside both tests even at ties by the split halves. This gives one triangle with the same supports per chain and proves the option.

### 6.2 Local options and a joint pattern lower bound

Fix one scale $s$ with
\[
                 q^u\gamma_k\le e_s .                        \tag{5}
\]
For example this includes $u\le s\le\lfloor k/2\rfloor$ for $a\ge16$ and large $q$. Designate any subset of tested lines having the global option as global, including the root. For a global line used **directly by a local one**, require residue at most $e_k$ on the retained columns. Exact covers qualify. This interface condition is essential to the proof below. All other non-input tested lines are **local**, with arbitrary two-comparison predicates. Use the DAG on tested lines, joining a module output to its external leaves. For semantic proofs use the actual inference edges. For a local $v$ let $Q_v$ be the **joint tuple of original slices** at $v$ and all local descendants reachable through local vertices only. A descendant is counted once. No coefficient or graph parameter enters this definition.

**Theorem C.** For every choice of global covers as above, prescribe any $2^{\lfloor p/32\rfloor}$ possible joint patterns per local $v$. Except on the union of the global column exceptions and a further mass $2^{-p/2}$, at least one $Q_v$ must fall outside its list. In particular, after deleting the designated global lines, some remaining local descendant cone must realize more than $2^{\lfloor p/32\rfloor}$ joint patterns. Some connected component must have
\[
                 \Omega_a\big(p/(k\log m)\big)
                        =\Omega_a(q/H^4)
\]
distinct slice tests, identifying identical slice functions. Equivalently, the component cannot be described by fewer such two-comparison tests determining all its slices. With exact global covers on the full crossing the exceptional mass is just $2^{-p/2}$. The pattern conclusion holds simultaneously for all these scales with fixed lists and covers outside the **sum** of their exceptional masses. The per-scale conclusion needs no simultaneous choice.

**Proof.** Maintain a common mark set $Z$, initially empty, independent of the column. At each global piece run the triangle operation at $s$ excluding $Z$, adding its seeds to $Z$ afterwards. In syntax use the entire private computation for that piece, adding seeds in processing order. The computation of $Z$ uses only the fixed global pieces and their orders. Its final fraction is at most $LB g M_s^*\gamma_s\le g q^{-u}$. A global output outside the current $Z$ covers its original slice except for the cover residue. Earlier offers remain justified when $Z$ grows.

At a local vertex use the slice version at $k$ (or its private computation) with the then current $Z$ already excluded. Also exclude just the local deficits inherited along local edges. More precisely, carry a set $U_v$ equal to the union of local children's $U$ sets and all seeds in this local computation. Reset $U$ to empty at global outputs. In a local computation exclude inherited $U$ even outside the child slices. This conservative rule is allowed. Then outside current $Z$ and $U_v$ the entire local slice is offered. At each column the union of **all** local seed sets has fraction at most $LB\gamma_k\le e_s$.

At a local gate each global child now costs at most $e_k|X|$ in residue by the interface condition. At a global gate a local child costs at most $e_s|X|$ by (5), and another global child costs at most $e_s|X|$ directly. Thus a semantic gate misses at most $2e_t |X|=n_t/4$ at its own scale $t$, with at most $2g$ incident offers. In §5.1 just one external demand can contribute such misses per gate, with at most $g$ external offers plus ordinary comparisons. The exact guard is used at each module output. Each global triangle computation works on its full order, so external coverage is available also on extraneous pairs at intermediate gates.

Local descriptions are determined by $Q_v$. The global mark set at each stage is fixed, and local inherited marks are determined recursively by these very slices, independent of the actual offers of global children. One can compute candidate local descriptions on any putative tuple, regardless of whether the tuple gives a successful derivation. There are at most $LB(gM_s^*+2^{\lfloor p/32\rfloor}+2)$ descriptions, within $2^{p/8}$ since $\log m^k=o(p)$. On columns fitting all lists and covers the exact global root offers at least half of $X$. Apply (1). The original column exceptions sum to at most $1/8$, so at least one tuple must have more patterns than its list can hold. Each distinct two-comparison test supplies at most $(|X|+1)^2$ possibilities. This proves the component bound.

**Variants and scope.**

* With no local vertices one may choose any global scales nondecreasing towards premises, without (5). At each vertex the two incoming residues still fit, and the mark sum stays at most $LB g q^{-2u}$. This recovers the adaptive 44N size test. Failure to assign scales forces one path failing at all scales in order. Process from root towards premises assigning the least passing scale at least the maximum incoming choice, starting at $u$. At the first failure follow maximizing predecessors back. Each skipped integer failed at the vertex which skipped it and the last vertex failed at all remaining integers. Only reachable vertices are necessary.
* More generally give local vertices scale $k$, charge global triangles at their own scales and use arbitrary local record lists as in §4 or §5. It suffices that at every gate the actual uncovered rows in each pool are at most $n_t/4$, that (1) is small, and that the root offers half the rows on the columns at issue. For example zero local deficits entering global computations require no gap (5). One must not charge $e_s$ as if it were $e_k$ for $s<k$.
* Another usable interface permits **total** global residue entering local computations at most $e_s/2$ per column, with $LB\gamma_k\le e_s/2$. Include the omitted row sets of just those frontier globals in each local tuple and in the inherited local marks. Carry them through local edges. The same proof works since their union plus all local seeds is at most $e_s|X|$. Each frontier residue can be made a function of its original slice by using a fixed retained representative column for each such slice in all its triangle thresholds. This preserves prefix orders, inside coverage, incidence and residue on retained columns. Use empty slices at discarded columns for these covers. Thus in this variant count the distinct tests **including the frontier**. For example it suffices to have $e_s/(2L)$ residue per frontier line. The dyadic proof gives this by scaling both thickness cutoffs down by $2L$.
* The main gain over merely enumerating a bounded number of triangle pieces per vertex is that a single local test is free to range over **all** $(|X|+1)^2$ slices, much more than the permissible global piece count. Even a group of arbitrarily many copies of several such tests can be handled jointly. The distinction is between the hypotheses on proof fragments. Optimal proof lengths may still coincide.

### 6.3 Branching with reuse

Use the following convention for DAG Stabbing Planes. A state stores integer inequalities $S$. Start empty, split on $A,\bar A$, retain subsets of $S\cup\{A\}$ and $S\cup\{\bar A\}$ on the two edges, and require real infeasibility of input plus stored inequalities alone at a leaf. No extra path assumptions at a merge are allowed.

There is a contextual boundary $\bigvee_{B\in S}\bar B$ for a state. Weaken the two child clauses and cut, with contraction when needed. At a leaf, eliminate real variables by pairing each lower with each upper bound using positive integer multipliers cancelling the variable. Retain zero-coefficient rows. These comparisons characterize extendibility, including one-sided bounds. Eventually a false constant follows. Tracing it back gives a nonnegative integer combination, which can be flattened to one multiple per used original row. Carry the target context on each row, using complementary axioms for stored assumptions and weakening for input rows. Combine and delete the false constant. This costs polynomially many occurrences in the input and branching description ignoring bit cost, with only one extra working disjunct beyond the state context after contraction. Contexts can be treated as sets.

Thus with states of width $w$ the direct theorem applies with width at most $w+1$ (or $2w+2$ before contracting binary contexts). With only **merged** states bounded, take those and the contradiction as boundaries and the remaining computations as private trees. This gives Theorems B, C and D with their actual size and record hypotheses. Use separate copies of input and box leaves in private trees, so they create no additional merges. For larger widths use (3)–(4) and the corresponding incidence bound, or count actual profiles directly. The argument needs control of the descriptions, which can fail even for width two. Unbounded state storage additionally removes the automatic bound on possible slices and can increase boundary arity. A lower bound just for two stored inequalities would not by itself address that issue.

### 6.4 Same-column diagonals after removing easy uses

Here is the strongest consequence. It has **no record hypothesis**. A vertex may use global and local offers simultaneously. Only the part left uncovered by the global offers can transmit a local record.

Use a new setting in this subsection. Take
\[
 r=m/q,\quad b=2g+4,\quad p=\Theta_a(m/(q^5H^3)),\quad
 s=\lfloor q/(8a)\rfloor,\qquad M=\lfloor q^{s/2}\rfloor .
\]
Use the exact $p$ of §2, and $e_j=r m^{-j}/8$ with this $r$. Let $D_0$ be the number of possible collision answers, at most $k^2m^2 q$. Put
\[
 h_0=\left\lfloor\frac{p}{64\lceil\log(D_0+1)\rceil}\right\rfloor,\qquad
 \lambda=\frac{e_s}{4L},\qquad
 \rho_t=\frac{e_t}{g},\quad \rho_*=\frac{\lambda}{2g},
 \qquad \kappa(\rho)=\rho/(2gM).
\]
Call a column **hard at a line** if covering the whole row slice there requires more than $h_0$ valid collision answers. An answer covers exactly the rows on which it is valid at that column. Even when restricting a predicate to hard columns, measure thickness relative to the original universes.

**Theorem D.** Suppose $LB\le q^{s/4}$, using $B=1$ for binary semantic search, and (4) for width-two syntactic boundaries. With probability at least
\[
              1-k\left(L/M+2^{-p/2}\right)=1-o(1)
\]
over **one and the same uniform column** $y$, the following holds for every integer $q/4\le t\le k$. Stop search at all vertices easy at $y$. There is a reachable connected subgraph of the remaining tested DAG with
\[
                     \Omega_a(m/(q^6H^4))
\]
**distinct predicates on the crossing**. At each of its vertices, $y$ belongs to the column side of a block of an induced diagonal of order $>M$ and thickness $(\rho_t,\kappa(\rho_t))$, **all of whose columns are hard at that vertex**. The subgraph consists of a vertex and descendants reached through vertices of this same kind. At the starting vertex one can require the stronger thickness $(\rho_*,\kappa(\rho_*))$ for the whole diagonal. This vertex also has a rare inherited record in the precise sense below. The subgraph may depend on $y,t$.

In particular this applies to polynomial-size proofs testing all reused lines. Failure with greater probability gives size $>q^{s/4}$ for semantics or $\log(L+2)=\Omega_a(q)$ for syntax with those boundaries. This trades some diagonal order for simultaneous location, distinctness and an answer-cover requirement. At $t=\lfloor k/2\rfloor$ every block in the cone has at least $r m^{k-t}/(8g)$ rows. At $t=k$ even the minimum row count grows as $r/(8g)$. At the starting vertex $\rho_* / \rho_t=m^{t-s}/(8L)$.

**Proof, easy outputs.** An easy vertex can offer its full slice immediately using a list of at most $h_0$ answers. For each row take the selected pair of the first answer that covers it. Use only answers whose specified common color holds at the column, in a fixed order. Then coverage by a listed answer is determined by the row. Each map is a terminal description valid whenever enabled, counted using the slice and the padded list. This uses at most $(|X|+1)^2(D_0+1)^{h_0}$ choices per vertex. The root is hard for every $y$, since one answer covers at most $m^{-2}$ of the rows and $h_0<m^2$.

**Two thicknesses at once.** For fixed $t$, perform §6.1 on the hard columns of each predicate. Choose fixed orders for each distinct predicate and use the same pair of prefix lengths whenever the same slice occurs, choosing any representative. This preserves the matrix. Partition each layer into two row-size ranges, at least $\rho_*$ and $[\rho_t,\rho_*)$. Here $\rho_*>\rho_t$ and $e_t<\lambda/2$ for large $q$, since $as\le q/8$, $t\ge q/4$ and $L\le q^{s/4}$. Call a rectangle heavy in its range if its column fraction is at least $\kappa(\rho)$ for the lower endpoint $\rho$. Discard columns of the other rectangles in those two ranges. The discarded fraction per predicate is at most $g\sum_{\rho=\rho_t,\rho_*}\kappa(\rho)/\rho=1/M$, where the sum has just two terms. Row-light rectangles below $\rho_t$ will cost at most $e_t|X|$ rows per column.

In each range of each layer keep precisely the heavy rectangles that belong to **no** antichain of size $>M$ among the heavy rectangles of that range and layer. The retained rectangles partition into at most $M$ chains, since a longer antichain would already have been one among the originals. Enlarge these chains as in §6.1. These are the global pieces, at most $2gM$ per line. At a fixed column at most $g$ are incident, because even different ranges of a layer have disjoint column supports. Restrict the global pieces to hard columns. Use the exact global root. All this data is chosen in advance. Columns in the same hard slice class have exactly the same global row sets because the prefix lengths were canonicalized.

Write $A'_v$ for the part of the original hard slice $A_v$ outside the union of these global pieces. At a retained hard column call a vertex **local** if $|A'_v|>e_t|X|$. The following facts give the two thickness conclusions.

* A local column meets a heavy rectangle omitted by the antichain test. That rectangle and its antichain witness the required diagonal, including this very column. Both cross directions are absent in the original predicate.
* If $|A'_v|>\lambda|X|$, at least one such rectangle must be in the larger range. The row-light pieces contribute at most $e_t|X|$, and at most $g$ smaller-range rectangles contribute together at most $g\rho_*|X|=\lambda |X|/2$.

Both facts follow by looking at the original partition, whether or not the chain enlargements cover additional entries.

**Accounting.** Precompute the common mark set $Z$ of Theorem C at scale $s$ for every global piece, even when it will be unused. At a vertex process its global pieces before any local computation. The marks depend on the fixed orders and are meaningful even without justifying the unused offers. The final fraction is at most $LB(2gM+1)q^{-s}=o(1)$. In a given column use just the incident global pieces. Their final guards are exact, as in §5.1. Every local computation works on the rectangle $A'_v$ and only on that row set, as in §4 and §5.2. Let $A''_v=A'_v\setminus Z$ with $Z$ taken at that stage. For an easy or nonlocal vertex pass $U_v=\varnothing$. At a local vertex set
\[
       I_v=A''_v\cap\bigcup_{w\text{ child}}U_w,
\]
using external leaves in syntax. Use the following deterministic record, in the displayed order of precedence.
\[
 M_v=
 \begin{cases}
 A''_v & |A''_v\setminus I_v|\le\lambda|X|,\\
 \varnothing & |I_v|\le e_t|X|,\\
 I_v & \text{otherwise}.
 \end{cases}
\]
Run the local computation at scale $t$ on $A''_v\setminus M_v$. Let $U_v$ consist of $M_v$ and all its local seeds, within $A''_v$. The extra local offer covers $A''_v\setminus U_v$. No residual record propagates through easy or nonlocal vertices. Outside the current $Z$, a hard nonlocal child misses at most $e_t|X|$ rows, and a local child misses only its $U_w$. The union of all $U$ sets at the column has fraction at most
\[
                  LBq^{-t}+L\lambda\le e_s ,
\]
since $LB\le q^{s/4}$ and $e_s=q^{a-1-as}/8$. This follows by taking the set union as in §4.

Each global gate can therefore meet the $2e_s|X|$ miss limit. At a local semantic gate two nonlocal children cost at most $2e_t|X|$ with $I_v$ empty. If there is a local child, the nonlocal residue costs at most $e_t|X|$ and ignoring a small $I_v$ costs at most that much again. In syntax a gate has at most one designated demand. Each original child has at most $g+1$ incident offers including the local one, so $b$ suffices. These are exactly the premises of §3.3. Only computations reachable before easy stops need to be justified.

**Rare records.** Fix arbitrary lists of up to $2^{\lfloor p/64\rfloor}$ records for each vertex per original slice. The starting vertex in the theorem can be required to miss its list. In particular choose lists containing all records of conditional probability at least $2^{-\lfloor p/64\rfloor}$ given the slice and local status (use a fixed default policy on discarded columns). At that vertex $|I_v|>e_t|X|$ and $|A''_v\setminus I_v|>\lambda|X|$. This is a large uncovered part even after using the global option.

To prove this, look from any reachable local vertex through local descendants only. Put
\[
              d_*=\left\lfloor
              \frac{p}{64\lceil\log(2+L(|X|+1)^2)\rceil}
                    \right\rfloor=\Omega_a(m/(q^6H^4)).
\]
If this cone uses at most $d_*$ distinct predicates, record their indices in a fixed list of at most $L$ predicate classes and their current slices. This specifies the entire local computation. Starting at that vertex, follow a tested edge precisely when its target predicate is in the list. Every listed predicate has local status wherever it occurs at that $y$. Conversely a local target reached this way must be listed. At every stopped edge $U$ is empty. Global marks are fixed in advance and $A'_v$ at each local vertex is determined by its slice. This recovers all record and seed sets recursively. The number of padded lists is at most $(1+L(|X|+1)^2)^{d_*}$.

Otherwise the current local computation still needs just the original slice and $M_v$, since inherited information is used only through this record. Include both trivial records $\varnothing,A''_v$ as well as the prescribed lists in the count. If there is no reachable local vertex with more than $d_*$ classes in its cone and a nontrivial record outside its list, the description count needed is at most
\[
 LB\left(2gM+2+(|X|+1)^2\big((D_0+1)^{h_0}+2+2^{\lfloor p/64\rfloor}\big)
                   +(1+L(|X|+1)^2)^{d_*}\right)\le 2^{p/8}.
\]
These descriptions are fixed before choosing the column. The root would offer at least half the rows. By (1) this costs at most $2^{-p/2}$ in column probability in addition to $L/M$ discarded columns. Sum over $t$. A nontrivial record forces the two asserted size inequalities and hence the stronger diagonal at its vertex. This proves Theorem D.

**Equality specialization.** On hard columns an equality is already a disjoint family of rectangles. Retain the $M$ largest by row size as exact global pieces. At any remaining hard column the whole slice is a single block of fraction at most $1/M$. Use the same proof with $g=1$ for incidence and $b=4$ (even $b=2$ suffices for binary semantic search since the global and local options are exclusive). No column discard is needed for this variant, which makes no claim on column thickness. The nontrivial starting record requires a block of row fraction **strictly above $\lambda$ and at most $1/M$**, with a large local cone and many answers. The menu and cone bounds use the corresponding $p$. The unrestricted gap is real in these estimates, since $1/(M\lambda)=32L m^s/(r M)$ is exponentially large. Theorem D itself applies to equalities with both thicknesses without any conversion.

## 7. Separations and the next obstruction

### 7.1 Grid and ladder

Consider the collision axiom on fixed cells in positions one and two with specified common color. On this event encode $h=s-3$ further pointers in base $m$ and compare for equality with $ah$ independent base-$q$ digits from other column cells. There are $m^h$ blocks of row fraction $m^{1-s}$ and column fraction $q^{-2}m^{-h}$. Each pair of different codes fails equality in **both** cross directions. At scale $s\in[u,k]$ the row fraction exceeds $e_s$ and the number exceeds $gM_s^*$ since their ratio is $q^{6s+2u-3a}/g$. Removing the allowed column fraction loses at most $q^2/(8q^u)$ of the blocks. A triangle inside cannot touch two blocks by nesting. Thus even the direct global option fails. Yet on each column the nonempty slice fixes just $s-1$ pointers. For $P_k$ every row qualifies using a free fiber. With the collision axiom as child the exact record is empty. Every duplicate or grid of identical falsity sets does the same with this direct child at the origin. More generally the whole grid costs one varying slice function in Theorem C, whatever its treewidth. This also allows independent choices of codes in many disconnected grids separated by exact global vertices.

For a syntactic realization let $d_1,\ldots,d_f$ denote the literal values in a clause, $f\ge2$, and $V$ the row code minus column code. For $P_0$ greater than the sum of absolute coefficients and absolute constant of $V$, set
\[
 Z=P_0\Big(\sum_{i<f}2^{i-1}d_i-2^{f-1}d_f\Big)+V.
\]
The disjunction $(Z\ge1)\vee(-Z\ge1)$ fails exactly at clause violation with equal codes on the cube. Under $d_f=0$, add $2^{f-1}+1$ copies of $-d_f\ge0$ and the required nonnegative multiples of the other digits to the clause sum. Under $d_f=1$ use $2^{f-1}$ copies of $d_f\ge1$ and upper bounds on the positive digits. Scale the respective bounds by $P_0$ and use $\pm V\ge1-P_0$ from boxes, weakening constants by adding $0\ge-1$ as needed. Discharge each case by carrying its complementary assumption on every line (replace assumed leaves by complementary axioms). Cut the two resulting clauses directly. This uses width two. Scale the positive atom in the same negative context along two grid axes and add the incoming positive atoms at interior grid vertices. The falsity sets do not change. In the direct test any width-two subderivation of a single such line with a bounded joint slice tuple can also be handled by Theorem C. For example one can use one-step combinations with a precomputed box bound, collecting box-only derivations as empty-falsity global lines. With the cases grouped into private trees, all grid copies can use one common slice test. The claim about empty records above is for the indicated direct collision child and copies, without an assumption about arbitrary intermediate presentations.

The equality ladder splits a matched prefix into agreement or disagreement on the next bit. With independent digits both children are equalities (flip one column bit), each taking half the rows in an active block. At every level the two cross directions between different codes are absent. The one-branch ladder continues only on agreement, sending disagreement to a terminal certifying the first-bit answer, with a final equal terminal. Split by first row bit as needed for rectangular answers. This still shows that discarding both child blocks by threshold can lose an entire parent. In the new test masks can be carried at cost at most one new seed set per active vertex. The joint slices of the ladder on $d$ bits are functions of the same $d$ column bits, even though there are $2^d$ final blocks. It does not force an information overflow for $d=O(\log |X|)$. These easy fragments are consistent with the theorem.

### 7.2 A high-information merge, even with one fixed output slice

We now test the **exact direct rule** $M=I$, $t=k$, $r=q^6$, $b=2$ and then allow lossy choices throughout. Write $h=\lfloor p/32\rfloor$. We construct a polynomial-size binary search fragment over the actual crossing. Each label uses at most two comparisons. On a column event of probability $q^{-2}$ a fixed slice receives a record that, for any preselected list of $2^h$ lossy descriptions, escapes that list with conditional probability $1-o(1)$. Unlike the ladder this example brings information back together.

Work inside the fixed collision of §7.1 and make $n=q^4$ disjoint row bands by assigning consecutive distinct values to pointer three. In each band restrict each of the last four pointers to $q^2$ values. Keep all other coordinates free. In particular positions $4,\ldots,k-4$ give $d=k-7$ free digits. For each band $i$ use independent column cells to select a lexicographic code $j_i$ of these $d$ digits. Choose the first $d-1$ digits independently uniformly and fix the last to a middle value (use zero-based $m/2$). The number of codes is $J_0=m^{d-1}$. They use $na(d-1)$ color cells disjoint from the two fixed cells, available since $na(d-1)<km-2$ for large $q$.

At the band node split into code $\le j_i$ and code $>j_i$. Split the former into $<j_i$ and $=j_i$. Send the three results to the fixed collision terminal. Merge the band outputs by a balanced binary tree of consecutive band unions, in derivation order. Concretely each union has its two subunions as search children. All masks below are computed *before* a possible final lossy description.

* The equality slice $S_i$ has size $s_0=q^8$. It has no qualifying row. For any core of size $<k$ there is a remaining position, with at most $q^2<r$ choices on the whole slice. No distribution there is $r$-spread. Blocks for distinct codes are disjoint on the row and column sides and neither off-diagonal direction satisfies equality.
* Every row of either strict comparison slice belongs to a free fiber of size at least $m/2-1\ge r$ in the last code digit. This holds even for the boundary prefix. These slices are offered entirely. Thus at the weak comparison the exact mask is $S_i$ and the remainder qualifies. At the band node and then every union node the exact deficit is precisely the union of the relevant $S_i$, because removing the matched tuples still leaves the stated fibers.
* The final input record $I$ is therefore one independent block in each band. Even allowing $n_k/4=q^6/4$ misses, a proposed record must contain at least $s_0/2$ rows of **every** chosen block. Allow an overmark budget of $q^{10}\gamma_k|X|=q^{10+6k}$, larger than a polynomial multiple of the seed allowance. A fixed record that works has size at most $T=ns_0+q^{10+6k}$. In any band at most $2T/s_0$ choices can match it. Conditional on the collision columns a list of $2^h$ fixed proposals succeeds with probability at most
\[
                    2^h\left(\frac{2T}{s_0J_0}\right)^n=o(1).
\]
Indeed $\log J_0=a(k-8)\log q$, $\log(2T/s_0)\le(6k+4)\log q$ for large $q$, and $h=O(q^4/H)$. The output slice is fixed throughout this event.

**Realization by genuine width-two cuts.** Use zero-based digits, band numbers $1,\ldots,n$, and $L_0=m^d$. Let $D_3$ be the linear third digit and $V$ the nonnegative $d$-digit code in one-hot bits. Let $G$ be the sum of the collision literal values and the out-of-range selector bits at the last four positions. Put
\[
      Z=L_0D_3+V+P_0G,\qquad
      U(l,b')=(-Z\ge1-l)\vee(Z\ge b').
\]
Use $P_0$ larger than all upper thresholds on the **entire cube**, bounding their column digit sums by boxes. All thresholds are integer affine forms moved to the left when needed. For band $i$ cut the interval $[iL_0,(i+1)L_0)$ at $iL_0+j_i+1$, and its left part at $iL_0+j_i$. Combine adjacent intervals by a single complementary cut on their common endpoint. This implements both the band splits and the balanced tree. On the crossing $U$ fails exactly on the desired interval with $G=0$. Off the crossing the cuts are still literal complements. No one-hot promise is needed for soundness.

For each bottom interval, derive $Z\ge b'$ by adding $P_0$ times the collision axiom to the box consequence
\[
         L_0D_3+V+P_0(G-\textstyle\sum_{\rm collision}d_i)-b'\ge-P_0
\]
and weaken. This consequence uses only nonnegative terms and an upper bound on $b'$ (constant slack follows from boxes). All box-only lines are empty on the crossing. For the exact direct rule the scaled axiom and the unit inequalities have zero deficit. Each nonempty unit slice has full last-code fibers or initial segments of length at least $m/2$, using the middle digit. Thus weakening to the tiny equality interval really does create the stipulated seed. The size including coefficients is polynomial, since all codes use $O_a(k\log q)$ bits per coefficient and there are polynomially many box terms and bands.

**Robustness to intermediate choices.** Now allow misses $n_k/4$ and overmarks $\gamma_k|X|$ throughout this actual fragment. No row of $S_i$ can be offered at the equality node, even on a subset. At each succeeding interval on its path, the sibling excludes $S_i$ completely. Hence at most $n_k/4$ missing rows from that block can return at any such step, by the miss bound alone. The path has at most $2+\log n$ cuts, so the final record still contains at least $s_0/2$ rows from every $S_i$. The nonempty-slice nodes number $O(n)$ by the construction (box-only lines contribute nothing). The union estimate of §4 bounds the final record by $O(n)\gamma_k |X|\le T$ for large $q$. Thus the very same list bound holds **for any direct policy** with these allowances. In particular the explanation cannot be merely that a deterministic tie-breaking rule gave inconvenient records. This example targets the $q^6$ simultaneous-scale version at $t=k$, without a claim for all $r,t$ or for a module that hides these cuts.

### 7.3 A further rule and its limitation

Permit an additional description consisting of a fixed subset of a previous offer, with the very same row certificates, clipped to a prefix in its own fixed order. The inclusion in the previous offer must hold on the active columns, and the new certificate map and order are charged in $J$. Such a copy is sound immediately and remains a valid child in the proof of (1). More generally allow a fixed partition of the offered rows into parts copying specified earlier certificates, with actual containment in each corresponding offer checked on use. For these copies no degree bound is needed, since they make no new rainbow inference. A copied map still counts as a whole description, including which certificate each row receives. This extends the menu theorem whenever the same offer-size and description bounds are met.

In §7.2 every interval can copy the original collision pair directly, with no loss, even using just the immediate children. At a merge all rows have the same pair regardless of the child. The interval slices have at most $(|X|+1)^2$ possibilities per line. The ladder with a fixed easy output partition presents the same phenomenon. Thus we can absorb these examples, including arbitrary repetitions, without requiring the direct policy to succeed on them.

There is also a precise limitation to relying on copying alone. For each column one can choose a violated collision on every row and copy those choices from the terminals up a covering DAG. A **fixed** full-root map of such choices succeeds on at most $\delta$ of columns by §3.1 with $C=\varnothing$ and the uniform row law. Even with many possible paths for each choice, $2^{p-1}$ fixed maps cover at most half the columns. Copying avoids the exhibited merge when certificates agree, but arbitrary choices of terminal answers require many maps. What is missing is a bound for an *optimized mixture* of such copies and spread compression on an entire short refutation. Neither the obstruction nor the lifting proof gives that bound.

### 7.4 The weaker cone geometry at the largest scale can occur on typical columns

Here is a different obstruction, this time for arbitrary equality labels. It survives the easy-output filter of Theorem D at $t=k$. It uses genuine distinct successive slices and different answers.

In each of the first $q$ positions find the first cell colored $i$ in position $i$, searching the first $c=2q\log q$ cells. Write $z_i(y)$ for its index. If any search fails use an unmatched sentinel for the entire code. Failure has probability at most $q\exp(-c/q)=o(1)$. For $j=1,\ldots,m$ let
\[
        F_j=\{x_{1:q}=z(y),\quad x_k\ge j\}.
\]
These are equalities by using disjoint sentinels for excluded rows and columns. Split $F_j$ into $F_{j+1}$ and its part with $x_k=j$ (just the latter at the end). For the latter, column $y$ knows the color $i$ at $(k,j)$ and the index $z_i$. Split by these column choices in a binary tree, restricting the same equality to a column set at each node. Each terminal is valid for the collision $(i,z_i),(k,j)$ of color $i$. The whole fragment has polynomial size, for example $O(mqc)$ vertices. It solves only its starting equality.

For every successful column the first $m/2$ nodes form a connected chain of different predicates. The first $q$ selected colors are a permutation, so each valid answer there must name the last selected cell. At least $m/2$ answers are necessary, above $h_0$. Every code in $[c]^q$ occurs. Each matched block along this chain has row fraction at least $m^{-q}/2$, above $\rho_k$. Its column fraction is at least
\[
       \left(q^{-1}(1-1/q)^c\right)^q\ge q^{-7q},
\]
since $(1-1/q)^q\ge\exp(-2)>1/8$ by integrating $1/(1-z)$ up to $1/q$. This is above $\kappa_k$. The $c^q>M$ blocks are mutually isolated in both directions, and all their columns are hard. The chain is longer than the numerical cone threshold in Theorem D. Thus the connectedness, distinctness, answer count and ordinary diagonal thresholds at this scale can occur in a small computation. The additional starting-vertex thickness in Theorem D fails here, since $m^{-q}<\rho_*$ for polynomial size. All these chain slices are determined by a **single** common code and the public chain index. They do not give the high joint description length needed by the proof of that theorem. Their row fractions are too small for its intermediate scales. Finding the first colored cell here uses arbitrary side labels. No linear-atom implementation of this last example is assumed.

## 8. Changing the gadget

A small absolute discrepancy and a large induced diagonal can coexist on a lifted clause, even when their interaction is tested by a parity of **all** the free gadget outputs.

Let $\ell=\log q$, take even $d=\Theta(\ell)$, and use independent blocks $x\in\mathbb F_2^d$, $y\in\mathbb F_2^{d+\ell-1}$ with
\[
            g_j(x,y)=\sum_{i=1}^d x_i y_{i+j}\pmod 2,
                  \qquad 0\le j<\ell.
\]
Interpret $g$ as a color. For a nonzero mask on its outputs the corresponding sign matrix has orthogonal rows. Indeed a nonzero difference of inputs times the mask, viewed as polynomials over $\mathbb F_2$, has nonzero highest coefficient. Summing the resulting nontrivial linear character over $y$ gives zero by pairing on a nonzero bit. On $k$ blocks take a parity with $h$ nonzero block masks and write its sign as $H_0$. In uniform probability norms the operator $f\mapsto\mathbf E_y H_0(x,y) f(y)$ has norm $2^{-dh/2}$. To see this, multiply by its adjoint. The kernel becomes equality on the $h$ masked row blocks, so the product is $2^{-dh}$ times averaging over the remaining blocks, a projection of norm one.

For an equality matrix $F$ and arbitrary row and column restrictions $A,B$,
\[
 \left|\mathbf E\, H_0\,1_{F\cap(A\times B)}\right|
       \le 2^{-dh/2}\sqrt{\mu(A)\mu(B)} .
\]
Apply the operator estimate on each matched rectangle and sum by Cauchy–Schwarz, using **both** disjointnesses. For $w$ comparisons the dyadic partition of §6.1 with $w$ depth indices gives the same bound times $\lceil\log(2|X|+1)\rceil^w$ on the new row universe. This counts no individual diagonal blocks. For conditional correlation on $A\times B$ divide by $\mu(A)\mu(B)$, and for conditioning further on $F$ one must divide by its conditional density too. This last division matters.

Lift the $q+1$ versus $q$ collision search by this gadget. Include a clause forbidding each complete bit pattern on two different positions giving the same color. There are at most $k^2 2^{4d+2\ell-2}$ such clauses, of width $4d+2\ell-2$. This is polynomial, unsatisfiable by pigeonhole, and every assignment is a crossing. Fix one forbidden pattern, for example all zeros on the first two positions, and in $h$ free positions pair adjacent bits of $x$, swapping within each pair. Require the first $d$ column bits in these positions to equal that swapped string. On the product fixing the forbidden pattern this has $2^{dh}$ blocks with row and column fractions $2^{-dh}$ each. Distinct codes disagree in both cross directions. Yet $g_0$ is zero on every matched block because the two products in each pair cancel. The parity of those $h$ first outputs has conditional sign **one** on the matched set, while its unconditioned signed contribution on the restricted product is only $2^{-dh}$. The equality is linear code equality of actual bits and §7.1 gives a width-two syntactic derivation with the clause as guard. Prefix tests and bit flips give the same ladder construction on these strings.

This rules out a gadget-only inference from small signed correlation to absence of thick induced diagonals at their own scale. It does not rule out a potential using correlations across different vertices. No pointer-spread hypothesis has been assumed for these bilinear blocks. Theorems A–D use the pointer instance.

### 8.1 Near saturation by a single equality

One can go further. The spectral estimate for equality is asymptotically tight **at perfect conditional bias**. Pick a power of two $e$ in $[2\ell,4\ell)$ and put $d=2e,\ Q=2^e$. Build a field of size $Q$ by successive quadratic extensions of the binary field. Indeed in any current field of characteristic two the additive map $z\mapsto z^2+z$ has kernel $\{0,1\}$, so choose $c$ outside its image. The quadratic $T^2+T+c$ has no root, hence is irreducible. Taking remainders modulo it gives a field by the Euclidean algorithm and doubles the binary dimension. This proves the required existence constructively, using the first eligible $c$ in a fixed bit order.

Identify the binary row space of dimension $2e$ with two coordinates over this field. The $Q+1$ subspaces
\[
             L_s=\{(v,sv):v\in\mathbb F_Q\},\qquad
             L_\infty=\{(0,v):v\in\mathbb F_Q\}
\]
partition its nonzero vectors after removing zero. Each has binary dimension $e$. The binary orthogonal complements $L_s^\perp$ for the ordinary bit dot product have dimension $e$ by independent linear constraints. They meet pairwise only at zero because two different original subspaces span the whole space. Counting $(Q+1)(Q-1)=Q^2-1$ gives a second partition. Use the row part index and the column complement index on its first $d$ bits as equality labels, excluding zero with disjoint sentinels. The extra column bits are free.

Every matched pair now has $g_0=0$. Every off-diagonal pair is outside the equality, in both directions, irrespective of its sign. In $h$ independent positions compare the tuple of indices. This gives $(Q+1)^h$ isolated blocks, each with both side fractions $((Q-1)/Q^2)^h$. On the restricted product fixing the first two positions the absolute signed correlation of the equality with the parity of those $h$ outputs is
\[
 \left(\frac{(Q+1)(Q-1)^2}{Q^4}\right)^h
       =2^{-dh/2}\left((1+1/Q)(1-1/Q)^2\right)^h .
\]
For $h\le q$ the ratio to the upper bound lies between $1-2h/Q$ and one, by expanding the factor and using $(1-z)^h\ge1-hz$ for $0\le z\le1$ (induct on $h$). Since $Q\ge q^2$ the ratio tends to one uniformly. This example has exponentially more mass than the bit-swap example at growing $dh$.

**A 4-CNF realization.** The part indices need not be linear functions of raw bits. Use one selector bit per possible row word and one per possible column word at each position. Require at least one word on each side by the prefix chains of §2. For two positions forbid every four selectors whose chosen word pairs give the same gadget color. Choosing any available word on each side proves unsatisfiability. Both alphabets have size $q^{O(1)}$, so this is an explicit polynomial 4-CNF. On the one-word crossing the part index, including the two different zero sentinels, is an integer linear form on its own selector bits. Encode tuples in base $Q+3$ using $Q+1$ part digits and two sentinel digits. Equality holds exactly on the matching, also when several positions are tested (no sentinel is shared). Use the four literals of one fixed forbidden pattern in the first two positions in §7.1. This realizes the near-saturating matching by an actual width-two syntactic derivation. Thus even a sharp one-label discrepancy estimate on the bilinear crossing does not prevent a derivable diagonal of spectral-scale mass. This construction tests the spectral route, without a claim of a small refutation of the new CNF.

## 9. Reproduction and status

From the repository root the two commands are

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -W error -B rhofloor/sketches/blueprints/seam_45n_non_destructive_lifting_width2_dag_rcp/probe_seam45n.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -O -W error -B rhofloor/sketches/blueprints/seam_45n_non_destructive_lifting_width2_dag_rcp/probe_seam45n.py)
```

Both exited zero and produced identical output ending in `PASS seam 45N`. The probe checks small spread pools exhaustively, including prefix losses and recovery through a sibling. It tests 65,536 prefix tables, 24,576 two-order cases, both directions of cross-pair failure including single-edge corruptions, mixed thickness ranges, 11,025 parameter trials, 8,960 interval cuts, the ladder, the guarded merge and lossy list volume, the endpoint answer cover, 36,864 spectral subtests, a two-position field matching with 25 blocks, repeated-predicate cones and 4,096 residual cases. It checks the large budgets by integer exponents for $q=2^{96},a=16$. Small examples exercise the individual predicates. They need not meet the asymptotic moment hypothesis and do not replace the proofs.

**Where this leaves the problem.** In the direct theorem there is no cumulative charge over diagonal blocks. In the hybrid theorem the common marks are reserved for the deliberately limited global cover. The remaining pieces are charged per active column. The unavoidable quantity in this proof is the number of possible fixed certificate maps on a local slice. At a vertex of Theorem D even trivial full and empty records are excluded, the record must escape a large list conditional on the slice, and the vertices carrying information to it cannot all be explained by cheap answers. The one-axiom merger fails the hard-answer test. The first-colored-cell chain fails the stronger thickness and record tests. The spectral example shows why one-label correlation alone cannot supply the missing bound.

I have no proof that every small DAG admits a successful compression within those description budgets, or that the simultaneous structure in Theorem D is impossible. Thus GGKS Question 10.1 and unconditional superpolynomial size for unrestricted-coefficient width-two DAG $R(\mathrm{CP})$ remain open here. For the stated DAG branching model one would additionally need to handle unrestricted widths of merged states, for example by a width reduction or an argument that controls their slices and demands directly.
