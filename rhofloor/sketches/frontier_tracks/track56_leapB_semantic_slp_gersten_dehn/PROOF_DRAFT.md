# Compressed group derivations and semantic square fillings

## Statements and conventions

Write $c_g(x)=gxg^{-1}$ and $[x,y]=c_x(y)y^{-1}$. All group equalities used to construct a derivation hold in the free group, before imposing relations. All counting statements about triangles use **ordered triples with repetitions**. The circuit convention acts on column vectors, so the rightmost gate acts first.

The main result is an explicit finite presentation with reduced identities of length $4n+4$ requiring at least $H(n-1)+4$ proof instructions, for $n\ge2$, even after adjoining any finite sequence of acyclic definitions. The second group of results gives obstructions to semantic fillings, an explicit nearest-neighbor circuit lower bound, and two finite graph certificates. [The public theorem index](TRACK56_LEAN_STATUS.md) records the correspondence to the formal statements. [`track56_master_capstone`](../../../RhoFloor/Frontier/Track56.lean#L14) takes the full type of each public source theorem in the four constituent modules.

## 1. Derivations and area

### 1.1. Programs

A word instruction produces a signed generator, the inverse of an earlier word, or a concatenation of two earlier words. Given the resulting word bank, a proof instruction takes a relator, inverts an earlier proof, conjugates it by a word register, or multiplies two earlier proofs. Operands may coincide. Both programs start with empty banks. A free identity can also be returned with no proof register.

The inductive relation `Run` records a topological order. Its last constructor appends one instruction and inserts its result into the available set. It charges even duplicate outputs. A proof register also stores the multiplication depth, zero at a relator, preserved by inversion and conjugation, and one plus the larger input depth at a multiplication. Every lookup has an earlier producer. Conversely a list of instructions with numeric back references induces such a run by naming registers by their values and depths. This permits arbitrary sharing. See [`Run.weaken`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L28) and [`Run.join`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L33).

For $R\subseteq F(X)$, a signed translated cell is $c_g(r^{\pm1})$ with $r\in R$. The predicate `AreaLE` exhibits a list of at most the specified length whose ordered product is the required free word. Inversion reverses the list and inverts its entries. Conjugation left-multiplies each translating element. Multiplication appends lists. These are [`AreaLE.inv`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L97), [`AreaLE.shift`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L106) and [`AreaLE.mul`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L91).

**Area doubling.** At every occupied register of depth $d$ after $q$ instructions, $d<q$ and the product has a certificate of length at most $2^d$. At a product, $2^a+2^b\le2^{1+\max(a,b)}$. The other instructions follow from the preceding list operations, starting with one cell. The empty output uses zero cells and depth zero. Hence
$$
  \operatorname{Area}_R(w)\le2^d\le 2^{q-1}
$$
with truncated natural subtraction. This is [`proofDag_vanKampen_area_le_two_pow_mulDepth`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L136).

For completeness when $X$ is nonempty, every free word can be built in an extended word bank, including $1=xx^{-1}$. Consider words producible from arbitrary initial banks by appending finitely many instructions. They include $1$ and the relators. They are closed under inversion and multiplication by concatenation of programs, since enlarging the word bank preserves previous proof instructions. Building a conjugator first proves normality. This subgroup contains the normal closure, giving [`proofDag_complete`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L594).

### 1.2. Acyclic definitions

For $j\in\mathrm{Fin}(s)$ take a word program $D_j$ on $X\sqcup\mathrm{Fin}(j)$. In the full alphabet add $z_jD_j^{-1}$, using the output word and the canonical inclusions. Define $\psi(x)=x$ and recursively evaluate $\psi(z_j)$ by substituting the earlier images in $D_j$. Free lifting gives a homomorphism. On the base it is the identity, and each definition maps to $1$ by [`retract_inl`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L199) and [`retract_def`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L205).

Compile definitions in order. A positive extension generator aliases its stored value. A negative one may require one inverse instruction, within the signed-generator budget. A base letter, inverse or concatenation costs at most one instruction. Induction on the partial bank therefore costs at most $S_{\rm def}=\sum_j |D_j|$ word instructions. Applying the same simulation to the given word program adds at most $p$ more. No expanded word length enters this sum.

In the proof simulation each source register either maps to $1$ or has a target register of its image, possibly at a different depth. A definition requires no register. Inversion and conjugation preserve the empty case, and a product with an empty operand aliases the other operand. Every remaining source instruction emits at most one instruction. At output we get
$$
   \widehat w=\psi(w),\qquad \widehat q\le q,\qquad \widehat p\le p+S_{\rm def}.
$$
See [`slpDehn_ext_retraction_invariance`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L276), [`retractProof_sound`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L299), [`retractProof_size_le`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L302) and [`wordSize_retract`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L305). The named compiler chooses a certified run noncomputably. The cost bounds concern the emitted programs. A base identity also has an extended proof, since the kernel of the map into the enlarged presented group contains $R$ and hence its normal closure. See [`extension_proof_exists`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L605).

### 1.3. Integer fillings

A `Move` on a state set $A$ is a permutation with an integer fee. The product acts in path order and satisfies
$$
 F(uv,g)=F(u,g)+F(v,g\cdot u),\qquad
 F(u^{-1},g)=-F(u,g\cdot u^{-1}).
$$
Lifting generator moves to the free group builds in free cancellation. A representation is closed if every relator fixes every state. Its action factors through the presented group. A translated signed cell then fixes its starting point and has fee $\pm F(r,g\cdot k)$ for translation $k$.

`HomFill` uses signed unit cells with equality of boundaries tested against all such integral edge weights and all initial states. This is an integral chain formulation. Each integer coefficient expands into repeated signed cells. Every weighted action pulls back along the orbit map to weights on the Cayley graph. Conversely use the right regular action and the indicator of any one positive directed edge to recover that edge's coefficient. For a finite list one may choose any witnessing translation, sign and relator for each entry. A cell word determines the same tested boundary for all its representations. Combining repeated cells may decrease list length, and expanding a chain of norm $m$ gives a list of length $m$. Thus minimization gives the ordinary integral homological filling area for identity words.

Products of cells give homological fillings by [`AreaLE.hom`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L668). If $|F(r,g)|\le1$ for every relator and state, the triangle inequality bounds $|F(w,g)|$ by the length of **every** homological filling. This is [`gersten_bound`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L679).

## 2. Two compressed examples

### 2.1. Heisenberg

Use $X,Y,Z$ and relators $[X,Y]Z^{-1},[X,Z],[Y,Z]$. Let $m\ge1$, $r=2^m$ and $L_r=[[X^r,Y^r],X^r]$. Write $D(A,B,C)=[A,B]C^{-1}$. Free cancellation verifies
$$
\begin{aligned}
[A^2,B]&=c_A([A,B])[A,B],\\
[A,B^2]&=[A,B]c_B([A,B]),\\
D(A^2,B,C^2)&=c_A(D)c_{c_A(C)}(D)[A,C],\\
D(A,B^2,C^2)&=D\,c_{CB}(D)c_C([B,C]),\\
[[A,B],A]&=D[A,C]^{-1}c_A(D^{-1}).
\end{aligned}
$$
Here each $D$ on the right has arguments $(A,B,C)$. A single-axis doubling costs two proof instructions, a diagonal doubling costs four, each defect update costs four, and the last line costs five.

Form successive powers of $X,Y$ through $2^m$ and of $Z$ through $2^{2m}$. Store the $m+1$ inverses of the $X$ powers. This costs $5m+4$. For $0\le i<m$ put $b=2^i$. Form $c_{X^b}(Z^b)$ and $Z^{rb}Y^b$ in another $3m$ word instructions.

Start with the three relators. Double the first axis of $[X,Z]$ through $X^r$, then the second through $Z^{r^2}$. Also double the second axis of $[Y,Z]$ through $Z^{r^2}$, retaining the register at $Z^r$. This costs $10m$ after the initial three. Starting at $[X,Z]$ and $[Y,Z^r]$, respectively, build the two sequences of $m-1$ diagonal updates. The first defect iteration reaches $D(X^r,Y,Z^r)$ and the second reaches $D(X^r,Y^r,Z^{r^2})$. Finish with the last identity. The proof cost is $3+10m+8(m-1)+8m+5=26m$. This is an exact construction cost, with no optimality assertion. See [`heisenberg_loop_log_slp_dehn`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L526).

For the lower bound take the distinct letters $0,1,2$ and coordinates $(x,y,u)$ where $u=z-xy$. The three moves are
$$
 (x+1,y,u-y),\quad (x,y+1,u),\quad (x,y,u+1),
$$
with fees $u,0,0$. Each relator closes and has absolute fee at most one. The $r$th power of the first move has twice-fee $2ru-r(r-1)y$. The inner commutator shifts $u$ by $r^2$ and has constant twice-fee $-2r^3+r^2(r-1)$. Comparing the two orders of this move and $X^r$ gives outer fee $r^3$. Hence [`heisenberg_homological_floor`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L769) gives $8^m$ and area doubling forces at least $3m+1$ proof steps for $m\ge1$.

### 2.2. Baumslag–Solitar

For $R=bab^{-1}a^{-2}$ use states $(s,t)\in\mathbb Q\times\mathbb Z$ with $a$ adding $2^t$ to $s$ and $b$ adding one to $t$. Define $\epsilon(s)$ to be $1$ on $2\mathbb Z$, $-1$ on $1+2\mathbb Z$, and zero elsewhere. On the reachable dyadic states the odd-denominator dyadics are exactly the integers. The fee on $a$ is $\gamma(s,t)=\epsilon(s)(2^{\max(t,0)}-1)$, and that on $b$ is zero. The inverse convention supplies both orientations.

The cell fee is $\gamma(s,t+1)-\gamma(s,t)-\gamma(s+2^t,t)$. For $t<0$ it vanishes. At zero it equals $\epsilon(s)$, and at positive heights translation by $2^t$ preserves both parity classes so it again equals $\epsilon(s)$. On $[b^nab^{-n},a]$ from $(0,0)$ the two high edges are based at $0$ and $1$ with opposite orientations. The fee is $2(2^n-1)$ by [`bs12_two_adic_gersten_cochain`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L854).

Let $P_n=c_{b^n}(a)a^{-2^n}$. Free multiplication gives $P_{n+1}=c_{b^n}(R)P_nc_{a^{2^n}}(P_n)$, with $P_0=1$. Its cost is at most $2^n-1$ cells. The target equals $P_n c_a(P_n^{-1})$, proving the matching upper bound for every natural $n$. Both ordinary and integral homological area are therefore exactly $2(2^n-1)$ by [`bs12_homological_area_exact`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L887). This corrects the linear homological-area remark in the earlier sketch.

## 3. The Hydra double

### 3.1. Presentation and travel time

Use $a_0,a_1,a_2,a_3,t,s$. The first four relators are
$$
 [t,a_0],\quad [t,a_1],\quad
 c_{t^{-1}}(a_2)(a_2a_1)^{-1},\quad c_{t^{-1}}(a_3)(a_3a_2)^{-1}.
$$
The other four are $[s,h_i]$ with $h_0=a_0$ and $h_i=a_it$ for $1\le i\le3$. Put $w_n=c_{a_3^n}(a_0)$ and $W_n=[s,w_n]$. The letters at each junction are either of the same sign or have different generators. The two copies of the middle block each have length $2n+1$, so [`hydra_word_length`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L712) gives reduced length $4n+4$.

In any group satisfying the base relations let $q(j)=3\cdot2^j-2$. The following positive words use the $h_i$ alphabet.
$$
 B_j=h_2h_1^j,\quad C_0=h_3,\quad C_{j+1}=C_jB_{q(j)},\qquad
 U_0=\varnothing,\quad U_{n+1}=U_n C_{H(n)},
$$
where $H(0)=0$, $H(n+1)=q(H(n))$. We claim
$$
 a_2t^{2j+1}=t^j B_j,\qquad a_3t^{q(j)}=t^j C_j,\qquad a_3^n t^{H(n)}=U_n.
$$
For the first induction use $a_2t=t a_2a_1$ and commute $a_1$ past powers of $t$. For the second use $a_3t=t a_3a_2$, then the first formula at $q(j)$ and $q(j+1)=2q(j)+2$. The third follows by applying the second at $H(n)$ and multiplying on the left by $a_3^n$. The lengths satisfy $j+|C_j|=q(j)$, $|U_n|=H(n)$, and $U_n$ contains no $h_0$. These equations certify the travel words directly.

In the positive head-removal process, after $j$ preceding removals a fresh $a_2$ becomes $a_2a_1^j$ and takes $j+1$ steps, ending at time $2j+1$. A fresh $a_3$ at time zero ends at one. Since $\theta^{j+1}(a_3)=\theta^j(a_3)\theta^j(a_2)$, its end time starting at $j+1$ is one plus the end time for $a_2$ starting at $q(j)$. Thus it ends at $2q(j)+2$. Composition gives $H(n)$ for $a_3^n$. The Lean inductions use the equivalent travel and length recurrences for these blocks.

Since $a_0$ commutes with $t$, we obtain $w_n=c_{U_n}(h_0)$. The stable letter $s$ commutes with each factor, proving $W_n=1$. See [`hydraPath_length`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L346), [`hydraPath_travel`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L395), [`hydra_conjugate`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L404) and [`hydra3_identity`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L437). In particular [`hydra_proof_exists`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L684) supplies a finite proof for every extended instance.

### 3.2. Exact prefix rule

Work in the free group on natural-number generators. The triangular maps preserve every initial segment. Define $\theta(a_i)=a_i$ for $i=0,1$ and $\theta(a_i)=a_ia_{i-1}$ for $i\ge2$. The inverse $I$ fixes the first two generators and satisfies $I(a_i)=a_iI(a_{i-1})^{-1}$. The compositions are the identity by induction on the generator and free lifting, as in [`hydraTheta_inverse`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L34).

Use the canonical reduced representative `FreeGroup.toWord`. In Mathlib, `FreeGroup.Red` relates lists by cancellation, while `IsReduced` is the predicate on a single list. For a reduced nonempty word the first letter of its reduced image under $I$ obeys the following rules.

* A positive $a_j$ stays first.
* A negative $a_0^{-1}$ stays first. For $j\ge1$, let $r$ count the consecutive negative successors after $a_j^{-1}$, ending at $a_{j+r}^{-1}$. Odd $r$ gives $a_{j+1}^{-1}$. Even $r$ gives $a_1^{-1}$ for $j=1$ and $a_{j-1}$ for $j\ge2$.

For [`hydra_theta_inv_exact_prefix`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L210), define the bare negative head as $a_j^{-1}$ for $j\le1$ and $a_{j-1}$ otherwise. If $v$ does not begin with $a_j$, then $I(a_j)^{-1}v$ has this bare head. Indeed the rightmost $a_j^{-1}$ survives, and the remaining factor $I(a_{j-1})$ uses only smaller indices. Its positive head survives by descent in the index.

Induct on word length, retaining the stronger even assertion that the image factors as $I(a_j)^{-1}v$ with $v$ not starting with $a_j$. For a negative head, reducedness excludes $a_j$ next. The inductive prediction can give a first $a_j$ in the transformed tail only from a positive $a_j$ or a negative successor with even successor count. The latter, for $j\ge1$, gives the odd case. The stronger assertion factors that tail as $I(a_{j+1})^{-1}v$ with no initial $a_{j+1}$ in $v$. Multiplying by $I(a_j)^{-1}$ leaves $a_{j+1}^{-1}v$. In every other case the bare-head argument applies. No negative successor produces a positive $a_0$.

For a positive head of index zero or one, an inverse first letter in the transformed tail requires that very inverse in the original tail, excluded by reducedness. For $j\ge2$, consider $a_j I(a_{j-1})^{-1} I(u)$. If $u$ begins with $a_{j-1}$, remove this letter. The remaining tail cannot begin with $a_{j-1}^{-1}$ and therefore cannot transform to an initial $a_j^{-1}$. Otherwise $I(u)$ cannot start with $a_{j-1}$, since $u$ also cannot start with $a_j^{-1}$. Apply the bare-head argument at $j-1$. Neither case cancels the leading $a_j$. This separates the length and index inductions of the lexicographic argument.

### 3.3. Eight disjoint sets and the exact metric

Let $L_i$ be left multiplication by $a_i$ on this free group. The permutation action $a_i\mapsto L_i$, $t\mapsto I$ respects $t^{-1}a_i t=\theta(a_i)$. Here $h_i$ acts by $u\mapsto a_i I(u)$ for $i>0$, and $h_0$ acts by $L_0$.

Let $P_i$ consist of words beginning with $a_i$ and $N_i$ of words whose $I$-image begins with $a_i^{-1}$, for $0\le i\le3$. The prefix rule makes the eight sets disjoint. For $i=0$ the negative condition is equivalent to beginning with $a_0^{-1}$. The identity is in none. Each $h_i$ takes the complement of $N_i$ to $P_i$. Its inverse takes the complement of $P_i$ to $N_i$, since for positive index $I(h_i^{-1}u)=a_i^{-1}u$. Thus every nonempty reduced subgroup word sends the identity into the set of its leading letter. This proves injectivity into the permutation group and consequently into the presented base group obtained by killing $s$. See [`hydra_bucket_disjoint`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L241), [`hydra_subgroup_free_ping_pong`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L287) and [`gamma_subgroup_free`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L658).

The conjugate $U_nh_0U_n^{-1}$ is reduced as $U_n$ is positive and avoids $h_0$. Its subgroup distance is exactly $2H(n)+1$. We may compute it in the permutation image because the subgroup map is injective. This is [`hydra_metric`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L536).

### 3.4. The double cochain and the logarithm

Use right multiplication on the permutation group as state action. Send $s$ to the identity permutation of states with fee $f(g)$, the reduced subgroup distance at $g$ in the free subgroup and zero outside it. Other letters have zero fee. This implements the pushforward through the quotient killing $s$ and the preceding permutation representation. Each base relator closes with zero fee. The other four close with fee $f(g)-f(gh_i)$. Either both states are outside the subgroup, or their distances differ by at most one by the free-word triangle inequality applied in both directions.

On $W_n$ from the identity the fee is $f(1)-f(w_n)=-(2H(n)+1)$. See [`dist_lipschitz`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L546), [`hydra_cells_bounded`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L606), [`hydra_phi_target`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L615) and [`double_commutator_cochain_area_lb`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L622). Retract any extended proof before applying the area bound. For $n\ge2$, $h=H(n-1)\ge1$ and
$$
   2^{h+2}< 6\cdot2^h-3=2H(n)+1 \le 2^{h+3}.
$$
A program with at most $h+3$ proof instructions would give area at most $2^{h+2}$, a contradiction. This proves [`hydra3_slp_dehn_tower_lb_with_extensions`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L630). When $n=1$ the fee magnitude is three and this argument only gives three instructions. With $T(0)=0$, $T(n+1)=2^{T(n)}$, induction gives $T(n)\le H(n)$ by [`hydra3_exact_recurrence`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L313). This supplies the non-elementary lower bound for WL54.3 without a diagram theorem or a normal-form theorem for HNN extensions.

## 4. Semantic cells

### 4.1. Holonomy

Let a directed edge $u\to v$ carry $g$ in an arbitrary group. A walk may traverse an edge backwards with inverse label and concatenation multiplies labels in order. The cone triangle with spokes $h$ is sound exactly when $h(u)g h(v)^{-1}=1$, or $g=h(u)^{-1}h(v)$. Telescoping over a walk proves flatness on closed walks. Conversely choose a basepoint in each component and for each vertex choose a walk to it from that basepoint. Its label defines $h$. The loop formed by the first walk, the edge, and the reverse of the second walk proves soundness by flatness. See [`SemanticHolonomyGraph.sound_spokes`](../../../RhoFloor/Frontier/Track56SemanticHolonomyHypercube.lean#L41) and [`semantic_cone_sound_iff_flat`](../../../RhoFloor/Frontier/Track56SemanticHolonomyHypercube.lean#L55).

On a four-cycle use $A=(01)$, $B=(12)$, $A^{-1},B^{-1}$ in the permutation group of three points. The product moves zero, so no spokes work by [`twisted_c4_no_cone`](../../../RhoFloor/Frontier/Track56SemanticHolonomyHypercube.lean#L79). This is the three-point model of $\mathrm{GL}_2(\mathbb F_2)$, whose action on the three nonzero vectors is faithful and has $3\cdot2=6$ choices of ordered basis. The Lean witness uses permutations.

### 4.2. The cube

Orient each edge by its endpoint with a zero in the changing coordinate. Over $\mathbb F_2$ a chain acts on edge weights by evaluation. The retained boundaries generate `Fillable` under addition, with a square retained exactly for ordered axes $p<q$ with commuting labels. The word around a positively based square is the commutator, giving this criterion.

Fix $i<j$. The weight $\alpha_{ij}(x,r)=[r=i]x_j$ is independent of the choice of endpoint of an $i$-edge. A square avoiding $i$ contributes zero. With $i$ present, the two contributing edges have equal $j$-coordinates unless the other axis is $j$, in which case their sum is one. Thus [`cup_square`](../../../RhoFloor/Frontier/Track56SemanticHolonomyHypercube.lean#L129) and [`semantic_hypercube_cocycle_vanishes_on_comm`](../../../RhoFloor/Frontier/Track56SemanticHolonomyHypercube.lean#L142) detect the missing pair and annihilate the entire retained boundary space if $g_i,g_j$ fail to commute.

The canonical path changes each differing bit in increasing order. At the step for $i$ its $j$-coordinate still equals the starting value, hence the path value from $x$ to $y$ is $(x_i+y_i)x_j$. In particular the path from $v$ back to $o$ also uses increasing order. With $a=u+o$ and $b=v+o$, the triangle value is
$$
 a_io_j+(a_i+b_i)(o_j+a_j)+b_i(o_j+b_j)
   =(a_i+b_i)a_j+b_i b_j.
$$
See [`cup_geo`](../../../RhoFloor/Frontier/Track56SemanticHolonomyHypercube.lean#L157) and [`cup_triangle`](../../../RhoFloor/Frontier/Track56SemanticHolonomyHypercube.lean#L173). Reversing the axis order would change the formula.

The split variables $a_i+b_i,a_j,b_i,b_j$ are independent. The form is a sum of two hyperbolic products, so its conventional Arf invariant is **zero**. It takes the value one six times and zero ten times among the sixteen difference assignments. The historical theorem name retains the Stage 1 spelling. Including the two origin bits gives exactly 40 silent columns out of 64 by [`silent_count`](../../../RhoFloor/Frontier/Track56SemanticHolonomyHypercube.lean#L194).

For $m$ disjoint pairs the injection of the $2m$ selected axes permits an equivalence into $m$ column pairs and the remaining columns. Restricting the equivalence to silent triples replaces each factor of 64 by 40. If $D$ counts triples detected by at least one chosen pair, this gives
$$
    8^m D=(8^m-5^m)(2^d)^3 .
$$
When all selected pairs are ordered and noncommuting, every detected triple is unfillable. For one pair $D=3(2^d)^3/8$. This is an exact count of the obstruction. The theorem makes no converse claim for the undetected triples in an arbitrary subcomplex. See [`semantic_disjoint_pairs`](../../../RhoFloor/Frontier/Track56SemanticHolonomyHypercube.lean#L260) and [`semantic_hypercube_canonical_triangle_arf1_and_three_eighths`](../../../RhoFloor/Frontier/Track56SemanticHolonomyHypercube.lean#L277).

## 5. Gate identities and cut ranks

Over $\mathbb F_2$ write $E_{ij}=I+e_ie_j^\top$. For $i\ne j$ the induced row addition squares to the identity. Applying $E_{ij}E_{jk}E_{ij}E_{jk}$ to any matrix, for three distinct indices, changes only row $i$ by adding row $k$. Taking the identity yields $E_{ik}\ne I$. See [`cnot_steinberg_heisenberg_commutator`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L40).

A Toffoli gate adds the product of two control bits to its distinct target and is an involution. For $N\ge5$ embed the first five wires. In the composition $ABAB$ with $A=T_{0;1,2}$ and $B=T_{1;3,4}$, the two changes to bit one cancel. Bit zero gains $(x_1+x_3x_4)x_2+x_1x_2=x_2x_3x_4$. The all-ones vector witnesses nonidentity. See [`toffoli_self`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L66) and [`toffoli_commutator_eq_cccx`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L71).

For $S\subseteq[0,N)$ let $M_S$ be $M$ supported on $S\times S^c$, with all other entries padded by zeros. Its rank is the corresponding rectangular block rank. Define
$$
 \Psi(M)=\sum_{k=0}^N \big(\operatorname{rk} M_{[0,k)}+\operatorname{rk} M_{[k,N)}\big).
$$
The end cuts vanish. If the target is outside $S$, the block is unchanged. If both wires are in $S$, its new rows are in the old row span. Otherwise adjoining one row suffices, raising rank by at most one. The reverse inequality follows by involutivity. An adjacent pair crosses precisely the cut with index the larger endpoint, affecting only one direction there. Since $\Psi(I)=0$, induction bounds $\Psi$ by circuit length. See [`cnot1D_cutRank_potential_step_le_one`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L164) and [`cutRank_bound`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L184).

For $A_{ij}=[i+j\ge N-1]$, reversing columns gives a lower unitriangular matrix. Determinant signs coincide in the binary field, giving [`antiTriangular_det`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L202). At cut $k$ the upper-right block has rank at most $r=\min(k,N-k)$ by its row and column support. Restrict to rows $i<r$ and columns $N-1-j$ for $j<r$. The minor is again lower unitriangular. Transposition gives the same rank for the opposite block. The sum of the minima is $\lfloor N^2/4\rfloor$ since increasing $N$ by two increases the sum by $N+1$ and the cases zero and one vanish. Thus
$$
   |C| \ge \Psi(A)=2\lfloor N^2/4\rfloor
$$
for every circuit of adjacent row additions computing $A$. See [`antiTriangular_cut`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L240), [`antiTriangular_cutRank`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L265) and [`antiTriangular_cnot1D_lb_ge_half_sq`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L270).

## 6. Finite certificates

In $K_4\square K_4$ move horizontally then vertically. A horizontal weight on an undirected edge $ab$ at height $t$ can be written $f(a,b,t)+f(b,a,t)$, and likewise vertically. This represents arbitrary edge weights and kills loops. A triangle projects in each factor to three successive traversals. A weight detecting a single factor edge independently of the other coordinate vanishes on all rectangle boundaries. If all three projected vertices differ, this weight detects an edge used once, excluding fillability. Thus a fillable triangle uses at most two values in each factor.

Choose an ordered pair of distinct endpoints in each factor, extending a singleton if necessary. Encode the projected triples by two Boolean triples. On these six bits, the horizontal parity is the sum of one weight for each horizontal change, taken at the starting height. Vertical parity uses the same rule with coordinates exchanged and the horizontal triple rotated forward, since vertical motion comes second. The finite parity identity shows both contributions are zero or both are sums over the two opposite sides. Consequently every nonzero fillable triangle is one rectangle boundary by [`encoded_triangle`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L412) and [`k4_fillable_single`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L464).

Testing a corner edge in each direction distinguishes different rectangle boundaries and witnesses nonzero boundary. Encoding is injective, and the preceding decomposition makes it surjective onto the triples using the given rectangle when restricted to the nonzero patterns. Exactly 24 of 64 Boolean patterns contribute. Every one of the $6^2=36$ squares is used 24 times. Normalizing by $16^2$ gives $3/32$ for this single-square filling on canonical triangles in $B_1$, as in [`k4xk4_b1_congestion_eq_three_over_32`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L529). This counts that filling rule without optimizing over arbitrary simultaneous choices of fillings.

For $GP(8,3)$ take the two rings modulo eight with steps $\pm1$ and $\pm3$ and join corresponding vertices. Each neighbor list contains three distinct vertices, adjacency is symmetric, and the ring bit plus index parity changes across every edge. Odd cycles are impossible. Any two different vertices have at most one common neighbor by the finite list check, excluding a simple four-cycle. Outer indices $0,1,2,3$ followed by inner $3,0$ and the closing spoke give a simple six-cycle. See [`mobiusKantor16_girth_eq_six`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L332).

## 7. Scope

WL54.3 is resolved here for the unrestricted presentation model. **WL56-B1 remains open** for superpolynomial compressed lower bounds when ordinary area is at most $2^{\mathrm{poly}(n)}$. **WL56-B2 remains open** for an explicit unrestricted circuit lower bound via semantic complexes. The cut argument uses adjacency essentially. Neither the finite graph certificates nor the cochain estimates settle those questions. The Lean package covers the results indexed above. The broader Stage 1 comparisons involving other groups, complexity embeddings, asymptotic counting and two-dimensional grids are outside these formal statements.
