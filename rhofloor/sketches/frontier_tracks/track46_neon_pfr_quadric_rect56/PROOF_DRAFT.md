# Track 46 • Proof guide

This guide follows the Lean declarations in the [status index](../../../RhoFloor/Frontier/TRACK46_LEAN_STATUS.md). The two geometric problems use different ambient spaces. Throughout, indices may repeat a sheet. In the matrix problem the field is arbitrary unless a counting argument requires finiteness.

## 1. Three constraints on square matrices

See [Track46RectCore](../../../RhoFloor/Frontier/Track46RectCore.lean).

### 1.1 Shift and transvection

`shiftMat` puts an $n\times n$ matrix into diagonal rank form for $n=2,3$. For each rank $r$, the selected $Q$ and $D_r-Q$ have unit determinant. The explicit determinants are $1$ or $-1$ over the integers. Undoing the invertible changes of coordinates preserves both units. In `shiftFamily` project onto $n$ coordinates of a basis and lift the rows of $Q$. Independence of the projected rows proves independence before projection, both for the lifted family and for its difference from the given family. `exists_li_triple_shift_li` is the three-vector statement. `shifted_mod` uses this argument in a quotient.

For a three-dimensional parameter space $E$, write $A,B:E\to M_m(K)$ and $c:E\to K$ for the two matrix pencils and the right side. The coefficient pairs have zero common kernel. Seek a unit $P$ satisfying

$$\operatorname{tr}(A(t)P^{-1}+B(t)P)=c(t)\quad(t\in E).$$

For $v^\top u=0$, $(I+uv^\top)^{-1}=I-uv^\top$. Replacing $P$ by $P(I+uv^\top)$ adds
$v^\top(B(t)P-P^{-1}A(t))u$ to the trace. If the three increment vectors are independent modulo $Ku$, solve the three residual equations and $v^\top u=0$ simultaneously. This is `trace_inv_add_trace_codim3_of_li_transvection`. `trace_lift` extends equations on a basis by linearity.

* In `full_eval` choose $u$ with three independent $A(t_i)u$. Take $w$ outside their span. Split the three $B(t_i)w$ by the shift lemma modulo $Ku$. Choose $P^{-1}$ taking $w$ to $u$ and $A(t_i)u$ to the lifted shifts. Both lists are independent. The increment test applies.
* In `two_eval` two evaluations are independent, $A(t)u=0$, and $\mathrm{im}\,B(t)$ escapes $Ku$. Pick $w$ outside both the two-vector span and $B(t)^{-1}(Ku)$. These are proper linear subspaces. Set $b'=B(t)w$. Split the two remaining vectors modulo $\langle u,b'\rangle$. The third increment is $b'$. The two quotient dimensions needed here and above follow from $m\ge4$.

### 1.2 Selection of an evaluation

Call $u$ good when some two $A$-evaluations at $u$ are independent. If an independent matrix pair never gives independent evaluations, Track 41's rank-one rigidity gives a common image line and independent row factors. Transposing both pencils gives a separating evaluation (`tr_pair`). Transposition preserves the trace problem by cyclicity. Swapping the pencils corresponds to inverting $P$.

`pair_off_line` lets a separating evaluation avoid any prescribed line. Two dual tests produce a quadratic minor $q$ equal to 1 at a good $u$. If it vanished off the line, $u$ would be on it. Choose $v,w$ independent modulo that line. In the third mixed difference at $0$ along $u,v,w$, the six terms involving a nonempty subset of $\{v,w\}$ vanish, as does $q(0)$. Expansion gives zero for the whole difference, contradicting $q(u)=1$. This works over the binary field.

`eval_or_kernel` uses failure of the trace problem as a temporary hypothesis. Given two independent evaluations and a third parameter outside their span, its evaluation must lie in the span of the first two by `full_eval`. Subtract a combination to get a nonzero $t$ with $A(t)u=0$. By `two_eval`, $\mathrm{im}\,B(t)\subseteq Ku$.

**Noninjective projection.** In `noninj_hit`, if $A=0$, apply the earlier result that a sheet of codimension below $m$ meets the units. If $A$ has rank two, take two independent matrices and a nonzero $t\in\ker A$. Then $B(t)\ne0$. Use `pair_hit` to find a separating evaluation away from a nonzero column of $B(t)$, transposing first if necessary. If $A$ has rank one, $B$ is injective on the two-dimensional kernel of $A$. Swap the pencils, use those two pure parameters and choose the third with nonzero opposite component. Subtracting a combination of the two pure parameters preserves that component. The same line-avoidance argument contradicts the forced image containment. The symmetric branch covers a noninjective $B$.

**Both projections injective.** A good $u$ exists after possible simultaneous transposition. Suppose there is no solution. For each good $u$ take the $t$ above. Both $A(t)$ and $B(t)$ are nonzero. Whenever $A(t)v\ne0$, either $v$ or $u+v$ is good. Otherwise every evaluation at both vectors lies in the line through $A(t)v$, forcing the same at $u$. This is `good_translate`. It proves `no_constant_kernel_rank2_triple` and `rank2_triple_good_span_top` by choosing $v$ outside the putative proper span and $\ker A(t)$.

Track 20's row filtration applied to the transposed $B$-pencil gives **one fixed subspace** of dimension at most three containing a nonzero column of every nonzero $B(t)$. The forced image containment puts each good $u$ in this fixed subspace. This contradicts full span for $m\ge4$. `trace_all` and `trace_inv_add_trace_codim3_surjective_glm` assemble the cases. The common-image and two-pure statements are specializations at the end of the file.

This replaces [Stage 1, Branch 5](./WISH_PROOFS.md#L203). Containment in the union of a hyperplane and a plane does not preclude full span. In binary dimension four take $\langle e_1,e_2,e_3\rangle$ and $\langle e_1,e_4\rangle$. The verifier checks this counterexample to the inference.

### 1.3 Square products

Write the constraints using Frobenius pairings with $(A_i,B_i)$. `choice_left` sets $X=P$, $Y^\top=P^{-1}T$. The trace coefficients become $(TB_i,A_i^\top)$. This preserves independence for unit $T$. Also try the transposed target with factors exchanged. If both choices lose independence, `bad_choice` supplies pure pairs $(A,0),(0,B)$ with $A,B\ne0$ and $T^\top A=TB=0$. Complete them to a basis with $(C,D)$ in `solve_reduced`. At least one of $(A,C)$ and $(B,D)$ is independent. The nonzero annihilator and excluded corank one imply $\operatorname{rank}T\le m-2$.

For $v\cdot z=0$, `base_pair` constructs $XY^\top=T$ with $Xz=Yv=0$ by placing dual rows in the two orthogonal hyperplanes, padding the diagonal normal form and undoing the transformations. The base factors pair to zero against coefficients killed by $T^\top$ and $T$, respectively. Adding $pv^\top,qz^\top$ leaves the product unchanged (`add_outer`).

* In `mixed_free` choose $v$ with $Av,Cv$ independent and off the line of a chosen nonzero row of $B$. Solve for $z$ orthogonal to $v$ and pairing to 1 with that row. First solve for $q$ using $Bz$, then for $p$ using $Av,Cv$, subtracting all base contributions. Swap if the other side separates.
* If neither side separates, `killed_together` gives $T^\top C=TD=0$ too. On the independent side, say $(A,C)$, choose $p$ so $A^\top p,C^\top p$ are independent. Choose $q$ with $B^\top q\ne0$. In `mixed_fixed` meet the pure $B$ right side with $z$ outside the span of $A^\top p,C^\top p$. The solution hyperplane has dimension $m-1>2$. Then solve three independent equations for $v$ including $v\cdot z=0$. The four base contributions vanish.

This proves `matmul_mm_codim3_surjective_unless_rank_m_sub_1` for $m\ge5$. The unit result already holds for $m\ge4$.

## 2. Rectangular products

See [Track46Rect](../../../RhoFloor/Frontier/Track46Rect.lean). Assume $5\le m<b$ and write $b=m+d$, $d\ge1$. The proof uses the Track 41 bound at codimension at most $d+3$. Otherwise `exists_pair_frob_constraints` produces exactly $d+4$ independent coefficient pairs $(U_i,V_i)$.

### 2.1 Avoiding a three-dimensional obstruction

`exists_k_dim_obstruction` applies row filtration to a matrix space of dimension at most $k$. It gives $H$ of dimension at most $k$ such that a matrix in the space whose rows all lie in a subspace disjoint from $H$ is zero.

In `exists_avoiding_d_subspace_3d`, a $d$-tuple evaluates $d+1$ chosen matrices independently. Rotate the tuple so its first vector is in the nonzero intersection with the obstruction $F$. Call the kernel of evaluation on the remaining slots $R$, of dimension $r$. Evaluation on the first vector embeds $R$ into $K^m$.

`exists_replace_vec_avoiding` uses a complement $H$ of the tuple span plus $F$. If $r=0$, any nonzero complement vector works. Otherwise choose a left inverse for evaluation on $R$ at the first vector. Evaluation at $h\in H$ followed by this left inverse gives an $r\times r$ matrix $A(h)$. When $\dim H\ge r$, some nonzero $h$ has $\det A(h)\ne0$ or $\det(I+A(h))\ne0$. Indeed the alternating sum of the determinant difference over subset sums of $r$ independent inputs vanishes by expansion. If both determinants vanished at all nonzero inputs, only the empty subset would contribute, giving 1. Use $h$ or the old first vector plus $h$. This retains independent evaluation and reduces the intersection dimension.

For $r\le m-2$ the old span plus $F$ has dimension at most $d+2$, giving the required room. Otherwise `exists_small_ker_preserving_tuple` retains only slots that decrease the kernel until it equals $R$. Their number $t$ satisfies $t+r\le d+1$. The shortened tuple and $F$ span at most $t+3$ dimensions since the first vector lies in $F$. Thus $t+3+r\le d+4<b$. Replace the first vector and pad from a complement, keeping independence and the smaller intersection. Iterate until the intersection is zero.

### 2.2 Corank one

`matmul_rank_m_sub_1_codim_b_sub_m_add_4` puts the target into $\operatorname{diag}(I_{m-1},0)$ and transforms both families of constraints contragrediently. Row reduction separates independent top-row constraints from $k$ pure bottom-row constraints.

* With $k=0$ set both last rows to zero and apply Track 41 at size $(m-1,b)$.
* Row-reduce the bottom system on its second component. When all bottom constraints have independent second components, set the first last row to zero. Choose the second last row satisfying the equations and escaping the row obstruction of the first top projection. Its solution space has dimension $b-k>d+4-k$. Dual hyperplane coordinates retain independent top constraints and reduce the product to size $(m-1,b-1)$ with at most $d+3$ equations. `matmul_rank_m_sub_1_one_side_zero` handles this branch and swapping handles the purely first-component system.
* In the remaining case there are $p\ge1$ pure first equations and $t\ge1$ independent second components, $p+t=k$. Split the top constraints into the first projection and its pure-second kernel. Their obstruction dimensions sum to at most $d+4-k$. Choose the first last row $x$ satisfying the $p$ equations outside the span of the $t$ second coefficient rows and the pure-second obstruction. Choose $y$ satisfying the other equations and $x\cdot y=0$ outside the first obstruction. Both choices have strict dimension room from $b>d+4$. The two dual blocks have length $b-2$. Independence of the restricted constraints follows first from the obstruction on the first projection and then from that on the pure-second kernel. The core has at most $d+2$ equations. For $d=1$ its target is the unit of size $m-1\ge4$, so apply the square unit theorem and its lower-codimension predecessors. For $d\ge2$ apply Track 41. Reinsert the last rows and undo the coordinate changes.

### 2.3 All other ranks and sharp thresholds

If either projected coefficient space has dimension at most $d$, `matmul_surjective_from_left_split_lt_b` or its swap applies. For example, let $K_Y$ consist of $Y$ with $(0,Y)$ in the sheet direction. Use the row obstruction of $K_Y^\perp$, project the allowed $X$ rows modulo it and apply the earlier full-row-rank theorem. A nonzero annihilator of $Y\mapsto XY^\top$ on $K_Y$ would produce a nonzero matrix in $K_Y^\perp$ with rows in the span of $X$, contradicting the projected independence.

With both projection dimensions at least $d+1$, suppose one has an evaluation of rank at least two. `greedy_subspace_separation` appends slots increasing evaluation rank until the $d$ slots see rank at least $d+1$. Choose $d+1$ independent evaluations. The pure opposite pencil has dimension at most three. Use `exists_avoiding_d_subspace_3d` to avoid its obstruction. Complete the tuple to the first $d$ rows of an invertible $P$. Use coordinates $X=[X_L\mid X_R]P$ and $Y=[0\mid Y_R]P^{-\top}$. Row reduction on the $X_L$ coefficients leaves at most three independent equations on $(X_R,Y_R)$. A dependence would give a pure opposite matrix supported on the avoided row span. Solve the square system using `matmul_mm_codim3_surjective_unless_rank_m_sub_1` and the earlier results for zero through two constraints. Solve the remaining linear equations using $X_L$.

Otherwise both projections have evaluation rank at most one everywhere. Rigidity supplies fixed image lines. Move their generators into the first rows of two invertible coordinate changes. The system prescribes $d+4\le b-1$ linear equations on those rows and their dot product. `kb_hits_nonzero_target_of_codim_le_b_sub_1` chooses nonzero solutions even for dot product zero. It row-reduces the second coefficients, chooses the first vector outside their span and appends the dot equation. If these equations uniquely determine the second row at target zero, the first coefficient span has dimension at least two, so a variation inside the second coefficient hyperplane can force a nonzero right side. Otherwise use a nonzero kernel variation if needed. `schur_extend_mb` completes the remaining rows by dual blocks, treating proportional orthogonal rows separately.

`matmul_surjective_of_codim_le_b_sub_m_add_4` collects the cases. `ExactAvoid` includes both universal hitting at codimension at most $t-1$ and an actual avoiding witness at $t$. Track 20's zero-row witness gives $t=b$ for $m=5$. Its upper-triangular witness gives $t=6$ for $b=m+1$, $m\ge6$. The preceding tracks supply $m=2,3,4$. A union bound using the finite-field size of each affine sheet gives `matmul_rect_sheet_cover_lb_m5`.

## 3. Binary hyperbolic geometry

See [Track46Hyperbolic](../../../RhoFloor/Frontier/Track46Hyperbolic.lean). Put $V=\mathbb F_2^b\times\mathbb F_2^b$, $Q(x,y)=x\cdot y$, $B(u,v)=Q(u+v)+Q(u)+Q(v)$. A `Sheets` family consists of indices $I$, origins $z_i$ and $b$-dimensional directions $W_i$ with $A_i=z_i+W_i$ inside the zero fiber. Coverage is a separate hypothesis. Write $M=|I|$, $m(p)=|\{i:p\in A_i\}|$, and $c(v)=|\{i:v\in W_i\}|$. In particular $c(0)=M$.

### 3.1 Theorem A

For an isotropic $b$-space $W$, the restriction $Q|_W$ is linear. The polar map $V\to W^*$ has kernel $W^\perp=W$ and hence is surjective. Represent $Q|_W$ by $B(z,-)$, giving $Q(z+w)=Q(z)$ on $W$. Track 31 excludes a $b$-dimensional sheet at any nonzero value. Two constant cosets with the same direction meet by the earlier intersection theorem, hence coincide. Conversely a constant sheet has isotropic direction by polarization. Recovering that direction by subtraction gives the bijection on sets of points in `f2_lagrangian_sheet_bijection`. Recentering at a common point realizes the intersection as a translate of $W_i\cap W_j$, of size $2^{\dim(W_i\cap W_j)}$.

The last section of the module proves two companion statements.

* For a symplectic $M$, $x\mapsto Q(Mx)+Q(x)$ is linear by polarization. The map $z\mapsto B(z,M-)$ is injective between spaces of equal dimension. Its unique preimage $z$ gives $Q(Mx+z)=Q(x)+Q(z)$. The image of the standard singular $b$-space would give a forbidden constant sheet if $Q(z)\ne0$. Thus the affine bijection preserves $Q$.
* Let $U$ be isotropic of dimension $r=b-n$. Count pairs of a Lagrangian containing $U$ and a vector of it outside $U$. Each Lagrangian contributes $2^b-2^r$ vectors. Conversely there are $2^{b+n}-2^r$ possible vectors in $U^\perp\setminus U$, each extending $U$ to an isotropic $(r+1)$-space. The induction starts at $n=0$ with one choice. For positive $n$, cancel the positive factor $2^b-2^r$ to multiply the preceding count by $2^n+1$. Taking $U=0$ proves the product formula. The set bijection transports cardinalities and `f2_affine_sheet_card_five` evaluates the product.

### 3.2 Theorem D and the origin convention

Write $\chi(t)=(-1)^t$ and $\widehat f(v)=\sum_y\chi(B(v,y))f(y)$. All sums and cleared identities in Lean use integers or natural numbers. Orthogonality follows by translating a character sum by a vector where the character equals $-1$. Since $W_i=W_i^\perp$ and $B(z_i,v)=Q(v)$ on $W_i$, its translated indicator has transform $2^b\chi(Q(v))1_{W_i}(v)$. Thus $\widehat m=2^b\chi(Q)c$ and $\widehat c=2^b c$.

For $b\ge1$, the zero-fiber size gives $\sum_y\chi(Q(y))=2^b$. Translate by $v$ to transform this quadratic sign. For $M=2^{b-1}+s$ put $e=m-1_{Q=0}$ and $c'(0)=s$, $c'(v)=c(v)$ otherwise. Then

$$\widehat e(v)=2^{b-1}\chi(Q(v))(2c'(v)-1).$$

At zero the value is $2^{b-1}(2s-1)$. This origin correction is essential. For a cover $e\ge0$. Summing against $\chi(B(v,a))$ over $v\in U$ gives

$$2^{b-1}\sum_{v\in U}\chi(Q(v)+B(v,a))(2c'(v)-1)
=2^{\dim U}\sum_{a+y\in U^\perp}e(y)\ge0.$$

`pair_slice` implements the two-vector calculation directly by summing $e(p)$ times the product of $1-\chi(Q(x)+B(x,p))$ and its $y$ analogue. When $x,y,x+y$ are nonzero the sign of the cross term after substitution is $\chi(B(x,y))$. For $B(x,y)=1$ this gives $c(x)+c(y)+c(x+y)\le s+1$. For $B(x,y)=0$ it gives $c(x)+c(y)\le s+c(x+y)$. The former forces pairwise orthogonality above $(s+1)/2$, which extends by bilinearity to the span and bounds its dimension by $b$.

For the factorial second moment count ordered distinct indices and use the intersection cardinality from A. This gives $\sum_p m(p)(m(p)-1)=\sum_v c(v)(c(v)-1)$, including $M(M-1)$ at zero on the right.

For the cubic identity, Walsh inversion and `cube_walsh` show that $\widehat f=2^b g$ implies $\sum_{x,y}f(x)f(y)f(x+y)=2^b\sum_v g(v)^3$. Use $(f,g)=(c,c)$ and $(\chi(Q)c,m)$. The sign on each ordered pair in the second sum is $\chi(B(x,y))$. Subtract and cancel 2 to obtain

$$2^{b-1}\left(\sum_v c(v)^3-\sum_p m(p)^3\right)
=\sum_{B(x,y)=1}c(x)c(y)c(x+y).$$

Both moment identities hold for any family of maximal sheets inside the quadric, without assuming coverage.

### 3.3 Theorem B

Suppose $b,s\ge2$. Set $C_s=\{v\ne0:c(v)=s\}$ and $V_s=\langle C_s\rangle$. Track 41 gives total isotropy of $V_s$ and $c(v)\le s$ for $v\ne0$. The isotropic pair inequality makes the sum of two saturated vectors saturated whenever their sum is nonzero. Span induction, including the zero and scalar cases, gives $C_s=V_s\setminus\{0\}$. Counting $(i,v)$ with $v\in W_i\cap V_s$ gives, for $d=\dim V_s$,

$$\sum_i2^{\dim(W_i\cap V_s)}=M+s(2^d-1)=2^{b-1}+s2^d.$$

`f2_saturated_overlap_phase` uses the exact Track 41 excess slice. For a saturated direction, the opposite phase has total excess zero. Therefore every overlap $p$ with $m(p)\ge2$ satisfies $B(p,v)=Q(v)$ for all $v\in V_s$. In particular $p+V_s$ is contained in the quadric. This formulation works in the original coordinates.

### 3.4 Theorem C

Let $b=2k+1$, $k\ge2$, $M\le 2^{2k}+2^{k-1}+1$. The earlier affine bound gives $3\le s=M-2^{2k}\le 2^{k-1}+1$. Suppose $\dim V_s=b$.

Any two distinct indices have a common point $p$ by A. For every $x\in W_i\cap W_j$, both $p$ and $p+x$ are overlaps. Track 41's full-dimension overlap statement gives $x\in V_s$. By B, $p+V_s$ is a third maximal sheet. The involution $\Phi(w)=w+B(p,w)p$ satisfies $Q(p+\Phi w)=Q(w)$. Transport all three directions at this one point by $\Phi^{-1}$. The earlier linear intersection parity theorem applied to the three pairs shows that equal parity of $r_i=\dim(W_i\cap V_s)$ and $r_j$ forces $\dim(W_i\cap W_j)\ge1$. The choice of $p$ is local to each pair.

In `parity_caps` let $F,G$ be the classes of parity $k,k+1$ and write $B_r=(2^r-1)(s-1)+1$. A class containing an index with $r_i\le r$ has at most $B_r$ members. Every other member needs a shared nonzero direction among at most $2^r-1$ choices, each usable by at most $s-1$ others. The available mass is $L=\sum_i(2^{r_i}-1)=s(2^b-1)$. The integer certificate substitutes $t=2^{k-1}$ and $x=s-1$ with $1\le x\le t$. It gives $B_k+B_{k-1}<M$ and strict contradictions in these four cases.

| Case | Forced lower bound exceeding $L$ |
| --- | --- |
| $\lvert G\rvert\le B_{k-1}$ | $(M-B_{k-1})(2^{k+2}-1)$ |
| $\lvert G\rvert>B_{k-1}$ and $\lvert F\rvert>B_k$ | $M(2^{k+1}-1)$ |
| $\lvert G\rvert>B_{k-1}$ and $B_{k-2}<\lvert F\rvert\le B_k$ | $(M-B_k)(2^{k+1}-1)+B_k(2^k-1)$ |
| $\lvert G\rvert>B_{k-1}$ and $\lvert F\rvert\le B_{k-2}$ | $(M-B_{k-2})(2^{k+1}-1)$ |

Thus $\dim V_s<b$. The argument never identifies distinct indices having the same direction.

### 3.5 Theorem E

Extend each sheet to dimension five, which can only increase multiplicities. Use the same involution to move a putative point of multiplicity at least 16 to zero. Let $k$ be the number of linear sheets. By Track 41, $k=16$ or $17$. There are $19-k$ sheets missing zero. Here $s=3$, $V=V_3$, $\dim V\le4$ by C, and $Q|_V=0$ by the overlap phase at zero.

Let $\ell(v)$ count linear directions containing $v$. Off zero $\ell(v)\le c(v)\le3$. Among the 527 nonzero singular points write $U$ for those with $\ell=0$ and $T$ for those with $\ell=3$. The linear sheets contribute $31k$ incidences. Splitting them by parity relative to the standard singular space gives at least $g(g-1)+(k-g)(k-g-1)$ ordered pair incidences, with minima 112 and 128. Summing
$\ell(\ell-1)+2=2\ell+2\,1_{\ell=0}+2\,1_{\ell=3}$
gives $|U|+|T|\ge87$ or $64$, respectively (`missing_plus_triples`).

Every nonzero $v\in V$ lies in a linear sheet. Otherwise its three directions exhaust the at most three nonlinear indices. A nonlinear sheet containing $v$ and having direction containing $v$ would contain zero. This contradicts coverage because $v$ is singular. Also $T\subseteq V\setminus\{0\}$.

For a nonlinear sheet $A_i$ put $a=|W_i\cap V|$ and $h=|\{p\in A_i:\ell(p)>0\}|$. Theorem A applied against each linear sheet yields

$$k+a-1\le\sum_{v\in W_i}\ell(v)=\sum_{p\in A_i}\ell(p)\le 2h+a.$$

The left side counts zero and the nonzero vectors in $W_i\cap V$. The right side uses that all triple points lie in $V$ and any nonempty affine slice is a translate of the directional intersection. Consequently $h\ge8$, so $|U|\le24(19-k)$. This forces at least 15 triple points for $k=16$ and at least 16 for $k=17$. Since $|V\setminus\{0\}|\le15$, only $\dim V=4$ and $T=V\setminus\{0\}$ could remain.

Every nonlinear direction then meets $V$ trivially because each nonzero vector of $V$ already uses all three indices. Self-orthogonality and the dimension formula give $\dim(W_i\cap V^\perp)=10-\dim(W_i+V)=1$. All $h$ points are overlaps, hence lie in $V^\perp$ by B. This gives $h\le2$, contradicting $h\ge8$. The original family therefore has multiplicity at most 15. `ip_f2_b5_affine19_max_window` adds the Track 37 lower endpoint for maximal sheets.

## 4. Induced proof-complexity bounds

See [Track46](../../../RhoFloor/Frontier/Track46.lean). Assume $5\le m<b$ and write $t=b-m+5$. Via Track 31's coordinate equivalence, the entire fiber over $T_0=\omega E_{00}$ lies in the variety since $\omega^2+\omega+1=0$. Applying rectangular surjectivity to the whole space witnesses a point in that fiber.

A sound input with nonempty falsifier sheet has a base point. Translate by it and transport the clause direction to matrix pairs. Codimension below $t$ would hit $T_0$, contradicting soundness. Clause width dominates codimension. Boolean falsifiers lift along the field embedding. Codimension invariance therefore bounds each Boolean input sheet by $2^{2mb-t}$ points, including the empty case. Refutation input indices cover the Boolean cube, giving at least $2^t$ such indices. For a separate cover of the full extension-field domain, discard empty sheets and apply the avoiding-sheet bound to obtain $4^t$. The first diagonal has $t=6$ for $m\ge5$.

`pin_tree` recursively fixes each coordinate to zero or one and combines the two children by the binary semantic rule. At the leaves every falsifier lies in the Boolean image. Evaluation commutes with the field embedding, so Boolean unsatisfiability proves soundness. The all-zero pins give a nonempty input sheet. This constructs a witness for the hypotheses and leaves the three numerical estimates as induced lower bounds.
