# Track 44 proofs over the binary field

The numbers below refer to the [42 capstone conjuncts](BRIEF.md). Write $F=\mathbb F_2$, $E$ for a finite-dimensional $F$-space, $d(U)=\dim E-\dim U$, and $A[c]=\sum c_iA_i$. A form of degree $k$ means an alternating $k$-linear scalar map. A product of forms means a wedge. We use the associated bilinear map to compute quadratic rank. Ranks of a family are lower bounds on **all** combinations with nonzero coefficient vector. The proof uses the earlier results stated at their points of application.

## Basic identities and cuts (1–7, 13–15)

For positive degree define $S(A)=\min\{d(U):A\vert_U=0\}$. The zero subspace is a witness. Define $J(u)$ by requiring simultaneous vanishing of every $u_i$. For a sum of $r$ slices $\sum \ell_j B_j$, intersection of the $r$ kernels kills the sum at cost at most $r$. Conversely, choose coordinates of $E/U$, pull them back and append zeros to obtain $r$ functionals defining $U$ whenever $d(U)\le r$. The exterior ideal identity used from Track 42 says that a form vanishing on their common kernel is a sum of these functionals wedged with forms of one lower degree. In an adapted dual basis this follows by grouping each monomial by its first factor in the annihilator of $U$, then expressing that factor in the given functionals. This proves the predicate equivalence, hence equality of infima.

Intersecting killing spaces proves subadditivity. Pullback does not increase $S$, by taking the kernel of the composite with the quotient by a killing space. A killing space inside $U$ maps back into $E$ with the same dimension. Thus $S(A)\le d(U)+S(A\vert_U)$. The kernel of $x\mapsto\iota_xA$ kills $A$. The formal statements about attainment, the nested subspace bound and the radical bound also work with Lean's natural-valued finrank outside finite dimension. They use the zero subspace, preservation of finrank by inclusion and truncated subtraction.

Write $D_x=\iota_x$ for insertion in the first argument. The sign is trivial, so forms commute, $D_x(AB)=(D_xA)B+A(D_xB)$, and zero-forms act by their scalar. To derive the product identity in Lean, realize both forms as top Boolean differences using Track 39. In the finite difference of $fg$ the third term $(\Delta_x f)(\Delta_x g)$ has degree at most $\deg f+\deg g-2$. Taking the top difference of order $\deg f+\deg g-1$ leaves precisely the displayed rule. The wedge of a positive-degree form with itself is zero by pairing complementary choices of slots. Restriction respects products. These facts apply throughout.

* In $\sum\ell_iτ_i=0$, contract at $x$ and restrict to the common kernel of the $\ell_i$. The cubic $τ[(\ell_i(x))]$ vanishes there. A minimum slice rank above $s$ forces this coefficient vector to vanish for every $x$.
* In $\sum A_iτ_i=0$ with $A_i$ quadratic, contract at $x,y$. For each $i$ the term $A_i(x,y)τ_i$ remains after killing $D_xA_i,D_yA_i,D_yD_xτ_i$. These are at most three linear cuts per index. It follows that $S(τ[(A_i(x,y))])\le3s$. Thus $3s+1$ suffices, including 4 for one cubic. The bound $3s(s+1)/2+1$ follows from $s(s+1)\ge2s$.
* In $\sum τ_i u_i=0$ with cubics $u_i$ not all zero, take a common killing space $W$ of codimension $J(u)$. Some $D_vu_i$ restricts nontrivially to $W$. Otherwise every $W+Fv$ still kills all $u_i$ by expansion and alternation. Maximal dimension would imply $W=E$ and $u=0$. Contract at such $v$ and restrict to $W$. Only $\sum (D_vu_i)\vert_W\,τ_i\vert_W$ survives. Choose $x,y\in W$ giving a nonzero coefficient vector. The previous calculation costs at most $3s$ inside $W$. Lifting gives $S(τ[c])\le J(u)+3s$.

## Contractions and small dimensions (8–12)

For alternating bilinear maps $A,B$ let $K=\ker A$, $X=\ker B$, $Y=\ker(A+B)$, $T(v)=B(v,-)\vert_K$, and $R=B\vert_{K\times K}$. Then $X+Y\subseteq\ker T$ by symmetry and $X\cap Y\subseteq\ker R\subseteq K$. The range of $R$ is contained in that of $T$. Rank-nullity and the sum-intersection formula give

$$
\operatorname{rk}A+2\operatorname{rk}R
\le\operatorname{rk}B+\operatorname{rk}(A+B).
$$

Suppose all contractions of $τ$ have rank at most $2r$. At $r=0$ they all vanish. If the maximum is smaller, evenness of alternating rank allows induction at $r-1$. Otherwise take $A=D_vτ$ of rank $2r$ and $B=D_xτ$ with $x\in K$. Both $B$ and $A+B=D_{v+x}τ$ have rank at most $2r$. The inequality gives $\operatorname{rk}R\le r$, hence at most $2\lfloor r/2\rfloor$. Induction on $K$ costs $2r+\max(0,4\lfloor r/2\rfloor-2)\le4r-2$ for $r\ge1$.

For row 9 put $r(v)=\operatorname{rk}D_vτ$ and $B=\{v:r(v)\le2R\}$. If $S(τ)\ge12R-1$ and $R\ge1$, halving at $3R$ supplies $x$ with $r(x)>6R$. Rank subadditivity gives $r(x+v)>4R$ for $v\in B$. Thus $B$ and $x+B$ are disjoint. If they cover $E$, the sum of any two elements of $B$ has rank at most $4R$ and must belong to $B$. This makes $B$ a subspace of codimension at most one. Restricting the bilinear maps cannot increase rank, so halving on $B$ gives $S(τ)\le1+4R-2$, impossible. Take $y$ outside both sets. Evenness gives all three asserted lower bounds.

A binary linear map $b$ with $b(x)\in\{0,a(x)\}$ everywhere for a linear $a$ is zero or equals $a$. Indeed, choose $x$ with $b(x)\ne0$ and compare $x+y$ with $x$ for $b(y)=0$. This forces $a(y)=0$. In row 10 each $A$-orthogonal pair spans an isotropic subspace. Extending to one of maximum dimension among its isotropic superspaces proves $A(x,y)=0\Rightarrow B(x,y)=0$. Apply the binary observation in each argument. The same argument by induction on arity proves `form_collinear` for forms of every degree, starting with scalars.

In dimension six halving at $r=1$ handles the case where all ranks are at most two. Otherwise some $D_vτ$ has rank four by evenness and the nonzero radical vector $v$. On a complement $U$ of its radical the restricted form $A$ is nonsingular of dimension four. Multiplication by $A$ from degree one to degree three is injective by the quadratic wedge kernel formula of Track 39 and hence bijective by dimensions. Write $τ\vert_U=\ell A$. The map $u\mapsto u+\ell(u)v$ is injective. Its pullback of $τ$ is $τ\vert_U+\ell A=0$, since terms with two copies of $v$ vanish. This gives codimension two.

For the sharp seven-dimensional example use coordinates $(X_0,Y_0,X_1,Y_1,X_2,Y_2,t)$. Put
$$
A=\sum_i X_iY_i,\qquad τ=tA+X_0X_1X_2+Y_0Y_1Y_2,\qquad
q(X,Y,t)=t^2+X\cdot Y.
$$
Here $q$ is an ordinary quadratic function. Each term of $A$ repeats a factor against either pure triple, and $A^2=0$, so $Aτ=0$. For $x=(X,Y,t)$ and $y=(Z,W,b)$, vanishing of $τ(x,y,-)$ gives
$$
X\times Z+tW+bY=0,\quad Y\times W+tZ+bX=0,\quad X\cdot W+Y\cdot Z=0.
$$
The cross product uses the usual three coordinates with signs reduced modulo two. Multiply the second vector equation by $t$ and add $Y$ crossed with the first. Use $Y\times(X\times Z)=X(Y\cdot Z)+Z(Y\cdot X)$. Interchange $X,Y$ and $Z,W$ for the other three coordinates. Dot the second equation with $Y$ for the last coordinate. Together these give $q(x)y=(tb+Y\cdot Z)x$. Lean checks the seven scalar linear combinations explicitly. If $q(x)=1$, the radical is exactly $Fx$, so the contraction rank is six. In particular contraction in the $t$ direction gives $A$ of rank six. Row 6 bounds $S(τ)$ by three. On a killing space of codimension at most two, every contraction at a vector of that space would have rank at most four, since restriction costs at most twice the codimension. Then $q$ vanishes throughout that space, so its polar form $A$ vanishes there too. Rank six rules this out.

## Interpolation and witnesses (16–22)

For a cubic kernel element write $T(v)=(τ_i(v))$ and $U(v)=(u_i(v))$ for a triple $v=(x,y,z)$. In the threefold derivative of each product, every mixed term contains a factor obtained by inserting two directions into a cubic. Kill these six linear factors per index. Equivalently, expand the first derivative and use the two quadratic-cubic calculations above. The surviving terms give
$$
S\big(u[T(v)]+τ[U(v)]\big)\le6s.
$$
At minimum $S(τ)\ge6s(s+1)+1$ the $τ_i$ are independent. The vectors $T(v)$ span $F^s$ because an annihilating functional would give a relation. Choose a basis of such evaluations and interpolate a linear $M$ by $MT(v)=U(v)$ there. Let $D(a)=u[a]+τ[Ma]$. On the basis $S(D(a))\le6s$. Consequently $S(D(a))\le6s^2$ on the whole space. For every triple, adding $D(T(v))$ to the displayed combination yields $τ[MT(v)+U(v)]$ of slice rank at most $6s^2+6s$. Thus $MT(v)=U(v)$ everywhere. The matrix $C$ of $M$ gives the required rows. Each $D(e_i)$ is now $τ$ applied to row $i$ plus column $i$ of $C$. Its rank bound forces symmetry.

Conversely, diagonal terms vanish by squaring and off-diagonal terms cancel in pairs. Sending the upper triangle, including the diagonal, to these combinations is linear, injective by independence and surjective by interpolation. Its dimension is $\sum_{j=1}^s j=s(s+1)/2$. For $s\ge1$ the Stage 1 threshold $2s^3+(9s^2+5s)/2+4$ dominates $6s(s+1)+1$. Doubling the difference gives $(s-1)(4s^2+s-6)$, zero at one and positive thereafter.

Track 42 supplies determinant-coordinate cubics on $(\mathbb F_{2^m})^3$ for $1\le s\le m$, with rank $2m$ for every nonzero contraction of each nonzero combination. A killing space of codimension below $m$ would contain a nonzero vector whose contraction vanishes on that space, contradicting the rank bound. Track 42 also supplies the direct sum of a three-dimensional volume and a determinant component with a rank-two contraction and no killing space of codimension below $m$. Taking an attaining subspace gives row 19. Pulling any family back under $E\times F\to E$ preserves all ranks by the section and makes $(0,1)$ a common radical vector.

For row 21 use $L=\mathbb F_{2^s}$, an $F$-basis $b_i$ and a nonzero coordinate functional $f$. Set $τ_i=f(b_i\det_3)$ on $L^3$ and $\ell_i$ equal to coordinate $i$ of the first entry. A nonzero combination has functional $z\mapsto f(bz)$ with $b\ne0$, so the determinant rank result applies. Killing the first entry costs $s$ cuts and gives the matching upper bound. The identity $\sum_i\operatorname{coord}_i(x)f(b_i y)=f(xy)$ converts $\sum \ell_iτ_i$ to $f$ of the Laplace expansion of a determinant with a repeated column. At least one $\ell_i$ is nonzero.

For row 22 start with the Track 42 obstruction on $F^{9s}$. Every nonzero contraction of each nonzero combination has rank $6s$, the wedge sum vanishes, and some $u_j$ lies outside the span of $τ$. Thus the minimum is at least $r=3s$. The following descent enforces equality without assuming that the imported existential statement exposes a particular killing space.

If every rank exceeds $r$, the ambient dimension exceeds three. Some hyperplane preserves $u_j$ outside the restricted span. Otherwise write it on each hyperplane using coefficients $a_H$. On $H\cap K$ the combination with coefficients $a_H+a_K$ vanishes at cost at most two, forcing all coefficients to agree. Every triple lies in a hyperplane, so $u_j$ would already be in the original span. Restrict to a preserving hyperplane. The minimum falls by at most one and the wedge equation persists. Induct on dimension until the minimum is exactly $r$. Pull back along a retraction at each step. Its section preserves all ranks and detects any purported representation of $u_j$. This proves existence in the original dimension. It does not assert that the descended family retains uniform contraction rank.

## Mixed relations and circuit elimination (23–29)

For $\sum ω_iδ_i+\sum η_jτ_j=0$, fix $x$ and take $y$ with every $ω_i(x,y)=0$. The pair calculation on the concatenated family gives $S(τ[(η_j(x,y))])\le3(r+s)$. Thus every $η_j(x,-)$ lies in the span of $ω_i(x,-)$ by the common-kernel criterion. Track 35's local-to-global span theorem says that for $r$ linear maps whose nonzero combinations have rank at least $2r+2$, membership in the pointwise span implies membership in the linear span. Apply it to the maps into the dual.

For $\sum ω_iβ_i+\sum L_jτ_j=0$ restrict to $K=\bigcap\ker L_j$, of codimension at most $s$. The minimum rank of the $ω_i$ there is at least $4r+2$. The quadratic case of Track 39's relation theorem gives $β_i\vert_K=\sum_j c_{ij}ω_j\vert_K$ with scalar coefficients. Contract the original relation at $x$ and restrict to $K$. The terms with an undifferentiated $L_j$ vanish. With $a_i=(D_xω_i)\vert_K$ and $b_i=(D_xβ_i)\vert_K$ this yields
$$
τ[(L_j(x))]\vert_K=\sum_j\left(b_j+\sum_i c_{ij}a_i\right)ω_j\vert_K .
$$
This costs at most $r$ slices on $K$, hence at most $r+s$ globally. The given bound forces $L_j=0$. At $r=0$ use row 7 directly. Both mixed statements are independent of the following elimination argument.

### Reducing one relation

Fix a linear space $\mathcal R$ of globally degree-at-most-three Boolean functions. All operands, replacements and corrections stay in $\mathcal R$. On a current subspace $W$, take $n$ products $A_iB_i$ of degree bounds $(p,q)$ equal to $(3,3),(2,3)$ or $(2,2)$. Suppose the sum has degree at most $p+q-1$. By the product rule for top differences, their top forms $T_i,U_i$ satisfy $\sum T_iU_i=0$.

For $n>0$ pivot on $A_0$. If its top form vanishes, for $p=3$ the first product already has bounds $(2,3)$. For $p=2$ one cut makes the affine $A_0$ constant, after which the product is a correction in $\mathcal R$ and its slot can be zero. Otherwise choose a $p$-tuple $v$ with $T_0(v)=1$, set $a_i=T_i(v)$ and take $b_i=U_i(v)$ for equal degrees or zero for $(2,3)$. Then
$$
M=\sum_i(a_iB_i+b_iA_i)
$$
has degree at most $q$ and its degree-$q$ form has slice rank at most $6n$. This is the triple calculation for $(3,3)$ and the pair calculation for $(2,3)$. For $(2,2)$ contract at $x,y$ and kill $D_xT_i,D_xU_i$ to leave only $T_i(x,y)U_i+U_i(x,y)T_i$. The latter two cases actually cost at most $3n$ and $2n$. Pass to a killing subspace of the top form. Top differences commute with linear restriction, so $M$ now has degree at most $q-1$.

Pointwise write $z=A_0$. Using $a_0=1$ and $z^2=z$ gives the exact pivot identity
$$
\sum_i A_iB_i
=Mz+\left(\sum_i a_i b_i\right)z+
\sum_{i>0}(A_i+a_i z)(B_i+b_i z).
$$
The first product now has bounds $(q-1,p)$, the correction is in $\mathcal R$, and the remaining products retain bounds $(p,q)$. Their sum has degree at most $p+q-1$ because both removed terms satisfy that bound. Inducting on the remaining slots costs at most $6n^2$ by $6n+6(n-1)^2\le6n^2$. The empty case costs zero. Whenever the starting sum has degree at most three, the new product sum does too after subtracting the correction. Repeat for $(3,3)\to(2,3)\to(2,2)\to(1,2)$. Cut the linear parts of the final $n$ affine operands. The remainder is in $\mathcal R$ on a space of codimension at most $18n^2+n$.

### One space for the entire program

Number input and gate wires together. For an exceptional wire $j$ consider all globally degree-at-most-three sums of exceptional wires with largest index $j$ and coefficient one there. If there is one, choose just one. Its terms factor into pairs belonging to the fixed space $\mathcal R_j$ of globally degree-at-most-three affine combinations of wires strictly before $j$. Row 26 expresses this sum as a member of $\mathcal R_j$ on a subspace costing at most $18t^2+t$. Intersect these spaces for at most $t$ indices. This costs $t(18t^2+t)=18t^3+t^2$, bounded by the Stage 1 polynomial since $t^4\ge t^3$ for natural $t$.

Given any globally degree-at-most-three affine wire expression, remove the constant and good-wire terms temporarily. The exceptional part still has degree at most three, so a chosen relation exists at its largest index $j$. Add that relation and its replacement to the original expression. Their sum vanishes on the common space, each has global degree at most three, and the coefficient at $j$ cancels. No later wire is introduced. Descending induction thus eliminates all exceptional wires while preserving any initial strict support bound. This explains why a single relation per eligible index suffices.

Rebuild each good gate with the resulting earlier good operands and put zero gates at the exceptional indices. Induction in wire order proves equality on the common subspace for good wires and vanishing for the others. Every new wire has degree at most three there. Restriction descends to the quotient modulo degree at most two. The new wire classes lie in the image of the old span, hence their dimension cannot increase. The elimination at the full wire cutoff gives the simultaneous affine replacement property.

Finally Track 23's degree-three peeling theorem on that subspace charges at most the restricted quotient dimension and gives a common list of $3150m$ separable products $G_r(x)H_r(y)$ of arbitrary functions spanning the wire polar forms for a program with $m$ gates. Each target entry for multiplication or squaring has degree at most two and uses an affine output, so it has a replacement. Polarization kills constants and distributes over the replacement coefficients. With total codimension at most $h=d_2+B(t)$, the Track 35 multiplication extractor gives tensor rank at most $3150m$ at side $n-\lfloor\sqrt h\rfloor$. The Track 36 squaring extractor together with Track 30's off-diagonal extraction result (`Track30.lean:4347`) gives the same bound at side $\lfloor n/2\rfloor-\lfloor\sqrt h\rfloor$. These imported statements are the only final circuit-to-tensor steps. Both side lengths truncate at zero.

## Partition rank and the endpoint (30–34)

Define $P(B)$ as the least number of products with both degrees positive summing to $B$, for $\deg B\ge2$. A slice decomposition witnesses existence. Concatenating lists proves subadditivity. A nonzero form requires at least one term. For a quadratic any split is $(1,1)$, so a length-$p$ decomposition kills the quadratic in at most $p$ linear cuts. Thus $\operatorname{rk}A\le2P(A)$.

For a quadratic $A$ and a degree-$k$ form $B$, twice differentiating $BA$ gives
$$
D_yD_x(BA)+A(x,y)B=(D_yD_xB)A+(D_xB)(D_yA)+(D_yB)(D_xA).
$$
For $k\ge3$ all three products have positive degrees on both sides. Sum this formula over a zero relation. The combination with coefficients $A_i(x,y)$ has $P\le3s$, so a minimum above $3s$ forces every multiplier to vanish. Also $ks(s+1)/2+k+1\ge3s+1$ in this range.

**Correction at $k=2$.** The first right-hand product can now have a scalar factor. Track 39 gives a full-rank alternating form on $F^{2r}$ for every $r\ge1$. Its partition rank is at least $r$ and its square vanishes. At $r=5$ the isotropic-subspace bound of Track 23 gives a killing space of codimension at most five and hence at most five slices. This proves exactly $P=5$ at rank 10. In symplectic coordinates the witness is $e_0e_1+e_2e_3+e_4e_5+e_6e_7+e_8e_9$. With the same form as multiplier it meets the proposed $s=1,k=2$ threshold and contradicts injectivity.

For 44B take two quadratics $A,B$ on dimension $4R$ from the two-component field family of Track 39. Each of $A,B,A+B$ has full rank. At rank at least six the Track 39 kernel formula gives $\dim\ker L_2(A)=1$. Since $A^2=0$ and $A\ne0$, this kernel is its span. Hence $AB\ne0$ whenever all three ranks are at least six. On any subspace of codimension below $2R-2$ the ranks remain at least six. Therefore $S(AB)\ge2R-2$, while $P(AB)=1$. The entire image of $L_2(A)$ lies in $\ker L_4(AB)$ by associativity and squaring. Rank-nullity gives the lower bound $\binom{4R}{2}-1$.

## Three contractions settle WL2A.1 (35–40)

Take a cubic $A$ and quartic $B$. In $D_zD_yD_x(AB)$ the term differentiating $A$ three times is $A(x,y,z)B$. All seven other terms are products of positive degrees. More explicitly the first derivative splits into $B(D_xA)$ and $A(D_xB)$. Two more derivatives of the first give the scalar term and three products by row 30's identity. The second is cubic times cubic, whose double derivative is four products of types $(1,3),(2,2),(2,2),(3,1)$. In particular the branch with three derivatives on $B$ still leaves a linear factor. If $AB=0$ and $A\ne0$, choose a triple where $A=1$ to get $P(B)\le7$.

Apply the same computation to $AB+CD=0$. The total derivative cancels and
$$
P(A(x,y,z)B+C(x,y,z)D)\le14
$$
for every triple. A nonzero $A$ supplies a triple with first coefficient one. This proves the precise Stage 1 WL2A.1 conclusion with weaker hypotheses. No independence of $A,C$ is required.

Now suppose $BD=0$ for quartics and $P(B)\ge15$. Differentiating once gives $(D_xD)B+(D_xB)D=0$, where $D_xD$ denotes contraction of the form named $D$. Apply the preceding estimate at $y,z,w$. If $B(x,y,z,w)=0$ then $D(x,y,z,w)=1$ would force $P(B)\le14$. The binary collinearity argument therefore gives $D=0$ or $D=B$. Conversely both square-zero solutions work. For $D\ne0$, splitting according to $P(B)\le14$ gives $P(B)\le\max(14,P(D))$. This argument concerns a single quartic multiplier. It does not remove the degree hypotheses in the circuit theorem.

## The Pfaffian family and the dimension boundary (41–42)

For a quadratic $A$, write $A_{xy}=A(x,y)$ and
$$
G(x,y,z,w)=A_{xy}A_{zw}+A_{xz}A_{yw}+A_{xw}A_{yz}.
$$
This is multilinear, and repetitions give one zero term and two equal terms. It commutes with restriction and $D_xG=(D_xA)A$. Write $K_x=\ker A(x,-)$. Restricting to $K_x$ loses at most two ranks. For any positive-degree $u$ with $uG=0$, differentiation followed by restriction gives
$$
(D_xu)\vert_{K_x}\,γ_2(A\vert_{K_x})=0.
$$
The other term vanishes because $D_xG$ contains $D_xA$. Use this relation successively.

1. At rank at least four, choose $x,y$ with $A_{xy}=1$. Vanishing of $G$ on $(x,y,z,w)$ for $z,w\in K_x$ would make $A\vert_{K_x}=0$, impossible.
2. At rank at least six a linear annihilator vanishes at every $x$ by the restriction identity and the first step.
3. At rank at least eight, a quadratic annihilator $u$ vanishes on all $A$-orthogonal pairs by the second step. Thus $u=0$ or $A$. If $AG=0$, differentiation gives $(D_xA)G=0$ since $A(D_xG)=(D_xA)A^2=0$. The second step gives $A=0$, a contradiction.
4. At rank at least ten, a cubic annihilator vanishes whenever its first argument is orthogonal to the others. If a triple has a pair $x,y$ with $A_{xy}=1$, replace the remaining vector $z$ by $z'=z+A_{zx}y+A_{zy}x$. This preserves the evaluation and makes $z'$ orthogonal to $x,y$. If no such pair exists the vanishing criterion already applies.
5. At rank at least twelve a quartic annihilator vanishes if one vector is orthogonal to the other three. Consider a tuple where $G=0$. If the first vector is orthogonal to the others we are done. Otherwise permute the tuple to have $A_{xy}=1$. The same replacement gives $A_{z'w}=A_{zw}+A_{zx}A_{yw}+A_{zy}A_{xw}=G(x,y,z,w)=0$. Thus the annihilator vanishes on the zero set of $G$. Binary collinearity gives zero or $G$. Since $G$ is nonzero and $G^2=0$, the kernel is exactly the line $FG$.

For dimensions 5 through 11, rank-nullity gives at least $\binom N4-\binom N8$ in the fourth kernel. Direct evaluation gives at least 5 through dimension seven and at least 69 from eight through eleven. In each even dimension $2m\ge12$ take a full-rank alternating form and apply the five steps. With symplectic pairs $P_i$ its Pfaffian is $\sum_{i<j}P_iP_j$. The source in dimension four is already a line, so the stated minimality starts at dimension five.

The [umbrella](../../../RhoFloor/Frontier/Track44.lean) introduces no further hypotheses. It assembles these results in their source order. The independent numerical examples in the [verifier](verify_track44.py) serve as checks and supply no Lean proof premises.
