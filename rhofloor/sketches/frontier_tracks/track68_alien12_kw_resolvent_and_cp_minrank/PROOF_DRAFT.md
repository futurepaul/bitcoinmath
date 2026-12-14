# Proof draft · Track 68

The theorem names below are in `RhoFloor.Track68`. We use $+$ for XOR on
$\mathbb F_2$. The circuit and Schur lemmas use signed differences over a
commutative ring, which also gives the identities over the dual numbers.

## 1. Circuit semantics and the two-copy resolvent

A `Port` evaluates a constant plus a dot product on inputs and a dot product
on AND results. `Net.Legal` requires the two ports at gate $i$ to have zero
coefficients for every $j\ge i$. The output is another port. Each affine
expression can be made using XORs and constants, and collapsing a network
of XORs into coefficients does not consume an AND. `Net.run` recursively
evaluates earlier wires. `run_fixed` and `unique` prove existence and
uniqueness of the simultaneous solution under legality.

Write the two wire coefficient matrices as $M,N$, the input matrices as
$\alpha,\beta$, and the output coefficients as $\ell,\gamma$. With
$A_i=a_i(x)$ and $B_i=b_i(y)$ evaluated on the corresponding solutions, set
$$
K=D_A N+D_B M,\quad L=I-K,\qquad
v_k=D_A\beta_{\bullet k}+D_B\alpha_{\bullet k}.
$$
For $w_i=a_ib_i$ the exact product difference gives
$$
L(w(x)-w(y))=\sum_k(x_k-y_k)v_k .
$$
`difference_system` uses no reduction by $x_i^2=x_i$. The compiled border is
$$
H_k=\begin{pmatrix}\ell_k&\gamma\\-v_k&L\end{pmatrix}.
$$
`schur` applies the block determinant identity when $\det L=1$, obtaining
$\det H_k=\ell_k+\gamma L^{-1}v_k$. Contracting against $x-y$ proves
`Net.cyclic` and `cyclic_kw`. These require actual fixed points and the unit
determinant hypothesis. They do not infer either from the mere presence of a cycle.
For legal networks `strictK` and `Strict.det` give the hypothesis. `depth` says
each nonzero edge of $K$ already occurs in one of the two port matrices.
This preserves the AND dependency schedule. It says nothing about the time
required by a generic algorithm for evaluating an arbitrary determinant.

## 2. Rank, formulas and span programs

For a single-use network every wire has at most one destination among both
input ports of all later gates and the output. Input coordinates may repeat.
Let $u=\gamma L^{-1}$. In reverse order, `back_paths` expresses each $u_i$
as a constant or a parent's coefficient multiplied by exactly one of $A_j,B_j$.
Consequently $u_i(A,B)=u_i(A,1)u_i(1,B)$. Each $u_i(A,1)$ is in the span of
$$
1,\quad u_j(A,1)A_j\quad(0\le j<t).
$$
This follows by reverse induction. A $B$-edge retains the parent's left
factor and an $A$-edge uses one of the displayed generators. The outputs
$\ell_k+u v_k$ all lie in this same span as functions of $x$, proving
`formula_rank`. `formula_total` builds separate chains of literal products
for all minterms, then XORs the selected chains. Zero inputs require only
a constant port.

For any tuple of stacked rank $r$, `rank_factor` chooses a basis of its
column space to write $\Psi_k(x,y)=\sum_i U_{xi}V_{i,(k,y)}$.
The target is the all-ones vector indexed by $y$ with $f(y)=0$.
Row $(k,i,b)$, available if $x_k=b$, has entry $(b+y_k)V_{i,(k,y)}$.
On a positive input, coefficient $U_{xi}$ on the available rows gives the
target by the KW equation. On a negative input every available row vanishes
at column $y=x$. This proves `span_compilation`, including constant functions.

Conversely take accepting coefficients $c_x$ supported on available rows and
a linear functional $d_x$ annihilating those rows on rejection. Extend each
by zero to the opposite case. Then $c_x S=f(x)\mathbf1$ and
$d_x(\mathbf1)=1+f(x)$. For coordinate $k$ sum $c_x(i)d_y(S_i)$ over all
rows querying $k$. Multiplication by $x_k+y_k$ preserves each term because
a nonzero term has opposite literal values. The contraction therefore gives
$f(x)(1+f(y))$. Add its transpose to obtain a KW tuple with at most two
left factors per row. This is `Program.span_converse`.

## 3. The two walls and affine entries

Set $D=f(x)+f(y)$, $e_i=1+x_i+y_i$ and $H_k=D\prod_{j<k}e_j$.
For distinct inputs only the first differing coordinate contributes to the
contraction. Equal inputs give zero. For the general size-$n+1$ border,
order $n$ nodes by reverse distance from the output. Give the top node
output coefficient $D$, let the successive edge weights be $e_0,e_1,\ldots$,
and inject the unit vector at distance $k$. `Chain.solve` gives $H_k$ at readout.

For the shared diagonal model use $2n-1$ nodes and scalar weights
$D,e_0,1,e_1,1,\ldots,e_{n-2},1$ in that order. Both fixed wire matrices
are the unit shift. Both input selectors inject at distance $2k$.
Split each scalar weight into its $x$ and $y$ parts as in `scaleA` and
`scaleB`. The output coefficient is one, and the selected weight multiplies
the product of earlier weights. `state_step` proves the resulting product
equals $H_k$. For $n=1$ the sole node has weight $D$. At $n=0$ there are no
coordinates and `DiagonalSize` assigns the empty family cost zero. The
positive-input construction uses exactly the asserted size. These witnesses
place $f$ itself inside a free label, explaining why one-copy coupling matters.

For $\mathrm{IP}(a,b)=a\cdot b$, the two halves of the tuple are $b(x)$ and
$a(y)$. These are affine determinants of size one. For any implementing
circuit the $2t$ input coefficient rows at its AND ports define a linear map.
Any kernel direction $d$ fixes all wires under every translation by $d$,
so the output difference is constant. For inner product the polar pairing
is nondegenerate, forcing $d=0$. Cardinality gives $2m\le 2t$ and $m$
parallel products suffice. Thus the affine-entry size is strictly smaller
than MC for $m\ge2$.

## 4. Stabilizers and the obstruction

For a separating ordered pair $z$, its stabilizer preserves the differing
coordinates. Any invariant tuple is constant on each stabilizer orbit.
The KW sum on $z$ is one, so at least one contributing orbit must have odd
cardinality. `necessary` groups the sum by the orbit itself. Conversely, on
a representative of each pair orbit choose the indicator of one odd orbit,
or zero on nonseparating pairs. `transports` chooses transformations to a
common representative. Stabilizer invariance makes the transported vector
independent of those choices. This gives `orbit_criterion`.

For the right pullback action and a witness $P$, the differences
$c_g=P^g-P$ are homogeneous and $c_{gh}=c_g^h+c_h$.
A homogeneous $Q$ with $c_g=Q^g-Q$ exists precisely when $P-Q$ can be made
fixed. `obstruction` expresses vanishing in these explicit cocycle and
coboundary terms. For symmetric AND take all ones and change two coordinates
to zero. Swapping those coordinates forces equal contributions whose sum
vanishes. For any odd-order group, summing the translates of a witness
preserves its contraction and gives a fixed tuple.

## 5. Coupled split ranks

For a primitive additive character $\chi$ of $\mathbb Z/m$ in a characteristic-two
splitting field define
$$
E_a u(x)=\sum_g\chi(ag)u(gx).
$$
Multiplication by $m$ is the identity in the field. Character orthogonality
gives $\sum_a E_a=I$ and $E_aE_b=[a=b]E_b$. Applying these projectors to the
columns of the stack gives `block`. For a fixed tuple the stack intertwines
row and column rotations, so these are its split character images. We take
the maximum rank over **all** frequencies, including zero, and then minimize
over a single binary invariant tuple. `coupled_attained` supplies an optimizer.
This formulation also handles composite odd orders and several Frobenius
orbits of characters.

Scalar extension preserves rank by a rank factorization and a compression
to an identity matrix of the original rank. The character sum reconstructs
the stack, giving $r\le mR$. For the converse, average a rank-$r$ optimizer.
For each term $u(x)v(j)$ the $a$-projected average factors as
$$
\left(\sum_g\chi(ag)u(gx)\right)
\left(\sum_h\chi(-ah)v(hj)\right).
$$
This follows by shifting the row summation by the column rotation.
Each summand costs at most one rank in each character. The same average
works simultaneously for all frequencies. This proves `zero_loss`.

## 6. Why the proposed decoupled bound fails

The Stage 1 proof assumes that for every nonfixed $y$ the orbit indicators
multiplied by $x_k+y_k$ span any orbitwise target. This fails if $y$ belongs
to the affine hull of another orbit. For example, with five bits the orbit
of $00011$ contains $00110,11000,10001$. Their XOR is $01111$, a nonfixed
point in a different orbit. The sum of the three differences from $01111$
is zero, so a linear functional cannot take value one on all three.

Failure of that argument alone would leave the bound open. The next steps
prove its negation, in `regular_counterexample`, without restricting the
trivial block at any stage.

1. **A full basis on many orbits.** Work at an odd prime $p$ with $2$ primitive
   modulo $p$. For a nonconstant odd-weight word $x$, form $M_x$ with the
   $p$ rotations of $x$ as columns. If $M_xv=0$ then
   $\sum_i x_i v(k-i)=0$ for all $k$. Squaring the convolution operator
   cancels off-diagonal terms in pairs, so the same relation holds with
   $v(k-ai)$ for every $a=2^d$, hence for all nonzero $a$. Choose $j$ with
   $x_j=0$. Sum $\sum_i x_i v(k+a(j-i))$ over all $a$. Only the $a=0$
   summand can survive and it equals $v(k)$. Summing over $i$ first gives
   $\sum_l v(l)$ because every contributing $j-i$ is invertible and $x$
   has odd weight. Thus $v$ is constant, hence zero. This proves
   `rotations_bijective`. The order calculation for 101 uses $100=2^2 5^2$
   and the two proper prime-divisor tests.
2. **Remove the trivial part.** From any candidate subtract its row-rotation
   sum. The residual $R$ has zero trivial block and unchanged nonzero blocks.
   If all nonzero blocks had rank at most two, `residual_rank` gives binary
   rank at most $r=2p$. Write $R_k(x,y)=\sum_a U(x,a)V(a,k,y)$, padding if needed.
3. **Interpolation cancels the free columns.** Let $x,y$ range over the
   nonconstant odd words and put $w=M_x^{-1}y$. Then $\sum_g w_g=1$ and
   $\sum_g w_g gx=y$. Weight the KW equations at $(gx,y)$ by $w_g$ and sum.
   Every row-invariant column disappears. The residual alone satisfies
   $$
   \sum_g w_g\sum_k ((gx)_k+y_k)R_k(gx,y)=f(x)+f(y).
   $$
   At $x=y$ the weight vector selects the identity rotation, so the left
   side vanishes for *arbitrary* replacement coefficients $z_{ak}$ in place
   of $V(a,k,y)$.
4. **Encode the tests.** Add $f(x)$ to the left side and expand
   $w_g=\sum_l (M_x^{-1})_{gl}y_l$. The result is a matrix $A$ indexed by
   sample rows $x$ applied to a vector depending only on $y,z$. The vector
   includes one constant and the two entries $y_l z_{ak}$ and
   $y_l z_{ak}y_k$ per $(g,l,k,a)$. Thus its width is $D=1+2p^3r$.
   There exists $z$ giving zero in every row exactly when $f(y)=0$.
   For sufficiency use $V$ and for necessity inspect row $y$.
   A projection with kernel $\ker A$ replaces $A$ by a $D\times D$ binary
   matrix. The recognition test uses at most $D^2$ bits, independently of
   the original trivial rank.
5. **Count.** Every word is either an odd word or its complement. Apart
   from the constant odd word, the odd words lie on the sampled necklaces.
   Their number of necklaces is at least $(2^{p-1}-1)/p$. Each necklace
   can receive a freely chosen bit, producing invariant functions distinguishable
   by the recognition test. `code_count` would force this many bits to fit
   in $D^2$. At $p=101$ the lower bound is
   $12\,550\,996\,041\,863\,657\,440\,561\,417\,875$, whereas
   $D^2=173\,257\,073\,732\,976\,025$. This contradiction proves existence
   of a counterexample. The proof even allows a noninvariant starting tuple.

## 7. Dual numbers and the formula anomaly

The arithmetic uses `DualNumber (ZMod 2)`. At the formal input
$x+\varepsilon e_k$, the wire slopes solve $L(x,x)z=v_k(x,x)$.
The output slope is exactly the Schur readout, proving `diagonal`.
Write $F(T)=C(x+Te_k)$ over the polynomial ring. Both zero and one are roots
of $F(T)-F(0)-T(F(1)-F(0))$. Divide by the monic polynomial $T(T-1)$ and
evaluate the quotient at zero. Substitution of $\varepsilon$ and the pinned
Hamming-neighbor equation give `ghost_jump`.

For arbitrary legal dual-valued parameters, the signed contraction continues
to hold over the dual ring. `product_rule` expands its determinant variation
one column at a time. Cramer's identity identifies the column sum with
$\operatorname{Tr}(\operatorname{adj}(A)\delta A)$ without any invertibility
assumption on the border. Taking the second component yields `trace_tangent`.

For a perturbation confined to one port, propagate activity along nonzero
base wires. The two ports of the same gate cannot both be reached. Indeed,
the single-use graph has at most one successor at each step and indices
increase strictly. A varying wire coefficient at the source reads only
earlier, unaffected gates. The map $a+\varepsilon b\mapsto a+b$ is
multiplicative whenever one factor has zero second component. Apply this
fact to the value recurrence and the two-copy forward recurrence together.
The result is the Boolean evaluation with the parameter toggled. Subtracting
the base evaluation gives `zero_anomaly`. This concerns parameter flips,
not input flips, which may still have nonzero ghost quotients.
