# Track 83 proof guide

[BRIEF.md](BRIEF.md) gives the exact quantified statements. Module names
below omit the common `RhoFloor.Frontier.Track83` prefix. All avoidance
statements use `Track73.Avoid`, including the bit printers in `NC03`. In
the avoidance argument $d=m+1$ is always positive.

## 1. Rational gate matrices

For `ShapeAt k` with $k\ge2$, write $g=(x_p\oplus b)\oplus\bigwedge L$,
where the $k-1$ literals in $L$ can repeat or use the pin. Put
$\sigma(b)=(-1)^b$ and $z=(1,(\sigma(x_i))_i)$. The witnesses in `Factor` are

$$
v=(k-2)e_\varnothing+\sum_{(i,s)\in L}\sigma(s)e_i,\qquad
w=\sigma(b)e_p,\qquad
E=(wv^\top+vw^\top)/2,\qquad
B=a ww^\top/2+vv^\top/(2a).
$$

For $a>0$, the two squares $(a w^\top x-v^\top y)^2$ and
$(a w^\top y-v^\top x)^2$ give $2x^\top E y\le x^\top Bx+y^\top By$.
Together with symmetry and $B\succeq0$ this is `Track73.Major`.
`rank_bounds` factors both matrices through two columns. Rank can drop on
repeated wires. Since $v^\top z$ is twice the number of false literals
minus one, the sign of the conjunction converts it to its absolute value.
Thus, with $T=2k-3$,

$$
1\le t=\sigma(g)z^\top E z\le T,\qquad
z^\top Bz=B_a(t)=a/2+t^2/(2a).
$$

The endpoint chord gives $(u+c)B_a(t)-t\le F(c)$ for $u+c\ge0$,
where $F(c)=\max_{j\in\{1,T\}}((u+c)B_a(j)-j)$.
For $\rho=\max(B_a(1),B_a(T)/T)$ the same argument gives $B_a(t)\le\rho t$.
Clearing denominators and using $(a^2-T)^2\ge0$ yields
$(T+1)^2\le4B_a(1)B_a(T)\le4T\rho^2$. Equality holds for $a^2=T$.
This is optimality within the one-scale endpoint bound. The rational
certificates work even when this equality has no rational solution.

## 2. Weighted inverse inequality

In `Woodbury`, take $S\succ0$, $D\succeq0$, `Major B E`,
$q=\operatorname{tr}(S^{-1}B)$, $0\le c<1$ and $(1-c^2)q\le c$.
Use $\phi(D,S)=\operatorname{tr}(DS^{-1})$ and write $S[x]=x^\top Sx$.
Track 73 gives $B[x]\le q S[x]$. Since $(1-c)q<1$, both
$R_\pm=S+cB\pm E$ are positive definite. Applying the majorization to
$(cx,y)$ and using $(1-c^2)B[y]\le cS[y]$ gives

$$2x^\top Ey\le cB[x]+S[y]+cB[y].$$

When $c=0$, $q=0$ and the same bound follows directly from majorization.
For a test vector $v$, take $p=R_-^{-1}v$, $n=R_+^{-1}v$,
$x=(p+n)/2$, $y=(p-n)/2$. Expanding the two energies gives

$$
v^\top x=\tfrac12(R_-[p]+R_+[n])
  = S[x]+cB[x]+S[y]+cB[y]-2x^\top Ey \ge S[x].
$$

Now $v^\top x\le 2v^\top x-S[x]\le v^\top S^{-1}v$ by the variational
inequality. Track 73's `weighted_mono` gives
$\phi(D,R_-)+\phi(D,R_+)\le2\phi(D,S)$ for every PSD weight.
This proof uses rational operations throughout. For either update
$R=S+cB-sE$, $s^2=1$, we have $R[x]\le(1+(1+c)q)S[x]$.
Testing the variational inequality again and taking weight $B$ yields

$$\phi(B,R)\ge h(q,c)=\frac{q}{1+(1+c)q}.$$

## 3. The signing trace and avoidance

The unused matrices sum to $D+B$ immediately before processing $B$.
At every step `Schedule` uses the rational shift

$$
c=\frac{q+q^2}{1+q+q^2},\qquad
\frac{c}{1-c^2}-q=\frac{q^4}{1+2q+2q^2}\ge0.
$$

For $q\ge0$ we have $0\le c<1$. The selected sign minimizes the new
weighted trace, breaking ties in favor of $s=1$. Two weights are useful.

* With an arbitrary priority order use $D+B$. Subtract the charge for
  the removed matrix to get $\phi(D,R)+h(q,c)\le\phi(D+B,S)$.
* With minimum-leverage selection use $D$. The mean inequality directly
  gives $\phi(D,R)\le\phi(D,S)=\phi(D+B,S)-q$. This pays $q\ge h(q,c)$.
  This stronger step permits the rational shift even in the greedy proof.

`Run` records each removal, shift, tie rule and sign. `run_unique` is an
induction comparing two runs with the same initial data and priority rule.
`shrinking_schedule` constructs a run by induction on the unused set and
proves the two payment bounds, the final positivity and the cost bound.
For $S_0=u(\epsilon I+D_0)$ with $u,\epsilon>0$, `start_budget` bounds
$\phi(D_0,S_0)\le d/u$ by discarding the nonnegative regularizer trace.
The successive drops telescope to $\sum h(q_i,c_i)\le d/u$.
`trace_budget` also states this scalar implication for arbitrary shift
sequences satisfying the drops and endpoint conditions.

`Pricing` requires $p\ge0$, $g(0)=0$ and, for $n+1$ unused gates,

$$F(c)+g(n)\le g(n+1)+p\,\mathrm{payment}(q).$$

The greedy case may use $(n+1)q\le\phi(D+B,S)\le d/u$ since the minimum
is at most the mean. Hence $\sum F(c_i)\le g(N)+p\,d/u$.
`signed_avoid` takes explicit matrices, pointwise cost inequalities and
any priority selector that picks a member of every nonempty set.
Put $w=-(g(N)+p\,d/u)>0$ and $\epsilon=w/(du)$. If the signed target
were $G(x)$, the nonzero lift $z$ would have final energy bounded by
$u\epsilon d+\sum F(c_i)\le0$, contradicting positive definiteness.
`priced_avoid` selects the `Fits` witnesses. `apply_plan` uses the estimate
on exactly $Cd$ outputs and extends the missing string by projection.
The Lean development gives a deterministic rule conditional on the fixed
witnesses and priority function. It does not bound the growth of rational
numerators and denominators.

## 4. Exact pricing certificates

### Arbitrary order

For $D_q=1+q+q^2$ and $H_q=1+2q+3q^2+2q^3$ the charge is $qD_q/H_q$.
Multiply $-r+p h(q,c)-((u+c)B_a(t)-t)$ by $D_qH_q>0$.
The result is `polyCert`. For each endpoint $t=1,T$ the identities in
`SOS` expand it into nonnegative multiples of powers of $q$, squares,
and products of squares with nonnegative factors on $q\ge0$.
The verifier reconstructs every coefficient from those six identities.
Both sides have degree at most five, so verification at six distinct
rational points establishes each polynomial identity.

| $k$ | $a$ | $u$ | $p$ | $r$ | $C$ |
|---:|---:|---:|---:|---:|---:|
| 3 | 5/2 | 7/25 | 31/10 | 297/500 | 19 |
| 4 | 7/2 | 1/5 | 41/10 | 87/140 | 33 |
| 5 | 9/2 | 4/25 | 53/10 | 28/45 | 54 |

Taking $g(n)=-nr$, the required strict inequality is $p<Cru$ in each row.

### Convex filling and rational bins

`Karamata` proves strict convexity of $L(y)=F(y/(1-y))$ for rational
$y<1$. For each endpoint line the strict chord gap, after multiplication by
$(1-x)(1-y)(1-z)$, is $B_a(t)(y-x)(z-y)(z-x)>0$ for $x<y<z<1$.
Use the maximizing line at $y$. For caps $1>X\ge Y$ and feasible
$0\le x<X$, $0<y\le Y$, set $r=\min(X,x+y)$. Then $r\ge\max(x,y)$,
$0\le x+y-r\le Y$ and either the first bin fills or the second empties.
Two strict chords, or equality for a swap, give
$L(x)+L(y)\le L(r)+L(x+y-r)$. In `Fill`, `pull_head` applies this argument
through a whole tail, preserving the residual budget. `finite_karamata`
then bounds the sum for every feasible finite allocation by front filling
in decreasing cap order with the same total.

`continuous_domination` embeds a step with $n+1$ remaining in
$(n/d,(n+1)/d]$. At each rational $x$ in this cell,
$xq\le(n+1)q/d\le P/d\le1/u$. With integral block endpoints $s,r$,
the steps with $n\ge sd$ and $n\ge rd$ thus satisfy $sq\le1/u$ and
$rq\le1/u$, respectively. This works for every integer $d\ge1$.

The Lean proof bounds the loss on each bin by a chord. Write $y=c/(1+c)$ and
$A(l)=(1+2l+2l^2)/(1+l)$. For a bin $0\le l\le q$, $c\le H$,
`bin_chord` and `price_bin` require only

$$F(0)\le b,\qquad F(H)\le b+p A(l)\frac{H}{1+H}.$$

Indeed $y=q/A(q)$ and $A(l)\le A(q)$ by cross multiplication.
The chord therefore gives $F(c)\le b+pq$. The right endpoint $H$ is
the tilt of the upper leverage cut, or $1$ in the unbounded bin.
`Bins` proves the following exhaustive partitions. Every row starts at
zero. Infinity denotes an unbounded final interval.

| $C$ | Block start | Upper leverage cuts | $b$ |
|---:|---:|---|---:|
| 12 | 0 | $2/5,7/5,\infty$ | $-7/12$ |
| 20 | 0 | $2/5,7/5,\infty$ | $-7/12$ |
| 9 | 0 | $1/3,2/3,25/27,\infty$ | $0$ |
| 9 | 1 | $1/3,2/3,25/27,17/10,25/9$ | $-9/20$ |
| 9 | 3 | $1/3,2/3,25/27$ | $-27/50$ |
| 16 | 0 | $1/3,2/3,20/27,3/2,\infty$ | $-1/4$ |
| 16 | 2 | $1/3,2/3,20/27,7/5,50/27$ | $-7/20$ |
| 16 | 5 | $1/3,2/3,20/27$ | $-1/2$ |

`Blocks` uses $g(n)=nb_0$ for a single block. For three blocks take

$$g(n)=nb_2+\min(n,rd)(b_1-b_2)+\min(n,sd)(b_0-b_1).$$

The increments are exactly the applicable constants, including the
boundary steps. The normalized margin is $g(Cd)/d+p/u$.

| $C$ | $T$ | $a$ | $u$ | $p$ | Margin |
|---:|---:|---:|---:|---:|---:|
| 12 | 3 | 2 | 1/3 | 2 | $-1$ |
| 20 | 5 | 14/5 | 13/50 | 5/2 | $-80/39$ |
| 9 | 3 | 9/5 | 9/25 | 7/5 | $-113/450$ |
| 16 | 5 | 11/4 | 27/100 | 17/10 | $-407/540$ |

The Python check also replays the blueprint's separate falling-cap
calculation. It rounds each root upward on a rational grid using the
integer discriminant and confirms the defining inequality. Decreasing
chord slopes bound a fractional final bin. Each budget cell uses the
upper spend and largest feasible remaining caps. The printed millionths
are ceilings of exact fractions. The Lean avoidance bounds depend only
on the rational partitions above.

## 5. From shapes to printers

`Families` certifies pointwise dominance of the shape-3 envelope by the
shape-4 envelope on $0\le c<1$ at matched $u$ using respective shape-3
scales $5/2,2,9/5$ for $C=33,20,16$. If at least $m+1$ outputs are UAC,
Track 73 solves that projection. Otherwise at least $Cd$ shaped outputs
remain at $N\ge m+Cd$. For `Mixed 3` take identical envelopes at $C=9$.
`Atlas` computes the four actual masks, transports NPN transforms along
wire maps, and checks both parity masks against Track 73's cut table.

For `Track66.NC03` and $m\ge1$, either the `Other` set contains $3m$
coordinates, where Track 60 applies, or its complement contains at least
$Cd$ when $N\ge(C+3)m+C-1$. Track 66's classification puts every remaining
gate in `Hard`. `hard_shape` transports that representation along inverse
Bool and bit conversions. When $m=0$ and $C\ge2$ the bound forces a positive
output count, which contradicts the required wiring. These cases give
the bounds for $C=19,12,9$.

## 6. Matrix randomization and splitting

Use $\mathbb F_2$ throughout. Move the last column of the Hessenberg matrix
to the front. This is a coordinate convention in `IK02`. It puts the
subdiagonal ones on the diagonal of the unit upper triangular block $U$.
The matrices are

$$
L=\begin{pmatrix}a&b\\c&U\end{pmatrix},\quad
R_1=\begin{pmatrix}1&r\\0&V\end{pmatrix},\quad
R_2=\begin{pmatrix}1&0\\t&I\end{pmatrix}.
$$

Here $a$ is one by one and $U,V$ have dimension $n=k-1$.
In $R_1LR_2$ the three free blocks are $VU,b+rU,Vc+VUt$.
Invertibility recovers $V,r,t$ successively. The domain and codomain
of this free map are the same finite type. Both masks have determinant
one. The Schur determinant formula determines the remaining corner from
these free blocks and the determinant, proving `ik02` including uniqueness.

`triangleEquiv` exposes each strict upper column as a vector of length
equal to its index. Thus the mask count is $\binom{k}{2}+k-1$.
In ordinary column order the formal census treats each upper literal as
a separate symbol. For $j<k-1$, $t=j-i$, the entry consists of the literal,
the fresh subdiagonal contribution and $t$ products from intermediate rows.
For the last column, $t=k-1-i$, there are $t$ quadratic products from the
left multiplication and $2t$ from multiplying earlier linear terms by the
right mask. Earlier quadratic terms yield $\binom t2$ cubic products.
There are two linear slots unless $i=0$, when only one remains.
`monomial_census` sums the two indexed counts to $\binom{k}{3}$ cubics
and $\binom{k}{3}+3\binom{k}{2}$ quadratics. In `Expansion`, `regular_entry` and
`last_entry` prove these expansions for the entries of the actual matrix
product. For ordinary row $i$, `slots` selects $i\le h<j$, with $h$ indexing
lower row $h+1$. Mapping these indices to natural numbers gives an interval
of length $j-i$. At $j=n$ the number of nested product slots is
$\sum_{i\le h<n}(h-i)=\binom{n-i}2$, by `last_slot_count`.
These are counts of syntactic product positions before simplification.
The independent Python symbolic expansion checks the counts after
cancellation for distinct variables at sizes 2 through 16. Specializing
the symbols to constants or shared inputs may cancel terms.

For $M$ products and $l$ linear literals, the slot inequality for a tree
with $X$ ternary XOR nodes and $M+X\ge1$ is
$2(M+X-1)+l\le M+3X$, equivalent to $X\ge M+l-2$ with natural subtraction.
`splits` counts $M+X-1$ masks at the lower endpoint, truncated at zero.
Diagonal entries with two linear literals use zero masks and one output.

For $M=h+1$ products and two linear literals, `pathCode` uses one product
$a$, $h$ products $t_i$ and the XOR $b$ of the two literals. Its outputs are

$$a+v_0,\quad t_i+w_i,\quad v_{i+1}-v_i-w_i,\quad b-v_h.$$

The first three groups recover all masks by forward substitution. Their
parity with the last bit is $a+\sum t_i+b$. With just one literal $b$,
`topCode` fixes $v_h=b$ and drops the zero last bit. `path_fiber` and
`top_fiber` prove unique masks exactly on the indicated parity fiber.
`entry_masks` counts the domains and codomains. For $k\ge2$, `aik_count`,
`aik_cubic` and `aik_outputs` give, for this indexed construction,

$$R=4\binom{k}{3}+6\binom{k}{2}+k-2,\quad
3R=2k^3+3k^2-2k-6,\quad O=R+1.$$

This counts the specified split. The slot lower bound concerns connected
mask trees with those slots. No optimality over general encodings is used.

For $0<s<L$, $r_i\ge R>0$, $m=s+\sum r_i$ and $N=\sum(r_i+1)$,
summing the lower bounds proves $N=m+(L-s)$ and $NR<(R+1)m$.
For $s=0$ with every $r_i=R$, equality occurs. `support_bound` requires
a surjection from the disclosed bit and $R$ uniform-mask coordinates
onto $O$ output coordinates, which forces $O\le R+1$ by counting.

For a UV dot product of length $r=h+2\ge2$ use products at both path ends.
`uv_local` shows that only the `0x03fc` and `0x3cc3` tables with signed
wiring are needed. There are $2r-3$ masks and $2r-2$ outputs per entry.
With $n=4r$ this gives $2m=n^2(n-5)$ and $2(N-m)=n^2$.
The inequalities $m^2\le2(N-m)^3$ and $(N-m)^3\le4m^2$ are the finite
form of the claimed order of growth.

## 7. Goldreich projections

For arbitrary length-$M$ vectors write $P=a+b+c+de$ coordinatewise.
`Goldreich` uses $(de+r,a+b+c-r)$ or $(de+r,a-r+s,b+c-s)$.
Summing decodes $P$. For a target on that fiber the first coordinate
fixes $r$, and the last fixes $s$ in the second scheme. This proves
uniqueness. The first block alone is onto by choice of $r$. In the
two-mask scheme the last two blocks together are onto by solving for
$s$ then $r$. The one-mask parity block is onto by direct subtraction.
All these statements hold with the input fixed. `p5_reduction` therefore
decodes any missing target to a missing original vector, for any input
type and any five vector-valued functions.

`p5_local` identifies the actual table on every bit with the indicated
signed inputs. When the five columns are wire selections the two
libraries are respectively `0x03fc` with `0x6996` and `0x03fc` with
`0x3cc3`. For seed length $s$ the exact deficits $2m-N=2s$ and
$3m-2N=3s$ give the stated limiting ratios when $s/M$ tends to zero.
The statements concern the images and fibers. They do not assume that
any generator is secure.

## 8. Parity witnesses and the scope of repetition

`Walsh` takes absolute expectation under the uniform input cube.
A `Cylinder k` is the event of matching a fixed pattern on $k$ distinct
coordinates. Its mass fraction is $2^{-k}$ by counting the free bits.
Two compatible order-two cylinders overlap on a cylinder of order at
most four. If a common pin cancels, output signs contribute a constant
of magnitude one and the remaining signed expectation is

$$1-2\Pr(f)-2\Pr(g)+4\Pr(f\land g).$$

* For order three and $N>m$, two pins agree. Dropping the intersection
  gives at least $1/2$. The three tail coordinates must be distinct.
* For order two and $N>3m$, four pins agree. A compatible pair gives
  at least $1/4$. Otherwise four disjoint quarter-mass events cover the
  cube, forcing constant parity and absolute bias one. Output flips can
  change the parity value. `gadget_uniform` counts exactly two preimages
  for every target on three gates sharing one pin and four input bits.
  This prevents lowering four to three in this local argument. It says
  nothing about uniformity of an expanded output string.
* `forest_collision` contracts a two-pin edge, removing one edge and
  one vertex and preserving the strict count inequality. A loop closes
  a cycle. With no edges left, two tags share a pin. Lifting a contracted
  character either leaves it identically one or requires the contracted
  edge, since it equals one on the equal-coordinate subspace. The result
  contains zero or two tags. Python independently constructs such paths
  by breadth-first search. The Lean statement is existential.

`normalize` handles any nonempty signed tail. Contradictory literals give
the empty event. A satisfiable tail collapses to a cylinder on its distinct
wires. One wire becomes a signed XOR edge, possibly a loop. At least three
wires give mass at most $1/8$. Two wires require satisfaction by the shared
assignment $v$ in `repeated_mixture`. For any two tags either their masses
sum to at most $3/8$, or they have a common witness and overlap by at least
$1/16$. Thus `forest_tag` gives bias at least $1/4$ when $N>m$.

The extra premise matters for the proposed selection rule. With input
$(p,a,b,c)$, take outputs

$$p\oplus ab,\quad p\oplus(\neg a)(\neg a)c,\quad
a\oplus bc,\quad b\oplus ac,\quad c\oplus ab.$$

The sole repeated pin is $p$. Its two tail events are disjoint quarters.
`repeated_pair_fails` proves zero bias for that pair. This example rules out
the unrestricted two-tag argument. Other subsets can have large bias.

## 9. Finite obstructions

`merge_test` distinguishes a fixed false factor, which fixes the pin, from
a fixed true factor, which leaves an XOR equation with both projections
onto. A fixed pin forces both factors true when it differs from the target.
When pin and target agree the equation only excludes the all-true pair.
`collapse_test` proves monotonicity exactly when both factor flips equal
the target. Kernel evaluation gives all eight triangle targets and exactly
two missing alternating targets on the four-cycle. `cancellation` proves
the alternating rational identity. Finally, `positive_rank_floor` assumes
$PQ-D\succ0$ and $D\succeq0$ on the chosen space. Then $PQ$ is invertible
and its rank cannot exceed the intermediate dimension. The conclusion
requires this strict domination. No empirical phase transition is asserted.
