# Track 114 · Proof draft

## Setting and provenance

A product is an AND of two affine forms in raw inputs and earlier
product values. Addition is over the binary field unless a count, probability,
integer penalty or exponent is involved. The readout is affine. In the paired
problem the two copies have the same homogeneous operand rows, possibly
different constant bits and independent readouts. A common input translation
is one way to produce such a pair. The cyclic problem counts solutions of
simultaneous product equations and need not have a unique trace.

The frozen [24A report](../../blueprints/seam_24a_paired_mc_past_1p5n_and_low_corr_pcp/SEAM_REPORT.md)
is the source for the algorithms and the complexity inputs. Its line 20
refers to Seam 23A at immutable commit
`94e1aeb17ceae27ab34c35e030a48248b15fd878`.
The relative link resolves on `main` at the integrated Track 110 revision
`27a5a1a1554af9abe94df553a0796defffb8734f`.
Both revisions have the same report digest
`55da1f858929f8ecc367fe1db6ed0ef1aef559c1029db0b953b1bd52d38bd154`.
This worktree branches earlier. The finite Walsh, rank, trace, reverse,
filtration, routing and simulation lemmas adapt the corresponding Track 110
sources to this base. In particular the costs, reverse potential and paired
scheduler below use the 24A parameters.

## 1. Fourier passes

Write a sign as $\chi(u)=(-1)^u$. A one-bit count is half the difference
between the domain cardinality and the sign sum. In a product graph there
are four accepted points in the eight-point cube. Summing a character with
indices $(l,a,b)$ on those four points gives $2F$, where $F=2[a=b=0]$
at $l=0$ and $F=\chi(ab)$ at $l=1$. Division by eight gives $F/4$.
The tensor expansion followed by character orthogonality gives
$4^s S=2^v\sum_t [L+\mathrm{rows}(t)=0]\mathrm{amplitude}(t)$.
Clearing the denominator works also for $v<2s$. The affine frequency
system has nullity $3s-D$ when consistent. All multiplicities refer to
seeds, including repeated images.

The two-variable elimination rule sums $\chi(xy+xu+yv+w)$ to
$2\chi(w+uv)$. A single isolated variable gives twice a linear test.
For five weights $w_j(0)=j,w_j(1)=1$, complete by parity to six bits,
and let $Q$ be their second elementary symmetric function.
`merged_exceptions` checks the two signed terms and the all-equal
correction of `correction` for every input at both $j=2$ and $j=3$.
Three descendants each remove four weights. The terminal exponent is at
most $\min(k,m\log_2(3)/4)$, with bounded work for up to four of each kind.

For $a=11451/20000$, $b=3388/20000$, $x=8371/20000$, the binary
branch pays $2a+b,a+b$. At rank three pay $2x+a+b,x+b$. The price
$xk+(a-x)(m+h)+bm$ covers both forced moves and transfers of a quadratic
term. Low-rank graph images give unary or binary weights with signs
linear on their support. The inverse tables have common denominator two.
The joint nullspace of the $2h$ phase operands lies in the polar radical.
A nonzero transformed frequency has prescribed restriction there, or a
translation pairs opposite signs. Rank-nullity bounds its free dimension
by $d-t+2h$ when the $d$ arguments have joint rank $t$. The least of
the original, image and transformed dimensions is at most $\min(k,m+h)$
since $d\le2m$. Thus the binary bill $aK+bm$ fits. Substituting the initial
dimension proves (1), $(31581s-8371D)/20000$. On a trace $D=s+r$.
The raw phase either cancels within fibers or permits image enumeration.
Crossing the resulting line with $r$ gives $23210s/28371$.

For cycles a rank-three primal split loses two dimensions and one
equation in each child. Enumerating all 51 affine images of a triple
leaves only affine tests and forbidden pairs. At joint pair rank $d$,
branching has Fibonacci drops one and two. Orthogonality instead leaves
$2t-d$ multiplier bits. The envelope (2) is
$\min(2777d/4000,2t-d)$, with crossing $8000t/6777$.
It fits $(1101d+2798t)/5000$ because $(2777/4000)(1+2\cdot1101/5000)\le1$.
Kraft's inequality pays for all terminal paths. At $D/s=399/250$ the
two bills are $0.9110392$ and $0.9110442$, each at most $18221/20000$.
`rounding`, `powers` and `Splits` use denominator $10^9$ and upper
numerators $672427206,748176212,618030525$ with lower neighbors one less.

For retuning evaluate at $39/25$. The Fibonacci constraint forces slope
above $0.69$. Interpolation between $d=200/169$ and $d=2$ puts the
primal line above $0.90$. For the dual, divide each child's discount by
its chosen probability and apply weighted AM–GM. The weighted costs
$b+7a/5$ and $b+4x/3+a/3$ dominate the entropies at $2/5$ and $1/3$.
Their strict lower estimates $0.97$ and $0.918$ follow by powering.
Weights $89/140,33/100$ leave at most $a+b+11x/25$ on the left and
more than $0.90$ on the right. This obstruction concerns the two budgets.

## 2. Keeping common characters symbolic

For (3) add the same $R^\top h$ to both readout masks, add $h\cdot w$
to the phase and divide by $2^g$. The strict triangle determines the
reverse masks uniquely. With $p=u+v$ the common term cancels from
$t=c^0+c^1+E^\top p$. The test is $p_i=t_i A_i+\alpha_i\lambda^1_i$.
If $\alpha_i=1$ propagate $p_i(A_i+1)$ by idempotence. Otherwise the
corresponding second row and flip are zero and no propagation is needed.
The transpose identity cancels all interior terms and leaves
$\sum_i(p_iB_i+v_i\beta_i)$ in addition to the raw phase.

Replace each $A_i$ by a distinct bit. A forced step preserves the fiber,
a fork halves it. At level $j$ the dimension in the processed bits and
characters is $g+F$. Changing the $U$ coordinates with $t_i=p_i=0$
preserves both the tests and updates. The injection `common_free` gives
$U\le g+F$. For $\phi=161804/100000$, $\rho=\phi/2$, the potential is
$\rho^{-z}\phi^{F-U}$. Relative mass is two at a nonzero $t$, at most
$\phi/\rho$ on a forced zero and $(1+1/\phi)/\rho$ on a branching zero.
Induction and $\phi<2^{2777/4000}$ give (4) with $\sigma=1223/4000$.

The two estimates at the zero cutoff require separate certificates.
The older $\rho^7<(47628/100000)^2$ handles the Hölder moment.
For small-zero enumeration $a_0\sigma=8561/8000$ and `small_zero_powers`
also proves

$$2^{8561}\,47628^{8000}>100000^{8000}.$$

Therefore $2^{-a_0\sigma}<47628/100000$. Combining with
$147628^{500}<2^{281}100000^{500}$ proves
$\log_2(1+2^{-a_0\sigma})\le281/500=L_0$. This supplies the extra
certificate required at line 163 of the frozen report.

On $r$ independent coordinates the fiber multiplicity is $2^{m-r}$.
Hölder with weights $7/9,2/9$ gives (5), or
$m+7b_0g/9-73r/750$ with $b_0=2777/4000$. For $2r+g\le m$ put
$X=m+b_0g$, $Y=r+g+rL_0$, $M=\lceil(X-Y)/((9/2)\sigma)\rceil$.
Then $X\ge Y$. For fewer than $M$ zeros, even rejected pivot patterns
are covered by the binomial bound in `rare_patterns`. Enumerate $h$
and one reverse row-space guess. For at least $M$ zeros keep a prefix
only if it can reach the cutoff. The two exponents are
$Y+(7/2)\sigma M$ and $X-\sigma M$. Rounding costs at most
$(7/2)\sigma$. The meeting at $2r=m-g$ gives
$1427m/1500+21191g/36000$ and $21191/36000<589/1000$.
The decreasing estimate also covers $g>m$ directly.

For the relaxation use $r=10t,m=2r$ and a lower-left identity block,
with the other half of the mask fixed to ones. Each of
$\binom{10t}{3t}$ pivot patterns permits $2^{10t}$ free masks.
`mask_relaxation` verifies the moment and a lower exponent $1881/2000$
up to a polynomial factor. These are abstract masks. Feasibility of
that population in a true scan is outside the claim. Two direct copies
of (1) on the shared raw space bill at least $1.4839m$.

## 3. Paired histories and sharpness

The reference process appends a fair difference at an active gate
and zero at an inactive one. Expose a new row only outside
$W=\mathrm{span}(R,\{e_i:i\in I\})$. Swap or shear the operands first
if a quotient relation permits a known row. A fresh question bisects
the conditioned flat by translation in the coannihilator. Earlier rows
vanish at the new inactive coordinate, so every inactive unit adds one
rank. At a leaf there are $s-u-f$ free differences and the path
probability is $2^{-f}$. This reference law need not assign positive
actual input mass to every path.

At a fixed difference, `cell_exact` equates the affine active tests and
the retained inactive product with the original pair of equations. This
gives (6), $H=s-f-\delta u$, $\delta=1779/20000$.
For the other counter write each required row as a linear combination
of fresh rows and earlier inactive units. Under
$Rz^0=y$, $R(z^0+z^1)=w$ and equality on inactive coordinates,
`both_sides` reconstructs both values. The identity holds for entire
rows, allowing later entries to cancel. At each inactive gate guess
the first operand and substitute its product with the second. At active
gates keep the full second operand. `pinned_bijection` sums over both
traces, the common values and all pins. It eliminates exactly one value
of each guess for a genuine pair, for an arbitrary signed readout.
The joint character identity clears the factor $2^{2f}$ from the two
families in (7). There is no division by the number of possible $y$.
The first family costs $f$ and the second is folded into the reverse
scan. This gives (8), $L=u+(1-\epsilon)(s-u)+(1+\nu)f$, including all
inactive pins, with $\epsilon=73/1500$ and $\nu=589/1000$.

Dispatch separately at each leaf. Interpolating its cheaper bill gives
(9) with $B=2^{(2+\nu)t}$, $Z=2^{-\delta+(\delta+\epsilon)t}$.
At $t=557/100000$ the powered upper brackets are
$B<2^{61/4230}<10100459/10^7$ and
$Z<2^{-50/567}<9407066/10^7$. Rank one costs $B(1+Z)/2$ or one.
Rank two costs $B/2+B^2(1+Z)/4$. The upper rational rank-two
substitution leaves exactly $6727408380564027/2000000000000000000000$.
The induction `schedule` bounds the whole tree by
$2^{(1-t\epsilon)s}$. This proves (10) with exponent
$149959339/150000000$, a saving about $1.279$ times $446607/2106926607$.

At $558/100000$ the lower brackets are $2^{9/623}>1010063/10^6$
and $2^{-147/1667}>940707/10^6$. Continuity and strict monotonicity
give a unique intervening root. The rank-one inequality holds there.
Each checkpoint first tests one fresh row and, upon failure, a second.
The three increments $(1,0),(2,0),(2,1)$ have probabilities
$1/2,1/4,1/4$. With $q$ independent checkpoints every pattern occurs
by toggling one common first operand against $2q$ distinct raw bits.

The [frozen probe](../../blueprints/seam_24a_paired_mc_past_1p5n_and_low_corr_pcp/probe_seam24a.py)
at lines 1227–1237 uses one raw bit and the repeated pair `(2, 2)`.
That is a formal exposure-frequency experiment. Only two source strings
are realized there. Lines 1250–1256 instead use distinct second operands
and a common first operand fixed at zero and flipped to one. Those are
the two sections of a single shared translated raw bit. The independent
verifier checks both sections with that bit actually present, as well as
the formal transcript fibers of the repeated-source construction.

The proof of `sharp_history_clock` chooses the padding after the type.
For $i$ late checkpoints and $j$ inactive ones the multiplicity is
$\binom qi\binom ij$. The root makes the tilted masses sum to one.
Some type has mass at least $1/(q+1)^2$. Set $s$ by rounding up
$((2+\nu)(q+i)+(\epsilon+\delta)j)/\epsilon$. This leaves room for
$3q$ gates and $H-1\le L\le H$. The contribution of this type alone
is at least $2^{(1-t\epsilon)s}/(2(q+1)^2)$. Pascal summation identifies
the type formula with the actual checkpoint tree. This proves sharpness
for the sum over histories of the cheaper of the two specified budgets,
$\sum_h 2^{\min(H_h,L_h)}$, along an unbounded sequence.

## 4. Transfer and its hypotheses

The integer clause charge $uv-2uz-2vz+3z+zw$ dominates $uvw$ and
is exact for $z=uv$. The signed XOR expansion is checked on the whole
four-bit cube. Charge disagreements on paths of single-coordinate
overwrites. Conditional on the old and new source bits each transition
is a translation. Every violated clause on the common proof table costs
one unless a path has already paid. Honest continuations give zero.

The simulation uses Williams Theorems 2.1–2.2 and the Ben-Sasson–Viola
AC0 PCP as specified in the frozen report. Assume the resulting
hierarchy separation, the padded score gap and canonical word in
$\mathbf E^{\mathbf{NP}}$, and inclusion of the fixed-gap score
simulation in the forbidden time class. A single guessed description
is used throughout. `unary_gap` reserves the binary ceiling
$\lceil\log_2 m\rceil$ in the exponent. Rational enlargement then
excludes eventual $\mathrm{MC}(\lfloor cN\rfloor)$ containment for
every real $0\le c<150000000/149959339$. The unrestricted structural
$3N/2-O(\log N)$ result in $\mathbf P$ attributed to Braulov et al.
in the report is stronger. The two routes use different inputs.

## 5–6. Pinning and product uses

At two points either one operand agrees or their sum agrees. Pin that
affine form, losing at most one dimension. On a prescribed flat the
product of two affine forms has degree at most one exactly when their
joint linear rank is at most one. At rank two independent directions
give a nonconstant first derivative. At smaller rank a constant
combination can be pinned through the whole flat. A collision of the
suffix map therefore gives a constant derivative after the prefix has
been made affine. The derivative disperser rules it out. Counting
distinct suffix images yields $2j\ge N+d$ for formal row deficit $d$.
For a quadratic suffix the derivative is affine. One further pin
preserves the direction and makes it constant.

For a quadratic prefix witness use $k-1$ dimensional projected flats.
A nonzero quadratic pivot determines all but two components of a
linear multiplier from the cubic coefficients. Each nonzero wedge
has at most six representations by ordered pairs, by recording its
two pivot rows. Zero wedges occur for zero or equal rows. The two
nonlinear orders and the affine cases cost at most $16/2^{k-1}$.
Forcing the preceding product coefficient costs a factor two. At most
$k$ exceptional steps need be skipped. A union over locations and
charts gives (11), $2^{(k+1)N+t-(k-6)(t-k)}$. The explicit cut in
`cut_size` makes the exponent negative. `prefix_asymptotic` states
the leading bound in arbitrary slack units. Ignoring one coordinate
costs at most one dimension. Reinserting it via $x_0+z_t$ followed
by the other raw coordinates gives an injective suffix at the cut.
Earlier cuts expose the raw coordinates themselves. Later cuts
inherit failure of the prefix condition. This is a barrier for the
specified whole-map witness and fixed program order.

To separate planes reserve zero, the coordinate vectors and the
first two coordinates' sum. With $\ell=3+\lfloor\log_2(4s+10)\rfloor$
the forbidden set satisfies $2|D|<2^\ell$. Choose $u$ outside $D$
then $v$ outside $D\cup(u+D)$. Inductively each projected nonzero
triple is fresh. Each later guard plane has its own previous guard
wire and a new coordinate. The final plane uses the remaining tag and
last guard. The zero section reproduces the original computation.
Every other section vanishes, preserving the number of disagreements.

Count product uses by later operand slots, omitting the readout.
Take the ancestor closure of the products used at least twice and
let its size be $H$. Topological one-pin induction handles this set.
The remaining $n=s-H$ occurrences are disjoint trees towards the roots.
Raw affine sums introduce no product vertices. `Forest` records every
product function, so readout-only values survive a bypass. A pending
forest of size $r$ has degree at most both $r+1$ and $K+1$ and can
be linearized through any surviving point with $r$ pins. Small products
are retained. For a large product arrange $l\le r$. A constant-one
left side passes the right forest through unchanged. Otherwise choose
a zero, linearize the left side through it and pin it to zero.
This retires $M=l+r+1\ge K+1$ vertices at cost at most $l+1\le(M+1)/2$.
The inductive credit $2(K+1)\dim S+(K+2)r$ accounts for live vertices
and yields (12), codimension at most $H+n/2+n/(2(K+1))$.

For (13) use the degree defined by finite differences. Given a constant
$i$-flat through zero, try to extend by $z$ in a complementary space.
The derivative in $z$ has degree at most $D-1$ as a function on
the old flat. Its values on sums of at most $D-1$ basis vectors
determine it, by another derivative induction. Each resulting equation
in $z$ has degree at most $D$. The product of the indicators has degree
less than the complement dimension and sums to zero in the binary field.
The known zero solution forces a second solution. Degree zero is
constant immediately and degree one needs only the empty support.
Thus $d>k+D\sum_{j<D}\binom{k}{j}$ suffices.

Apply the supplied Braulov et al. / Li–Zhong nonconstancy property
at $k=O(\log N)$. For each fixed $K$ the flat cost is sublinear.
`uniform_forest` fixes a positive precision $L$ and uses $K=4L$ to
prove $L(2N)\le L(s+H)+N$ eventually, uniformly in the description.
At trace fan-out one $H=0$. This gives the restricted $2N-o(N)$
bound in $\mathbf P$ conditional on the explicit disperser interface.

## 7. Verification

Choose a functional $L$ with $L\Delta=1$ and project by
$P(x)=x-L(x)\Delta$. On the image of $A$ the lost dimension is
one exactly when the shift belongs to that image. Extend a left inverse
of the inclusion of $\mathrm{im}(PA)$ to obtain affine coordinates.
Translation toggles the distinguished coordinate and preserves all
others. Uniform surjection averaging proves (14), even at rank zero.
Affine input substitution introduces no products.

In the language-specific model truncate accepting paths above the
rank cutoff and enumerate each queried image, maintaining a common
partial word. For sufficiently large $B$ polynomial overhead still
fits the hierarchy gap. Assuming this simulation interface, infinitely
many YES lengths require rank above $m-B\lceil\log_2m\rceil$ on every
accepting path. The reference-bit bound follows from the maximum
possible drop $|b|$ on a reference mismatch.

For asymmetric addresses take a complement to $\ker A+\ker B$.
Its dimension is the intersection rank $h$ by dual annihilators.
Uniform averaging over the complement and two kernels gives the
independent conditional product (15) and price $h+23210s/28371$.

For universal consistency record the guessed bits and both full and
Y-portion counts for each marginal. Even if Y cuts through an image,
the count of the spliced witness is the first witness's outside count
plus the second witness's Y count. Induct on the query index. Matching
records make both diagonal states and the spliced state agree after
every step. Thus soundness makes records injective on a packing.
This gives (16), $\log_2|\mathcal C|\le b+4q2^h\log_2(2^N+1)$.
Maximal Hamming packing covers the cube by balls. Raising the
parameter-$1/4$ binomial estimate to the fourth power avoids fractional
exponents. The resulting rate $1-H_2(1/4)$ is at least $1/8$.
If the overhead fits $2^p$ after that factor of eight, `packed_rank`
gives $r\le h+p$. Polynomial overhead means $p=O(\log r)$.
Squarefree coefficient uniqueness proves the Reed–Muller dimension
$\sum_{i\le D}\binom{\ell}{i}$. An injective encoding carrying the
required payload must face the same record bound for exact equality.
The splice uses arbitrary words and untrusted auxiliaries. Promises on
the whole joint word and description-aware verifiers require separate
arguments.
