# Track 66 · Proof draft

All theorem names below are in `RhoFloor.Track66`. The live circuit layer uses
`AvoidsRange` on circuits. This development adds the function-level predicate
`RhoFloor.RangeAvoidanceDeepFloor.Avoids G y`, defined by $\forall x,\ G(x)\ne y$.
It has the same meaning as the word-printer predicate used in Track 60.

## 1. Signed rank-two barriers

Write $E=ab^\top+ba^\top$, $B=aa^\top+bb^\top$, $Q=R^{-1}$, and
$\Phi_D(R)=\operatorname{tr}(DQ)$. All matrices in the barrier argument are
rational. For $R\succ0$, put
$\alpha=a^\top Qa,\ \beta=b^\top Qb,\ \gamma=a^\top Qb$.

### The exact local test and update

For the positive sign, set $d=(1-\gamma)^2-\alpha\beta$ and
$p=(1-\gamma)Qb+\beta Qa$. Direct multiplication gives
$(R-E)p=db$ and $b^\top p=\beta$. When $b\ne0$, positivity of $R-E$
therefore forces $d>0$. The zero case has $d=1$. In the converse direction
apply inverse Cauchy–Schwarz to $z=x-(b^\top x)Qa$. This gives
$$
 (1-\gamma)^2 (b^\top x)^2
 \le \beta\bigl(x^\top (R-E)x+\alpha(b^\top x)^2\bigr).
$$
For $b^\top x\ne0$ strict positivity follows from $d>0$. For $b^\top x=0$
it follows directly from $R\succ0$. Gram Cauchy–Schwarz gives
$\gamma^2\le\alpha\beta$, so $d>0$ also implies $1-\gamma>0$.
Replacing $b$ by $\sigma b$ gives the full signed test in `rank2_posDef_iff`.

The two vectors obtained by swapping $a,b$ in the pivot equation give the
two inverse columns. Apply the resolvent identity, multiply by $D$ and trace.
For $W=QDQ$ and $W_{uv}=u^\top Wv$, `rank2_woodbury_resolvent_eq` gives
$$
 \Phi_D(R-\sigma E)-\Phi_D(R)
 = \frac{\beta W_{aa}+2(\sigma-\gamma)W_{ab}+\alpha W_{bb}}
 {(1-\sigma\gamma)^2-\alpha\beta}.
$$

### Averaging without eigenvalues

`weighted_nonneg` eliminates one positive diagonal pivot at a time. Subtracting
the corresponding weighted column outer product leaves a positive semidefinite
matrix with that column zero. A zero pivot already has a zero column. This proves
$\operatorname{tr}(DA)\ge0$ for $D\succeq0$ whenever $x^\top Ax\ge0$ for all $x$,
and justifies weighted trace comparison over the rationals.

If $q=\operatorname{tr}(QB)\le\kappa<1$, Cauchy–Schwarz bounds
$x^\top Bx\le\kappa x^\top Rx$ and
$(x^\top Ey)^2\le(x^\top Bx)(y^\top By)$. Both signs preserve positivity.
Taking $y=QEx$ gives $EQE\preceq\kappa^2 R$.

For each $v$, let $p=(R-E)^{-1}v$ and $n=(R+E)^{-1}v$, and put
$x=(p+n)/2,\ y=(p-n)/2$. The average inverse quadratic form is
$$
 2v^\top x-x^\top Rx-y^\top Ry+2x^\top Ey.
$$
Apply $2u^\top z-z^\top Rz\le u^\top Qu$ first with $u=v+Ey,z=x$.
The bound on $EQE$ leaves $2(EQv)^\top y-(1-\kappa^2)y^\top Ry$ beyond
$v^\top Qv$. Apply the same inequality with $u=EQv,z=(1-\kappa^2)y$.
Weighted trace comparison yields
$$
 \frac{\Phi_D(R-E)+\Phi_D(R+E)}2-\Phi_D(R)
 \le \frac{\operatorname{tr}(WEQE)}{1-\kappa^2}
 \le \frac{\operatorname{tr}(WB)\operatorname{tr}(QB)}{1-\kappa^2}.
$$
The second inequality expands the four outer products and bounds the two
cross terms by the Gram inequalities for $W$ and $Q$. For $D=I$ this gives
the stated $R^{-2}$ trace formula.

### Choosing the coordinate and the sign

Suppose $D\succ0$ dominates $\sum B_i$ and $\Phi_D(S)\le P$. Shift to
$R=S+\delta D$. The variational inequality with $z=R^{-1}v$ yields
$\Phi_D(R)+\delta H\le\Phi_D(S)$ where $H=\operatorname{tr}(DW)>0$.
Among $n$ remaining coordinates write $q_i=\operatorname{tr}(QB_i)$ and
$w_i=\operatorname{tr}(WB_i)$. Their sums are bounded by $P,H$ respectively.
Select an index with $n(q_i H+w_i P)\le2PH$. Nonnegativity and the square
$(q_i H-w_i P)^2\ge0$ imply
$$
 q_i\le 2P/n,\qquad q_iw_i\le PH/n^2.
$$
Thus $2P\le\kappa n$ and $P\le(1-\kappa^2)\delta n^2$ suffice to pay the
entire averaged increase from the shift decrease. At least one sign works.
`bss_schedule` iterates with unused coordinates and keeps a total signing
function. It permits a different $\kappa$ at each step.

* With $T=N/2$, $u_0=1/13$, $P=13d$, $\delta=1/(13T)$ and $\kappa=1/5$,
  both inequalities hold for $n\ge T\ge200d$. The terminal value is $2/13$.
* With $N\ge650d$, use $P=12d$ and
  $u_t=1/12+(246d/5)(1/(N-t)-1/N)$. The difference is
  $246d/(5n(n-1))$. The same cutoff works and $u_T\le4/25$.

### From matrices to words

For a literal $\ell$, put $z_\ell=(-1)^\ell$. The gate identity is
$$
 \sigma z_g=\tfrac12\sigma z_\gamma z_c
 (1+z_{\ell_a}+z_{\ell_b}-z_{\ell_a}z_{\ell_b}).
$$
Use disjoint coordinate blocks of sizes $m,m+1$ and the Stage 1 vectors
$a_i,b_i$. The identity term makes $D=I+\sum B_i$ positive definite even
with repeated or unused wires. Reflection of the second block sends each
$E_i$ to its negative while preserving $D$, proving `two_sided_certificate`.

The rational test vector is $v=(3z_L,z_R)$ with $z_R=(1,z_L)$.
Its squared norm is $10m+1$ and each covariance contribution is at most 18.
Scaling by $1/\sqrt3$ gives the requested real bound $6N+4m+1$.
For selected signs $s_i$, set $z_{y_i}=s_i z_{\gamma_i}$. If all selected
outputs matched, each $v^\top s_i E_i v$ would be at least 6, by the four
possible literal pairs. The certificate bounds their sum by
$3u_T(6N+4m+1)<6T$. This proves avoidance for both schedules.

The Boolean classifier examines all eight outputs of a gate. An output fiber
of size at most three supplies an easy gate. The remaining balanced tables are
covered by affine, signed majority, signed multiplexer and signed AND-XOR
shapes. `cover256` is a kernel-reduced finite check. The proof transports
the classification along the wiring map, with no distinctness requirement.
For at least $3m$ other gates apply `Track60.mixed_232_linear_3m_avoid` to
that restriction. Otherwise select exactly $400(2m+1)$ hard gates and extend
the avoided word to the full output. This proves the stronger $803m+400$ bound.

## 2. Binary extraction

A strip of rank at most $r$ has all columns in an $r$-space, by repeatedly
adjoining an independent vector to its column span. Count ordered bases of all
such spaces. Forgetting the space is injective since the frame spans it.
There are at most $2^{tr}$ frames in the ambient space. Each space has
$\prod_{i<r}(2^r-2^i)>2^{r^2}/4$ bases. The integer product estimate follows
by induction on $k$ in $n^k(n+1-2^k)\le n\prod_{i<k}(n-2^i)$, then splitting
off the last factor with $n=2^r,k=r-1$ for positive $r$.

For each space $W$, map $(Z,v)\in K\times W^N$ to the matrix with columns
$v_j$ minus the chosen strip of $Z$. These are precisely the bad shifts
associated with $W$. The total image size is at most the sum of domain sizes,
strictly below $2^{tN}$ under the cap. `union_avoid` invokes Track 57's
natural-number conditional expectation on the images. An embedding of
$[\lfloor N/t\rfloor]\times[t]$ into the rows assembles independent strips.
Every low-rank competitor differs somewhere in each strip, giving an injection
of strip indices into the Hamming disagreement set.

For the quotient argument let $P=K\cap W$. If $u-v\in P$ and $x+u,y+v$
both have rank at most $r$, their difference lies in $W$ and has rank at most
$2r$. Separation makes it zero, so $x-y\in P$. Were every code class blocked,
choosing a bad shift for each representative would inject $W/P$ into $K/P$.
The quotient dimension identities prohibit this. Track 60 supplies the actual
rank-separated Gabidulin space for the constant-rate corollary.

For a quadratic printer remove the constant, split the input into fixed and
free coordinates, and quotient the output by the span of polar values on
distinct free basis pairs. The polar form is bilinear and alternating.
Its entire image on the free coordinates therefore dies in this quotient
of dimension at least $k-\binom{m-t}{2}$. Each fixed assignment now gives
an affine map. The sum of image sizes is at most $2^m$, strictly below the
quotient size. Track 57 fixes a missing word bit by bit. Surjectivity lifts
it back, then the original constant is restored.

## 3. Universal bounds

**Moments.** Expand the $t$-fold features and group tuples by their odd
support. Repetitions cancel and support size has parity $t$. Swapping the two
row sums with the feature sums expresses the squared Gram sum as a sum of
squares. Equal labels contribute the full squared row count. Cauchy–Schwarz
bounds the number of equal-label pairs from below by the square of the tuple
count divided by the number $D_t$ of labels. Bias controls every off-diagonal
pair of the $M$ row subsets via symmetric difference. This gives
$(M-D_t)/(D_t(M-1))\le\varepsilon^{2t}$. `welch_parameters` proves both
binomial counts. The proof works directly with finite sums.

Using uncompressed tuples gives the swapped denominator floor $N^{-m}$.
Keeping matching sampled words gives the collision probability, at least
$2^{-N}$ by Cauchy–Schwarz and at least $N^{-k}$ by matching tuples.
For either $X=N^m$ or $X=(N+1)^k$ the certificate implies
$r\log 2+8\delta mk\le\log X$ by $\log(1-2\delta)\le-2\delta$.
Combining the two bounds cancels $m,k$ and gives the stated logarithmic ceiling.

**Ball indicator.** Index errors by any finite type, preserving multiplicity.
Independent batches are represented column first. For a pair of errors,
the collision condition is membership of every stacked column in the kernel
of the concatenated matrix. Rank-nullity gives probability $2^{-m\,\mathrm{rank}}$.
The transpose has the same rank and its kernel tests both syndrome equations.
Summing over labels gives a square. The Walsh delta identity, proved by a
single-coordinate translation, expands the column-ball count into a product
of character sums. `ballWalsh` uses the unnormalized Hamming-ball transform.

For any distribution, one diagonal collision has probability at least the
reciprocal image-size bound. Summing diagonals and choosing a minimizing index
gives the universal floor. For the uniform upper bound every concatenation
has rank at least the minimum $r_*$ of its left blocks. Thus
$2^{-mr_*}\le\Lambda\le |I|^2 2^{-mr_*}$. Taking base-two logarithms yields
the two-sided sandwich for $m>0$.

**Kikuchi and Goldreich5.** Walk induction toggles the traversed edge in the
odd-multiplicity set and maintains its binary boundary. The girth condition
forces the set empty on return. Hence the signs cancel. For the unsigned
normalized matrix $P$, reversibility passes to $P^r$. With $D=\sum_i d_i$,
$a=P^r_{ij}$ and $b=P^r_{ji}$ one has
$2D d_i a\le D^2ab+d_i d_j$ by detailed balance and a square. Summing yields
$\operatorname{tr}(P^{2r})\ge1$ including isolated vertices. An active pair
exists by splitting a four-edge and padding from its complement, using
$2\le\ell\le m-2$ and nonzero weights.

At first bit one the gate sign equals four-parity. Each monomial of total
degree at most three misses some remaining variable. Flipping that bit
cancels its signed sum. Orthogonality forces a nonpositive signed evaluation
and therefore uniform error at least one. The two one-sided inequalities
follow by literal cases. Summation confines matching inputs to the middle band
when the signed cubic sum has magnitude below $N/4$. Existence of such a signing
at a particular asymptotic stretch is outside this last implication.
