# Proof guide for Track 86

All unqualified Lean names are in `RhoFloor.Track86`. The statement transcript in `BRIEF.md` gives the precise binders. Matrices and all decisions used to sign gates are rational. Real coefficients enter the sharp scalar optimization and the sum-of-squares obstruction. Write $X[v]=v^\top Xv$ and $z(b)=(-1)^b$. A spin vector has squared norm its dimension. For signed literals the lift includes the constant coordinate $z_0=1$.

## 1A · Direct decrease of the remaining trace

Let $B$ be positive semidefinite, $E$ symmetric and $B\pm E$ positive semidefinite. Adding $(B-E)[x+y]$ and $(B+E)[x-y]$ proves $2x^\top Ey\le B[x]+B[y]$. This is the polarized inequality of Track 73's `Major`, obtained by `polarized`. There is no rank or invertibility assumption on $B$.

For $S\succ0$, put $q=\mathrm{tr}(S^{-1}B)$ and $R=S+cB$. Assume $0\le c<1$ and $(1-c^2)q\le c$. Track 73's `cov_le` gives $B[x]\le q S[x]$, hence $B[x]\le cR[x]$. Applying the polarized bound to $x$ and $\pm x$ proves $R\pm E\succ0$.

Put $y=R^{-1}Ex$. For $c>0$, use the polarized bound at $(cx,y)$ to get

$$2c\,y^\top Ex \le c^2B[x]+B[y]\le c^2B[x]+c\,y^\top Ex.$$

Thus $H=R-ER^{-1}E\succeq S$. For $c=0$ use $q\le0$ and the Track 73 sandwich bound $x^\top ES^{-1}Ex\le q B[x]$. The same conclusion holds. Left multiplication by $H$ proves the inverse identity, using $H=(I\pm ER^{-1})(R\mp E)$ with both choices. The rational variational inequality for $S^{-1}$ at $H^{-1}x$ proves the last comparison in

$$\tfrac12\big((R-E)^{-1}+(R+E)^{-1}\big)=H^{-1}\preceq S^{-1}.$$

This proves `schur_drop`. For the remaining positive semidefinite sum $D$, trace against $D$ preserves this comparison. `pick` takes the smaller of the two potentials, selecting $R-E$ on ties. With $\phi(D,S)=\mathrm{tr}(DS^{-1})$, `direct_drop` gives

$$\phi(D,S_{\rm next})\le\phi(B+D,S)-q.$$

The decrement is exactly the removed term in the upper bound. Scalar sharpness follows from `scalar_schur` with $B=E=q>0,S=1$ and $1+cq-q>0$. The blueprint's proposed simultaneous Gram pair has a separate realizability problem. The null vector $(1,-1)$ of $G$ forces $a=b$ since $S^{-1}$ is positive definite. The same vector must then be null for $W$, contrary to the displayed $W$.

## 1B · Signing and rational endpoint certificates

Let $d$ be the spin dimension, $u>0$ the initial multiplier, $M\ge0$ the slope, $A=\sum B_i$, $P=d/u$ and $C>MP$ a guaranteed lower bound on the total fees. Set

$$\epsilon=(C-MP)/(u(d+1)),\qquad S_0=u(\epsilon I+A).$$

Then $\phi(A,S_0)\le d/u$. Inductively each $0\le q_i\le P$, each update is positive definite and $\sum q_i\le P$ by `sweep_bound`. For any candidate input with all the prescribed local conditions, suppose its vector $v$ satisfies $v^\top v=d$ and

$$(u+c_i)B_i[v]-z(y_i) E_i[v]\le M q_i-f_i(v),\qquad \sum_i f_i(v)\ge C.$$

Summing the updates cancels $u A[v]$ and gives $S_{\rm final}[v]\le u\epsilon d+MP-C=-u\epsilon<0$. This contradicts positive semidefiniteness even for dimension zero. This is `aggregate_pass`. Uniform fee $h$ gives `one_pass` with $C=Nh$. The order is any duplicate-free list containing every index. `sweep` specifies the sign using a suffix sum. `stream_eq` replaces that suffix by $D=A_{\rm rem}-B_i$ from a running total. Once initialized, `stream` processes one block per step and never searches for a gate. Precomputing the initial total requires the matrices or a preliminary sum. The more specialized existence theorems can choose witnesses and a finite enumeration classically.

For rounding, `bracket` starts at $[0,P/(P+1/2)]$ and bisects at rational midpoints. Its lower endpoint $a$ satisfies $a\le (1-a^2)q$ and the upper endpoint $c$ satisfies $(1-c^2)q\le c$. The initial upper test follows by substituting $P$ for $q$. After $26+(\mathrm{Nat.log2}(\lceil P\rceil)+1)$ steps the width times $\max(1,P)$ is at most $\eta=10^{-7}$. Thus $c<1$, $c\le a+\eta$ and $(c-q)P\le\eta$. The grid depends only on the original budget.

`Rate` permits any rational price $h$. The uniform pair and shared-cycle certificates use positive prices, with sign opposite to the blueprint’s intercept. In the general cycle pass, a zero-reward edge incurs a negative fee. At an endpoint with energy $B>0$ and reward $t$, write $A_0=t-h-(u+\eta)B$, $s=2r-A_0/B$, $R_0=A_0-Br^2s$ and $R_1=M-B(1-r)^2(1+s)$. Coefficient comparison in `cubic_identity` gives

$$Mx-\big((u+\eta+x)B-t+h\big)(1-x^2)
=B(x-r)^2(x+s)+R_0(1-x)+R_1x.$$

The verified signs $s,R_0,R_1\ge0$ make this nonnegative on $[0,1]$. Use $x=a$, $a/(1-a^2)\le q$ and $c\le a+\eta$ to obtain the rounded envelope. For pairs $E=(UV^\top+VU^\top)/2$ and $B=\alpha UU^\top/2+VV^\top/(2\alpha)$, two squares prove `pair_major`. If $(U^\top v)^2=1$ and $t=z(y)E[v]\in[1,T]$, the energy is $\alpha/2+t^2/(2\alpha)$. Convexity bounds it by its endpoint chord. `convex_pair` therefore only needs two endpoint checks.

| $T$ | $\alpha$ | $u$ | $M$ | $h$ | $r_1,r_T$ | Strict budget factor above $M/(uh)$ |
|---|---|---|---|---|---|---|
| 3 | 9/5 | 13/50 | 27/50 | 231/500 | 99/200, 143/200 | 9/2 |
| 5 | 127/50 | 1/4 | 21/20 | 107/200 | 33/100, 141/200 | 8 |
| 3 | 9/5 | 1/4 | 21/20 | 107/200 | 1/10, 3/5 | 8 |
| 7 | 81/25 | 231/1000 | 77/50 | 1389/2500 | 433/2000, 1413/2000 | 12 |
| 9 | 39/10 | 19/100 | 19/10 | 29/50 | 9/50, 18/25 | 18 |

For $k\ge1$ AND tails, $U$ evaluates to the pin spin and $V$ evaluates to $k-1$ plus the sum of the tail spins. The latter is $-1$ if all tails are true and otherwise between $1$ and $2k-1$. This proves `pinned_signal` including repeated, complemented and constant inputs. Set $d=m+1$ to get `pure03fc`, `pure01fe` and `and4_pin`. In particular $5(m+1)$ also suffices for two tails. The two rows with budget factor $8$ use identical rates.

For five tails, `pinned_signal` gives $T=9$. The last row certifies both endpoints in `covers6`. Since $M/(uh)=500/29<18$ and $m+1>0$, the hypothesis $N\ge18(m+1)$ gives $M(m+1)/u<Nh$. Applying `signals` with `rate6` proves `and5_pin` for $\mathrm{AND}_5\oplus x_6$ with the same wiring freedoms.

For `aik06` take the UAC subset. If it has at least $m+1$ members, apply Track 73 flat peeling. Otherwise the complement has at least $8(m+1)$ at total length $9m+8$. For `all_nc03`, Track 66 classifies every ternary function. There is no restriction on the $2^8$ truth tables. If at least $3m$ coordinates satisfy `Other`, project to $3m$ of them and apply Track 60's mixed result. Otherwise at most $3m-1$ are removed, and $2N\ge15m+7$ leaves $2N'\ge9(m+1)$ on the hard side. The proof converts the two-element field to Boolean literals. At $m=0$ and positive length the required wiring cannot exist. The rounded bound $8m+4$ implies the displayed inequality. Neither mixed proof asserts an online classification algorithm.

### How far the scalar comparison goes

`constant_greedy` realizes the scalar recursion $\Psi_n=nq^*$ with $q^*=d/(uN)$ for $N>0,u>0$. For a nonnegative cost budget, sorting any nonnegative feasible leverage list gives $q\le(q+\sum s)/(|s|+1)$ at each tail and permits the exact remaining-budget decrement. `greedy_cost` proves an equivalence preserving the sum of any rational cost function of single leverages. It concerns the scalar inequalities alone.

At constant leverage with equality in the scalar shift, the two endpoint restrictions imply $(u+c)(\alpha^2+3)\le3\alpha$, hence $4(u+c)^2\le3$. Completing the square gives $4uc\le1-c^2$. The ratio $(1-c^2)/(uc)$ therefore has minimum four, attained at $(\alpha,u,c)=(\sqrt3,\sqrt3/6,\sqrt3/3)$. These are `constant_ceiling` and `constant_equality`. The decimal 4.44986 concerns a different optimization over varying leverages. Constant-list feasibility alone does not establish that decimal as an exact optimum.

## 1C · Twin incidences

For an injective list $e\mapsto(a_e,b_e)$, use two disjoint copies of the tail variables and a pin $p_e$ shared by the two gates on each incidence. Their XOR is the XOR of two disjoint ANDs, with six ones on sixteen assignments and bias $1/4$ under uniform independent tails. The packed table `0x7888` has Walsh magnitudes four before normalization. `bent_threshold` gives the sign witness $(1+z_0+z_1)(1+z_2+z_3)$ of coefficient mass nine. In particular flat Walsh spectrum does not imply failure of quadratic threshold representation.

At weight at most two, at most two twin pairs disagree. Isolate at most one incidence per copy by activating just its two endpoints, or activate none. Injectivity prevents additional hits. Set each pin using the first desired bit and the first copy's AND. The selected disagreements then give every second bit. A pattern on up to three coordinates extends by zero unless all requested bits are one, when taking every pin one and all tails zero works. These are `twin_cover` and `twin_triples`.

In $\mathbb Z/21$ take all incidences $(x,x+d)$ for $d\in\{0,1,4,14,16\}$. The twenty ordered nonzero differences are distinct. Thus each pair of points has exactly one common line and there is no four-cycle. Points $0,1,5$ and lines $1,5,0$ give a six-cycle. The graph is simple and bipartite. `plane4` and `order_four_cover` give $105$ incidences, $84+105=189$ inputs and $210$ outputs. In general, with $p=q^2+q+1$, $m=(q+5)p$ and $N=2(q+1)p$ give $(q+5)N+8m=2(q+5)m$. This is a parameter identity. The concrete order-four witness suffices without a general existence theorem for planes.

## 2A–2B · Full local ideals and real squares

Work with a unit-diagonal matrix with homogeneous index $o$. Write $A=X_{oa},B=X_{ob},C=X_{oc}$ and $s=z(y)$. The three `quadEq` conditions are

$$1+A=s(C+X_{ac}),\quad 1+B=s(C+X_{bc}),\quad 1+A+B-X_{ab}=2sC.$$

For `xorEq` the conditions are $X_{ab}=sC,X_{bc}=sA,X_{ca}=sB$. A local square-free quadratic has seven real coefficients on $1,a,b,c,ab,ac,bc$ in spin notation. To prove its moment vanishes, evaluate it on the four fibre points and take the linear combination with weights $(1+\alpha A+\beta B+\alpha\beta X_{ab})/4$ for spins $\alpha,\beta\in\{\pm1\}$. The three equalities supply the remaining moments. Positivity of these interpolation weights is unnecessary. `full_quad` and `full_xor` perform the calculation for both targets, using symmetry for the last XOR equality. `localLift_eval` identifies the linear matrix evaluation with the actual polynomial on spins.

For a finite index type take $X=LDL^\top$. If $L$ has unit diagonal and off-diagonal entries only in columns of strictly lower level, the maximal level of a differing coordinate witnesses injectivity of right multiplication by $L$ on row vectors. `ldl_pd` transfers strict positivity from the diagonal pivots. The same factorization makes each real square nonnegative under moment evaluation, since its image is $\sum_k D_k(\sum_i v_iL_{ik})^2$.

To justify evaluation of an identity known only on the Boolean cube, let $P_S$ be the outer product of the spin vector flipped on $S$. Simultaneously flipping all spins fixes its matrix, allowing $x_o=0$. For $i\ne j$, $T_{ij}=P_\emptyset-P_{\{i\}}-P_{\{j\}}+P_{\{i,j\}}$ is four on entries $(i,j),(j,i)$ and zero elsewhere. Set $T_{ii}=0$. Every symmetric unit-diagonal rational matrix satisfies

$$X=P_\emptyset+\sum_{i,j}\frac{X_{ij}-1}{8}T_{ij}.$$

Hence every rational-linear functional into the reals that is constant on the spin matrices has the same value on $X$ by `extend_spins`. Apply this to a purported identity equal to $-1$, comprising real squares of affine forms and local degree-two vanishing terms. The squares evaluate nonnegatively, the other terms to zero. This proves `sos_barrier` for the displayed proof system. Each of the next two families supplies its hypotheses by taking one summand index per local gate, with repetitions allowed. This argument concerns local fibre ideals at degree two. It does not assume that every target has a Boolean preimage.

### Goldreich

For each ordered injective edge $(a,b,c,g,h)$ with targets $y,s,t$ introduce two separate mask coordinates $L_j,R_j$. Use independent basis directions of pivot one for the constant and all base spins. The two new rows are

$$e_{L_j}+\tfrac{z(y)}2(e_o+e_g+e_h),\qquad e_{R_j}+\tfrac{z(s)z(y)}2 e_a,$$

with new pivots $1/4,3/4$. Their weighted squared norms are one. For $(g,h,L_j)$ the two input means and their product moment vanish, and the other three moments are $z(y)/2$. For $(a,L_j,R_j)$ the only nonzero pair is $a,R_j$ with moment $z(s)z(y)/2$. All means and pairs on $(b,c,R_j)$ vanish. This checks nine equations per edge. Distinctness is needed only within an edge. The pivot lower bound holds also for the empty family. No blanket statement about kernel coincidences follows for repeated edges.

### Valiant

Take arbitrary $n\ge1,r\ge3$. For each cell use $r$ leaf masks and $r-3$ internal masks. The base coordinates are independent bits $U_{ik}, V_{kj}$ with probabilities of one $2/3,3/4$ and independent fair internal bits. `factor` expands the finite product sum, and `independent` packages the normalized nonnegative law using Track 81's `Law`. Push it forward by appending $(U_{ik}\mathbin{\&}V_{kj})\oplus y_{ijk}$. This makes every leaf gate correct pointwise.

Center the base spins, writing $\tilde U=z(U)+1/3$ and $\tilde V=z(V)+1/2$. The exact leaf spin is

$$z(y_{ijk})\left(\tfrac34\tilde U+\tfrac23\tilde V-\tfrac12\tilde U\tilde V\right).$$

The basis consists of the constant, the centered atoms and one signed product $-z(y_{ijk})\tilde U\tilde V/2$ per leaf. Distinct supports are orthogonal since some centered factor occurs exactly once. A pair of supports determines $(i,j,k)$ uniquely. The pivots are $1,8/9,3/4,1,1/6$ for the constant, $U,V$, internal masks and leaf products, respectively. This gives unit lower rows and proves `UV.true_gram`. The attained floor is $1/6$. Distinct independent $U$ spins have moment $1/9$, excluding the proposed universal lattice of multiples of $1/12$ by `entry_denominator`.

Within one cell, distinct nodes are centered and pairwise orthogonal. Every injection of three such nodes satisfies all XOR moment equations for either target. `UV.valiant_pd` allows arbitrary $r-2$ of these triples in each cell and arbitrary targets, and proves all leaf and triple equations. There is no pointwise requirement on the tree outputs under the product law.

## 2C · Kernel compression

Fix $Lx=L0$. Two coordinates can be identified exactly when their functions on this fibre coincide. A coordinate can be set to zero exactly when that function vanishes. `kernel_tests` needs a family in the fibre that detects all additive Boolean functions on it by vanishing. For affine $L$ with linear part $A$, any spanning family of $\ker A$ works by additivity. Coordinate and XOR-of-two-coordinate tests then recover exactly the weight-one and weight-two homogeneous consequences. Lean uses this explicit detection hypothesis and does not implement Gaussian elimination.

Retain one variable per distinct nonzero restriction. Every fibre point is a pullback from this cube, although the converse can fail. `pinned_rewire` keeps constants, signs and repetitions in the allowed class. With $m_{\rm eff}$ retained variables, $2N_Q\ge9(m_{\rm eff}+1)$ supplies a missed target on the larger cube, hence on the fibre. This gives the total $N_L+\lceil9(m_{\rm eff}+1)/2\rceil$. For the worst-case bound, non-surjective $L$ already omits a word. Otherwise $2^{N_L}\le2^m$ and $m_{\rm eff}\le m$, so $2(N_L+N_Q)\ge11m+9$ suffices even for general $L$.

Replacing a pin by XOR of two free inputs yields $(a\land b)\oplus c\oplus d$, equal to `0x1ee1` at $(!a,!b,c,d)$. Replacing a tail gives $((a\oplus b)\land c)\oplus d$, the complement of `0x06f9` at $(a,b,!c,d)$. `ejection` verifies tiers zero and one. `hard_substitution` proves failure of the ordinary quadratic threshold test for both representatives. These identities concern the four free slots before further identifications.

## 3A · Correlated cancellation on the atlas

Track 81's core has 18 tier-zero records. `planes_census` compares the stored samples directly to the eight points satisfying the designated pair equation and checks the restricted truth table for all eight assignments. Sixteen are parity of the remaining three free bits up to a constant. Fifteen use pair XOR one and `0x1ee1` uses zero. For `0x1681` and `0x19e1` no pair plane works in either orientation. Their duals have twelve entries counted with multiplicity and ten distinct points. After XOR with 8 and 4 respectively, each pair character sums to four and the fourth character to minus four. Normalization gives $1/3,-1/3$.

Let $x_i=Z_{g(i)}\oplus c_i$ for uniform independent class bits. For each gate require $g(p)=g(q)$ and the prescribed relative flip, with $g(a),g(p),g(d)$ pairwise distinct. Its restricted sign is a constant times three distinct class spins. A function of at most two input coordinates misses at least one of those class bits. Reflecting that bit reverses the signed integrand. `annihilate` extends by addition to Track 81’s `Degree 2` for rational-valued functions (`Track81Parity.lean:14`). Summing over gates then contradicts any pointwise lower bound one. A matched family has distinct selector classes, one class per matched pair and $d\ne k$ for the other data bit. An arbitrary bipartite graph of pairs need not give three distinct classes. For example if the two other slots are identified, the restricted parity loses two factors and a linear test can correlate.

For `0x1be4` the table is $(s\ ?\ v:u)\oplus d$. The shear $w=u\oplus v$ is its own inverse with $u$ fixed. The result on $(s,u,v,d)$ is exactly the value of packed `0x1ee1` on $(!s,!w,u,d)$. `matched_bijection` applies this identity simultaneously at every matched coordinate with last input $u_d$.

## 3B · Offsets and odd cycles

`PairOffset` asks for a rational quadratic $Q$ and distinct slots $i,j$ with $z(f)Q\ge1+z_i z_j$ in the stored orientation. The seven positive records are `0693, 0697, 069f, 1698, 169a, 169e, 1be4` in hexadecimal. Their Track 81 decoded offsets are a single pair with coefficient $-1$. For each of the other eleven, `separates` checks a multiset containing the origin that annihilates every signed quadratic column. Any proposed inequality has nonnegative right side everywhere and value two at the origin. Summing gives a contradiction for all pairs at once, proving `exact_seven`.

On each mux edge from $b$ to $c$ with selector $s$ and last input $d$, use $U=e_d,V=e_b+e_c$ and plain dimension $m$. The identity

$$z(\mathrm{mux}(s,b,c,d))\,z_d(z_b+z_c)=1+z_bz_c=t_e\in\{0,2\}$$

has energy $\alpha/2+t_e/\alpha$. On an odd cycle the product of all edge products is one. At least one edge therefore agrees, so $2\le t=\sum_e t_e\le2\ell$. `odd_reward` works for any permutation of an odd finite index type.

For a common bit per cycle, sum the edge matrices. `cycle_major` preserves the polarized bound and `cross_rank` gives rank at most $2\ell$ for the signed matrix. The energy $\ell\alpha/2+t/\alpha$ is affine in $t$. The next endpoint data satisfy `CycleRate`, including the strict budget $M/u<(4\ell-1)h$.

| $\ell$ | $\alpha$ | $u$ | $M$ | $h$ | $r_2,r_{2\ell}$ |
|---|---|---|---|---|---|
| 3 | 29/25 | 13/50 | 64/25 | 896/1000 | 63/200, 3/5 |
| 5 | 9/10 | 21/100 | 189/50 | 949/1000 | 59/250, 3/5 |
| 7 | 19/25 | 185/1000 | 474/100 | 949/1000 | 191/1000, 33/50 |

A single constant-shift calculation does not control the varying leverages in an arbitrary pass. For **all** odd lengths use an individual bit per edge and sum the fees around each cycle. Set $\alpha=1$, $w=1/(\ell/2+2)$, $u=9w/10$, $P=m/u$ and assume $m>0$. Then $Pw\ge1$ and rounding gives $u+c\le w+q$. The energy $1/2+t_e$ is at most $5/2$. Charge slope $5/2$ and fee $t_e-w(1/2+t_e)$. At $t_e=0$ this fee is $-w/2$. The sum of fees is $(1-w)t-w\ell/2\ge1$ per cycle. Thus $T>(5/2)m/u$, equivalently $36T>(50\ell+200)m$, suffices. For $\ell\ge3$ this follows from $T\ge(4\ell-1)m$. This proves `cycle_sweep` and `odd_cycles` even with interleaving of cycles. The three displayed lengths give $11m,19m,27m$ cycles or $33m,95m,189m$ gates.

Finally `0x069f` has signed linear form $-z_c-z_d$ with reward $1+z_cz_d$. On a triangle the rewards sum to twice the absolute value of the sum of its three vertex spins. If all outputs equal one common target bit, dividing by two gives a signal of magnitude one or three. Use $U=-e_0,V=e_a+e_b+e_c$ in dimension $m+1$. Its cross matrix has rank at most two. The width-three bound gives $2T\ge9(m+1)$ triangles, or $3T\ge13.5(m+1)$ gates for a triangular packing. `packed_mux` and `packed_triangles` transfer the conclusion along an injection of the prescribed gate occurrences. Neither theorem infers such a packing from the output count alone.
