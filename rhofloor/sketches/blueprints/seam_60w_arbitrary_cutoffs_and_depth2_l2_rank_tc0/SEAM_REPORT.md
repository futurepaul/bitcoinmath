# Seam 60W · Threshold banks beyond the cubic endpoint

Stage 1 research manuscript and [exact finite checks](probe_seam60w.py). The starting points are [59W](../seam_59w_deterministic_banks_and_depth2_l2_rank_tc0/SEAM_REPORT.md), especially its projected comparison and its final hardness argument, and the different bank in [58W](../seam_58w_walsh_peeled_correlated_ltf_and_depth2_l2_rank_tc0/SEAM_REPORT.md). All probabilities use independent uniform signs unless qualified. Logs are binary. Constants may depend on the fixed class parameters. Results are asymptotic. Loop 6 also gives a computable finite additive certificate.

## Result and quantifiers

Fix positive integers $A,b$ and a rational $\kappa>0$. Use at most $b$ common coordinate blocks of sizes $n_l\ge\kappa n$ partitioning the inputs. There are $M\le n^A$ rows. In block $l$ row $i$ has one arbitrary nonnegative magnitude $m_{il}$ times a sign pattern $\sigma_{il}$. Only nonzero rows need be listed. A pattern is supplied even for a zero magnitude. Write $L_i$ for the resulting linear form, $\ell_i=L_i/\|L_i\|_2$, and $t_i$ for its cutoff in units of $\|L_i\|_2$. Test
\[
 |\langle\sigma_{il},\sigma_{kl}\rangle|\le n_l^{3/4}\quad(i\ne k),\qquad
 t_i^2\le \lfloor\log T\rfloor,\qquad
 T=\left\lfloor\lfloor\log n\rfloor^{1/256}\right\rfloor .
 \tag{1}
\]
The first condition alone is the bank test. It has a deterministic polynomial-time construction. All choices of magnitudes and allowed cuts can follow that construction. The range includes every fixed number of standard deviations eventually. Rows with arbitrary far cuts can also be discarded if the sum of their minority probabilities is small, paying that sum. No such argument is assumed for intermediate rare cuts.

Put $r=100(A+b+1)$ and $p=2^r$. For **every** passing bank, simultaneously for all adaptive real $w_i$, arbitrary threshold and even a shift $P_*$ of degree $<r$, consider
\[
 f=\left[P_*(x)+\sum_i w_i[\ell_i(x)\ge t_i]\ge0\right].
 \tag{2}
\]
One can choose $P_*$ separately for each pattern of constantly many input characters $\chi_S(x)=\prod_{i\in S}x_i$. Constant terms include the top cutoff. The following claims hold.

* Pair CAPP for any Boolean predicate of two outputs and constantly many input characters has deterministic quasipolynomial bit time and certified additive error $O(T^{-1/p})=O((\log n)^{-1/(256p)})$. The two banks may differ and use the same input arbitrarily, even with different partitions. There is no joint regularity promise.
* A **single** real approximant works on every split with squared uniform error $O(T^{-1/p})$ and rank $n^{\mathrm{polylog}\,n}$. This is an existence bound via Fourier projection. The CAPP routine does not have to output its Fourier coefficients. It implies error at least $1/2-O(T^{-1/(2p)})$ against one explicit bit in $\mathrm P\subseteq\mathrm E^{\mathrm{NP}}$. The conclusion includes arbitrary additional bottom gates on individually chosen sets of $<r$ inputs, since their weighted sum is an allowed shift.
* One may first condition on a common set of $s$ extra bits and use the hypotheses on the remaining $n$ bits on **every** face. Charge $2^s$ in time and rank. This allows exceptional weights and cutoffs on those bits whenever all residual comparisons meet the hypotheses or become constant. For $s\le n^{1-\delta}$, fixed $0<\delta<1$, the exponent is sublinear. The hardness proof for this variant uses common free data positions, as specified below.

In particular $A=4$ works even at $M=n^4$, with just one block for ordinary signed majorities or two for genuinely mixed magnitudes. These are structural upper bounds. The unrestricted rank fork, unrestricted deterministic threshold CAPP and a separation of complexity classes remain open. We pursue the rate option in Target C. No improvement to private-order counting is claimed.

Use polynomial or quasipolynomial total bit length, rational forms, cutoffs, weights and explicitly listed shift coefficients for the algorithms. Testing (1) uses integer powers and squared rational inequalities. Unit directions occur only in analysis. For computation scale each form and cutoff by a common power of two so that the form's norm belongs to $(1/2,1]$. The same convention applies to nonzero suffix norms and conditional standard deviations, rounding the divisor upwards to a power of two. For the real top quantifier one may realize the dichotomy first by integer coefficients on the listed Boolean features (including parity-pattern indicators times monomials). Move the cutoff into the finite gap, enforce unit signed margins, split unrestricted variables into positive and negative parts and clear a basic solution's determinants. This costs polynomially many bits in the feature count. There is no implicit numerical rounding of a real bottom comparison across a tie.

## Loop 1 · How many levels must be removed?

To construct (1), take the sum over pairs and blocks of the $4q$-th powers of the signed inner products divided by $n_l^{3q}$ with $q=2A+4$. Independent entries give expectation $O(n^{2A-q})$ by counting even multiplicities. Fix signs successively to minimize conditional expectation in the expanded polynomial, erasing monomials with unset odd exponents. Degree is fixed, a failure costs at least one and the entire construction takes polynomial bit time. This also gives high probability for independent signs.

Write a multilevel as $k=(k_l)$, $N_k=\prod_l\binom{n_l}{k_l}$, $|k|=\sum k_l$ and $e(k)=\sum_l\min(k_l,n_l-k_l)$. The row frame $R_k$ consists of the values $\chi_S(\sigma_i)/\sqrt{N_k}$ on sets with these block sizes. The one-block Gram entry for inner product $v$ on $m$ coordinates obeys
\[
 f_0=1,\quad f_1=v/m,\quad (m-j)f_{j+1}=vf_j-jf_{j-1},
 \qquad f_{m-j}=\chi_{[m]}(\sigma_i\sigma_{i'})f_j .
 \tag{3}
\]
Multiply the elementary symmetric sum by the coordinate sum to get the recurrence. For any fixed integer $a$, every level between $a$ and $m-a$ has absolute off-diagonal entry $O_a(m^{-a/4})$. Indeed the bound holds at $a,a+1$ by induction, the maximum contracts by a factor $1/2$ every two steps up to $m/4$, and the remaining growth to $m/2$ is at most $(1+O(m^{-1/4}))^m$. Complements finish the proof. Taking a product across blocks with the exponents capped at $r$ gives
\[
 \|R_kR_k^\top-I\|_{\rm op}\le n^{-2}
       \quad(e(k)\ge r/2),\qquad
 \max_{i\ne i'} |(R_kR_k^\top)_{ii'}|=O(n^{-1/4})\quad(e(k)>0).
 \tag{4}
\]
Use absolute row sums for the first bound. Even an arbitrarily large fixed polynomial row count is covered by moving $r$.

Every row function of the signed block sums has coefficients of the form $c_{ik}\chi_S(\sigma_i)/\sqrt{N_k}$. Its squared mass there is $c_{ik}^2$. **Keep every level with $e(k)<r$ exactly.** Complement each block with more than half its coordinates used. This expresses that part as a sum of at most $2^b$ block-parity products times polynomials of degree $<r$. These are all added to the moving shift. For the other levels (4) gives squared norm within $1\pm n^{-2}$ of $\sum_i a_i^2\sum_k c_{ik}^2$ for any weighted combination with coefficients $a_i$, by applying the Gram separately on every included multilevel.

**Attack.** For the seven-sign cutoff $[\sum x_j\ge3]$ the coefficient on a fixed pair is $5/128$. Choosing top weights proportional to that pair's signs aligns all contributions. In general this alignment gives exactly $M$ times the single-row energy on that particular set for equal cutoffs and unit top norm. Even a zero cut can similarly align the full parity. In two blocks a row ignoring block two can put the same obstruction on the parity of block one alone. Keeping only the affine and global-parity terms misses these directions.

## Loop 2 · A polynomial with small fourth moments on one resampled bucket

The scales below leave large slack. Define
\[
 \begin{gathered}
 U=10^5(r+b+10)^2,\quad \tau=T^{-4U},\quad K=T^{10U},\quad h=T^{-5},\\
 R=T^{40},\quad k_0=2T^{60}+1,\quad D=2(k_0-1)+1,\qquad
 \omega=T^{-100U},\quad \delta_0=T^{-2000U},\quad B=T^{4000U}.
 \end{gathered}
 \tag{5}
\]
In particular $(CD)^{CD}=n^{o(1)}$ but may exceed every power of $T$. We never spend that factor against $\tau$. Use $z_i,u_i$ for the dyadically scaled form and cut. In the integrated Chebyshev step of 59W use just a square, with $\mathcal T_k(\cos v)=\cos(kv)$,
\[
 H(y)=\frac{\int_{-1}^y(\mathcal T_{k_0}(v)/v)^2\,dv}
             {\int_{-1}^1(\mathcal T_{k_0}(v)/v)^2\,dv},\quad
 q_i=H((z_i-u_i)/(2R)),\qquad Q_i=(q_i)_{\deg\ge r}
 \tag{6}
\]
after multilinear reduction on signs. These are rational. On $[-1,1]$, $0\le H\le1$, its derivative is $O(k_0)$, and step error outside $[-s,s]$ is $O(1/(k_0s))$. Indeed near zero the absolute quotient is $\ge k_0/2$ on $|v|\le1/(2k_0)$, everywhere it is at most $k_0$ by the sine formula, and its square is at most $v^{-2}$. Off $|z_i|\le R$, interpolation at $D+1$ equally spaced nodes on that interval bounds $|q_i|$ by $(C|z_i|/R)^D$. Summing the absolute Lagrange basis gives this bound using $D!\ge (D/e)^D$. The sign exponential moment implies $\|z_i\|_m\le C\sqrt m$, so the off-box eighth moment is smaller than every inverse power of $T$.

The probability that $z_i$ lies in an interval of radius $s$ is $O(s+n^{-1/10})$. Smooth at width $n^{-1/10}$ and replace coordinates through second order, using $\sum_j |(z_i)_j|^3=O(n^{-1/2})$ and bounded normal density. Use the probability bound at $s=T^{-18}$ for the central interval. On the rest of the box split into shells $2^j s<|z_i-u_i|\le 2^{j+1}s$, $j\ge0$. Their probabilities are $O(2^j s+n^{-1/10})$, and the squared errors are $O((R/(k_0 2^j s))^2)=O(T^{-4}4^{-j})$. Summing these products, instead of paying the worst shell's error on the whole cube, gives
\[
 \|[\ell_i\ge t_i]-q_i\|_2^2=O(T^{-18}),\qquad
 \|Q_i\|_4=O(1).
 \tag{7}
\]
For the second statement subtract the bounded-$L^2$ projection of degree $<r$ and use $\|P\|_4\le3^{d/2}\|P\|_2$ for degree $d$ multilinear polynomials on independent signs or standard normals in any mixture. This follows by expanding the fourth power in one coordinate and applying Minkowski to $P_0^2+3P_1^2$ for $P=P_0+x_jP_1$, then inducting.

Sort the nonzero top weights by decreasing absolute value. Remove a head until the suffix is empty, its maximum is at most $\tau$ times its **own** Euclidean norm, or $K$ removals have occurred. Give empty and regular stops priority. For a nonempty suffix divide the whole score by the dyadic upper rounding of its norm. Write $a_i$ for the resulting suffix coefficients, extended by zero, so $1/2<\|a\|_2\le1$. Include its exact low and complemented levels from Loop 1 in $P$. Write $J$ for the sum of the removed head comparisons with their scaled coefficients. On each fixed character pattern the result is
\[
 f=[S+e\ge0],\qquad S=P+J+Z,\qquad
 \begin{array}{c|c|c|c}
 &Z&\mathbb E e^2&\text{tolerance }a_0\\ \hline
 \text{regular}&\sum_i a_i Q_i&O(T^{-18})&h\\
 \text{irregular at }K&0&O(1)&T\\
 \text{empty}&0&0&0
 \end{array}
 \tag{8}
\]
with $\deg P<r$ and $\|Z\|_2=O(1)$. For empty use divisor one. For the other cases apply (4) to the high part of the error, since $D<\min n_l/2$ eventually. This also bounds $\Pr(|e|>a_0)$ by $O(T^{-2})$ with the empty case exact.

**Attack.** Plain truncation at $D$ gives the second moment needed in (8), but the general fourth-moment bound $3^{D/2}$ would exceed the bucket budget. The bounded ridge in (6) will control repeated labels. Distinct labels require a separate cancellation proof in Loop 5.

## Loop 3 · Cancel the low polynomial on a box of inputs

We prove the following bounds **before** making any decision tree. They hold for any fixed polynomial $P$ as in (8), with unrestricted coefficients, and any fixed multiple of the indicated width.
\[
 \Pr(|S|\le C a_0)=O(T^{-1/p})\qquad
             \text{for either nonempty stop in (8)} .
 \tag{9}
\]
Always fix character choices formally and bound on the whole cube, then union over constantly many choices. Conditioning the distribution on a parity in this argument would be unjustified.

### Find one nonvanishing chaos in the regular case

Let $H_j$ be the probabilists' Hermite polynomials. For $j=r,r+1$, the inner product of the original row with $j!$ times the elementary symmetric sum of degree $j$ in the signed weighted coordinates of $\ell_i$ equals
\[
             \varphi(t_i)H_{j-1}(t_i)+O_r(n^{-c}) ,
 \tag{10}
\]
where $\varphi$ is the standard normal density and $c>0$. Here is a verification. For weights $\beta$ of unit norm and maximum $O(n^{-1/2})$, the first two power sums in $\beta_j x_j$ are $\ell_i,1$, and higher fixed power sums are $O_r(n^{-1/2})$. Newton's identities therefore give $H_j(\ell_i)+O_r(n^{-1/2}(1+|\ell_i|)^j)$, using $H_{j+1}(z)=zH_j(z)-jH_{j-1}(z)$. Smooth the half-line at width $n^{-1/10}$ and apply the scalar replacement of Loop 2 to the product with $H_j$. The third derivative costs $O_r(n^{3/10}(1+|z|)^j)$ and intermediate sums have bounded fixed moments. Cauchy and the interval estimate pay for the boundary. Integration of the normal expression gives (10) by differentiating $\varphi H_{j-1}$. The test polynomial itself has bounded norm. The adjacent polynomials have no common root by the same recurrence and their maximum absolute value has a positive minimum on the line. Since $\varphi(t_i)\ge c' T^{-1}$, (7), (4) and $\|a\|_2>1/2$ imply that one of these two degrees of $Z$ has squared norm $\ge c''T^{-2}$.

Color coordinates independently in $r$ colors. Choose a coloring for which a constant fraction of this degree's squared norm hits every color. Each such monomial has probability at least $r!/r^r$ of doing so, and the fraction is bounded by one. Simultaneously one can require every color in each block to have size $n_l/r+O(n_l^{3/4})$ and each pair inner product there to equal its full block value divided by $r$ up to $O(n_l^{3/4})$. The latter events hold with probability $1-o(1)$ by the bounded independent exponential tail. In the irregular case require just these size and pair properties. This coloring is for the proof only.

For two independent copies of every color write $x^\epsilon$ for corner $\epsilon\in\{0,1\}^r$, and $\Delta F=\sum_\epsilon(-1)^{|\epsilon|}F(x^\epsilon)$. For an event $E$, successive Cauchy or Jensen in the independent color groups gives
\[
 \Pr(E)^p\le\mathbb E\prod_\epsilon\mathbf1_E(x^\epsilon),\qquad
 \Delta P=0,\qquad
 \|\Delta Z_j\|_2^2=p\sum_{|S|=j,\ S\ \mathrm{hits\ all\ colors}}\widehat Z(S)^2 .
 \tag{11}
\]
For the inequality, duplicate the first group by squaring its conditional expectation inside the remaining integral, then duplicate the next group in the resulting product, continuing through all groups. Missing a color cancels both copies. All surviving corner monomials have distinct supports across corners. Thus it suffices to bound the probability of $|\Delta Z+\Delta J|\le Cp a_0$ by $O(T^{-1})$.

### Flattenings with one side of fixed size

For clarity use a symmetric ordered tensor $C_j$ with entries the multilinear coefficients divided by $j!$ on distinct tuples and zero elsewhere. Write $A_j=\sqrt{j!}C_j$, so $\|A_j\|_F$ is the standard deviation under signs or independent standard normals. For $Z_j$ or $\Delta Z_j$, $r\le j\le D$, we have
\[
 \begin{split}
 \|\operatorname{flat}_{s,j-s} A_j\|_{\rm op}
    &\le C D^{10(r+b+10)}\sqrt{\tau}
       &&(1\le s\le\min(j-1,r+1),\ \textbf{regular suffix only}),\\
 \|A_j(v,\cdot)\|_F&\le n^{-1/5}
       &&(v\text{ a coordinate or a head direction as below}).
 \end{split} \tag{12}
\]
For the second estimate include the unit-normalized restrictions of head directions to a single color and copy, on the duplicated domain. Head **indices must be disjoint from the suffix**.

To prove these estimates first work on one corner. In unordered coordinates split the multilevel between sets of block sizes $\alpha,\beta$, with the smaller side of size $s'\le r+1$. The coefficient matrix before masking intersections is
\[
 \sqrt{N_\alpha N_\beta/N_{\alpha+\beta}}\,
 R_\alpha^\top\operatorname{diag}(a_i c_{i,\alpha+\beta}) R_\beta .
 \tag{13}
\]
Here $|c_{ik}|\le C$ by (7). Converting to the normalized ordered tensor divides by $\sqrt{\binom j{s'}}$ on the symmetric subspaces, by counting the orders of the two subsets. The displayed prefactor is at most $C D^{s'}$ by cancellation of falling factorials. There are at most $(D+1)^{2b}$ choices. To mask intersections retain red left and blue right sets, with red probability $s'/j$. The reciprocal survival probability on disjoint sets is at most $(Cj)^{s'}$. This costs a polynomial in $D$ even on levels close to $D$.

Now $|\beta|\ge r/2$, so use (4) there. For unit $u$, at most $3/\tau$ entries of $R_\alpha u$ exceed $\sqrt\tau$ in magnitude. Otherwise a subset of $\lceil2/\tau\rceil$ such rows contradicts the coherence row-sum bound. The weighted norm is at most $C(\sqrt\tau+\tau\sqrt{3/\tau})$ by regularity. For a coordinate contraction before masking, the maximum direction entry is $O(n^{-1/2})$ and masking only deletes columns. For a head restriction the maximum inner product with an active one-slot row is $O(n^{-1/4})$ by the color properties, also when restricted to the summand's one block by zero extension. The deletion correction has norm at most $C\sqrt{D/n}$ times the unmasked matrix Frobenius norm, by Cauchy on at most $D$ deleted indices per column. Before the scalar factor this Frobenius norm is bounded by (4) and $\|\operatorname{diag}(a)R_\alpha\|_F\le1$ for a one-slot left side. Pulling a direction back to each corner changes nothing in these bounds. Add the $p$ terms. This proves (12). In particular the largest coordinate influence, the squared $L^2$ norm of a Boolean derivative, is at most $D^2 n^{-2/5}$.

### Projected normal comparison

Replace all duplicated signs by independent normals in the small-band test in (11), retaining the polynomials as multilinear. The loss in the upper bound is $n^{-\Omega(1)}$ with widening $o(h)$. Here and later the following smoothing detail prevents an exponential loss in the number of heads. Interpolate every head bit by a smooth step within distance $\zeta=n^{-1/100}$ of its cut and take the multilinear extension of the desired bounded test in these bits. For each fixed bit pattern smooth the scalar interval and widen first by $2\zeta$. Partial derivatives through order three are $O(\zeta^{-3})$ for orders up to three by finite differences of bounded values. They are independent of every jump height. Head boundary probabilities cost $O(pK(\zeta+n^{-1/10}))$ by the scalar estimate and the normal density. In a one-coordinate replacement the vector is affine in that coordinate. Matching the first two moments and summing cubic remainders costs at most
\[
 C\zeta^{-3}(pK+2)^3\,3^{2D}
 \left(D^2 n^{-1/5}+pK\,O(n^{-1/2})\right)=n^{-\Omega(1)}.
 \tag{14}
\]
Use (12), sum of influences at most $D$ times variance, and the fourth-moment inequality of Loop 2 on each derivative. This works also with the polynomial absent.

In the **regular case only**, take $F=\Delta Z_{j_0}(g)$ at the selected degree $j_0=r$ or $r+1$, $Y=\Delta Z(g)-F$, $\nu=\mathbb E F^2\ge T^{-4}$ eventually. For any measurable shift $W$ of the Gaussian head projections, independent standard normal $N$, and bounded smooth $\phi$ with bounded first two derivatives,
\[
 |\mathbb E\phi(F+Y+W)-\mathbb E\phi(\sqrt\nu N+Y+W)|
 \le T^{-U}(\|\phi'\|_\infty+\|\phi''\|_\infty).
 \tag{15}
\]
Here are details about the growing degree. Project by $\Pi$ off the span of all head directions separated by color and copy. Each same-color Gram is $I+O(K n^{-1/4})$ in operator norm. The lost gradient of $F$ and its derivative have $L^2$ Frobenius norms $O_r(\sqrt{p r K}\,n^{-1/5})$ by (12), orthogonality of distinct monomials and the inverse Gram bound. With $\partial^*V=g\cdot V-\operatorname{div}V$, Gaussian integration by parts twice gives $\mathbb E(\partial^*V)^2=\mathbb E(\|V\|^2+\sum_{ij}\partial_iV_j\partial_jV_i)$. Since $\partial^*\nabla F=j_0 F$, this bounds the divergence error too. Cauchy bounds the projection loss in inner products with $\nabla\Delta Z$ with an additional $O(\sqrt D)$ factor.

In the unprojected product $\langle\nabla F,\nabla\Delta Z_j\rangle$, match $l$ slots between the two tensors including the differentiated one. The constant is $j_0\nu$ for $j=j_0$ and zero otherwise. For the rest, the $L^2$ cost per matching order is at most
\[
 \frac{j_0j\binom{j_0-1}{l-1}\binom{j-1}{l-1}(l-1)!
            \sqrt{(j_0+j-2l)!}}{\sqrt{j_0!j!}}\,
 \|A_{j_0}\otimes_l A_j\|_F .
 \tag{16}
\]
The product formula follows by multiplying the Gaussian generating functions $\exp(v\cdot g-\|v\|^2/2)$, which introduces the cross factor $\exp(v\cdot w)$. Their expectation gives the factorial norm, and symmetrizing can only decrease the tensor norm. Full matching of the **smaller** tensor can leave a nonconstant term. If $l<j_0$ apply (12) on $F$, otherwise $j>j_0$ and apply it on the other factor. The prefactor is $O_r(D^{2r+6})$, as $j_0$ is fixed. Consequently the sum of the divergence error and the $L^1$ errors in $\|\Pi\nabla F\|^2$ from $j_0\nu$ and in $\langle\Pi\nabla F,\nabla Y\rangle$ from zero is at most $T^{-3U/2}$ eventually by (5).

Interpolate by $\sqrt t F+\sqrt{1-t}\sqrt\nu N+Y+W$. In the differentiated expectation replace $j_0 F$ by $\partial^*(\Pi\nabla F)$, integrate by parts in the projected directions and in $N$, and cancel the two $\nu\mathbb E\phi''/2$ terms. The remaining factors are bounded by $C(1+t^{-1/2})$ times the above errors and derivative norms. Conditioning on the complementary projection keeps $W$ fixed. This proves (15). Apply it to the widened interval smoothed at width $h$ with $W=\Delta J$. Bounded normal density gives $O(h T^2+T^{-U}h^{-2})$, enough for (9).

### Irregular heads

At an irregular stop the first $\lfloor K/2\rfloor$ scaled weights exceed $(\tau/2)(1-\tau^2)^{-\lfloor K/2\rfloor/2}$ in magnitude by geometric norm decrease, hence exceed any fixed multiple of $pT$. Following (14), the Gaussian head sums separated by color and copy can be replaced by independent normals of variance $1/r$. Their covariance differs from $(1/r)I$ in norm by $O(K n^{-1/4})$ by the coloring. Couple by the positive square root and union bound changes of corner decisions using the normal density at width $n^{-1/10}$ and the second moment of the displacement. Total loss is $n^{-\Omega(1)}$.

For each large head its alternating sum takes $+1,-1$ with equal probabilities at least $T^{-2}$ eventually. Force each copy-zero contribution into $[t_i/r+1,t_i/r+2]$ and each copy-one contribution into $[-4r,-4r+1]$ **translated by $t_i/r$**. Exactly the all-zero corner accepts. The crude density cost of these particular boxes in both copies is $\exp(-t_i^2-O_r(|t_i|+1))\ge T^{-2}$ eventually by (1). Swapping the copies of one color reverses the sign. Independence and Chebyshev yield $\Omega(K T^{-2})$ such fair choices except with probability $O(T^2/K)$. After conditioning on which are useful and on all other values, flip orientations to positive weights. A band narrower than their minimum jump is an antichain, of probability $O(T/\sqrt K)$ by counting initial segments of random permutations. This proves (9) by (11).

**Attack.** A singleton suffix invalidates a diffuse normal comparison. Its maximum normalized weight is one, and even a single high-degree Hermite component of one ridge need not be normal. This is why (12) and (15) explicitly require regularity where used. Also, two colors do not annihilate the quadratic $x_1 x_3$ when its variables have different colors. The order of the box must exceed the full unbounded polynomial degree.

## Loop 4 · A relative scale for an arbitrarily large low-degree shift

A small absolute band alone is insufficient for a generator. The low-degree polynomial in (8) can have enormous variance and can be highly irregular. We build a decision tree for it alone, separately for each formal character pattern. This uses the influence strategy of [Diakonikolas, Servedio, Tan and Wan](https://theoryofcomputing.org/articles/v010a002/) with a different stopping argument for moving shifts.

For a restriction let $s$ be the remaining standard deviation of $P$, $\mu$ its mean and $I_j$ its influences. Stop on $s=0$ or $\max I_j\le\delta_0 s^2$. Otherwise query an index of maximum influence. Truncate after $T$ successive blocks of $T^{3000U}$ queries each. Call an unstopped terminal leaf deep. Set $L=T^{2000U}$, $V=T^{40U}$. Use the following scale $\lambda$ on that leaf or any earlier stop, with $\bar s$ a dyadic upper rounding in $[s,2s]$ (zero if $s=0$).
\[
 \lambda=\max\{\,\mathbf1_{\rm nonempty},\
             \bar s\cdot (L\ \text{if deep, otherwise }1)\,\}.
 \tag{17}
\]
If $\lambda=0$ the suffix is empty and the remaining comparison is a lookup on the head bits. Keep it exactly for each pattern. Otherwise
\[
 \operatorname{Var}(P/\lambda)\le1,\quad
 \max_j I_j(P/\lambda)\le\delta_0,\qquad
 \Pr\{\lambda>0,\ |S|\le a_0+4\omega\lambda\}=O(T^{-1/p}).
 \tag{18}
\]
The first two are conditional, the probability is global. We prove the latter in three cases.

**Ordinary stops at bounded scale.** For a nonempty suffix and $s\le V$, (9) suffices since $\omega(1+2V)=o(h)$. For an empty suffix handle every $s>0$ by the next argument.

**Ordinary stops at large scale.** Ignore $Z$ if present, outside a global exceptional set of probability $O(T^{-2})$ where $|Z|>T$. Divide by $s$. The resulting band in $P/s+J/s$ has radius at most $T^{-30U}$ eventually, including the empty case. Conditional on a leaf, head linear forms lose only $\mathrm{polylog}(n)$ coefficients and retain variances bounded below. Their means and cuts are arbitrary. Smooth this band and the head cuts at width $\xi=T^{-30U}$. Replacement as in (14) costs
\[
 O_r\big((K+2)^3\xi^{-3}(\sqrt{\delta_0}+K n^{-1/2})+
                  K(\xi+n^{-1/10})\big)=o(T^{-1}).
 \tag{19}
\]
This uses the conditional regularity of $P/s$ and fixed degree. To bound the normal probability, rotate $g$ to $g\cos v+g'\sin v$ with independent standard normals and uniform angle. At each angle the velocity is independent standard normal. The derivative of $P/s$ along the rotation is a polynomial of degree $\le r$ in position and velocity with squared norm $\sum I_j/s^2\ge1$. By [Carbery–Wright, in the Gaussian form of Lemma 2 here](https://cseweb.ucsd.edu/~dakane/DiffuseDecomposition.pdf#page=6), the probability that its magnitude is $\le\sqrt\xi$ is $O_r(\xi^{1/(2r)})$. The version with first absolute moment gives the same bound by the fourth-moment inequality and interpolation. On each circle there are at most $2K$ head changes. Split also at the zeros of the derivative and its crossings of $\pm\sqrt\xi$, at most $O(r)$ more by trigonometric degree, ignoring constant pieces with no qualifying slope. On the remaining monotone pieces the angle length in the enlarged band is $O(\sqrt\xi)$ each by the mean value theorem. Thus the cost is $O_r(\xi^{1/(2r)}+(K+r)\sqrt\xi)=o(T^{-1})$. This step allows arbitrary jump heights.

**Deep paths.** The following estimate is uniform in any fixed real $c$, with $\mu_f,s_f$ at a final leaf:
\[
 \Pr_{\rm path}(\text{deep},\ |\mu_f+c|\le 100 L s_f)=O(T^{-2}).
 \tag{20}
\]
Here are details to address the possibly tiny scale. At a query, the expected drop of $\sum I_i$ is exactly the queried influence by orthogonality after averaging the queried sign. While active this is at least $\delta_0\sum I_i/r$. Charge zero potential to stopped paths. Thus, given the start of any block with deviation $s>0$, the expected squared deviation at its end, counted only on continuing paths, is bounded by $\varepsilon s^2$ with $\varepsilon=r\exp(-T^{1000U}/r)$. The remaining expected squared deviation cannot increase. For $Y=P+c$, $\mathbb E Y^2\ge s^2$ and $\mathbb E Y^4\le 9^r(\mathbb E Y^2)^2$ at that node. Consequently $\Pr(|Y|\ge s/2)\ge c_r>0$ by Cauchy. The probability of continuing with $|\mu_{\rm end}+c|\le s/4$ is at most $1-c_r+16\varepsilon$, by the conditional variance bound. On the other hand, the probability of continuing and later being deep with $|\mu_f-\mu_{\rm end}|>s/8$ or $100 Ls_f>s/8$ is at most $C L^2\varepsilon$, by conditional Jensen and total variance. Thus the event in (20) requires the small-mean test at each block except with probability $O(TL^2\varepsilon)$. Multiplying the conditional bounds proves (20).

To use it for $J+Z$, resample all queried bits once in their query order, **retaining the old transcript**. The resulting input $x'$ is uniform independent of the transcript. Just before a refresh, conditional on previous old answers, the current input is uniform and the next index is fixed. Hence (12) and summation over the path bound the $L^2$ change of $Z$ by $n^{-1/5}\mathrm{polylog}(n)$ and the change of each head linear form by $n^{-1/2}\mathrm{polylog}(n)$. Outside probability $o(T^{-2})$, the heads agree and the change in $Z$ is $\le h$ by the scalar interval estimate and Markov. Empty suffixes have $Z=0$ exactly. Also $|P-\mu_f|\le T^2s_f$ except with probability $T^{-4}$. For nonempty suffixes with $Ls_f<a_0$ use (9) directly. In all other deep cases the event of (18) now forces $|\mu_f+J(x')+Z(x')|\le100Ls_f$. Apply (20) by independence. This proves (18).

**Attack.** A lexicographic linear form with successive coefficients decreasing by a factor ten may never have a regular nonconstant suffix. Also $J$ could absorb the current conditional constant. Claiming every deep leaf has a fixed answer fails. The independent refreshed shift and the estimate over paths in (20) are both essential.

## Loop 5 · Can one replace whole buckets at quasipolynomial cost?

Let each coordinate independently choose one of $B$ buckets uniformly. Write $x^{(b')}$ for the input with bucket $b'$ replaced by fresh signs and $d_{b'}F=F(x)-F(x^{(b')})$. Expectations below include the partition. We adapt the bucket replacement idea of [Meka and Zuckerman](https://arxiv.org/abs/0910.4122). The key new issue is controlling the large degree of $Z$ at this accuracy.

For a fixed degree-$<r$ polynomial $G$ with variance at most one and influences $\le\delta_0$, and for a dyadic head form,
\[
 \sum_{b'}\mathbb E|d_{b'}G|^4\le C_r(B^{-1}+\delta_0),\quad
 \sum_{b'}\mathbb E|d_{b'}z_i|^4\le C(B^{-1}+n^{-1}).
 \tag{21}
\]
Indeed for a fixed bucket the squared second norm is twice the squared Fourier mass hitting it, at most twice the sum of its influences. Apply the fixed-degree fourth moment bound and average the squared sum. The total influence is bounded and distinct coordinates collide with probability $1/B$.

For $Z$ on the **unrestricted** cube we claim
\[
              \sum_{b'}\mathbb E|d_{b'} Z|^4
              \le C_r T^{300}/B+n^{-1}.
 \tag{22}
\]
For one $Q_i$, (6) is Lipschitz with constant $O(T^{60})$ when both forms are in the box. The exceptional fourth moment is smaller than any fixed inverse power of $T$ by the eighth moment calculation, including the other endpoint by Cauchy. Subtract the fixed-degree part. That projection has bounded norm and maximum influence $O_r(1/n)$ by symmetry of squared coefficients within each block. Thus the single-row sum is $O_r(T^{240}(1/B+1/n))+O(T^{-10000U})$. In the fourth-power expansion of $Z$, terms with one label repeated four times or two labels each repeated twice cost at most a constant times this bound by Cauchy and $\sum a_i^2\le1$.

Consider a term with a **singleton row label**. For a specified bucket, expand the four differences and fix which factors use the resampled input. For four multilevels of degrees $j_i\in[r,D]$, use ordered distinct coordinate slots within each factor, with a coefficient bounded by $(CD)^{CD}n^{-\sum j_i/2}$ by block symmetry, (7) and $n_l\ge\kappa n$. Each slot carries its row sign. Partition all slots by equality of their underlying coordinate. Each class must have size two or four, with at most one slot per factor, since sign expectations vanish for an odd total. Averaged over the bucket, each class contributes also a scalar in $[0,1]$ depending only on which factors are resampled. Indeed a split between old and fresh copies must have even counts in each. These scalars factor over distinct coordinates and are independent of their names.

For each consistent class pattern sum the signs over distinct coordinates of the prescribed blocks. Expand distinctness by inclusion-exclusion over collisions of the classes, equivalently the partition Möbius formula with coefficients $\prod_C(-1)^{|C|-1}(|C|-1)!$ on groups $C$ of merged classes. This formula follows by grouping signed permutations by their cycles, whose signed sum on any nonsingleton set is zero. All patterns, orderings, multilevel choices and absolute Möbius costs together are $(CD)^{O(D)}$. Each resulting free coordinate has a trivial sum bound $n$. Charge it its share $n^{-m/2}$ of the normalization if it contains $m$ slots. When $m=2$ and it meets the singleton row, the two labels differ and (1) saves $n^{-1/4}$ after normalization. For $m\ge4$, $n^{1-m/2}$ saves at least $n^{-1/4}$ **per singleton-row slot** even if signs cancel in the product. Other coordinates cost at most one. There are at least $r$ singleton-row slots. Thus the absolute averaged contribution per row tuple is bounded by
\[
 (CD)^{O(D)}n^{-r/4},\qquad
 B\left(\sum_i |a_i|\right)^4 (CD)^{O(D)}n^{-r/4}\le n^{-1}.
 \tag{23}
\]
This proves (22) with slack, using $B=n^{o(1)}$. The argument uses cancellation after averaging over buckets, before taking absolute values of the coordinate sums.

**Attack.** Four distinct sign rows can have product identically one. For example four distinct binary characters with labels of XOR zero are orthogonal in pairs. Charging a coherence saving to a four-way sign sum would be false. Its saving here comes entirely from the number of free coordinates.

### A common partition and both decision trees

Fix each formal character choice, refine the two trees by reading both transcripts consistently, and denote the joint leaves by $E$. Their indicators are subcubes, and the total number of queried bits is bounded by $m_0=2T^{3000U+1}$. Keep **each individual leaf's original scale**. On $E$ form a vector $V_E$ of all head forms and $(P+Z)/\lambda$ for each nonlookup output. Dimension is at most $m=2K+2$. For a fixed partition compute
\[
 \mathcal A=\sum_{\text{formal choices}}\sum_E \Pr(E)
       \sum_{b'}\sum_{j}\mathbb E_E |d_{b'}(V_E)_j|^4 ,
 \tag{24}
\]
where only free signs in the leaf are resampled, and $\mathbb E_E$ is uniform on that subcube **without parity conditioning**. We have
\[
 \mathbb E_{\rm partition}\mathcal A
 \le C_r\left(\delta_0+(K+T^{300})/B+ (K+1)/n\right).
 \tag{25}
\]
Here constants also cover the fixed number of parity choices, $\kappa,A,b$. To justify refinement, for any fixed bucket and function, average the within-leaf fourth differences over a partition into subcubes. The two draws share the outside signs and both belong to the leaf. Subtract their common reference, the mean given outside signs **before** refining. By $|a-b|^4\le8(|a|^4+|b|^4)$ and Jensen this average is at most 16 times the unrefined fourth difference. Apply this first inside each individual tree leaf for $P/\lambda$ using (18),(21), and directly on the full cube for heads and $Z$ using (21),(22). When $Z$ is present $\lambda\ge1$. This proves (25) even though a second tree can destroy conditional regularity.

Take a partition minimizing the computable (24) over a $4D$-wise independent uniform bucket family. To simplify exact generation, round $B$ up to a power of two throughout the bucket argument, changing bounds by at most constant factors. Each expanded moment sees at most $4D$ coordinates, so the average is unchanged. One explicit family evaluates a random degree-$<4D$ polynomial over a binary field of size the next power of two at least $\max(n,B)$ at distinct points, retaining the requisite binary coordinates. Vandermonde invertibility proves the property. Construct the field by trying monic polynomials and testing divisors up to half the degree. The search is polynomial in the field size. The seed length and evaluation cost after enumerating seeds are respectively polylogarithmic and quasipolynomial. In (24) one may expand on two independent copies and integrate signs exactly.

### Matching moments with parities

Use independent generators for the buckets. Inside a bucket partition positions by their incidence vector in **all** requested parity masks, including the peeled block masks of both banks. For each nonempty type generate a uniformly fair product sign independently. To generate a string of length $l$ with that product, put $k=m_0+4D$ and do the following.

* For $l\le k+1$ draw $l-1$ independent signs, then force the last.
* Otherwise generate $2k$-wise independent fair signs $e_1,\ldots,e_l$ by the field construction and output
\[
          x_j=e_j e_{j+1}\ (1\le j<l),\qquad x_l=c e_l e_1 ,
 \tag{26}
\]
with $c$ the drawn product. A test of $k$ output coordinates sees at most $2k$ underlying signs. Any nonempty proper subset of cycle edges has a vertex of odd incidence and hence product expectation zero. Thus the first $k$ moments match conditional on $c$.

Consequently in each bucket the generator matches the joint law of the product labels and any at most $k$ coordinates. Given a joint leaf and all product labels, feasible conditioning is identical in probability to true uniform and remaining moments through $4D$ agree. Buckets stay independent under this conditioning since the leaf just fixes coordinates. Their conditional laws need not be product on individual signs. The total seed length is $O(B(k+1)\log(n+2))$ up to fixed constants, with the same asymptotic bound for short types.

**Attack.** At length five let the first four signs be uniform subject to even parity and force the fifth by the prescribed product. Even though the prefix is three-wise independent, the last sign is constant conditional on that product. The probe checks this failure and the amount of slack needed in a prefix example. The cycle in (26) avoids a distinguished last unprotected sign.

## Loop 6 · Certify the pair and bound every split

Define a $C^4$ step $H_*(y)=\sum_{i=5}^9\binom9i u^i(1-u)^{9-i}$ for $u=\min(1,\max(0,(1+y)/2))$. Its derivative in the open unit $u$ interval is $630u^4(1-u)^4$. A convenient bound on each derivative through order four in $y$ is $10^{10}$ by expansion. Use independent interpolated head probabilities $H_*((z_i-u_i)/\omega)$ for each occurrence. This is a deterministic multilinear interpolation, summing over all bit patterns. For fixed bits we know $J$. For each nonlookup output use the following smooth estimate and band charge with $l=\omega\lambda$:
\[
 Q=H_*(S/l),\qquad
 C_0=H_*((S+a_0+2l)/l)-H_*((S-a_0-2l)/l).
 \tag{27}
\]
For lookup use the exact comparison and zero charge. Combine the two $Q$'s by multilinear extension of the requested predicate, with the actual character values. Interpolate this predicate estimate and **each** of the two $C_0$ charges over the heads. Call the resulting three functions $F_*,C_1,C_2$. They are bounded in $[0,1]$. On the correct head pattern the charge equals one on $|S|\le a_0+l$ and vanishes outside $|S|\le a_0+3l$. Thus under uniform signs the error of $F_*$ is bounded pointwise by $C_1+C_2$ plus the indicators of any residual exceeding tolerance or any head lying within $\omega$ of its cut. This includes equality in the original weak tests. By (18) and the head boundary estimates both charges have expectation $O(T^{-1/p})$.

Each of the three smooth functions, viewed on a fixed leaf and formal parity pattern as a function of $V_E$, has partial derivatives of order four bounded by $10^{60}\omega^{-4}$. Indeed a derivative on a head acts on the step and takes a finite difference of bounded continuations, and repeated derivatives on the same head act on the same step. Top derivatives act on the scaled score alone. The degree-nine derivative bound above, at most four differentiations and the two summands in a charge suffice. Neither the top weights nor the number of bit patterns multiply this bound.

Write $\mathbb E_G$ for exact averaging over the generator. For each test $F$ just described,
\[
           |\mathbb E_G F-\mathbb E F|
                 \le \mathcal B=10^{62} m^3\omega^{-4}\mathcal A .
 \tag{28}
\]
To see this, condition on the joint leaf and all bucket type products as in Loop 5. Replace one bucket at a time. With all other signs fixed, Taylor expand at the vector of **ordinary free-bucket means** of $V_E$, dropping the product constraints in that center only. Values and center are polynomials of degree at most $D$. The first three orders match by (26). Each remainder is bounded by $10^{60}\omega^{-4}m^3$ times the sum of fourth powers of component increments, by the fourth derivative along the line. These powers match their fully uniform **conditional** moments even in intermediate hybrids, by independence across buckets and degree at most $4D$. Undo the product conditioning with its true probability. For an upper bound sum over formal patterns even where the type products would select another one. We are left with ordinary free signs on the leaf, so Jensen against an independent free-bucket copy gives (24). The two remainders fit (28). In particular there is no inverse probability of a rare joint leaf. Equations (5),(25) imply $\mathcal B=o(T^{-1})$.

Return $\mathbb E_G F_*$ with the following error clipped at one:
\[
 \mathbb E_G(C_1+C_2)+3\mathcal B+
 \sum_{\mathrm{heads}}\Pr(|z_i-u_i|\le\omega)+
 \sum_{\mathrm{nonempty}}\mathbb E e^2/a_0^2 .
 \tag{29}
\]
Use a sum over formal choices as well if they affect the residuals or heads. The pointwise bound and (28) prove finite soundness, and applying (28) again to the charges proves the claimed rate. The width in (27) is applied **after** fixing the head, avoiding any Taylor term with a huge jump height.

**Bit implementation.** For polynomial, head and Walsh second moments use exact rational arithmetic. A signed block-sum count has a binomial distribution. For a Walsh coefficient subdivide each block by membership in the mask, summing the appropriate alternating binomial counts. For two rows subdivide by agreement or disagreement of their signs after orienting by the first row. This computes original pair moments, including ties, in polynomial time at fixed $b$. Expand the known polynomials and parity terms and integrate the row cross terms by the same single-mask count. Thus (8)'s actual error moment is available directly by squaring the difference, with constants included. There is no need to approximate probabilities of rare joint comparisons numerically. The coefficients of (6) can be expanded by the Chebyshev recurrence and polynomial arithmetic. All tree decisions can use exact second moments and comparisons of squared rationals. The scale and widths in (27) are rational. There are $n^{O(D+r)}$ raw monomials per bounded product, $2^{O(K+m_0)}$ leaf and pattern combinations up to fixed factors, and quasipolynomially many generator and partition seeds. All intermediate rational lengths are quasipolynomial by these bounds, using common denominators for sums and polynomial powers. For lengths with $T<2$, $D<r+1$, $2D\ge\min n_l$, or $m_0\ge n$, one may simply use the trivial bound one. Even where asymptotic estimates are ineffective, (29) is computable. The exponents make this an asymptotic construction only.

### Rank without a conditional correctness assumption

For each fixed formal character pattern use the hard bit $g=[S\ge0]$ with lookup cases exact. Its disagreement with the bit of (8) is $O(T^{-1/p})$ by (9) and (8), and zero in the empty case. Independently flip each sign with probability $\rho=T^{-6000U}$ to give $y$. Then
\[
       \Pr(g(x)\ne g(y))=O(T^{-1/p}),\qquad
       \sum_{|I|\ge\lceil1/\rho\rceil}\widehat g(I)^2
                              =O(T^{-1/p}).
 \tag{30}
\]
Indeed the chance of flipping a queried sign along the original path is at most $m_0\rho$. Conditional on the leaf and no such flip the other signs still have ordinary noise, and $P/\lambda$ changes in mean square by at most $4r\rho$ by its Fourier expansion. For $Z$ use the unconditional $O(D\rho)$ mean-square bound, since whenever it occurs $\lambda\ge1$. The chance of a change larger than $\omega$ in either normalized term is negligible by Markov. Each head changes only near its boundary or upon a large linear displacement, costing $O(\omega+n^{-1/10}+\rho/\omega^2)$ each. Apply (18) at the original input. Lookups need only their path and heads. The second assertion follows since the squared noise difference weights each squared Fourier coefficient by $2(1-(1-2\rho)^{|I|})$. This proof does not condition the head or $Z$ estimates on a favorable path.

Truncate the Fourier series in (30) separately per pattern and combine with the exact pattern indicators, products of factors $(1\pm\chi_S)/2$. All resulting terms are characters, each of rank one on every split, also after arbitrary pinning. The squared approximation error on the whole cube is bounded by a constant times the sum of the unconditional errors. If extra bits were conditioned first, multiply each approximant by the corresponding subcube indicator, also rank one, then sum. No accuracy is asserted on arbitrary pinned subcubes.

For the direct hardness transfer let $m'=\lfloor N/3\rfloor$ for total length $N$, use binary data coordinates $x$ and $2m'$ binary seed coordinates $y$ and ignore leftovers. Take the fixed cubic from 59W,
\[
 G(x,y)=\sum_{0\le i<j<m'} y_{i+j}x_i x_j\pmod 2 .
 \tag{31}
\]
Choose two disjoint data sets of size $q=\lfloor m'/3\rfloor$ avoiding the $o(N)$ designated positions, independently of seed values. Pin everything else. The target sign has normalized operator norm $2^{-h_y/2}$ for binary rank $h_y$ of the cross matrix $(y_{i+j})$ between these sets. Indeed rows are characters up to local signs and each distinct row occurs $2^{q-h_y}$ times. For every nonzero left selector $v$ its $q$ seed forms are independent by the distinct leading degrees of $X^j\sum_i v_i X^i$. Hence $\mathbb E 2^{q-h_y}=1+(2^q-1)2^{-q}<2$ by counting the kernel. For the signed approximant $R_*$ of rank $d_*=2^{o(N)}$, divide pinned matrices by $2^q$. Nuclear norm is at most $\sqrt{d_*}$ times Frobenius norm, so Cauchy over pins gives
\[
 |\mathbb E(-1)^G R_*|\le\sqrt{2^{1-q}d_*}\,\|R_*\|_2 .
 \tag{32}
\]
The global norm is bounded. Paying the root-mean-square approximation error proves the stated hardness. The language is uniform by direct evaluation. If designated bits include seed positions, the expectation is still over the full seed and the global approximant includes all faces.

**Attack.** Taking accurate marginal means and multiplying them fails even for two identical unbiased outputs. Formula (28) estimates the joint predicate on the common generator. Likewise, low rank only on a split chosen separately for each seed would not justify (32). The approximant above works on every split before seeing the seed.

## Reproduction and limitations

From this directory run

~~~sh
taskset -c 3 python3 probe_seam60w.py
taskset -c 3 python3 -O probe_seam60w.py
~~~

Python 3.14.10 returned byte-identical stdout in both modes, 11,384 checks. A separate in-memory syntax-tree pass found no assertions or floating constants and checked that all 699 executed true divisions returned fractions. The 16,926-byte source and stdout SHA-256 digests, respectively, are

~~~text
3ab91188161848afc18caf5d2c1b6c4e953490f84cda4d866e3722f3316e8ea3
1482b3bfff6293304f5713ed90765f3c3e23f5759d1e08f72a0c2cea7f2ecfd9
~~~

The two-block peel gives unnormalized high energies $(768,384,384,384,576)$ on five labeled cutoffs. The three-color alternating square sum is 174080. The projected integration-by-parts fixture uses 64 test monomials and a noncoordinate projection with a nonzero Hessian correction. Other checks cover Hermite and integrated Chebyshev identities, both jump orientations, nonconstant full contractions, fourth moments under resampling, the tree potential and refreshed transcript, parity conditioning and exact cycle fibers, band endpoints, noise weights and scale exponents. Two 59W regressions independently check the two centered quadratic contributions and distinguish the signed totals $-1$ and $3$ when left signs are erased.

From the repository root the mutation tool was run at seeds 60, 160 and 260, both with its default samples and with 16 draws per seed and optimized replay. All 48 expanded draws on the final source failed by exception in both modes, including the default prefixes. There were 1,536 candidate edits, with possible repeats across seeds. Separately 104 targeted substitutions each raised an arithmetic error in both modes. They included changes to the two centerings separately and together, both character factors, weak ties, complements, collision signs, box orientations, projected derivatives, parity indices, interpolation endpoints and scale exponents. Development runs exposed untested labels, equalities at boundary points, an index wrapping through the end of a Python sequence and equivalent operations on disjoint masks. These were addressed by independent label and boundary checks or by removing redundant operations. The mutation sample is not exhaustive.

These finite checks do not verify an asymptotic theorem or execute the full generator at its eventual parameter sizes. The main points for independent scrutiny are the fixed-side estimate (12), the refreshed deep-path estimate (20), the singleton cancellation in (23) and removal of product conditioning in (28). The rate exponent is extremely small. The result allows a common fixed block partition with arbitrary row-specific magnitudes and a slowly growing central range of cuts. It does not remove coherence, allow all cutoff sequences, handle arbitrary coordinate-by-coordinate magnitudes or settle the rank question outside these hypotheses.
