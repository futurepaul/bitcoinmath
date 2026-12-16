# Seam 23A · Counting translated products by exposing only needed differences

## Results and limits

Here are the deterministic exact times proved below. The input descriptions are explicit, depth and fan-out are unrestricted, and all algorithms in the table use polynomial space. The clock is $O^*(2^{\gamma s})$ with $s$ the number of products **per original program**, or the number of equations in the cyclic problem. For each counting application on $n$ bits the fixed-ratio saving applies at $s\le cn$ for every fixed $c<1/\gamma$.

| Problem | Verdict | $\gamma$ | Main change from 22A |
|---|---|---:|---|
| Single affine readout | **ESCALATE** | $2321/2837=0.81811772\ldots$ | Combine the two exceptional terms of the six-bit identity, retaining one signed unary weight. |
| Arbitrary cyclic $Z=AB$ | **ESCALATE** | $1139/1250=0.9112$ | Retain rank in the transition from triples to forbidden pairs. |
| One raw operand, syntax (4) | **ESCALATE** | $20000/20973=0.95360701\ldots$ | Reverse masks in the row space or a single symbolic scan with a weighted count of feasible masks. |
| General translated pair | **ESCALATE** | $2106480000/2106926607=0.99978802916\ldots$ | Test differences adaptively under the valid-string law. Sum over common unknowns inside the raw-input sum. |

* **ESCALATE the counting transfer.** The common hierarchy word of §5 escapes $\mathrm{MC}(\lfloor cN\rfloor)$ for every fixed $0\le c<2106926607/2106480000=1.00021201577\ldots$. This improves the **saving in the paired exponent** by a factor above 111. **MUTATE** at $1.01$ and $3$. The single-output reciprocal $2837/2321=1.22231796\ldots$ does not transfer by dropping pair terms.
* **Separate structural result.** [Braulov et al., Theorem 1.1](https://arxiv.org/pdf/2612.22834#page=3) already give $3N/2-O(\log N)$ in $\mathsf P$ via directional affine dispersers. Thus for the class exclusion alone every fixed $c<3/2$ is covered by that external result. I give the short argument in §5. This involves no general paired counter.
* **KILL** linear marginal penalties for the local verification task, and even short adaptive exact marginal transcripts for checking equality of arbitrary tables. **MUTATE** the general verifier question. A signed one-body optimum can itself encode a counting problem. A universal fake balanced word does not exist.
* **KILL** the inference of a critical fixed $c$ from ETH or SETH. §7 gives packing bounds, an exact sharp sparsification example at one clause per variable and a width-independent obstruction at three clauses per variable. These distinguish a particular reduction's budget from the complexity of unrestricted MC. No universal ceiling at $3$ is obtained.

The starting points are [22A §§1–5](../seam_22a_dual_fourier_past_1p185_and_paired_3n/SEAM_REPORT.md), [21A §§1,5](../seam_21a_highdeg_3n_influence_and_pcp_door/SEAM_REPORT.md) and [17B §§1,5](../seam_17b_williams_6n_codesign/SEAM_REPORT.md). These are mathematical arguments for review with a [finite probe](probe_seam23a.py). No priority claim is intended.

## 1 · A smaller unary recurrence and the dual clock

Bits, affine forms, phases and row operations are over $\mathbb F_2$. Costs, multiplicities and signed sums use ordinary arithmetic. Logs are binary. $O^*$ suppresses polynomial bit cost in the supplied input and variable counts. A program has raw bits $x$, product bits $z_i=A_iB_i$ with operands affine in $x,z_{<i}$, and an affine readout $L$. From $T=\sum_x(-1)^L$ recover the number of ones as $(2^n-T)/2$. Ranks always refer to homogeneous parts. Empty products and empty sums of bits have their usual identities.

### 1.1 · Fourier and Gaussian operations

For $s$ arbitrary affine triples $(Z_i,A_i,B_i)$ on $v$ variables, sum $(-1)^L$ over the solutions of $Z_i=A_iB_i$. Let $D$ be the rank of all $3s$ rows. With bars denoting homogeneous parts and subscript $0$ denoting constants, solve
\[
 \bar L+\sum_i(l_i\bar Z_i+a_i\bar A_i+b_i\bar B_i)=0.
\]
On failure return zero. On the resulting space of dimension $3s-D$ sum
\[
 2^{v-2s}(-1)^{L_0+\sum_i(l_iZ_{i,0}+a_iA_{i,0}+b_iB_{i,0})}
 \prod_i F(l_i,a_i,b_i).
 \tag{1}
\]
Here $F(0,0,0)=2$, the other $F(0,a,b)$ vanish and $F(1,a,b)=(-1)^{ab}$. Summing the four characters on the graph $Z=AB$ gives normalized coefficients $F/4$ on the three-bit cube. Substitution followed by orthogonality proves (1), including for dependent masks.

Quadratic signs under affine constraints cost polynomial time. Solve the constraints, then remove cross terms by
\[
 \sum_{a,b}(-1)^{ab+aU+bV+W}=2(-1)^{W+UV}
\]
for affine $U,V$ in the remaining variables. A variable without an internal neighbor instead gives twice the indicator that its coefficient vanishes. External variables may remain symbolic. Constraints can first be inserted by $[u=0]=\frac12\sum_t(-1)^{tu}$. The symbolic result is zero or a scalar times an affine-space indicator times a quadratic sign.

### 1.2 · Five unary factors in three calls

Write $w_j(0)=j,w_j(1)=1$ for $j=2,3$. For five arbitrary affine bits $y_1,\ldots,y_5$ put $p=\bigoplus_i y_i$, append $y_6=p$ and set $Q=\sum_{i<k\le6}y_i y_k$. Then
\[
 \prod_{i=1}^5 w_j(y_i)=
 w_j(1+p)\left(\frac{j^3+j}{2}+\frac{j-j^3}{2}(-1)^Q\right)
 +(j^4-1)[y_1=\cdots=y_5](-1)^{y_1}w_j(y_1).
 \tag{2}
\]
Indeed for even integer weight $h$ on six bits, $j^{6-h}$ equals
$(j^4+j^2)/2+(j^2-j^4)(-1)^{\binom h2}/2$ at $h=2,4$. At $0,6$ add $j^6-j^2,1-j^4$ respectively. Multiply by $w_j(1+p)/j$. The two corrections become $j(j^4-1)$ and $-(j^4-1)$ on the common all-equal flat. This last step merges the exceptions in [22A §1.3](../seam_22a_dual_fourier_past_1p185_and_paired_3n/SEAM_REPORT.md). No independence is needed.

Each term removes four weights net. The signs stay quadratic and equalities are affine. If neither type occurs five times, evaluate at most $2^8$ ordinary Gaussian sums by pinning all remaining arguments. Thus $m$ unary factors on $k$ bits cost $O^*(2^{\min(k,m\log(3)/4)})$ using enumeration as the alternative. An all-equal test may already hold identically.

### 1.3 · Low ranks and a second transform

Use
\[
 a=1145/2000,\qquad b=339/2000,\qquad x=837/2000
\]
as cost parameters, separate from bit and input names. On an affine domain of dimension $k$, allow a quadratic sign and $m$ unary weights or binary factors
\[
 f(l,c)=\begin{pmatrix}2&0\\1&1\end{pmatrix}_{l,c}.
\]
Exponent $ak+bm$ suffices. If $l=0$ require $c=0$ and multiply by two, and if $l=1$ delete the factor. For variable $l$ with dependent $c$, the value of $c$ at $l=0$ either forces $l=1$ or leaves $w_2(l)$. For independent $l,c$, branch into $l=c=0$ and $l=1$, losing $2a+b,a+b$. The unary bound follows from $\log(3)(1-a)\le4b$ by convex combination.

In (1) maintain $m$ unresolved triples, $f_*$ fixed-one quadratic terms, current dimension $k$, and potential exponent
\[
 P=xk+(a-x)(m+f_*)+bm.
\]
Constant $l=0$ forces both other bits to zero with scalar two. Constant $l=1$ adds $ab$ (the local bit product) to the sign and transfers one factor to $f_*$. Force a variable $l$ to one if the zero triple is impossible. All restrictions and forced moves weakly decrease $P$. For a rank-three triple split into the zero triple and $l=1$. The losses are $2x+a+b,x+b$.

Once only ranks one and two remain, every unresolved triple contains zero in its image. At rank one the absolute factor is $w_2(l)$. At rank two choose a second independent bit $c$ from the other two. The absolute factor is $f(l,c)$. The sign on the support can be made linear, since the other bits are homogeneous combinations of $l,c$ and $lc=c$ there. The only remaining quadratic terms come from the $f_*$ transfers.

Let $d\le2m$ be the number of arguments of these unsigned factors, with joint rank $t$. The following representations have dimensions bounded by $k,t,d-t+2f_*$ respectively.

1. Stay on the current space.
2. Make all $d$ arguments external, constrain them to equal the original forms, and sum out the old variables. Support is contained in the rank-$t$ image.
3. Fourier-expand just these unsigned factors, and sum out the old variables against the new characters. The normalized transforms are $f(v,u)/2$ at $(u,v)$ and $w_3(u)/2$ for $w_2$. For the support bound, the radical of the polar form of the old quadratic has codimension at most $2f_*$. Translating by any element in that radical changes the old phase by a constant. A contributing frequency must agree with those changes on the radical. The resulting linear tests on frequencies have rank at least $t-2f_*$ by restriction of a rank-$t$ map.

Use the first when $k\le m+f_*$, otherwise the second if $t\le m+f_*$ and the third in the remaining case. Thus $K\le\min(k,m+f_*)$ suffices. Now $aK+bm\le P$. The new quadratic need have no rank promise after the transform.

For integer certificates put $q=10^8$, $A=67245052,X=74820215$. For $(U,p)=(A,1145),(X,837)$ check $(U-1)^{2000}2^p<q^{2000}\le U^{2000}2^p$. The tests
\[
 [A(q+A)]^{2000}<2^{339}q^{4000},\qquad
 [X(q^2+XA)]^{2000}<2^{339}q^{6000},\qquad 3^{855}<2^{1356}
\]
certify both splits and the unary interpolation. Hence child budgets sum to at most the parent budget. Polynomial depth suffices to charge all internal and failed nodes.

### 1.4 · Single output

The general dual time exponent is $(3158s-837D)/2000$. A circuit has $v=n+s$ and $Z_i=z_i$, so $D=s+r$ for raw operand rank $r$. A raw readout outside that raw span gives cancellation on fibers. Otherwise enumerate the $2^r$ operand images with multiplicity $2^{n-r}$, or run (1). Every input has a unique trace. The crossing gives
\[
 \min\left(r,\frac{2321s-837r}{2000}\right)\le \frac{2321}{2837}s.
 \tag{3}
\]

## 2 · Arbitrary cyclic products

For $u$ equations in any number of common bits, solve extra affine constraints first. Count unsigned solutions. An affine sign, if desired, costs two restrictions. If $D\ge399u/250$, the dual exponent from §1 is at most $1139u/1250$. Otherwise use the following joint rank budget
\[
                       (11D+28u)/50.
\]
For a rank-three triple branch on $A$, imposing $A=Z=0$ or $A=1,Z=B$. Both children lose at least two joint dimensions and one equation, paying exactly one bit or more. The rank drop follows by restricting the full image to two independent coordinate equations before projecting away the triple.

At lower rank the local affine image contains at most four points. An empty accepted set fails. One or two accepted points or the whole image give affine restrictions or deletion. Iterate. A three-point subset of a plane excludes one joint value of two independent forms, hence becomes $ab=0$ after complements. For $t$ such pairs of joint rank $d$ choose the cheaper of the following clocks.

* Split into $a=0$ and $a=1,b=0$ and simplify degeneracies again. The drops one and two in rank give exponent $434d/625$, since for $V=61796628$ we have $(V-1)^{625}2^{434}<q^{625}\le V^{625}2^{434}$ and $V(q+V)<q^2$.
* Expand each indicator with normalized coefficients $(3,1,1,-1)/4$. Orthogonality leaves $2t-d$ frequency dimensions. Enumerate those frequencies with the signs from argument constants and the full domain multiplicity.

The minimum is at most $(11d+28t)/50$. Indeed $434/625<25/36$, and $\min(25d/36,2t-d)$ meets the budget line at $d=72t/61$. The first slope is larger than $11/50$, the second is smaller. With no constraints count all free assignments. At the dispatch point the two root upper bounds are $0.91112u$ and $0.911074u$, both below $0.9112u$. The probe checks the rational comparisons. Keeping $d$ in the endgame avoids charging for a rank that earlier splits already consumed. This still misses $0.88$.

## 3 · One raw operand without a prefix loss

Consider
\[
 z_i^\kappa=(A_i+\kappa\alpha_i)(B_i+\kappa\beta_i+E_i z^\kappa),
 \qquad \kappa=0,1,
 \tag{4}
\]
where $A_i,B_i$ are raw affine, $E$ is strictly lower triangular, and $\alpha_i=1$ or both $E_i=0,\beta_i=0$. We allow unrelated affine readouts with trace masks $c^0,c^1$. The goal is the signed sum of their XOR. Write $r=\operatorname{rank}E$.

### 3.1 · Reverse propagation

At a given input the reverse coefficients are unique. With componentwise multiplication define
\[
 u=\lambda^0 A,\quad v=\lambda^1(A+\alpha),\quad
 \lambda^0=c^0+E^Tu,\quad \lambda^1=c^1+E^Tv,\quad
 p=u+v,\quad t=\lambda^0+\lambda^1=c^0+c^1+E^Tp .
\]
These follow by backward substitution. The phase left in addition to the raw readouts is $p\cdot B+v\cdot\beta$.

First algorithm. Guess both $\lambda^\kappa$ in the corresponding translates of $\operatorname{im}E^T$. Then $u,v$ are affine, both defining equations are affine tests, and the residual phase is quadratic. Each input passes one guess. This costs exponent $2r$, avoiding forward trace guesses and their character expansions.

Second algorithm. Generate $p$ in descending order. At position $i$, $t_i$ is a constant and $\lambda_i^1$ is affine under constraints imposed so far. Test both values of $p_i$ by the following rules, dropping inconsistent children.

| Case | Require | Propagate as $v_i$ |
|---|---|---|
| $\alpha_i=t_i=1$ | $p_i=A_i+\lambda_i^1$ | $p_i\lambda_i^1$ |
| $\alpha_i=1,\ t_i=0$ | $p_i=\lambda_i^1$ | $p_i(A_i+1)$ |
| $\alpha_i=0$ | $p_i=t_i A_i$ | $0$ |

For the first rule $\lambda_i^1(A_i+1)=\lambda_i^1(p_i+\lambda_i^1+1)$. In the last, $E_i=\beta_i=0$, so the value is immaterial. Each propagated expression is affine with $p_i$ fixed. The tests are necessary and sufficient inductively. The final sign is affine. Every feasible prefix extends by any input satisfying the tests, so polynomial times the number of feasible masks covers traversal including rejections.

### 3.2 · A weighted bound on the feasible reverse tree

For an upper bound only, make all $A_i$ independent formal bits. This can only add possible masks. $B$ never enters feasibility. At $t_i=1$ the fresh $A_i$ gives two children, each pinning one independent bit. At $t_i=0$ there are one or two children. A single child has a forced $p_i$ and loses no dimension. Two children impose one independent equation each. Let

* $m$ count positions with $t_i=0$,
* $f$ count the forced positions there,
* $u_0$ count positions with $t_i=p_i=0$.

At a leaf the formal input fiber has dimension exactly $f$, by the tests above. Each of the $u_0$ skipped formal inputs is completely free. At a skip the test is independent of $A_i$, the propagated expression is zero, and later positions in the reverse traversal use $A_i$ only through that propagation. Thus $f\ge u_0$ on every complete path.

Let $\phi=(1+\sqrt5)/2,\ \rho=\phi/2$. For the formal feasible masks $\mathcal P$,
\[
 \sum_{p\in\mathcal P} \rho^{-m(p)}\phi^{f(p)-u_0(p)}\le2^s .
 \tag{5}
\]
Charge the edge multiplier from the summand divided by two at each position. At $t_i=1$ the two multipliers sum to one. At $t_i=0$ a forced child costs at most $\phi/(2\rho)=1$. Two children cost $(1+\phi^{-1})/(2\rho)=1$. This also proves (5) for the rational upper replacement $\phi=1.61804$ with $\rho=\phi/2$, since $1+1/\phi\le\phi$. The inequality $f\ge u_0$ is needed only at complete paths. Branching blindly on all masks, then checking (5), would fail the time bound.

Under uniform **unconstrained** $p$, $r$ coordinates of $t$ are independent fair bits. With $a=7/2$, Hölder applied to $\rho^{-m}$ and $\rho^{am}$ with powers $a/(1+a),1/(1+a)$ gives
\[
 |\mathcal P|\le 2^s\left(\frac{1+\rho^a}{2}\right)^{r/(1+a)}
 \le 2^{s-973r/10000}.
\]
Indeed $h=47628/100000$ satisfies $\rho^7<h^2$ and $((1+h)/2)^{20000}2^{8757}<1$ with the rational replacement. This uses the full rank $r$ without assuming independence of $p_i$ and the other $t_j$ after conditioning on feasibility.

Run the rank method when $20973r\le10000s$, the symbolic method otherwise. The smaller of $2r$ and $s-973r/10000$ is at most $20000s/20973$. The same bound holds with extra raw affine restrictions by substitution. In particular the reciprocal of this special exponent is $1.04865$. Arbitrary projected descriptions of the PCP word need not have syntax (4).

## 4 · Arbitrary depth

Write the side-zero operands as $A_i(x)+P_i z^0$ and $B_i(x)+Q_i z^0$. Side one uses the same homogeneous masks on $x,z^1$ with arbitrary constant flips $a_i,b_i$. Write $d=z^0+z^1$. At a gate the operand differences are
\[
 \alpha_i=a_i+P_i d,\qquad\beta_i=b_i+Q_i d.
\]
An inactive gate has both differences zero. The desired input translates are included by changing the constants. We use the same trace readout on the two sides, allowing arbitrary raw affine addends. The proof would also allow differing trace masks by taking an affine sign in the cyclic step.

### 4.1 · Fixed differences and the optimized Hölder benchmark

A string $d$ is valid if $d_i=0$ whenever gate $i$ is inactive. At active gates take either bit. This is a necessary condition, with no promise of realizability. Given a valid string, keep variables $(x,z^0)$ and replace $z^1$ by $z^0+d$. With $U,V$ the full side-zero operands, active gates impose just
\[
 d_i=\beta_i U+\alpha_i V+\alpha_i\beta_i,\qquad
 z_i^0=\begin{cases}d_i U&\alpha_i=1,\\ d_i V&\alpha_i=0.\end{cases}
\]
The first identity is the product difference. Multiplication by $U$ or $V$ respectively gives $UV$ by idempotence. Together they are equivalent to both products. Inactive gates retain one product. After solving the linear equations, §2 with $u$ inactive gates costs exponent $(1-\delta)u$, $\delta=111/1250$. The solution multiplicities are correct by triangularity before substitution.

Generate valid strings by fair bits at active gates and forced zeros otherwise. A valid prefix of length $i$ has probability $2^{u_i-i}$ where $u_i$ counts inactivity so far. In particular $\sum_{\rm valid}2^u=2^s$. For any subset $\mathcal D$ and $a>0$, put $\theta=\delta/(1+a)$. Hölder gives
\[
 \sum_{\mathcal D}2^{(1-\delta)u}
 \le 2^{s(1-\theta)}\left(\sum_{\mathcal D}2^{-au}\right)^\theta .
 \tag{6}
\]
If $g$ independent probability-$p$ events under uniform strings each force a distinct inactivity, the resulting saving per event is $\delta G_p(a)$ with
\[
 G_p(a)=\frac{-\log(1-p+p2^{-a})}{1+a}.
\]
For $0<p<1$ the unique optimizer is given explicitly by the unique $q\in(0,p)$ with
\[
 D_2(q\Vert p)=q,\qquad
 a_*=\log\frac{p(1-q)}{(1-p)q},\qquad
 \theta_*=\frac{\delta}{1+a_*},\qquad G_p(a_*)=q .
\]
Here $D_2=q\log(q/p)+(1-q)\log((1-q)/(1-p))$. Indeed the numerator of $G_p$ is strictly concave, its derivative is $p2^{-a}/(1-p+p2^{-a})$, and the derivative equation is exactly the displayed divergence equality. The divergence decreases from a positive value to zero on $(0,p)$. For $p=1/4,1/2$ the optimal $a$ are about $1.557,1.767$ and $q$ about $0.10177,0.22709$ respectively. This optimization still scales with $\delta$. The following argument uses a stronger estimate under the valid law itself.

### 4.2 · Expose a row only when needed

Process gates forward. Keep an independent list $K$ of all trace rows explicitly tested, with their values on $d$. Also remember all inactive positions $I$ so far. Use
\[
 W=\operatorname{span}(K,\{e_j:j\in I\}).
\]
Reading a trace row already in $\operatorname{span}K$ is free. Otherwise append it to $K$. If in $W$, its value is determined by $K$ and the forced zeros, and the new test is called dependent. Outside $W$ it is called fresh and has two possible outcomes. All terminology refers to the spans **before** appending. Let $f$ and $b$ count fresh and dependent additions, so $|K|=f+b$. A new inactive coordinate $e_i$ is always outside the previous span including the current tests, since all trace rows tested so far use only positions $<i$. Thus
\[
                   \dim W=f+u,\qquad b\le u .
 \tag{7}
\]

Before testing, if the two rows have rank below two modulo $W$, orient the gate to put a row in $W$ first. Use a swap or $UV=(U+V+1)V$ on both sides. These preserve the output and transform differences invertibly. Fix a deterministic rule for ties. Read the first row. If its operand difference is one, leave the second untested. Otherwise read the second, swap if its difference is one, and record inactivity if it too is zero. Each active gate now has a tested first row with difference one. Both rows of every inactive gate have been read.

Under the valid law, conditional on the history of **tests** the past difference bits are uniform on the affine space specified by the tested values and forced zeros. This holds initially. Each test cuts that space by an affine equation, the next choice is determined by the answers, and the next $d_i$ is either appended uniformly or fixed to zero. Thus fresh tests are fair even within a gate. It would be wrong to condition on already knowing every past bit and then call a fresh test fair.

Define $C=3f+b$ and $\lambda=459/100000$. For every prefix length $i$ we claim
\[
 \mathbb E_{\rm valid} 2^{\lambda C_i-\delta u_i}\le1 .
 \tag{8}
\]
By (7) it suffices to bound the expectation with exponent $3\lambda f_i-(\delta-\lambda)u_i$. Write $B=2^{3\lambda}, Z=2^{-(\delta-\lambda)}$. At rank two modulo $W$ the expected multiplier is $B/2+B^2(1+Z)/4$. At rank one the first difference is known. The multiplier is one or has expectation $B(1+Z)/2$. At rank zero there are no fresh tests and the multiplier is at most one. This proves (8) by induction. Explicitly $B<1009591/10^6$ and $Z<943301/10^6$ by raising to $100000$ and comparing with $2^{1377}$ and $2^{-8421}$. Substitution of these upper bounds gives both strict inequalities against one.

### 4.3 · High cost, including traversal

For an integer cutoff $T\ge0$, process strings with $C_s\ge T$ using fixed differences. The total leaf work up to polynomial factors is at most
\[
 2^s\mathbb E_{\rm valid} [C_s\ge T]\,2^{-\delta u_s}
 \le 2^{s-\lambda T},
\]
where the indicator and weight are both inside the expectation. Enumerate valid strings in ordinary bit order, computing the same tests from the prefix, pruning if $C_i+6(s-i)<T$. No step costs more than six in $C$. The number of retained nodes at level $i$ is
\[
 2^i\mathbb E_{\rm valid}\left[{\bf1}_{C_i+6(s-i)\ge T}2^{-u_i}\right]
 \le 2^{i-\lambda T+6\lambda(s-i)}\le 2^{s-\lambda T}.
\]
Here $u_i\ge0$ and $6\lambda<1$. Rejected children cost a constant number of attempts per node. This avoids assuming that a condition on the completed trace can be used as a free enumeration oracle.

### 4.4 · Low cost, with common coordinates inside the sum

In a separate traversal enumerate **only test outcomes**, branching on fresh rows, stopping at $C_i\ge T$. At a complete low leaf let $K$ have $q=f+b$ rows with values $w=Kd$. Introduce $q$ independent extra raw variables $y$, common to the two programs. In any read operand with row $hK$ replace its trace part by $hy$ on side zero and $h(y+w)$ on side one. Keep its original oriented raw part on each side. Unread second operands retain their original trace dependence. This gives (4), with identical raw products at inactive gates.

On the resulting traces enforce
\[
        K z^0=y,\qquad R(z^0+z^1)=w_R
        \quad\text{for the sublist $R$ of fresh rows}.
 \tag{9}
\]
No dependent difference check is needed. Each dependent row was in the span of the earlier tests and inactive unit rows. All recorded inactive products are identical on the transformed traces even before checking (9). Induction in test order therefore gives the entire $K(z^0+z^1)=w$. Consequently every substitution agrees with the actual operands of the transformed traces viewed in the original equations. These traces solve the original triangular programs and reproduce this test history. Conversely any true input in the class supplies exactly one $y=Kz^0$ and passes all checks, by gate induction. This argument does not require linear combinations used to express a row to be supported on an earlier subset of the basis.

Expand (9) by all $2^{q+f}$ characters, normalized by $2^{-q-f}$. Each changes only the two readouts, allowed in §3. The sum over $y$ is part of that call, without an external guess factor or a probability normalization for $y$. Every low leaf has mass $2^{-f}$ in the test tree. Hence
\[
 \sum_{\rm low}2^{q+f}=\sum_{\rm low}2^{-f}2^{3f+b}\le 2^T .
\]
The stopped test tree has polynomial times $1+2^{T/3+1}$ nodes, since each fresh branching increases $C$ by three and no other step branches. The low exponent is at most $(20000/20973)s+T$.

### 4.5 · Dispatch

Equate the high and low lines up to rounding by taking
\[
 T=\left\lceil\frac{97300000}{2106926607}s\right\rceil,\quad
 \frac{973}{20973}-\frac{97300000}{2106926607}
 =\lambda\frac{97300000}{2106926607}=\frac{446607}{2106926607}.
\]
The ceiling costs at most one bit. This proves the claimed paired exponent, including the empty circuit by direct evaluation. Both procedures use the same deterministic orientation rule. Low leaves never count high inputs. An affine input substitution with repetitions simply uses the original independent seed bits. The remaining large loss is the competition between a gain of only $\lambda$ per unit of $C$ and a cost of one bit per unit in the low procedure. This crossing is a limitation of these bounds.

All the algorithms stream choices depth first. Each node uses polynomial-size masks and systems. The quadratic sums and (2) have polynomial-bit coefficients and all normalizations can use powers of two of polynomial exponent. Sums of exponentially many terms with polynomial logarithms of their counts preserve polynomial bit length. The probe sometimes materializes small sets of leaves for testing. The counting algorithms need no such sets.

## 5 · Which exclusion follows

### 5.1 · The counting route

Use the unary hierarchy and model simulation in [Williams, Theorems 2.1–2.2](https://people.csail.mit.edu/rrw/improved-algs-lbs2.pdf#page=8) and the projected PCP of [Ben-Sasson and Viola, Theorem 1.1](https://eccc.weizmann.ac.il/report/2014/017/download/#page=3). Specifically, fix a unary $H$ in nondeterministic time $2^m$ outside nondeterministic time $2^{m-\lceil\log m\rceil}$. The smaller clock at $m+1$ is $o(2^m)$. Use the PCP for the accepting computation, absorbing polynomial simulation factors. Pad the uniform seed and proof addresses to $r=m+O(\log m)$. There are polynomially many projected queries (each coordinate a constant or a possibly complemented seed bit), and a polynomial-size 3-CNF decoder of the answers. On YES some proof passes every seed. On NO every proof fails at least half the seeds for sufficiently large $m$.

For clarity here is the [17B §1](../seam_17b_williams_6n_codesign/SEAM_REPORT.md) construction needed for §4. Route each occurrence separately from the original seed to its projected address on a common final proof tag. Use distinct initial and intermediate tags and one zero scratch coordinate. Permute each needed source to one representative destination by swaps through scratch, then fill duplicates and constants and apply complements. These are polynomially many single-coordinate overwrites. At each transition charge one for unequal values on its two tags at the successive addresses of the **same original seed**. For counting a given transition, pin the at most two source bits determining the old and new value in the changed coordinate. On each such piece the two addresses differ by a constant, including tags. Use exact branch probabilities, separately for each transition. The honest intermediate table applies the remaining operations and looks up the final proof, so collisions under projections are consistent.

For each clause's three initial literal-falsity bits $u,v,w$ and an additional bit $z$ at a separate tag on that seed, charge the integer
\[
 E=uv-2uz-2vz+3z+zw\ge uvw .
\]
Before $zw$ the expression is $3z,z,1-z$ at $u+v=0,1,2$. Equality holds with $z=uv$. Use $2ab=a+b-(a\oplus b)$ in ordinary arithmetic, giving singles and translated pairs on the common seed. If the final proof fails on a seed, a route mismatches or some initial clause is false. The total expected score is zero on the honest YES filling and at least $1/2$ on NO for every word.

Store all tags as one word on strictly increasing padded lengths $N=m+O(\log m)$. The canonical language takes the lexicographically first proof satisfying all seeds if one exists, fills the honest tags, and uses zeros otherwise and on unused positions or lengths. Generate the explicit constraints, and recover the proof by NP prefix-extension queries in time $2^{O(m)}$ including writing out the instances. Thus the word belongs to $\mathrm E^{\mathrm{NP}}$.

Under an eventual bound $\lfloor cN\rfloor$ for this word, for fixed rational $c$ below the paired reciprocal, guess one syntactically valid program and reuse it on every tag. Apply (3) and §4 on the seed variables after affine substitutions. Accept below $1/4$. Polynomially many calls and all polynomial overhead fit $2^{(1-\Omega_c(1))N}$, contradicting the hierarchy after hardwiring finite exceptions. The verifier makes no NP calls. Enlarge real $c$ to a rational still below the bound. This proves
\[
 \mathrm E^{\mathrm{NP}}\not\subseteq\mathrm{MC}(\lfloor cN\rfloor),
 \qquad 0\le c<2106926607/2106480000
\]
with the same word for all these ratios. Filling a special table with simple meanings does not impose (4) or bounded depth on the circuits promised by containment.

### 5.2 · A stronger external lower bound has a different mechanism

For comparison, here is the argument of [Braulov et al., §3.1](https://arxiv.org/pdf/2612.22834#page=5) using the Li–Zhong construction quoted in their Theorem 2.1. For each sufficiently large $N$ there is a uniformly polynomial-time bit with nonconstant derivative in every nonzero direction of every affine flat of dimension at least $k=O(\log N)$, restricted to that flat.

Any two points survive together in a flat of codimension at most $t$ on which the first $t$ gates are affine. Inductively, at a gate with now-affine operands choose a nonzero combination of the two whose values agree at the two points. Pin it to this value. This fixes an operand or expresses one as the other plus a constant, making the product affine. Redundant pins do no harm. Thus a program for that bit needs more than $N-k$ gates, since an affine restriction of dimension at least $k\ge1$ has constant directional derivatives. Leave $j$ gates after the first $N-k$. Their $2j$ operand contributions from raw inputs and the prefix define a map $T$ with $2j$ bits. The readout is $c(x)+S(T(x))$ with $c$ an affine combination of raw bits and prefix gates. If $2j<N$, choose a collision of distinct points for $T$. On the preceding common flat $T,c$ are affine. Translation by the difference of the two points preserves $T$ everywhere there and changes $c$ by a constant, a contradiction. This proves $s\ge3N/2-k$. It supplies no procedure to sum an arbitrary prescribed translate.

## 6 · What can one-body measurements verify?

### 6.1 · Exact scope for a single linear score

Allow any fixed finite collection of affine query images, complements, signed rational coefficients, and free auxiliary proof bits on disjoint tags. After collecting multiplicities a linear score always has the form
\[
                     b+\sum_x w_x C(x).
\]
A uniform affine query contributes its coefficient times $2^{-\mathrm{rank}}$ to each address of its image, with the appropriate sign and constant for negation. Its minimum over unrestricted words is $b+\sum_x\min(0,w_x)$. Every minimizer agrees with the sign rule away from zero coefficients and is arbitrary on zero coefficients. With polynomially many uniformly given tests of polynomial bit complexity the minimizing word is computable in polynomial time at any address by solving linear systems. Even whole containment would supply a small circuit for that uniformly indexed minimizer, with a length convention as in §5.1.

Minimizing over independent auxiliary tags only adds a constant to the primary score. The same holds for auxiliary bits shared among many terms since the coefficients can first be collected. Thus a universal nonnegative penalty vanishing exactly on a specified set of primary assignments after existential extension requires that set to be a subcube (pin each nonzero coefficient). Conversely every subcube is obtained by unary pin penalties. Neither equality on two free bits nor the seven satisfying inputs of a three-literal OR is a subcube. Even a separating threshold on a single linear score cannot implement equality, since the scores at $00,11$ sum to the scores at $01,10$. And a penalty with pointwise minimum $uvw$ has mixed difference one in $u,v$ at $w=1$, impossible for affine dependence. The signed order-two score of §5 attains exact pointwise minimization. Hence **two is minimal for this local additive compiler**, including all its unrestricted auxiliary tables. The result assumes independent word positions, without a trusted nonlinear code constraint.

A single perfect-completeness one-query Boolean PCP also has a direct obstruction. Each seed pins a bit, is impossible, or is vacuous. An impossible seed or two conflicting pins at one address certify that no proof satisfies every seed. Equivalently, if no impossible seed or conflict exists, satisfy all pins independently. With efficient queries and polynomial seed length this gives a coNP upper bound. With polynomially many constant pin types on explicit affine images, check intersections by elimination in polynomial time.

### 6.2 · Adaptive exact marginals do not give cheap universal consistency

Here is a stronger restriction without linear postprocessing. On two disjoint tags let $X,Y$ be arbitrary tables of length $M=2^r$. A deterministic checker can guess $B$ bits, use arbitrary additional existential tables, and adaptively ask $Q$ exact affine marginals on the joint word, mixing tags if desired. Other access to the tables is forbidden. A nonempty affine image is uniform on its distinct points. Suppose every $X=Y$ admits acceptance and distance greater than $d$ always forbids acceptance. Then
\[
                 2^B(2^N+1)^Q(M+1)^Q
                 \sum_{j=0}^{d}\binom Mj\ \ge\ 2^M ,
 \tag{10}
\]
where $N$ is the full address width and guesses and query counts can be padded. In particular at $d=\lfloor M/4\rfloor$, $N=r+O(\log r)$, one needs $B+O(QN)=\Omega(M)$.

For each diagonal input choose one accepting witness and record the $B$ bits and two counts per query, the total and the contribution of tag $Y$, counting distinct addresses. Even if the seed width is larger than $N$ there are at most $2^N+1$ possible total counts. For fixed previous answers the query, its denominator and any sign are known. If two records coincide, use the first witness, its $X$ and all its auxiliary tables, replacing just $Y$ by the second diagonal value. Every total answer is preserved inductively, so the splice accepts. Each record class therefore lies within distance $d$ of one member. Counting balls proves (10). For the last consequence use $\sum_{j\le M/4}\binom Mj\le2^{H(1/4)M}$ from the binomial law with parameter $1/4$, with $H(1/4)<1$.

This covers even a checker reading exact statistics and then applying nonlinear logic. It requires completeness on **all diagonal tables** and soundness against arbitrary splicings. The spliced word may have no circuit under a fixed budget. It gives no impossibility for circuit-description access, or for a language-specific verifier needing only one honest proof.

### 6.3 · Why a universal random fake and a universal impossibility both fail

A point is an affine image. A pin to zero already detects a fractional $1/2$ answer. Conversely, given a fixed list of flats of dimensions $k_i$ with $\sum_i2^{-k_i}<1$, some linear character bit is exactly balanced on every flat. A uniform linear mask annihilates direction $i$ with probability $2^{-k_i}$, so avoid the union. This can spoof a list whose targets are all halves, without a single product. One cannot conclude this for arbitrary targets or adaptive lists from the union bound.

There is even a **genuine one-body SAT optimization**. For a CNF on $r$ bits write $V(x)$ for the number of violated clauses. The score $\mathbb E_x[(V(x)-1)C(x)]$ uses a whole-cube term and one weighted marginal per non-tautological clause, since each violation set is an affine subcube. Its minimum is $-\#\mathrm{SAT}/2^r$. Exact negativity certifies SAT, even via a word marking one satisfying point with at most $r-1$ products for $r\ge1$. The gap may be $2^{-r}$. This tests an assignment encoded as an address. A general accepting computation of time $2^m$ can require exponentially many witness bits, and this encoding does not put it into $m+O(\log m)$ address bits.

More generally the optimum for a polynomial list can be compared to a rational threshold in PP. Clear denominators of polynomial total bit length, then sum the polynomial-time computable nonnegative integers $\max(0,-w_x)$ by counting pairs $(x,j)$ with $0\le j<\max(0,-w_x)$ using a polynomial-width $j$. A fixed integer threshold on a bounded count reduces to majority by padding with an appropriate known number of accepting branches. With polynomial total absolute coefficient mass and inverse-polynomial promise gap one can instead evaluate the minimizing rule on random query images and estimate its score in randomized polynomial time. For example estimate each mean to less than a quarter of the gap divided by one plus the mass, using the variance bound and a union bound. These consequences do not separate the particular unary hierarchy language from those models. **MUTATE** general one-body Williams verification. Neither a fixed-depth description nor coverage by a low-cost literal selector as in [21A §5.1](../seam_21a_highdeg_3n_influence_and_pcp_door/SEAM_REPORT.md) follows from the numerical tests.

## 7 · How much SAT fits, and what hypothesis would it test?

### 7.1 · Explicit costs on the original $n$ variables

Assume $m>0$ clauses with distinct variables within each clause. Remove tautologies and repetitions within clauses first. Empty clauses give a constant answer. A separate chain per clause and an AND of the results costs exactly $\sum_j k_j-1$ gates for clause lengths $k_j\ge1$, hence $km-1$ at uniform width $k$. At $m=\Delta n$ the leading constant for this compiler is $k\Delta$. This is the minimum for disjoint clauses with $km\le n$, since the full monomial on their variables occurs once. Every affine readout of $s$ gates has degree at most $s+1$. Indeed expand a monomial from the readout backwards, eliminating each trace variable once in descending order and reducing squares. Each substitution raises degree by at most one. Repeating the same clause instead gives minimum $k-1$. Thus instance minima are not functions just of $k,\Delta,n$.

Here is a cheaper compiler at many linear densities. For widths $k_j\ge2$ choose one head variable per clause. Let $g$ be the number of heads used and $b$ the number used in both polarities. Within each head and polarity form the AND of all tail-clause satisfactions. Use the two results as a multiplexer controlled by the head, with a missing group equal to one. AND the results over heads. The exact syntactic bill is
\[
 \sum_j(k_j-2)+(m-g-b)+g+(g-1)
       =\sum_j(k_j-1)+g-b-1 .
 \tag{11}
\]
The selector costs one product by $U+x(U+V)$. A tail of width one is free. Unit clauses can be handled separately as affine pins for counting or extra final conjuncts for compilation. For width at most $k$ one can alternatively repeat a literal to fill a short tail when only a capacity bound is needed.

For exactly $k\ge2$, put each variable outside a candidate hitting set independently with probability $p$. Add a head to each uncovered clause. The expected initial size plus uncovered count is $(1-p)n+mp^k$. Conditional expectations construct a set within this bound in polynomial time for rational $p$ (the uncovered probabilities are products on remaining independent bits). Therefore one sufficient leading constant, with rational choices approaching the optimum, is
\[
 C_k(\Delta)=(k-1)\Delta+
 \min\{\Delta,\ 1-p_*+\Delta p_*^k\},\qquad
 p_*=\min(1,(k\Delta)^{-1/(k-1)}).
\]
For $\Delta>0$ the optimum can also be rounded to a rational grid of step $1/n$ for $O(1)$ extra gates at fixed $k,\Delta$. Optimality among all compilers is unknown here.

| Input | Separate leading charge per variable | Grouped guarantee |
|---|---:|---:|
| 3-CNF, $\Delta=1$ | $3$ | $3-2/(3\sqrt3)$ |
| 3-CNF, $\Delta=4.26$ | $12.78$ | $9.52-2/(3\sqrt{12.78})<9.334$ |
| 4-CNF, $\Delta=1$ | $4$ | $4-3/(4\sqrt[3]4)$ |
| 2-CNF, $\Delta=2$ | $4$ | $3-1/8$ |

In particular the separate $3n$ pool holds $m\le\lfloor(3n+1)/k\rfloor$ full-width clauses. Even the grouped compiler spends at least $2m-1$ at width three. Neither proves a lower bound for arbitrary linear-density formulas under unrestricted sharing. In the independent uniform distinct-triple model with independent signs and independently uniform choice of a head in each triple, the expected $g-b$ is
$2n((1-1/(2n))^m-(1-1/n)^m)$ by counting heads with only one sign. At density $4.26$ this contributes about $0.20943n$. The expected satisfying **fraction** is $(7/8)^m$ by fixing an assignment first. Markov's inequality makes the zero additive estimate accurate to any inverse polynomial with high probability. This says nothing about exact counting or worst-case inputs. No assertion about the precise random transition density is needed.

For general unbounded-clause-count 3-CNF there is a genuine obstruction to direct representation. All $2^{\binom n3}$ subsets of positive triples give distinct functions, tested by setting exactly the three variables of a chosen triple to zero. At most $s$ products on $n$ bits have at most
\[
 2^{\,2\sum_{i=0}^{s-1}(n+i+1)+n+s+1}
 =2^{s^2+2sn+2s+n+1}
\]
descriptions by padding with unused gates. Therefore some 3-CNFs need at least $(1/\sqrt6-o(1))n^{3/2}$ products. The same leading bound holds even if one can existentially project $O(n)$ additional variables from one program, or use a prescribed difference of the program with arbitrary constant flips. Each description with its extra masks determines one function and the extra $O(sn+s+n)$ bits do not change the leading term. This argument concerns representing the solution predicate. It does not exclude a counting reduction preserving just one scalar or using many calls.

### 7.2 · Other interfaces and exact versus additive

* Consistent XOR constraints of rank $r$ can be eliminated with exact multiplicities. As a predicate they cost exactly $\max(0,r-1)$ by taking independent satisfaction bits and using the degree bound in independent coordinates. Inconsistency is constant. With $t$ extra affine products constrained by equalities, eliminate all linear tests then apply §2 to $t$ equations. Alternatively compile their $t$ truth bits with $t$ products, then AND them and the $r$ affine tests for $2t+r-1$ products when $t+r>0$. This covers 2-XOR-SAT plus sparse product obligations.
* A fan-in-two Boolean circuit with $a$ nonaffine gates costs at most $a$ products by the two-bit algebraic normal form. A trace encoding gives one product equality per such gate plus affine equations. A Tseitin encoding of a two-input AND by the two implications to its inputs and the reverse implication has three clauses and a unique output value. Dense affine masks need additional wires if one insists on bounded fan-in XOR or bounded-width clauses. Linear MC alone gives no linear bound for that expansion.
* To count assignments with at least $h$ satisfied 2-clauses, form $m$ truth bits with $m$ products. Add the constant $2^L-h$ for $L=\lceil\log(m+1)\rceil$ and test the carry at position $L$ for $1\le h\le m$. In each of $L$ lower columns append a one only if that constant bit is one, combine triples by a full adder and a final pair by a half adder, leaving at most one bit. A full adder on $a,b,c$ outputs parity and $c+(a+c)(b+c)$, a half adder parity and $ab$. Each carry costs one product. If $v_0=m$ and $d_i$ are the constant bits, the column costs $v_{i+1}=\lfloor(v_i+d_i)/2\rfloor$. The exact bill for this schedule is $m+\sum_{i=1}^L v_i\le 2m+L$, since $v_i\le m/2^i+1$. At most one carry reaches column $L$ as $m+2^L-h<2^{L+1}$. Thresholds outside the range are constant. This gives MAX-2-SAT decision by nonzero count, without a width-uniform hardness assumption.
* To reduce any single output $F$ to a paired test use $G(x,t)=tF(x)$ with one new variable and product. Its unit difference equals $F$ in both orientations. Divide the full count by two, or retain the mean. The reverse conversion by duplication costs at most $2s$ products. It does not create an arbitrary $2s$-gate program inside a pair oracle.
* A bit-mean error strictly below $2^{-n-1}$ suffices to round a count on $n$ variables. Inverse-polynomial tolerance permits the same answer for zero and the conjunction accepting one assignment. Even padding with independent unused bits preserves the small fraction. A reduction requiring detection at that tolerance needs a separate gap argument. Randomized additive approximation of a supplied bit by sampling takes polynomial time at inverse-polynomial accuracy and constant confidence. This does not give a deterministic verifier.

### 7.3 · Sharp overhead at density one

Here is an exact example for **same-variable disjunctive sparsification**. Let $n=kB$ and require even parity separately on $B$ disjoint $k$-bit blocks, $k\ge2$. This is a $k$-CNF by excluding each odd assignment per block. Cover its satisfying assignments by a union of CNFs on the same variables, each with at most $n$ clauses of arbitrary width and no false positives. The exact minimum number of pieces is
\[
                         2^{(\lceil k/2\rceil-1)B}.
 \tag{12}
\]
In particular at $k=3$ it is $2^{n/3}$. The upper construction is disjoint. Pair bits within each block, leave a singleton if needed, and fix each pair parity and any singleton subject to even total parity. Each pair uses two binary clauses and a singleton uses one pin.

For the lower bound all solutions of a nonempty piece are isolated under one-bit changes. At a solution $x$, each variable has a critical clause where its literal is the unique true one, since flipping that variable must break a clause. Remove tautologies and duplicate literals first. Thus exactly $n$ clauses are present and the unique true literals form a bijection with the variables. Index clauses by that bijection. Draw $j\to i$ when variable $j$ is a false literal of clause $i$ at $x$. There are no loops.

At any other solution with flip set $S$, clauses outside $S$ retain their original true literal and cannot acquire another, by the same bijection argument. Clauses inside $S$ must each acquire exactly one true literal. Each flipped variable must become the true literal of exactly one clause. Hence every vertex in $S$ has **global** outdegree one, its edge stays in $S$, and the induced digraph has indegree one everywhere. The possible $S$ are unions of vertex-disjoint cycles of the graph restricted to vertices of global outdegree one. Any such cycle can be flipped alone, since it gives exactly one replacement in each affected clause and has no outgoing edge to another clause. It must therefore meet every block in an even number of positions. Each block can meet at most $\lfloor k/2\rfloor$ cycles. There are at most $B\lfloor k/2\rfloor$ cycles and $2^{B\lfloor k/2\rfloor}$ solutions per piece. Divide into $2^{(k-1)B}$ to obtain (12).

This obstruction concerns a literal clause budget. The parity example itself uses only $B-1$ products with free XOR. Even a clause compiler charging actual shortened widths can behave differently from a fixed full-width charge.

### 7.4 · A width-independent obstruction at any fixed clause density

For integers $L\ge2$ a CNF on $n$ bits with $m\le Dn$ clauses has at most
\[
       2^{(1-1/L)n}\left(1+(1+L)2^{1-L}\right)^m
 \tag{13}
\]
isolated solutions. This applies even when the width exceeds $L$.

First suppose a set of satisfying assignments each has a critical clause of length at most $L$ for every variable. Visit the variables in random order. If a variable is forced by a current unit clause use the forced value, otherwise choose fairly, rejecting on a conflict. Along a particular satisfying path the expected number of forced positions is at least $n/L$, since each variable is last in its chosen critical clause with probability at least $1/L$. For a fixed permutation with $a$ forced positions the path probability is $2^{-n+a}$. Jensen's inequality and disjointness give a count at most $2^{(1-1/L)n}$. This is the satisfiability coding argument with the needed hypotheses stated locally.

For any isolated solution choose a maximal-by-greedy list of its critical clauses, adding one whenever it contains at least $L$ variables outside the union so far. If $t$ are selected their variable union has size $U\ge Lt$. Count by the unordered selected subset. For a fixed subset restore **any fixed order**, with $d_i$ new variables introduced at its $i$th clause. In each clause exactly one literal is true, so given the older values the new variables have at most $1+d_i$ settings (one new true literal or none). Thus at most
\[
 \prod_i(1+d_i)\le(1+U/t)^t\le(1+L)^{U/L}
\]
settings suffice on the union for $t>0$, by concavity and decreasing $\log(1+x)/x$. On the complement every surviving variable has a short critical clause after substitution. Its original critical clause had fewer than $L$ variables outside the final union by maximality. The preceding random-order proof applies on $n-U$ variables to the assignments under consideration. Relative to $2^{(1-1/L)n}$ the extra factor is at most $((1+L)2^{1-L})^{U/L}$. For $L\ge3$ the base is at most one, so bound this by the $t$th power and sum over subsets. The empty subset uses the short-clause bound directly. For $L=2$ the same last comparison of powers need not hold. In that case the bound follows by taking the trivial count $2^n$ when $m\ge n$, and zero isolated solutions otherwise. This proves (13).

For every fixed $D$ choose $L$ sufficiently large. Then
\[
 \eta_D=1/L-D\log(1+(1+L)2^{1-L})>0 .
\]
For $D=3,L=14$ it is $>1/16$ by $8207^{336}<2\cdot8192^{336}$. The block parity formula above therefore needs at least $2^{(\eta_D-1/k)n}$ pieces at density $D$ whenever the exponent is positive. In particular at $k=64,D=3$ even $2^{3n/64}$ pieces do not suffice. This rules out a uniform arbitrary-small-overhead version of same-variable sparsification with a fixed clause density as width grows. It does not rule out a different representation exploiting the algebra of the predicate.

### 7.5 · Conditional ceiling audit

Use the historical hypotheses as quantitative counterfactuals. ETH posits a positive infimal deterministic exponent for 3-SAT. SETH posits that the supremum over fixed widths of the infimal decision exponents is one, and #SETH uses exact counting. [Dell et al., counting sparsification](https://arxiv.org/pdf/1206.1775) give disjoint sparsification for counting. For fixed $k$ and any fixed $\eta>0$ the version needed here yields at most $2^{\eta n}$ pieces of density at most a constant $D(k,\eta)$ on the original variables, with $O^*(2^{\eta n})$ time. Disjointness or equivalent multiplicity accounting is essential for counts.

Suppose an exact solver at some fixed $c>0$ takes $O^*(2^{(1-\epsilon_c)N})$, $0<\epsilon_c<1$. Given a compiler bill $\le an+o(n)$, pad with dummy inputs to fit, dividing counts by the dummy multiplicity. With $2^{\beta n+o(n)}$ calls and no larger preparation cost, the **guaranteed** exponent in $n$ is bounded by
\[
                 \beta+(1-\epsilon_c)\max(1,a/c).
 \tag{14}
\]
For an explicit separate full-width charge after sparsification use $\beta=\eta,\ a=kD(k,\eta)$. For the grouped charge use the relevant width distribution or a valid upper bound. For (14) to certify an improvement below one requires $\beta<\epsilon_c$ and $c>a(1-\epsilon_c)/(1-\beta)$. More generally replace the maximum by the actual width ratio after the reduction. This is an exact crossing for that clock comparison, with no lower bound on actual runtime implied.

* A fixed positive improvement at width three alone does not contradict ETH. Even elementary branching on a remaining clause with $j\le k$ distinct variables considers only $2^j-1$ settings of those variables, giving a base at most $\max_{1\le j\le k}(2^j-1)^{1/j}<2$ for every fixed $k$, with empty formulas evaluated directly. To contradict ETH one needs exponents approaching zero. A **subexponential** fixed-$c$ exact solver for any $c>0$ would do so by sparsifying with arbitrarily small constant $\eta$ and padding by a constant depending on $\eta$.
* For SETH or #SETH a reduction to a fixed-gap solver needs a **uniform positive gap** in the resulting exponents across fixed widths. Even separate fixed improvements for all $c$ may shrink to zero. For the standard full-width bill a fixed $c$ with fixed gap cannot pay $kD(k,\eta)$ as $k$ grows and $\eta$ is kept small. For example at any fixed density cap $D$ the obstruction in (13) applies once the requested overhead is sufficiently small and $k$ sufficiently large. For a literal charge of $k$ per clause even $n$ isolated-solution-critical clauses already cost $kn-1$. No clause count is an unrestricted MC lower bound.
* The [October 2026 fixed-width counting manuscript, main theorem](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex) states deterministic polynomial-space $2^{o(n)}\operatorname{poly}_k(n+m)$ exact counting at every fixed width. Taken as stated it already contradicts all three historical hypotheses. No algorithm here relies on that manuscript. In particular its fixed-width conclusion cannot simply be applied after expanding all dense linear forms with a superlinear number of extra variables.

**Verdict.** There is no numerical $c_{\rm ETH}$ or $c_{\rm SETH}$ supplied by these arguments for merely beating $2^n$ by some fixed gap. The ratio $3$ crosses some explicit packing budgets and misses others. No contradiction at $3$ follows by these reductions, nor is this a consistency proof relative to the hypotheses. An unconditional upper ceiling for a fixed-gap solver, or a width-uniform near-size-preserving hardness reduction to dense affine products, remains open here.

## 8 · Reproduction and audit scope

From the worktree root run

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B rhofloor/sketches/blueprints/seam_23a_paired_mc_past_1n_toward_3n/probe_seam23a.py)
~~~

The [probe](probe_seam23a.py) uses only the standard library, seed 230428, with assertions for one pinned core, the address-space cap, niceness, warnings, enabled asserts and disabled bytecode. It adapts Gaussian elimination, the two transform implementations, and basic circuit arithmetic from the 22A probe. The final run exited zero with 17.895 user CPU seconds and 18,620 KiB peak RSS. Resources may vary. All displayed clock certificates are integer-power or exact rational comparisons. In particular the Hölder benchmarks are numerically bracketed by testing the divergence equation at rational endpoints, while the final clocks use the direct inequalities.

| Comparison against full assignment enumeration | Cases |
|---|---:|
| Arbitrary cyclic triples, including forbidden pairs, repeats and affine degeneracies | 3,100 |
| One raw operand with independent output masks and forced symbolic scan | 2,400 |
| Of those also forced through the rank algorithm | 1,974 |
| All one-gate masks on two bits with all readouts and four operand flips | 4,096 |
| All two-gate masks on one bit with last-gate readout and sixteen operand flips | 16,384 |
| Further paired descriptions with 3–9 gates, including repeated gates, dense fan-out, chains, shears and actual translates | 2,500 |

The 22,980 paired cases use the default dispatch. In 360 of the larger cases the probe also forces a second cutoff, checks true traces pointwise and runs the high solver alone. It tests single counts on all one-gate descriptions and the larger cases. The small audit evaluates the dual even on primal dispatches, and materializes reference sets, extra work excluded from the algorithms. By the end of these groups the counters include 134,469 rank-three dual splits, 28,780 binary dual splits, 4,970 three-term expansions, 1,881 return transforms, 14,065 low leaves and 50,641 feasible affine systems reaching the cyclic routine. There were no count mismatches.

Other tests include every input to (2) for both ratios, 320 trials of all three representations, formal reverse fibers and the stronger weighted inequality through all triangular four-position matrices with all initial mask sums and second initial mask zero, 900 lazy test trees with every prefix checked for mass and moment, and 320 extra systems with affine side equations. The probe also checks empty programs, the penalty, adaptive transcript splices, sign minimization, simultaneous balance, grouped CNF circuits, the unit-difference embedding, positive triples on five bits, all CNFs of at most three different nonempty non-tautological clauses on three bits, parity partitions through width eight and all threshold input vectors through ten clause bits. It tests the local full-adder identity and the exact carry bill. The finite tests do not establish the asymptotic theorems or validate the external complexity inputs.

The highest-priority review points are the use of independent **formal** operands in (5), the filtration for (8), the omitted dependent checks in (9), and the unrestricted-table quantifiers in (10). A speedup to the requested $3N$ through this particular transfer would require a paired exponent below $1/3$ or a change of verification method. None of the obstruction proofs imposes such a ceiling on the underlying class.
