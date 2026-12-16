# Seam 24A · Counting by test history, and what a shared operand buys

## Findings

For explicit descriptions with $s$ products in the original program, the following times are deterministic $O^*(2^{\gamma s})$ in polynomial space. For cyclic systems $s$ counts equations. Input dimension is arbitrary.

| Exact task | Exponent $\gamma$ | Verdict |
|---|---:|---|
| Single bit | $23210/28371=0.81808889\ldots$ | **MUTATE** constants in the two Fourier passes |
| Cyclic products | $18221/20000=0.91105$ | **MUTATE** the same rank envelope, with a barrier to $0.90$ |
| One raw operand as in (3) | $1427/1500=0.95133333\ldots$ | **ESCALATE** split by the number of zeros in a reverse mask |
| Unrestricted translated pair | $149959339/150000000=0.9997289266\ldots$ | **ESCALATE** remove the dependent-row charge, sum shared characters symbolically, dispatch per history |

The paired exponent saving is $40661/150000000$, about $1.279$ times the previous saving. The reciprocal of the new exponent is $1.0002711468\ldots$. The same word in $\mathsf E^{\mathsf{NP}}$ escapes eventual $\mathrm{MC}(\lfloor cN\rfloor)$ for every fixed $0\le c<150000000/149959339$ by this counting route. The stronger unrestricted structural result of [Braulov et al., Theorem 1.1](https://arxiv.org/pdf/2612.22834#page=3) covers $c<3/2$ in $\mathsf P$.

* **ESCALATE** a restricted result beyond $3/2$. For an explicit polynomial-time bit, $s+H\ge 2N-o(N)$ where $H$ counts the union of the ancestor sets, including themselves, of products used in two or more later operand slots. In particular $s\ge 2N-o(N)$ for trace fan-out one, allowing arbitrary raw fan-out, affine additions and readout.
* **KILL** two shortcuts. Even permitting a quadratic prefix, requiring a collision of the whole suffix operand map and a common low-degree prefix flat has a sharp leading $3/2$ limit in the precise sense of §5. Distinct operands can hide arbitrary translated counts with logarithmic overhead, even if all local two-dimensional operand spans are disjoint away from zero.
* **KILL** a promise of easy pairs based solely on translated query geometry in the all-pair black-box hierarchy model of §7. Every large translated type contains arbitrary coordinate influence on essentially its rank. Low intersection rank makes asymmetric pairs cheap, but cannot implement universal consistency even on a large packed codebook. **MUTATE** fully general verifiers, general MC beyond $3/2$, and $3N$. No impossibility for description-aware verification is inferred.

The comparison point throughout is [23A](../seam_23a_paired_mc_past_1n_toward_3n/SEAM_REPORT.md) at immutable commit `94e1aeb17ceae27ab34c35e030a48248b15fd878`. Other starting points are [22A §§1–5](../seam_22a_dual_fourier_past_1p185_and_paired_3n/SEAM_REPORT.md) and [17B §1](../seam_17b_williams_6n_codesign/SEAM_REPORT.md). The algorithms and accounting are given below for independent review. There is no priority claim.

## 1 · Core counting bounds

All bit arithmetic is over $\mathbb F_2$, all ranks ignore constants, and logs are binary. Counts, probabilities and costs use ordinary arithmetic. A program has raw inputs $x$ of width $n$, products $z_i=U_iV_i$ with operands affine in $x,z_{<i}$, and an affine readout. Every input has a unique trace. We sum signs $(-1)^L$ and recover the number of ones by subtracting the sum from $2^n$ and halving. Repeated affine images retain their seed multiplicities. $O^*$ hides polynomial bit costs in the explicit description and dimensions.

### 1.1 · Dual evaluation

Here are the ingredients of the 23A procedure with new rational parameters. Given $s$ affine triples $(Z_i,A_i,B_i)$ in $v$ variables and an affine phase $L$, sum over the solutions of $Z_i=A_i B_i$. Stack the triples in a matrix of homogeneous rows of rank $D$. Introduce variables $(l_i,a_i,b_i)$ and solve
\[
 \bar L+\sum_i(l_i\bar Z_i+a_i\bar A_i+b_i\bar B_i)=0.
\]
An inconsistent system gives zero. Over its $3s-D$ free bits sum
\[
 2^{v-2s}(-1)^{L_0+\sum_i(l_iZ_{i,0}+a_iA_{i,0}+b_iB_{i,0})}
 \prod_i F(l_i,a_i,b_i),
 \quad F(0,a,b)=2[a=b=0],\quad F(1,a,b)=(-1)^{ab}.
\]
Indeed summing each character over the four points of the product graph gives normalized Fourier coefficients $F/4$. Raw summation enforces the linear system by orthogonality.

Quadratic signs with affine tests can always be summed in polynomial time. Solve the tests or insert $[u=0]=\tfrac12\sum_h(-1)^{hu}$. Eliminate an internal cross term by summing $(-1)^{ab+aU+bV+W}$ in $a,b$, giving $2(-1)^{W+UV}$ for affine $U,V$ in the other variables. An isolated internal variable gives twice the indicator that its affine coefficient vanishes. With external variables the result is a scalar times an affine-space indicator and a quadratic sign, or zero.

For $j=2,3$ put $w_j(0)=j,w_j(1)=1$. Five such weights of the same type on arbitrary affine bits $y_i$ admit the identity, with $p=\sum_{i=1}^5 y_i$, $y_6=p$, $Q=\sum_{i<k\le6}y_i y_k$,
\[
 \prod_{i\le5} w_j(y_i)
 = w_j(1+p)\left(\frac{j^3+j}2+\frac{j-j^3}2(-1)^Q\right)
 +(j^4-1)[y_1=\cdots=y_5](-1)^{y_1}w_j(y_1).
\]
To check, at six-bit weight $2,4$ the parentheses give $j^3,j$ respectively, and at $0,6$ the corrections give the required $j^5,1$ after addition. Each of three calls removes four factors net. With at most four of each type, pin their arguments and sum quadratically. For $m$ weights on $k$ bits we can also enumerate, giving exponent $\min(k,m\log(3)/4)$.

Set
\[
 a=11451/20000,\quad b=3388/20000,\quad x_*=8371/20000 .
\]
Use $a,b$ here as budget coefficients distinct from local bits. With an arbitrary quadratic sign, $m$ factors consisting of the unary weights and $f(l,c)=\left(\begin{smallmatrix}2&0\\1&1\end{smallmatrix}\right)_{l,c}$ cost exponent $ak+bm$. For a constant $l$ delete the factor, imposing $c=0$ and multiplying by two when $l=0$. For variable $l$ with dependent $c$, force $l=1$ if $c$ is one at $l=0$, otherwise keep $w_2(l)$. For independent forms branch on $l=c=0$ or $l=1$ with losses $2a+b,a+b$. Unary interpolation uses $(1-a)\log(3)\le4b$.

In the triple problem with $m$ undecided triples, $h$ transferred quadratic terms and dimension $k$, use
\[
       x_* k+(a-x_*)(m+h)+bm .
\]
A zero $l$ forces both other bits zero with scalar two, a one transfers its product to the phase. If the zero triple is impossible force $l=1$. These operations never increase the budget. At rank three split into the zero triple and $l=1$, losing $2x_*+a+b,x_*+b$. Once only ranks one and two with zero in the image and variable $l$ remain, the absolute factors are respectively $w_2(l)$ and $f(l,c)$ for an independent second bit. The sign can be made linear on the support since $lc=c$ there and the other two bits are linear combinations of $l,c$.

For these unsigned factors let $d\le2m$ count arguments, of joint rank $t$. Stay on the old space, expose arguments by affine equations and sum out the old bits, or Fourier-expand just these factors and sum out the old bits. The normalized transforms are $w_3/2$ and $f$ with arguments exchanged divided by two, by the two- and four-entry sums. The three dimensions are at most $k,t,d-t+2h$ respectively. For the last bound, the radical of the old phase's polar form has codimension at most $2h$. On it the phase changes by constants under translation. The new character must have precisely those changes, giving at least $t-2h$ independent tests by restriction. Additional Gaussian eliminations can further shrink support. Thus use dimension $K\le\min(k,m+h)$ by choosing the first if $k\le m+h$, the second if only $t\le m+h$, and otherwise the third. Then $aK+bm$ fits the budget. This proves the dual exponent
\[
                       (31581s-8371D)/20000 . \tag{1}
\]
For a circuit $D=s+r$ where $r$ is raw operand rank. A raw output part outside that span cancels on fibers. Otherwise enumerate the $2^r$ images with multiplicity $2^{n-r}$ or use (1), giving $\min(r,(23210s-8371r)/20000)\le23210s/28371$.

### 1.2 · Cycles

Solve affine side constraints first. Split an affine sign into its two level sets if necessary. At $D\ge399s/250$ use (1). Otherwise the primal exponent budget is
\[
                         v_0D+(1-2v_0)s,\qquad v_0=1101/5000 .
\]
Split a rank-three triple into $A=Z=0$ or $A=1,Z=B$. In each child the joint image loses at least two dimensions before dropping this triple, paying one bit. At rank at most two enumerate the local affine image. An empty accepted set fails. One or two accepted points give affine tests, and a wholly accepted image costs nothing. A plane with three accepted points forbids one combination of two independent forms, giving $ab=0$ after complements. Iterate restrictions. On $t$ forbidden pairs of rank $d$ take
\[
                    \min(2777d/4000,\ 2t-d). \tag{2}
\]
The first splits $a=0$ versus $a=1,b=0$ with rank drops one and two, simplifying degeneracies again. The second expands each indicator with coefficients $(3,1,1,-1)/4$ and enumerates the $2t-d$ bits after orthogonality, retaining constants and domain multiplicity. With $p=2777/4000$ the intersection is at $d=2t/(1+p)$ and $p(1+2v_0)\le1$ makes (2) fit the primal budget there, hence everywhere by slopes. Count remaining free variables exactly. At $D/s=399/250$ the primal and dual lines give $0.9110392$ and $0.9110442$, respectively.

For integer certificates put $q=10^9$, $A=672427206$, $X=748176212$, $V=618030525$. For $(U,i,j)=(A,11451,20000),(X,8371,20000),(V,2777,4000)$ verify $(U-1)^j2^i<q^j\le U^j2^i$. Then
\[
 [A(q+A)]^{20000}<2^{3388}q^{40000},\quad
 [X(q^2+XA)]^{20000}<2^{3388}q^{60000},\quad
 3^{8549}<2^{13552},\quad V(q+V)<q^2 .
\]
These certify the normalized child sums and unary interpolation. Polynomial recursion depth charges failed nodes and internal work.

### 1.3 · A limit of retuning

Even allowing real parameters, these two envelopes miss $0.90$. Consider $D/s=39/25$. A primal line paying one bit per loss $(2,1)$ and covering the crossing of (2) with Fibonacci slope $p\ge\log((1+\sqrt5)/2)>0.69$ must at this ratio cost at least $1-(11/25)(1/0.69-1)/2>0.90$ by interpolation between the crossing and $(2,1)$ in normalized rank and cost. Here we can take the best Fibonacci slope, since increasing it only raises the envelope.

For any nonnegative parameters satisfying the two dual branching tests, weighted AM–GM gives
\[
 b+\tfrac75 a\ge H_2(2/5),\qquad
 b+\tfrac43 x_*+\tfrac13 a\ge H_2(1/3)
\]
by giving the more expensive child probability $2/5,1/3$ respectively. $H_2$ denotes binary entropy. Weight these inequalities by $89/140,33/100$. Their left side is at most $a+b+(11/25)x_*$ and their right side exceeds $(89/140)0.97+(33/100)0.918>0.90$. Thus even a free unary endgame subject to these two tests would not suffice. This is a barrier for a specific pair of linear budgets.

## 2 · One raw operand with many simultaneous parity checks

Let $m$ be the number of gates and allow
\[
 z_i^\kappa=(A_i+\kappa\alpha_i)(B_i+\kappa\beta_i+E_i z^\kappa),\qquad \kappa=0,1 . \tag{3}
\]
Here $A,B$ are raw affine, $E$ strictly lower triangular of rank $r$, and $\alpha_i=1$ or else $E_i=0,\beta_i=0$. Allow a raw affine sign, arbitrary readout masks $c^0,c^1$ and $g$ tests $R(z^0+z^1)=w$, with no independence requirement.

**Claim.** With
\[
 \epsilon=73/1500,\qquad \nu=589/1000,
\]
the signed sum costs exponent $(1-\epsilon)m+\nu g$. In particular the $g$ common characters will cost strictly less than one bit each.

### 2.1 · A symbolic character inside a reverse tree

Introduce the $g$ character bits $h$ for the checks. Normalize by $2^{-g}$, add $h\cdot w$ to the phase, and add $R^Th$ to both output masks. For fixed raw bits and $h$, backward substitution gives unique masks
\[
 u_i=\lambda^0_i A_i,\quad v_i=\lambda^1_i(A_i+\alpha_i),\quad
 \lambda^0=c^0+R^Th+E^Tu,\quad \lambda^1=c^1+R^Th+E^Tv.
\]
Besides the raw phase and $h\cdot w$, the sign exponent is $p\cdot B+v\cdot\beta$, where
\[
 p=u+v,\qquad t=\lambda^0+\lambda^1=c^0+c^1+E^Tp .
\]
Scan $p$ backwards. Given its suffix, $t_i$ is fixed and $\lambda_i^1$ is affine in the raw bits and $h$. Try each $p_i$ with the affine test
\[
                   p_i=t_i A_i+\alpha_i\lambda_i^1.
\]
For $\alpha_i=1$ propagate $v_i=p_i(A_i+1)$, since $A_i(A_i+1)=0$. For $\alpha_i=0$ we may propagate zero since $E_i=\beta_i=0$. Check consistency after every step. With $p_i$ fixed all updates and the final phase are affine. Conversely, induction from the last gate shows these tests suffice. The affine sum at a leaf includes $h$.

To bound the tree replace all $A_i$ by distinct formal raw bits. This only enlarges possible prefixes because feasibility uses no $B_i$. Every feasible prefix extends. For any processed suffix of length $j$ count $z$ zero coordinates of $t$, $F$ forced positions among them, and $U$ positions with $t_i=p_i=0$. At $t_i=1$ the new formal bit gives both children. A branching test consumes one dimension in its processed formal bits plus the $g$ bits, a forced test consumes none. Thus this fiber has dimension $g+F$. Every one of the $U$ bits is unused by its test and contributes zero to backward propagation. It stays free. Hence $F-U\ge-g$ already at every prefix.

Use $\phi=161804/100000$, $\rho=\phi/2$, $b_0=2777/4000$, $\sigma=1-b_0$. At every level
\[
 \sum_{\text{formal prefixes}}\rho^{-z}\phi^{F-U}\le 2^j,\qquad
 \sum_{\text{feasible prefixes}}2^{\sigma z}\le 2^{j+b_0g}. \tag{4}
\]
At $t_i=1$ there are two unit multipliers in the first sum. A forced position costs at most $\phi/\rho=2$, and two children at $t_i=0$ cost $(1+1/\phi)/\rho\le2$. This proves the first estimate by induction. The second uses $\phi<2^{b_0}$ and the fiber inequality. Blind iteration over $h$ before scanning would lose the gain.

### 2.2 · Charge rare patterns by rank

Put $a_0=7/2$, $L_0=281/500$. We have
\[
            \log(1+\rho^{a_0})\le L_0.
\]
Integer checks are $1+1/\phi\le\phi$, $\phi^{4000}<2^{2777}$, $\rho^7<(47628/100000)^2$, and $(1+47628/100000)^{500}<2^{281}$.

If $2r+g>m$, run the whole symbolic tree. Hölder with powers $a_0/(1+a_0),1/(1+a_0)$ applied to the weights $\rho^{-z}$ and $\rho^{a_0z}$ bounds the leaf exponent by
\[
 \frac{a_0(m+b_0g)+m-r+r L_0}{1+a_0}. \tag{5}
\]
Indeed (4)'s first estimate bounds the first sum by $2^m\phi^g$, and on all $p$ there are $r$ independent coordinates of $t$ with $2^{m-r}$ choices per pattern. Ignoring the other zeros bounds the second sum. Every actual feasible prefix extends under the same raw input and $h$, covering traversal.

If $2r+g\le m$, write
\[
 X=m+b_0g,\quad Y=r+g+rL_0,\quad
 M=\left\lceil\frac{X-Y}{(1+a_0)\sigma}\right\rceil .
\]
Here $X\ge Y$. Split by the **actual total** $z$.

1. When $z<M$, enumerate patterns with fewer than $M$ zeros on $r$ information coordinates of $t$. Each extends uniquely to $t$ in $c^0+c^1+\operatorname{im} E^T$. Discard if the total is too large. For each retained pattern guess $h$ and $\lambda^1$ in $c^1+R^Th+\operatorname{im}E^T$, then set $\lambda^0=t+\lambda^1$. Now $u,v$ are affine, the two defining equations are affine checks, and the final phase is quadratic. Use a Gaussian sum. Each qualifying raw assignment and character passes one guess. Enumeration including failed patterns costs at most exponent $Y+a_0\sigma M$, since
\[
 \sum_{j<M}\binom rj\le 2^{a_0\sigma M}(1+2^{-a_0\sigma})^r
 \le 2^{a_0\sigma M+rL_0}.
\]
2. For $z\ge M$ use the symbolic scan, pruning at level $j$ if $z_j+m-j<M$. By (4) retained nodes at any level number at most $2^{j+b_0g-\sigma(M-m+j)}\le2^{X-\sigma M}$. Attempted children cost polynomial time per parent. The two streams partition contributions even when different characters of one input take different routes.

The larger exponent up to rounding is $(a_0 X+Y)/(1+a_0)$. It increases with $r$, whereas (5) decreases. At $r=(m-g)/2$ they agree at
\[
 (1-\epsilon)m+\left(\epsilon+\frac79 b_0\right)g,
 \qquad \epsilon=\frac{1-L_0}{9},\qquad \epsilon+\frac79 b_0<\nu .
\]
If $g>m$ only (5) applies and extension of its line to the left still gives an upper bound. This proves the claim. All tests allow prior affine restriction of the raw variables.

**Why this estimate still misses $0.90$.** The following relaxation retains the full-leaf moment $\sum_p\rho^{-z}\le 2^m$ for $g=0$, the linear map to $t$, and the option to pay $2^r$ per $t$ instead of the number of masks. At $m=2r$ use a lower-left identity block for $E$, and constants so the last $r$ coordinates of $t$ are ones. Retain all $p$ whose first half of $t$ has $3r/10$ zeros, $10\mid r$. There are $2^r\binom r{3r/10}$ and each pattern saturates the cap. Their moment fits since $\rho>2^{-0.31}$ and $0.88<H_2(0.3)<0.882$, so $0.882+0.31(0.3)<1$. Yet their exponent per gate tends to $(1+H_2(0.3))/2>0.94$. For the entropy estimates here and in §1 the binomial type of fraction $q$ has size between $2^{rH_2(q)}/(r+1)$ and $2^{rH_2(q)}$ when $rq$ is integral, by its modal binomial mass at parameter $q$. This is an abstract set of masks, with no claim of actual reverse feasibility. It identifies missing information such as when forced bits become available.

**Direct Fourier combination tested.** The simple way to apply both passes of §1 to (3) on the common input is to include two triangular traces. With no extra tests the $2m$ triples have joint rank $2m+r_x$, where $r_x\le2m$ is the common raw operand rank. This follows by eliminating the trace columns against the product-coordinate rows. The bill from (1) is $(46420m-8371r_x)/20000$, at least $1.4839m$ even at maximal raw rank. Merely applying the cyclic equation-count bound instead bills $1.8221m$. These figures are values of upper bounds. They show why this dispatch fails to improve the scan. The successful use of quadratic elimination in §2.2 is after a partial reverse-mask choice.

## 3 · Unrestricted depth with a local choice of counter

On side zero the operands are $A_i(x)+P_i z^0,B_i(x)+Q_i z^0$. Side one uses the same homogeneous masks with arbitrary operand constant flips $a_i,b_i$ and its own trace $z^1$. Both readouts may be arbitrary affine forms. A translated query on an affine image is a special case. Write $d=z^0+z^1$ and
\[
              \alpha_i=a_i+P_i d,\qquad \beta_i=b_i+Q_i d .
\]
A gate is inactive when both differences vanish. We first generate histories of tests, with no input assignments.

### 3.1 · Which equations are fresh?

Use the valid-string probability law of 23A. Adjoin $d_i=0$ at inactive gates and an independent fair bit at active ones. Actual traces always give valid strings, with no converse assumed. Maintain only the fresh rows $R$, their answers $w=Rd$, and inactive positions $I$. Put
\[
                     W=\operatorname{span}(R,\{e_i:i\in I\}).
\]
A test in $W$ is answered by linear combination. Otherwise append its row and branch on its value. Before testing the two rows of a gate, at rank below two modulo $W$ place a row in $W$ first by swapping or by using $UV=(U+V+1)V$ on both sides. This invertible change of differences preserves the product. Fix tie choices deterministically. Test the first difference. If it is one, keep the second unread. If zero test the second, swap it to the front if it differs, and record inactivity if neither differs. Thus the first row at an active gate and both at an inactive gate lie in the then known span.

Under this law the prefix of $d$ conditional on its **test history** is uniform on exactly the flat given by the fresh equations and recorded zero coordinates. Tests select affine slices and the next bit is appended fairly or fixed as prescribed. This proves the invariant inductively including the middle of a gate. A fresh test is fair under this conditioning. An inactive coordinate increases rank by one, since all current tests have support strictly earlier. With $f$ fresh tests and $u=|I|$ the rank is $f+u$, so a complete history has probability $2^{-f}$ and its $d$-flat has dimension $s-u-f$.

### 3.2 · The two leaf algorithms

**Fixed differences.** Enumerate exactly that flat by elimination. For a given $d$ use unknowns $(x,z^0)$, substituting $z^1=z^0+d$. For full side-zero operands $U,V$ at an active gate impose
\[
 d_i=\beta_i U+\alpha_i V+\alpha_i\beta_i,\qquad
 z_i^0=d_i U\ \text{if }\alpha_i=1,\quad z_i^0=d_i V\ \text{otherwise}.
\]
The first equation is the product difference. Multiplying it by the indicated operand gives $UV$ by idempotence. The constraints are affine and equivalent to the two products. At an inactive gate retain one product. After elimination apply §1.2 with $u$ equations and the affine output sign. With $\delta=1779/20000$ the leaf exponent is
\[
                          H=s-f-\delta u . \tag{6}
\]

**Raw reduction.** Introduce only $f$ new common raw bits $y$ representing $Rz^0$. Process the oriented gates in order. For a tested row needed in the first operand of an active gate or either operand of an inactive one use its expression in fresh rows and **earlier** inactive units. Use $y$ for the fresh rows on side zero and $y+w$ on side one, and common values for those inactive coordinates. These expressions exist by the time of the test. They can be recorded then. Only the resulting difference is needed to define the side-one raw operand.

At an inactive gate both operands now agree between sides. Pin its first operand, an affine form in $x,y$ after earlier pins, to either bit. Its output on each side becomes the same raw affine form. Substitute it everywhere, including in readouts and later tests. At an active gate retain the second operand in its original oriented form, even if also tested, substituting earlier inactive values and leaving earlier active outputs intact. Its first operand is raw with difference one. After $u$ pins the remaining $m=s-u$ gates have form (3). Solve the raw constraints with the full solution multiplicity. These pins cost at most $2^u$.

On the transformed traces impose exactly
\[
                    Rz^0=y,\qquad R(z^0+z^1)=w. \tag{7}
\]
Every inactive value is equal on both sides even without (7). Thus these tests imply agreement with every substitution, including those using dependent tested rows. In particular the old operands on these traces give the recorded answers. Both triangular programs hold and the designated history is reproduced. Conversely a true input in the history supplies a unique $y$ and pin path, and gate induction gives its actual traces. This proves the counting bijection even if a linear combination of fresh rows uses coordinates whose gate index is later than the operand being replaced.

Expand the first family in (7) by $2^f$ normalized characters. Each adds only a raw affine phase and a side-zero trace mask. For the second family all inactive columns cancel, giving exactly the $g=f$ common characters of §2. The sum over $y$ stays inside the raw sum, without a normalization for $y$. The leaf exponent is
\[
                      L=u+(1-\epsilon)(s-u)+(1+\nu)f . \tag{8}
\]
Compared with 23A's $3f+b$ charge after accounting for history probabilities, the new charge is $(2+\nu)f+\epsilon u$. No basis for the $b$ dependent reads is purchased. The common-character overhead is fractional. The first family still costs a full $f$. In histories with few dependent reads there is a small cost for the inactive pins.

### 3.3 · Potential and certificate

Walk just the test tree and at each leaf use the cheaper of (6) and (8). Both exponents are nonnegative and the tree has polynomial depth, so the sum of these budgets pays for traversal even with unary paths. There is no separate threshold traversal, and no attempt to filter a previously enumerated set of full strings.

Let $\mu=557/100000$. Weight the two exponents by $1-\mu,\mu$ to upper-bound the minimum. Since a history has probability $2^{-f}$, total work up to polynomial factors is at most
\[
  2^{(1-\mu\epsilon)s}\ \mathbf E[B^f Z^u],\qquad
 B=2^{(2+\nu)\mu},\quad Z=2^{-\delta+(\delta+\epsilon)\mu}. \tag{9}
\]
At quotient rank zero the potential multiplier is at most one. At rank one it is one if the first difference is one and has mean $B(1+Z)/2$ otherwise. At rank two its mean is $B/2+B^2(1+Z)/4$. This uses exactly one fresh test on the first-success branch. The following rational overestimates make both means strictly below one,
\[
 B<2^{61/4230}<10100459/10^7,\qquad Z<2^{-50/567}<9407066/10^7 .
\]
Raise to the indicated denominators and compare integers. Conditional induction gives expectation at most one. Therefore
\[
                 \gamma_{\rm pair}=1-\mu\epsilon
                   =\frac{149959339}{150000000}. \tag{10}
\]
This applies even to unequal final masks. The empty program uses an ordinary affine sum.

The rank-zero and rank-one gate simplifications here use local exposure, and the fixed-difference counter switches between primal and dual elimination on each residual system. The scheduling proof still interpolates two competing costs. We have not derived a rule that eliminates an arbitrary unprocessed prefix or suffix for free as soon as one gate has low rank.

All enumerations can be depth first with polynomial-bit matrices. Counts and quadratic sums use powers of two of polynomial exponent and products of polynomially many bounded-size local coefficients. Even the unary expansions have polynomial depth with constant-size coefficients. Common dyadic denominators and summing exponentially many such terms preserve polynomial bit length. The decision rules use only rational comparisons. These observations also cover inconsistent projections and zero-dimensional subproblems.

### 3.4 · Sharp bottleneck of the history budgets

There is a sharp leading exponent for the **sum of the two-way minimum budgets** (6),(8). Let $\mu_*$ be the unique positive root of
\[
                 B/2+B^2(1+Z)/4=1
\]
with $B,Z$ as in (9) at that variable parameter. The expression increases strictly, begins below one and exceeds one at $558/100000$. At the latter argument use $B>2^{9/623}>1010063/10^6$ and $Z>2^{-147/1667}>940707/10^6$. Thus $557/100000<\mu_*<558/100000$. The rank-one inequality still holds at the root since $B(1+Z)/2=2/B-1<1$. The upper envelope is therefore $1-\epsilon\mu_*$.

For a matching lower example give $2q$ initial gates distinct raw bits $x_i$ as their second operands, first operands zero flipped to one. Their $d_i=x_i$ are arbitrary. Use $q$ subsequent gates on disjoint pairs of these traces with zero flips. Add any further padding by active raw gates with no tests. The first $2q$ gates can also use a raw first operand flipped by one with unchanged second operand. This is realizable by a common input translation with a new shared first-operand bit. There are three outcomes per checkpoint, with $(\Delta f,\Delta u)=(1,0),(2,0),(2,1)$ and probabilities $p=(1/2,1/4,1/4)$. Every history is realizable on actual inputs. Pure infeasibility pruning cannot remove any of them.

At the root parameter put $\pi_i=p_i B^{\Delta f_i} Z^{\Delta u_i}$, a probability vector, and let $F,U$ be the means of the two increments under $\pi$. Take
\[
 s=\left\lceil q\,((2+\nu)F+(\epsilon+\delta)U)/\epsilon\right\rceil .
\]
There is room for the $3q$ gates since $F\ge1$. Choose the type with counts within two of $q\pi_i$ summing to $q$. On it $L-H=-\epsilon s+(2+\nu)f+(\epsilon+\delta)u=O(1)$. Thus the minimum budget is within a constant factor of its weighted geometric mean. Under $\pi$ the type has probability at least inverse polynomial in $q$, by the factorial formula and Stirling's bounds since all three proportions are fixed positive constants. Summing just this type in (9), with the change of law given by the multipliers, gives at least $2^{(1-\epsilon\mu_*)s}/\operatorname{poly}(s)$ for the sum of minimum budgets. This proves sharpness along an infinite sequence. The examples are easy if their structure is used. A genuine improvement must exploit more information than those leaf bills or improve a constituent algorithm.

## 4 · Counting transfer

We specify the external complexity inputs. [Williams, Theorems 2.1–2.2](https://people.csail.mit.edu/rrw/improved-algs-lbs2.pdf#page=8) give the unary nondeterministic time hierarchy and near-linear simulation used here. Fix a unary $H_0$ in nondeterministic time $2^m$ outside nondeterministic time $2^{m-\lceil\log m\rceil}$, adjusting small lengths. The latter bound at $m+1$ is $o(2^m)$. By [Ben-Sasson and Viola, Theorem 1.1](https://eccc.weizmann.ac.il/report/2014/017/download/#page=3) on the accepting computation, with polynomial factors in $m$ absorbed, seed and proof widths can be padded to $r=m+O(\log m)$. There are polynomially many projected queries, each coordinate a constant or a possibly complemented seed bit, and a polynomial-size 3-CNF decoder. A YES proof passes all seeds, and on NO every proof fails on at least half the seeds for all large $m$.

Here is the routing argument for completeness. For each literal occurrence use its own initial table on the seed, routing by single-coordinate overwrites to the projected address on one common final proof table. Use separate intermediate tags. With one scratch bit initially zero, move one representative of each used source by a permutation, implemented by swaps through scratch, then fill repeats and constants, apply negations and restore scratch. Use an identity transition as necessary. At each transition charge the XOR of successive answers for the **same seed**. Condition separately for each transition on at most two source bits determining the old and new changed coordinate. Each piece has a fixed offset including tags, and the exact branch probability is used. Honest intermediate tables apply the remaining operations to their current address before lookup, so projection collisions are consistent.

For each clause on the initial answers let $u,v,w$ denote literal falsity and $z$ a new tagged bit on that seed. In ordinary integers charge
\[
                      uv-2uz-2vz+3z+zw.
\]
The part before $zw$ is $3z,z,1-z$ at $u+v=0,1,2$, so the charge dominates $uvw$ with equality at $z=uv$. Expand by $2ab=a+b-(a\oplus b)$. Every term is a single or a translated pair. A seed rejected on the final proof either has some route mismatch or pays at least one at the clauses. Thus for every word the expected NO score is at least $1/2$ and an honest YES filling has zero. There are polynomially many rational terms. The guarantee is for a signed additive score. It gives no Boolean two-query rejection guarantee.

Store all tables on one word at strictly increasing padded widths $N=m+O(\log m)$. Define it by the lexicographically first proof passing every seed with honest auxiliaries on YES and zeros on NO, unused entries and other lengths. Constructing the all-seeds formula and finding the proof by NP prefix extension takes $2^{O(m)}$ time including writing out all queries. This defines one language in $\mathsf E^{\mathsf{NP}}$.

If this word eventually had programs of size $\lfloor cN\rfloor$ for a fixed rational $c<1/\gamma_{\rm pair}$, guess one syntactically valid program and reuse it on all projections. Compute the score by §§1–3 and accept below $1/4$. All nondeterministic work, including checking wrong guesses, takes $2^{(1-\Omega_c(1))N}$ with polynomial overhead and no oracle, contradicting the hierarchy after hardwiring finite exceptions. Rational enlargement handles every real $0\le c<150000000/149959339$. This proves the counting transfer claimed above.

## 5 · Exactly where whole-map collision pinning stops

### 5.1 · Two points and larger flats

The structural input is the polynomial-time family with $k=O(\log N)$ in [Braulov et al., Theorem 2.1 and §3.1](https://arxiv.org/pdf/2612.22834#page=5), crediting Li and Zhong. On every flat of dimension at least $k$, in each nonzero direction in that flat, the derivative of the bit is nonconstant. In particular the bit is nonconstant on all those flats, taking $k\ge1$.

For any two points $a,b$ one can make the first $t$ products affine on a flat through them of codimension at most $t$. With preceding products affine, at least one of $U,V,U+V$ agrees at the two points. Pin it to that common value, making $UV$ affine, possibly without a rank loss. Repeating proves the statement. A single point is allowed. This already requires $s>N-k$ for the structural family.

At the cut after $t=N-k$ gates, write the last $j=s-t$ gates as products of pairs of entries of $T$ plus linear combinations of earlier suffix gates in the respective operands. Here $T$ lists exactly the raw and prefix contributions of the $2j$ operands. The output is $c(x)+S(T(x))$ with $c$ affine in raw and prefix bits, by substitution. If $T(a)=T(b)$ for $a\ne b$, pin the prefix through the pair. Then $T,c$ are affine there and $T$ is invariant along $a+b$. The output derivative is constant, impossible. Thus $T$ is injective, giving $2j\ge N$. More precisely the homogeneous rank of its $2j$ rows on formal raw and prefix coordinates must be at least $N$. Any rank deficit $d$ from $2j$ raises the resulting bound by $d/2$. This accounts for repeated combinations in that map.

For a prescribed flat $P$ of dimension $d$, at an affine-operand step a **necessary and sufficient** condition for some affine restriction containing $P$ to linearize the product is rank at most one of the two operand restrictions on $P$. At rank two the product already has degree two there, as seen in independent coordinates. At lower rank pin a constant combination as above. Thus even three affinely independent points can fail, with $U=x_1,V=x_2$ on their spanned plane. A full two-flat in one suffix fiber also fails if that plane is ignored by the suffix and the prefix begins with this gate. Conversely when a suitable flat survives every step the same one-equation bound applies. A multi-point collision implies a pair collision and cannot be obtained by a stronger pigeonhole guarantee at $2j\ge N$.

Quadratic prefix values alone do not make a two-point collision propagate. Take $T(x)=x_1x_2$, $a=0,b=e_1$ on the plane. The derivative is $x_2$. Even on an affine prefix the next product need not be affine, and one more gate can give $(x_1x_2)x_3$. Higher derivatives are useful if a whole suffix layer has no internal dependencies. For instance if $T,c$ are affine on a flat and $S$ is quadratic then the output has affine first derivatives there. One further pin makes a chosen nonzero directional derivative constant, preserving its direction because the derivative is invariant along it. This contradicts the property on a flat of dimension at least $k+1$ before the pin. Unrestricted suffixes do not have this degree bound.

### 5.2 · A barrier even with arbitrary quadratic prefix flats

Consider the following precise witness for a program with a specified order. Choose **any** cut, require a collision of the entire map $T$ of the remaining gates, and require some affine flat of dimension at least $k$ on which **every** prefix product has degree at most two. We can drop even the requirement that the colliding points lie in the flat. For $k\to\infty$, $k=o(N)$, there exist ordered programs of size $(3/2+o(1))N$ with no such witness. Dependency edges can even force the order. Thus the leading $3/2$ of the affine proof is sharp for guaranteeing these necessary ingredients in all descriptions. This statement concerns the method. It does not assert minimality of the descriptions or that their outputs disperse.

Here is the random prefix estimate. Work initially on $N-1$ bits. At each step take two independent uniform affine forms in those bits and all previous products, including independent constants. Fix a $d$-flat, $d=k-1$. Conditional on the past and on all products so far being quadratic or lower there, the two forms restrict independently and uniformly to the span of the affine functions and the old products. Write $h$ for the dimension of the quadratic parts modulo affine. The full affine subspace is available from raw bits. Conditional on each quadratic part the lower terms are therefore uniform.

Call a step exceptional if $h<d$ and it increases $h$ while keeping the degree bound. There are at most $d$ such steps. At any step the probability of retaining the degree bound without an exception is at most $16\cdot2^{-d}$, as follows.

* With a fixed nonzero quadratic part $Q$ in the first operand, vary the second operand by a linear form $\ell$. The change in cubic part is the degree-three part of $Q\ell$. Its kernel has dimension at most two. Indeed change coordinates to a basis beginning with a pair with nonzero cross coefficient, say $12$. For each $i>2$ the coefficient at $12i$ determines $\ell_i$ from $\ell_1,\ell_2$ in the kernel. Thus at most $4/2^d$ of the shifts can work. Interchange the operands for the case that only the second has nonzero quadratic part, for a total upper bound $8/2^d$.
* When both operands are affine and $h\ge d$ their probability is at most $2^{-2d}$. When $h<d$ their linear parts are uniform. Fewer than $3\cdot2^d$ ordered pairs yield zero exterior product. Any nonzero exterior product arises from at most six pairs, since its alternating coefficient matrix has image exactly the plane spanned by the two factors and a binary plane has six ordered bases. Membership in the old $h$-space therefore costs at most $(3\cdot2^d+6\cdot2^{d-1})/2^{2d}$. A new quadratic part would be exceptional.

Require the first operand of each gate after the first to contain the previous gate. Conditioning on that coefficient costs at most a factor two per step. For $d>5$, taking a union over at most $2^t$ choices of exceptional locations and at most $2^{(k+1)N}$ basepoint and basis choices gives failure probability at most
\[
                     2^{(k+1)N+t-(k-6)(t-k)} . \tag{11}
\]
Here failure means existence of a flat with all $t$ gates quadratic or lower. Take, for example, $t=k+\lceil((k+1)N+k+1)/(k-7)\rceil$ for large $k$. The exponent is negative and $t=N+o(N)$. Choose a prefix with no such flat. Restoring one ignored bit $x_0$, any $k$-flat projects to dimension at least $k-1$ and restriction to a section preserves degree bounds. So there is still no such $k$-flat.

Finish by $\lceil N/2\rceil$ products using as successive raw and prefix contributions
\[
                         x_0+z_t,x_1,\ldots,x_{N-1}
\]
with a constant pad if needed, indexing the prefix from one. Add each preceding suffix output to one operand of the next suffix gate and read the last gate. Every cut before $t$ exposes among its suffix rows all raw coordinates, since $z_t$ belongs to that suffix. At $t$ the displayed map is injective because $z_t$ ignores $x_0$. At every cut from $t$ onward the prefix flat condition fails. This proves the barrier. In particular demanding a colliding $d$-flat or permitting arbitrary common quadratic flats cannot by itself break it. One can take $k$ of logarithmic order, enlarging the disperser threshold if needed. Cancellations in the final readout, compression of $S$ by a different representation, or requiring only selected prefix combinations to have low degree are outside the statement.

## 6 · Fan-out, cheap pins and an explicit restricted bound

### 6.1 · What one pin can accomplish

Suppose gates are expressed in formal coordinates consisting of the remaining raw variables and all previous unresolved products. If two homogeneous operand planes intersect in a nonzero **raw** row, pin that row. Each local product becomes affine in its formal coordinates since some nontrivial operand combination is constant. Complements do not matter. In the paired setting the constants may differ on the two sides. To preserve the common later masks under substitution, the affine replacements must have matching trace coefficients, or one must account for the resulting differences separately. For example, if both copies use the very same raw operand with no flip, pinning it works for all gates using it. A repeated mask involving unresolved products need not be a raw pin. Even a repeated $z_1=x_1x_2$ cannot be fixed to **one** by a single raw linear equation on the full input cube. Uses of $z_1$ in many distinct sums are a different matter again.

For a single circuit on $N$ bits at size $s>N$ and $0<t<N$, eliminating $t$ gates by $t$ independent pins increases $(s-t)/(N-t)$. More generally an improvement in that ratio requires killing more than $s/N$ gates per pin on average. For the Williams clock, a covering affine tree of codimension $t$ that uniformly removes $k'$ gates and preserves translated syntax costs at most exponent $t+\gamma_{\rm pair}(s-k')$ by (10). To certify a fixed gap at $s=cN$ via this bill requires $k'-t/\gamma_{\rm pair}\ge(c-1/\gamma_{\rm pair}+\Omega(1))N$. These are separate criteria. A single surviving flat suffices for structural lower bounds, whereas an exact count needs the whole partition.

### 6.2 · Distinct operand spans still contain the arbitrary pair problem

There is an exact reduction, with $O(\log(s+2))$ extra bits and gates, to instances in which **all** homogeneous operand planes have dimension two and intersect pairwise only at zero in the joint formal space. This forbids even sharing after individual swaps, complements and invertible local recombinations.

For a circuit $F$ and translate by $d$, introduce $\ell=3+\lfloor\log(4s+10)\rfloor$ raw tag bits $y$, with translation zero there. Add two tags $u\cdot y,v\cdot y$ to the operands of each old gate. Reserve the coordinate vectors of the tags and the sum of the first two for the guard. Choose each triple $u,v,u+v$ fresh, nonzero and outside the reserved set. If the forbidden set including zero is $D$, take $u\notin D$, then $v\notin D\cup(u+D)$. The width makes $2|D|<2^\ell$ even at the end. Use a further unused tag vector on the old output. The tagged formula agrees with $F$ on the zero section.

Append an AND chain on $1+y_i$ and a final product of that guard and the tagged output. The first guard plane uses exactly the three reserved nonzero projections of its first two coordinates. Each later guard plane contains a new raw coordinate and a distinct previous guard product, and these coordinates occur in no earlier guard plane. The final plane uses the last guard product and the further tag. Projection onto tags separates all old planes from one another, from the guard planes and from the final plane, since every nonzero vector of an old plane has nonzero tag projection disjoint from those sets. This also proves independence within each plane. The resulting bit is $[y=0]F(x)$, so disagreement counts under $(d,0)$ are unchanged, and disagreement probabilities shrink by $2^{-\ell}$. Any fixed exponential gain on this promise transfers with polynomial overhead for exact counting. Inverse-polynomial additive accuracy transfers with a polynomial adjustment. This kills the distinct-operand half of the proposed dichotomy as a separate shortcut. It does not lower-bound the counting time.

### 6.3 · A forest of actual product uses

Count a trace bit's uses by the number of later operand **slots** whose coefficient on it is one. Exclude readout uses. Let $H$ count the downward closure toward the inputs of all bits with at least two uses, including those bits. For every integer $K\ge1$ there exists a nonempty affine restriction on which every gate has degree at most $K+1$, with codimension at most
\[
                    H+\frac{s-H}{2}+\frac{s-H}{2(K+1)} . \tag{12}
\]

Make the closed set of $H$ gates affine first by the ordinary one-pin induction. All remaining trace uses form a forest toward later gates, with at most one parent slot per bit. Raw dependencies may be shared arbitrarily. Process its gates in order on the current flat. A pending value is an affine combination of raw variables and roots of disjoint retained subtrees, each of at most $K$ product vertices. At a vertex in such a subtree the two operands are affine combinations of raw variables and values of its child subtrees. Replacements below may bypass a vertex. Use these representations only for future operand slots. Earlier values that feed the readout retain their own degree guarantees under every further restriction.

At a new gate let $L,R$ be the sets of retained vertices contributing to its two operands, including all their retained ancestors toward the inputs. They are disjoint by the one-use property. If $1+|L|+|R|\le K$, retain the new tree. Its degree is at most its number of gates plus one, since an affine combination uses the maximum degree, and multiplying adds at most the two bounds. In the other case place the smaller set on the left.

* If the left operand is identically one on the current flat, pass through the right forest. This step is existential and costs no codimension. The old right roots remain separate trees, each within the size limit.
* Otherwise take a point of the current flat where the left operand vanishes. Make the $|L|$ retained gates on the left affine through that point in topological order, using at most one equation each. All bypasses are identities on the current flat. Pin the now-affine left operand to zero at cost at most one more equation. The new output is zero. Retire both forests from further operand use along with the new vertex. All earlier products still have their previous degree bounds.

In the second case $M=1+|L|+|R|\ge K+1$ vertices retire for cost at most $(M+1)/2$. These charged sets are disjoint. Hence at most $(s-H)/(K+1)$ such steps occur, proving (12). The constant-one case is essential. Passing through a sum of many small trees as one large tree would invalidate the induction. Charging the full ancestor closure avoids assuming that a bypassed shared vertex transmits only one of its inputs' products.

### 6.4 · From bounded degree to a constant flat

For a bit of degree at most $D$ on a flat of dimension $d$, a constant subflat of dimension $k$ exists if
\[
                    d> k+D\sum_{j=0}^{D-1}\binom kj, \tag{13}
\]
with binomial coefficients zero beyond $k$. Here is a proof for $D\ge1$. Start at a point. Given an $i$-flat of constancy for $i<k$, write its coordinates as $x_0+Vy$ and take a complementary direction space of dimension $d-i$. For a direction $z$ in the complement require the polynomial in $y$ given by $F(x_0+Vy+z)+F(x_0+Vy)$ to vanish identically. Its squarefree coefficients have $y$-index size at most $D-1$ because every term contains a $z$, and their total degree sum as equations in $z$ is at most $D\sum_{j<D}\binom kj$. The zero direction is a solution. There must be another, since the indicator product of one plus each equation has degree strictly less than $d-i$, so the sum of its values over the complement is even by summing monomials. This extends the flat by one.

Take the explicit bit of §5.1 and fix any constant $K$. With $D=K+1$ and $k=O(\log N)$ the right side of (13) is $o(N)$. Its impossibility on the flat from (12) implies
\[
                  s+H+(s-H)/(K+1)\ge 2N-o_K(N).
\]
Taking $K$ arbitrarily large after fixing any desired linear slack gives $s+H\ge 2N-o(N)$ uniformly over descriptions. Indeed $s>2N$ already suffices and otherwise $(s-H)/(K+1)\le2N/(K+1)$. Consequently $H=o(N)$ gives $s\ge2N-o(N)$, and even $H\le\eta N$ for fixed $\eta<1/2$ yields a constant strictly past $3/2$. This uses only the affine disperser property of the supplied family. The affine restrictions are existence arguments, with no efficient identity test presumed. The general paired clock (10) remains applicable to these forests. The $2N$ result does not require a paired exponent of $1/2$.

## 7 · How little correlation can a black-box verifier use?

### 7.1 · Translated statistics contain arbitrary influence

Consider a single word $C$ on $N$ bits. A translated type compares $C(Ax+a)$ and $C(Ax+a+\Delta)$ on a uniform seed, with $d=\operatorname{rank}A$ and $\Delta\ne0$. For every program $F(y,t)$ with $r=d-[\Delta\in\operatorname{im} A]$ ordinary bits and one distinguished bit, there is a program of the **same product count** on the word addresses for which the disagreement probability of that type equals
\[
                          \Pr_y[F(y,0)\ne F(y,1)] . \tag{14}
\]
Choose a basis starting with $\Delta$ and completing by vectors from $\operatorname{im} A$ to span their sum. Apply the dual coordinate forms after subtracting $a$, extending them arbitrarily to the ambient space. Use the first coordinate for $t$ and the others for $y$. If the shift lies outside the image then $t$ starts at zero. Inside, $t$ is uniform independent of $y$. In either case the second address toggles only $t$. Compose $F$ with these affine coordinates. The argument also works for singular $A$ and $r=0$. Conversely any translated type reduces directly to coordinate influence by using $C(Ax+a+t\Delta)$.

Thus high rank alone, unit shifts, disjoint tags and restriction to a specific nonzero translation cannot impose a cheap circuit syntax on **all** guesses. For example on $r\ge4$ coordinates the product of $y_1y_2$ and $y_3y_4$ uses a last gate with two independent prior-product rows, so no local invertible recombination makes one raw. Use an additional multiplication by $t$ to place it inside (14). Arbitrarily deep chains can be inserted. Even after unrestricted rewriting, computing the AND of $r$ variables as the disagreement needs multiplicative depth at least $\lceil\log r\rceil$ on the word, because each depth doubles degree at most and taking the difference cannot increase it. The two-row example is syntactic only. No semantic lower bound for (3) is claimed.

Here is a necessity result that does **not** assume universal equality as a subtask. Use the unary hierarchy language of §4. Suppose a polynomial-time nondeterministic black-box verifier on length $m$ can guess polynomially many bits, and its only further access to an arbitrary existential word on $N=m+O(\log m)$ bits is through polynomially many exact translated XOR means and polynomially many point evaluations. Arbitrary polynomial-time adaptive processing is allowed, including choosing the types from previous answers. Assume completeness with some word and soundness for all words. Zero shifts are free. Then it cannot be the case that on every sufficiently large YES length there is an accepting run all of whose nontrivial types have rank at most $m-\omega(\log m)$ with a common such saving.

Indeed, fix a sufficiently large constant $B$. Reject any path requesting rank greater than $m-B\log m$. Enumerate each image once and guess the required word bits on the union, enforcing consistency across all previous queries. For example preguess a sorted list of at most $2\,\mathrm{poly}(m)2^{m-B\log m}+\mathrm{poly}(m)$ address-value entries, check strict ordering and answer the sorted request lists by merging, rejecting missing entries. Sorting and rescanning cost only polynomial factors in $m$, also on a multitape machine. Any such partial assignment extends. Choosing $B$ larger than the overhead exponents puts this simulation inside the forbidden time of §4. Hardwiring finitely many exceptions is harmless. In fact for such a fixed $B$, infinitely many YES lengths require **every** accepting path to use a type of rank $>m-B\log m$.

For a nonadaptive list evaluated type by type on arbitrary circuit guesses, some type at those lengths therefore contains (14) on $N-O(\log N)$ bits. This is a worst-case statement about the individual statistic over unrestricted guesses. For adaptive lists the high-rank path statement remains valid, but the embedding need not reproduce the earlier transcript on that path. Nor does this prove that an aggregate signed score needs to evaluate individual terms. Arbitrary high-rank unary marginals would also evade this sparse-address simulation. The all-pair model is meaningful because of the reference-bit routing in [17B §1c](../seam_17b_williams_6n_codesign/SEAM_REPORT.md). Briefly, decode a logical bit by $D(s)=C(s,0)\oplus C(s,1)$. Each unary charge becomes a translated pair. For a signed charge $b(\tau\oplus D(s)\oplus D(t))$ use
\[
 b(\tau\oplus C(s,0)\oplus C(t,0))+|b|(C(s,1)\oplus C(t,1)).
\]
The extra term covers the largest possible decrease from a reference mismatch. Zero references give equality and all existing affine pieces stay translated.

### 7.2 · A genuinely cheaper asymmetric geometry

Take two affine addresses $Ax+a,Bx+b$ on the same uniform seed, without a common-linear-part assumption. Put
\[
  h=\dim(\operatorname{row}A\cap\operatorname{row}B)
    =\operatorname{rank}A+\operatorname{rank}B-\operatorname{rank}\binom AB.
\]
Condition on a basis of these $h$ shared linear forms. Complement the basis separately in both row spaces. The combined list of shared forms and the two complements is independent by the intersection definition. Thus given each common value, the two addresses are independent uniform points on the corresponding affine images. In particular the pair sign mean is exactly
\[
                  2^{-h}\sum_{\xi\in\mathbb F_2^h} M_A(\xi)M_B(\xi), \tag{15}
\]
where $M_A,M_B$ are the two conditional single sign means. This takes exponent $h+23210s/28371$ by §1, with polynomial space. It includes independent randomness at $h=0$ even when the two images themselves coincide. It would transfer for $h\le\eta N$ and $c<(1-\eta)28371/23210$ if all other verification costs fit. One can also condition on a basis of the rows of $A+B$ to obtain at most $2^{\operatorname{rank}(A+B)}$ translated pieces, paying that full multiplier. Neither transformation puts arbitrary skew pairs in syntax (3).

### 7.3 · Universal consistency forces large shared rank, even with codes

Consider a checker given a word with disjoint primary regions $X,Y$ and arbitrary existential auxiliaries. Allow $b_*$ guessed bits and $q$ adaptive exact statistics on width $N$, consisting of affine unary means, point reads or affine pair sign means as in (15) with shared rank at most $h_*$. Affine restrictions of seeds can be absorbed into the maps. Computation between statistics is unrestricted deterministic computation of the transcript and guesses. There is no other access to the tables. A polynomial list of weighted terms can be charged term by term. Suppose for a set $\mathcal C$ of tables every diagonal $(X,X)$ with $X\in\mathcal C$ admits acceptance and no pair of distinct members does. Then
\[
               \log |\mathcal C|\le b_*+4q\,2^{h_*}\log(2^N+1). \tag{16}
\]
Take one accepting witness per diagonal. For each query and each shared value record for each marginal the number of ones in the full conditional image and in its portion belonging to $Y$. Each image is uniform on distinct addresses. Four counts of at most $2^N$ per shared value suffice, using padding for unaries. Record the guessed bits too. On coincident records splice the second $Y$ into the first witness, retaining the first $X$ and all its auxiliaries. Inductively each next query is unchanged and its conditional counts are preserved, so (15) preserves every answer. The splice accepts, a contradiction. This proves (16), even if $Y$ varies inside a conditional image. It suffices to demand soundness against those splices.

For distance soundness take a packing with pairwise distances above the tolerance. For arbitrary length-$2^r$ tables and tolerance $\lfloor2^r/4\rfloor$, greedy deletion of Hamming balls gives $\log|\mathcal C|\ge(1-H_2(1/4))2^r$ by the binomial bound (sum under the law of parameter $1/4$). More generally, if a binary encoding of $2^r/\mathrm{poly}(r)$ free bits has the required distance, take its entire image. For exact equality mere injectivity suffices. With $N=r+O(\log r)$ and polynomial guesses and queries, (16) forces $h_*\ge r-O(\log r)$. Variable query counts can be padded. A cap only on selected accepting diagonal paths suffices if one such path exists per member.

This tests coding suggestions without assuming a particular decoder. An injective Reed–Muller, BCH or locally testable encoding carrying that many bits has the same obstruction for universal exact copy checking. For approximate checking the stated packing condition is needed. For example binary degree-$D$ Reed–Muller evaluations on $\ell$ bits have dimension $\sum_{i\le D}\binom\ell i$ by uniqueness of squarefree polynomials. At $\ell=r+O(\log r)$ a fixed $D$ cannot encode an arbitrary $2^r$-bit table, and even $D\le(1/2-\eta)\ell$ for fixed $\eta>0$ falls exponentially short by entropy. A trusted codeword condition on the **whole** joint word could invalidate the splice. An untrusted auxiliary table claiming local checks is already included in the witness. Honest low degree does not constrain a dishonest guessed circuit encountered by a procedure evaluating a type on every guess.

**Scope.** Equations (14) and (16) answer different questions. Large shared rank by itself does not force a common linear part. In particular two invertible address transformations can have full shared rank while their difference also has high rank. For universal consistency using translated pairs, (16) forces large rank even with arbitrary affine marginals and nonlinear postprocessing. For a language-specific all-pair translated verifier §7.1 gives the independent hierarchy obstruction. Neither proves that arbitrary proof encodings must implement universal consistency, that a splice has a small description, or that a verifier may never prefilter descriptions. I have no general construction meeting the low-$h$ promise of (15) and no impossibility theorem for all black-box containment arguments.

## 8 · Reproduction and limits of the audit

Run from the worktree root

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B rhofloor/sketches/blueprints/seam_24a_paired_mc_past_1p5n_and_low_corr_pcp/probe_seam24a.py)
~~~

The [probe](probe_seam24a.py) uses the standard library with seed 240426. It checks enabled assertions, warnings as errors, disabled bytecode, niceness, address-space limit and exactly one allowed CPU without requiring a particular CPU number inside Python. The Gaussian, two-pass dual, cyclic, affine and exposure routines adapt the 23A probe. The reverse split with symbolic common characters, inactive substitution, per-history scheduling, structural tests and geometric tests are exercised here. The probe materializes small reference sets and work counts. They are unnecessary in the polynomial-space algorithms.

| Exhaustive comparison inside each supplied case | Cases |
|---|---:|
| Cyclic systems and their dual sums, including forbidden pairs, low ranks and repeated rows | 3,100 |
| Three representations on quadratic phases with unsigned weights | 320 |
| One raw operand with the scheduled and full symbolic scans | 3,400 |
| Of those, also full rank enumeration | 2,434 |
| Four-position formal reverse scans over all triangular masks and base sums, two choices of common tests | 2,048 |
| One gate on two raw bits, all masks, readouts and operand flips | 4,096 |
| Two gates on one bit, all masks and flips with last-gate readout | 16,384 |
| Further translated descriptions with chains, repeats, shears, dense rows, independent readouts and genuine translations | 3,300 |
| Sixty-gate cases with positive fresh rank on the default low route | 40 |
| Exposure trees, mass and potential checked at every level | 1,200 |
| Forest and shared-ancestor restrictions with all surviving input points checked | 2,300 |
| Exact reductions to disjoint operand planes | 2,200 |
| Conditional independence and sign products for asymmetric affine addresses | 2,300 |
| Influence embedded into a specified affine translation | 2,000 |

The small paired tests compare both counters **at each history** on the empty case, the exhaustive one- and two-gate cases and 2,100 of the longer random cases, for 22,581 descriptions. The audit also checks single counts on the one-gate and 3,300 random cases, powers for the stated inequalities, the entropy and mask relaxations, realizability of the checkpoint histories, both affine and quadratic pinning failures, injective suffixes, 326 actual suffix collisions, the wedge and cubic-kernel counts through dimension five, an instance of (11), parity of common zeros, the clause penalty, small evaluation spaces and splicing of conditional counts. These finite checks do not establish the asymptotic results, validate the external complexity theorems or test every circuit at a growing size.

The final pinned run exited zero with 72.27096 user CPU seconds and 20,652 KiB peak RSS. Resource measurements may vary. Before the extra sixty-gate cases the counters included 134,807 rank-three dual splits, 27,589 binary splits, 5,026 three-term expansions, 1,891 return transforms, 3,275,060 scan leaves, 119,689 reverse prunes and 2,446 calls using both reverse streams.

The main open issues are reducing the common-value checks in (7), exploiting structure of the feasible reverse masks beyond (4), and overcoming the whole-map condition in §5 without relying on a small shared ancestor set. For the same numerical transfer at $3N$ a fixed-gap sufficient exponent would be below $1/3$. None of the barriers here places a ceiling on the unrestricted class.
