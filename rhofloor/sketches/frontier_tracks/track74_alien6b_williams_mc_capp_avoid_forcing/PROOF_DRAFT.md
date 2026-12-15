# Track 74 · Proof guide

The numbering follows the [Stage 1 proof sketch](../../blueprints/alien_hunter_6b/WILLIAMS_PROOFS_6B.md). The statements below give the quantifiers used in the Lean files. The [status table](TRACK74_LEAN_STATUS.md) links each file.

## 6B-1A · Quadratic sums and helper branching

Write $F=\mathbb F_2$ and $\Delta_u f(x)=f(x+u)+f(x)$. In `Degree`, `Deg 0` means constant and `Deg (d+1)` requires all first differences to have degree at most $d$. The shifted product rule proves closure under multiplication with additive degree bounds. The syntax `Layer` starts with affine forms and permits unrestricted XOR, promotion, and one more layer for a binary product. Induction gives degree at most $2^d$. In particular this definition covers every sum of products of affine forms.

A finite set $V$ is flat when it is closed under ternary addition. A direction stabilizes $V$ if translation by it preserves membership. A pivot consists of stabilizing directions $u,v$ with $\Delta_v\Delta_u q=1$. The two derivatives are affine. Cut first at $\Delta_u q=0$ using $v$ to pair the halves, then at $\Delta_v q=0$ using $u$. The remaining slice $W$ has one quarter of the points. For each $z\in W$, the four values on its translates indexed by $a,b\in F$ are $q(z)+ab$. The signed sum on $V$ is twice that on $W$.

If no crossing pair exists, every directional derivative along a stabilizing direction of $V$ is constant on $V$. The residual function either has a constant sign or has a translation pairing opposite signs. `normal_exists` recurses on the cardinality of $V$. `Normal.formula` and `dickson` give

$$
B(V,q)=\sum_{x\in V}(-1)^{q(x)}=|V|c/2^m,\qquad
\#\mathrm{SAT}_V(q)=(|V|-B(V,q))/2,\qquad c\in\{0,1,-1\}.
$$

For a nonempty slice, the polar kernel consists of the stabilizing directions with constant first difference there. Such directions preserve both cuts. Conversely a kernel direction of $W$ stabilizes $V$ by lifting across both halves. Symmetry of second differences and the two cut equations lift its constant derivative to $V$. Thus removing a pair leaves the kernel unchanged. At the final affine slice every direction belongs to the kernel. `Normal.rank` proves $|V|=2^{2m}|\mathrm{rad}|$ and $c=0$ exactly when some kernel direction changes $q$ on $V$. This identifies the rank by the index without choosing a matrix basis.

`Helpers` is a continuation representation. Each intermediate AND appends the product of two affine forms to the input of the next stage. After the $h$ helpers, the continuation is a `Layer` of depth one. Suppose all available wires are affine functions of the original input on the current slice. Fixing the left factor at $b$ makes the new wire $bR$. Keep one child if the factor is constant and otherwise recurse on both nonempty affine halves. This gives at most $2^h$ leaves. Disjoint nonempty slices give the independent bound $|V|$. The inductive certificate `Solve` records a normal form at each leaf and sums at each split. `Solve.correct` proves the count, and `helper_sat` proves the bound $2^{\min(h,n)}$. This is a bound on terminal invocations. There is no machine-time claim for finding pivots, reading an unbounded circuit, or executing an optimized elimination routine.

## 6B-1B and 1D · Cost accounting

`tseitin` builds one equation per helper and one final output equation. At each step the auxiliary head must equal the product of the two factors. The remaining equations are pulled back through the linear map that exposes this head to the continuation. Induction proves that over each input the solution fiber is either empty or exactly the specified trace.

For $n>0$ and $\gamma>0$, the modeled cost $2^{\gamma(1+c_h)n}$ beats $2^n$ exactly when $c_h<1/\gamma-1$. The named rates 0.8765, 0.8040 and 0.6943 are rational inputs from the blueprint. All three cutoffs lie below 0.45. The calculation concerns these exponents, with no claim about lower bounds on the running times of solvers. A binary tree of depth $k$ has at most $2^k-1$ internal nodes. For $k\ge1$, the checkpoint model with rate $1-2^{-(k+1)}$ and helper ratio $c_h/(2^k-1)$ gives exactly the cutoff $(2^k-1)/(2^{k+1}-1)<1/2$. The verifier budget $(9+c_V)n$ exceeds $10n$ when $c_V>1$. A total gate budget alone does not force that many helpers.

## 6B-1C · Walsh and Viola

Use $\chi_a(x)=(-1)^{a\cdot x}$ and normalized real Walsh coefficients. Translation by a unit vector kills the mean of every nontrivial character. The resulting kernel identity proves inversion, Parseval and the $\ell_1$ bound $2^{M/2}$ for the coefficients of the sign of an arbitrary Boolean top gate $G$. Inverting this sign after substitution reduces the count to the $2^M$ parities of the inner functions. XOR preserves their common degree bound. `walsh_dickson` supplies one normal trace for each parity at depth one.

For finite independent draws $Y,X$, let $g=(-1)^p$, $f(y)=\mathbb E_X g(y+X)$, $\mu=\mathbb E_Ug$ and $\nu=\mathbb E_Y f$. Suppose $X$ has bias at most $\delta$ on nonzero additive tests and $Y$ fools degree $D-1$ with error $\epsilon$.

1. The Fourier coefficients of $f$ are those of $g$ multiplied by the character means of $X$. Parseval gives $\mathbb E_U f^2\le\mu^2+\delta^2$.
2. A product of two translates of $g$ is the sign of a first difference up to translation. Cauchy–Schwarz and replacement of $Y$ by uniform give $\nu^2\le\mu^2+\delta^2+\epsilon$.
3. Using uniform for one of the two translating distributions instead gives $|\mu\nu-\mu^2|\le\epsilon$. Combining yields $(\nu-\mu)^2\le\delta^2+3\epsilon$.
4. For $0\le\delta\le1$, induction from the affine case gives $4\delta^{1/2^{D-1}}$ for $D\ge1$. `copies_succ` justifies the iteration using a product of uniform finite seed spaces. The sign-to-probability conversion divides the composite bound by two.

`Powering` realizes a small-bias draw as $(\phi(yx^i))_{i<n}$ over the field of $2^k$ elements, with a nonzero coordinate functional $\phi$. An additive test corresponds to a nonempty subset of exponents. Its polynomial is nonzero by inspection of a coefficient. Averaging over $y$ vanishes away from its roots, so its bias is at most $n/2^k$. This supplies a $2k$-bit sampler up to a finite reindexing.

Set $D=2^d$, $k=\lfloor\log_2 n\rfloor+1+(M+4)2^{D-1}$ using natural `log2`, including its convention at zero. The choice $\delta=(2^{-M-4})^{2^{D-1}}$ gives probability error strictly below $1/4$, even using $\sqrt{2^M}\le2^M$. The $D$ copies use exactly $2Dk$ bits. With $M=3\lfloor n/(4D2^D)\rfloor$ the linear part uses at most $3n/4$ bits. The remaining term is $2D(\lfloor\log_2 n\rfloor+1)+4D2^D$.

### Williams interface and a separate degree obstruction

`three_queries` proves closure for three affinely routed copies and any fixed Boolean combination. `Verifier` specifies the address length, the witness-description length, and checks on three times the witness width. `clock : V.simulate A ∈ fast` is a fast-class membership hypothesis on the resulting decision language; any implementation-specific runtime argument placing the simulation in `fast` remains explicitly external. `Complete` requires a witness with acceptance one on yes inputs. `Sound` limits every witness to acceptance at most one half on no inputs. A strict error below one quarter makes the threshold $3/4$ decide that promise. Thus under a containment-to-completeness implication, soundness, fast-class membership and a language outside `fast`, containment contradicts `simulate_eq`. `enp_bridge` targets witness width $\lfloor8n/25\rfloor$ and applies the Dickson test at composed width $3\lfloor8n/25\rfloor$. `nexp_powering` targets witness width $\lfloor n/(4D2^D)\rfloor$ and applies the sampler at composed width $3\lfloor n/(4D2^D)\rfloor$. `PolynomialMC` asks for both depth membership and polynomial multiplicative complexity of each inner function. This semantic class includes circuits that meet both requirements simultaneously.

The names of the source classes designate interface parameters. Their machine definitions, easy-witness theorems, hierarchy separations and the uniform runtime of the simulations are outside the proof. The finite equivalences and choices of traces are mathematical constructions. Their existence alone supplies no efficient code for enumerating them.

Independently, the indicator of a specified $M$-bit output pattern is a product of $M$ functions of degree at most $D$. Summing the accepting indicators gives degree at most $MD$ for every top function. At both proposed widths $MD<n$ for positive $n$. Conjunction has degree $n$, certified by iterated differences. This corrects the blueprint's full-degree claim. `singleton_useful` gives a useful singleton infinitely often for a language outside the eventual unlimited class, and `singleton_density` gives density below $2^{-kn}$ for each fixed $k$ once $n\ge\max(16,k)$.

## 6B-2A through 2C · Generators and avoidance

For zero-based gate index $i$ there are two affine forms on $n+i$ inputs and one output form on $n+s$ inputs. The product of the corresponding cardinalities is $2^{m}$ with

$$
m=\sum_{i<s}2(n+i+1)+n+s+1=s^2+(2n+2)s+n+1.
$$

`generator` uses a finite equivalence between these codes and an $m$-bit cube. Its output is indexed by the $2^n$ input vectors. `range_generator` proves exact coverage, with padding in `MC.pad`. If $(s+n+2)^2\le2^n$, expansion gives $m<2^n$. For the truncated natural budget $\lfloor\sqrt{2^n}\rfloor-n-2$ the same inequality holds from $n=2$ by handling the zero-budget case separately. At $n=0,1$ even the zero-gate code fails strict stretch. Counting supplies an omitted table without time constraints.

`FS2pAvoid` specializes the symmetric table referee to this family. A winning row and a winning column must agree at their intersection. Projecting to input $x$ supplies a winning row for bit one or a winning column for bit zero. `Resources.indexing` supplies the cost of accessing this bit. `shannon_bridge` contradicts infinitely many small lengths by taking the first such length at least two. `games_realizable` witnesses consistency with clocks removed. Uniform polynomial-time symmetric avoidance remains a hypothesis.

The parameter-degree claims concern normalized encodings. `dense` uses a free affine output plus products of homogeneous forms. Its parameter degree is at most two and is exactly two at every nonzero input with a gate available. At input zero the constant parameter remains. For formulas, independent affine leaves double the bound at each level. For selectable shared wires, each factor has one selector times a previous wire, summed over eligible wires. The recurrence is $b_0=0$, $b_{d+1}=2(1+b_d)$. Both bounds are attained on products of distinct parameters. Differentiating in a fresh parameter removes precisely that factor. These are maxima for the specified families. Degenerate circuits, repeated parameters or insufficient width can reduce degree. Extra output selectors would change the model.

The polar span is taken over actual pairs of weight vectors. Activating one left and one right coefficient on the same gate produces $x_i x_j$, including $x_i$ on the diagonal. Conversely expansion of all products and cancellation of the affine output put every polar in their span. Evaluating a putative dependence on the support of a smallest nonzero coefficient proves squarefree monomials independent. Counting subsets of sizes one and two gives $\binom n2+n$, and adjoining the empty subset gives one more. `small_space_strict` proves strict dimension loss from $n=3$. The explicit missing table `mon univ` is conjunction.

## 6B-3A and 3B · Inversion and the witness budget

For $y=Ax+B g(x)+c$ with invertible $A$, guessing the $s$ wire values $t$ gives the affine student $A^{-1}(y+c+Bt)$. The correct trace recovers $x$. The $2^s$ possible traces cost fewer candidates than the input cube exactly for $s<n$. This is a comparison of enumeration budgets.

`Opening` implements the four actual AND gates and the six XOR output masks, with the low bit first. Kernel reduction counts 46 images and 14 active traces. The translation formula proves recovery and zero errors. Four successive one-bit corrections recover the teacher's fixed valid witness. The teacher's replies are information in this protocol. No efficient method of obtaining them from the image alone is assumed.

For the fixed seed-60606 permutation $\pi$, a shift $c$ succeeds exactly when $\pi(x)\oplus x=c$. These fibers are disjoint. The kernel computes $\sum_c\max(f_c-2,0)=8$ from their sizes. Hence any 16 shifts cover at most $32+8=40$ inputs. A concrete list attains 40. Permutation bijectivity transfers this count to outputs. This is a finite separation between the two translation experiments.

Finally, with $T=2^\ell$, witness size $2^w$, and saving $b$, both costs beat $T$ exactly when $w<\ell$ and $w<b$. With $b=\sqrt\ell$, $w\ge0$ and $\ell\ge1$, this reduces to $w^2<\ell$. For $\ell=kr,w=cr,r=\log_2 n$, failure follows when $k\le c^2r$. For $r>c\ge0,r\ge1$ and $\ell\ge r^4$ it succeeds. The exponential case uses $r^4\le2^r$ from $r=16$. The explicit $r=12,c=4$ examples use direct arithmetic. These tests concern the stated discount and do not establish a general complexity-class dichotomy or a proof-system lower bound.
