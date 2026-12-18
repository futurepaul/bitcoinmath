# Seam 46Q · Two incompatible charges on an ordered \(A_5\) grid

Stage 1 research report, 17 December 2026. Mathematical arguments and an exact finite probe. No formalization or priority claim.

## 1. Results and boundaries

Use the \(b\)-by-\(2b\) rectangular grid of **vertices**, \(b\) odd. Read outward edge labels clockwise, taking the inverse at the opposite endpoint. Demand product one except at the centers of the two square halves. At the first demand the conjugacy class of \((123)\), at the second that of \((12345)\) in \(A_5\). Orient edges arbitrarily. Use one bit per edge and group element, one positive row clause, all pairwise exclusions, and one negative clause for every forbidden ordered star tuple. Write \(N=60|E|=\Theta(b^2)\). Width is at most 60 and size is \(O(N)\). Constants throughout are absolute unless parametrized.

**Theorem A.** These CNFs are inconsistent. Every proper subset of the vertex requirements is satisfiable. Even the two charged stars alone require labels generating the whole simple group. In characteristic two there is a local Boolean evaluation, in the sense defined in §2, through
\[
                 D=\lfloor c b^{1/3}/\ln b\rfloor
                   =\Theta(N^{1/6}/\ln N)
\]
on at least half the ambient dimension. It has **exact local support**. For any set of at most \(D\) edges, its nonvanishing tuple projectors on the starting space are precisely the restrictions of labelings satisfying all vertices except a chosen vertex of the giant component after deleting those edges. The choice anywhere in that component gives the same set. In particular the construction loses no legal single-star patterns. A second evaluation has radius \(\Omega(b)\) and growth at length \(j\) at most \(C^j\). The maximum radius without a density requirement is \(\Theta(b)\), over all local evaluations in characteristic two.

**Theorem B.** In the syntactic calculus of §2, write \(h\) for OR depth, \(M\) for the number of distinct OR subformulas and \(S\) for written size. Every refutation of the above family satisfies
\[
 D\le\min\big\{[C\ln(2M+2)]^h,\quad
 C\ln^3(2M+2)[C(1+\ln(S)/h)]^h\big\}.                    \tag{1}
\]
Thus \(\ln M=\Omega_h(N^{1/(6h)}/\ln^{1/h}N)\) at each fixed positive depth and \(S\le N^K\) requires \(h=\Omega_K(\ln N)\). The maximum product of OR fan-ins along a path (replace zero by one) is \(\Omega(b)\) at **any** size. The orders \(\Theta_K(\log N)\) for polynomial written size (for sufficiently large size exponent) and \(\Theta(\log N/\log\log N)\) for polynomial \(M\) are attained. In fact **every** inconsistent bounded-degree ordered \(A_5\) instance with nonempty conjugacy-invariant allowed products admits polynomial written size at bounded fan-in and ordinary depth \(O(\log N)\).

For the syntactic polynomial clauses of §3, \(d\) bounds equation degree, \(g\) counts chained definitions and \(L_0\) counts DAG lines. On this grid
\[
 \begin{split}
   d(1+g+\ln L_0)&\ge cD,\\
   dg\le c_0 b&\quad\Longrightarrow\quad
         d(1+\ln L_0)\ge c b/C^d .
 \end{split}                                                  \tag{2}
\]
This includes stretched-exponential bounds with \(d\le N^\epsilon,\ \epsilon<1/6\) and \(g\le cD/(2d)\).

**Theorem C.** Take independent uniform signed clauses on \(k\) distinct variables, \(m=\lceil\Delta n\rceil\), fixed \(k\ge3,\ \Delta\ge2^k\). With probability tending to one the formula is unsatisfiable, and **simultaneously** for all refutations
\[
   dg\le c_0 n\quad\Longrightarrow\quad
               d(1+\ln L_0)\ge c n/C^d.                      \tag{3}
\]
Constants here may depend on \(k,\Delta\). In particular \(\Theta(n/d)\) chained unbounded disjunction definitions with a sufficiently small constant are allowed even at \(d=\lfloor\epsilon\ln n\rfloor\) for small fixed \(\epsilon>0\). There is also a size-free \(\Omega(n)\) path-product bound. In the full syntactic Frege calculus every polynomial-size refutation needs \(\Omega(n)\) distinct OR subformulas occurring strictly below other ORs. More generally the deletion tradeoff (F) below allows exact subtrees with fan-in product up to a small multiple of \(\ln n\). But on the natural matching-based normal-form space through degree \(T=\Theta(n)\) from §4, **every** nonzero starting subspace in degrees at most \(j\) has growth through \(a\) at least
\[
         \prod_{i=j}^{j+a-1}\frac{n-3i}{i+1},
          \qquad j+a\le T.                                   \tag{4}
\]
This is exponential in \(a\) even near the top of that range. For the full filtered starts the exponential order is tight at linear \(j\). The estimate applies to arbitrary mixtures in the safe degree range, including direct sums. It rules out the half-density or constant-growth port there. It does not rule out changing the representations or imposing further relations. Unrestricted fan-in fixed-depth lower bounds of the requested strength on ordinary random fixed-width CNFs and PHP remain unresolved here.

**Two additional barriers.** Theorem D in §4 rules out even constant-radius, projectively consistent affine label sets over any odd prime with one coordinate per bit for random 3-CNFs at \(\Delta\ge15\). This includes the scalar shift model specified there. Theorem E gives a representation-independent growth lower bound \(\binom ma/\binom na\) for \(a\) selections in \(m\)-into-\(n\) PHP. It is exponential in \(a\) for fixed fractional excess.

**What is non-abelian.** The contradiction and its proof upper bound use the ordered word and conjugacy. Abelianization forgets both charges. The evaluation uses two different cyclic transports, coupled to the full noncommutative face action by a direct sum. The analytic stability theorem underneath is abelian. The exact support assertion explains how much more is realized than by just fixing edges to a subgroup. There is no claim of an irreducible matrix transport or a barrier for all group CSPs.

### Prior work checked

* [Xiao v1](https://arxiv.org/pdf/2612.22450v1), Theorem 1.1, §2.2, Definition 3.1, Proposition 3.2 and §§3–5 give the calculus, local evaluation and fixed-depth bound for a stretched complete graph with a different prime flow modulus. [Pang v2](https://arxiv.org/pdf/2610.00837v2), Theorems 1.1 and 7.2 already give \( \ln L_0\ge D_0( D_0/(16n))^d/(128d)\) at characteristic two without definitions if PC cannot refute through \(D_0\ge\max(32d,8w)\), including the random linear-degree application. Growing logarithmic degree **alone** in (3) is therefore old. Proposition 8.2 has the additional near-half-degree issue for modular Frege.
* [Braun v2](https://arxiv.org/pdf/2609.23015v2), Theorem 1.1, proves a DAG parity-resolution bit-PHP line bound \(\exp(n/(32768\ell^2))\) for \(n=2^\ell,\ell\ge32\), without chained definitions. [Alekseev et al., TR26-316](https://eccc.weizmann.ac.il/report/2026/316/download/), Theorems 6.5, 7.2 and 8.1 respectively cover random 3-CNF for semantic depth-three algebraic lines, logarithmic-width random CNFs for bounded bottom degree, and a semantic modular Frege hierarchy with deep inputs. [Conneryd](https://arxiv.org/pdf/2610.40397), Theorems 1.1, 1.3, Corollary 1.2 and §3 concern growing width, depth two and the matching method. None of these comparisons imports a proof lower bound.
* The local predecessors are Seam 43Q (commit `6609b85`, §§2–4,7, affine definitions and matching), 44Q (`a1953ec`, §§2–5) and 45Q (`2b1a014`, §§2–8, multiplier-uniform amplification, weighted Gaussian estimates, chained slices and proof upper bounds). We rederive the needed parts. New steps include fixing definitions **before** rebuilding a cyclic space, the all-subspace shadow obstruction (4), grid transport measured only at diagonal terminals, the two-charge face action and its support theorem, and the syntactic upper bound via contraction of ordered words. For background on rotation systems and conjugacy-valued excess see [Nonabelian flows in networks](https://onlinelibrary.wiley.com/doi/full/10.1002/jgt.22958). We do not claim that the group-theoretic cancellation phenomenon is new.
* The only external advanced theorem used in the proofs is the two-eigenvalue limit specified in §7. All estimates below concern sufficiently large parameters.

## 2. Local evaluation and the syntactic transfer

Use a field of characteristic two, extending scalars freely. A local evaluation on \(0\ne U\subseteq V\) (with finite-dimensional \(V\)) through \(D_0\) assigns endomorphisms \(T_i\) to the input bits. Words of length at most \(D_0\) on \(U\) depend only on the set of letters. For each input, width at most \(w\le D_0\), the product of the complements of its literal bits annihilates \(U\). By triangular evaluation of multilinear polynomials on subsets, cube identities hold on \(U\) within the degree budget. Charge total degree before reordering. A known zero can always be multiplied on the left. Let \(\mathcal M_a W\) span words of length at most \(a\) applied to \(W\), including the empty word. Evaluation on this span works through \(D_0-a\), including inputs if \(w\le D_0-a\), by commutation.

### Rank contraction

Suppose \(\dim\mathcal M_a U\le R\dim U\). Choose \(0\ne W\subseteq U\) minimizing \(\rho=\dim\mathcal M_a W/\dim W\) and put \(Z=\mathcal M_a W\). For a stack \(F\) of polynomials write \(r(F)=\operatorname{rank}(F|_Z)\). If \(\deg F\le D_0-a\), then \(r(F)\le\rho\operatorname{rank}(F|_W)\). Indeed its kernel on \(Z\) contains \(\mathcal M_a\ker(F|_W)\), of dimension at least \(\rho\dim\ker(F|_W)\). Stacking costs at most the sum of ranks.

For a list of bit polynomials \(u_i\) over the prime field of degrees at most \(e\le a\), draw \(t\) independent fair binary linear combinations \(Q_j\) of the list. Set
\[
 P=\prod_j(1+Q_j),\qquad B=1+P=\sum_i V_i u_i,\qquad
             \deg V_i\le(t-1)e                             \tag{5}
\]
by telescoping. For fixed \(F\) independent of the draws, \(\deg F+te+5a\le D_0\), we have
\[
        \mathbb E\, r((FPu_i)_i)\le(1-1/(2R))^t r(F).       \tag{6}
\]
Indeed initially the rank is at most \(r(F)\). At any step write \(J=(FPu_i)_i\) with the current partial product. On \(Y=JW\) the componentwise \(u_i\) commute and are idempotent with zero common kernel, since \(u_i\) fixes its own block. Set \(Y_j=Y\cap\bigcap_{i<j}\ker u_i\). Expose the combination backwards. The two tails differing by \(u_j\) agree on \(Y_{j+1}\) with image killed by \(u_j\). On \(Y_j\), after applying \(u_j\), their difference has rank \(\dim Y_j-\dim Y_{j+1}\). The sum of their ranks therefore includes twice the common restricted rank plus at least this difference, by projecting with \(u_j\). Iterating gives \(\mathbb E\dim QY\ge\dim Y/2\). The new kernel contains both the previous one and \(QW\subset Z\) by \(Q(1+Q)=0\). The gain modulo the old kernel is \(\dim JQW=\dim QY\), in expectation at least \(r(J)/(2R)\). The budget includes two extra tests on \(Y\) and the appended word on \(Z\). No invariance of \(Y\) is needed.

### Calculus and deterministic replay

Use Xiao §2.2 at \(p=2\). Lines are trees of variables, negations, ORs of sets, and residue tests of multiset sums. A singleton OR can be identified with its child, the empty OR is false, and AND is by De Morgan. Fresh variables, line reuse and arbitrary fan-in are allowed. Axioms are inputs, \(A\vee\neg A\), the true empty even test and negation of the empty odd test, and the following recurrence. Write \(X,Z'\) for tests of the old list at \(j,j-1\), and \(Y\) for its test at \(j\) after appending \(B\). Use \(Y\leftrightarrow((X\wedge\neg B)\vee(Z'\wedge B))\), the conjunction of the two implications, or any of
\[
 B\vee X\vee\neg Y,\ B\vee\neg X\vee Y,\
 \neg B\vee\neg Y\vee Z',\ \neg B\vee Y\vee\neg Z'.
\]
Rules are \(A\mapsto A\vee B\), enlarging a disjunct set, cut of \(\Gamma,A\) with \(\Delta,\neg A\) to \(\Gamma\cup\Delta\) (lists denote ORs), and in either direction replacing the whole line \(\{\bigvee\Gamma\}\cup\Delta\) by \(\Gamma\cup\Delta\). The last line is false. Count ORs only for \(h\), all written tree nodes including leaves for \(S\).

Evaluate fresh variables at zero, NOT by \(1+x\), the test at \(j\) by \(1+j+\sum x_i\). Give each distinct OR a consistent polynomial \(B_H\). Suppose degrees are at most \(A\ge1\), and a nonzero vector \(\xi\) with evaluation through \(50A+2w\) satisfying the inputs obeys (write equality on \(\xi\) as \(\simeq\))
\[
 (1+B_H)u_i\simeq0,\qquad
  [Pu_i\simeq0\ \forall i]\ \Longrightarrow\ PB_H\simeq0
      \quad(\deg P\le20A+w)                                \tag{7}
\]
for the immediate children. Then no such refutation exists. For ORs of at most three children or input clauses, take \(J=\prod_i(1+u_i)\). The first property gives \(1+B_H\simeq(1+B_H)J\), the second \(JB_H\simeq0\). Hence these gates are exact. This gives inputs, excluded middle and the small connectives in the recurrence, since \(Z'=1+X,\ Y=X+B\) as polynomials. Substitution into the expanded biconditional uses at most ten atom occurrences and can be done one factor at a time. For weakening the new complement kills the old line directly or via (7). In cut the conclusion complement \(P\) kills the side disjuncts. Thus \(P(1+A')\) kills the premise containing pivot \(A'\), and \(PA'\) kills the other. By induction both premises act as one, giving \(P\simeq0\). In merging the flat complement kills the grouped disjunction by (7), hence the nested line. The nested complement kills that group, so kills its children by multiplying by each child and using the first identity, hence kills the flat line. This proves both directions. All lines would act as one, impossible for false. In particular exact OR products rule out path product below \((D_0-2w)/50\) on any starting vector. Exact ORs obey (7) by telescoping.

### Consistency amplification for written size

Here \(R\le2,\ a=\lfloor D_0/10\rfloor\), with fixed \(w\). One direct bound follows by drawing (5) once per OR in bottom-up order with \(t=\lceil4\ln(4M+4)\rceil\). If \(1000t^h+10w\le D_0\), degrees are at most \(t^h\) and (6) gives total expected error rank below \(\dim Z\). A common nonzero kernel vector gives (7) by (5). This proves the first inequality of (1).

For the second, call two random bit polynomials consistent to error \(\delta\) at cost \(q\) if both degrees are at most \(q\) and
\[
           \mathbb E\, r(F(B+B'))\le\delta r(F)
              \qquad(\deg F+q\le a)                         \tag{8}
\]
for every fixed stack. Independent discrepancies multiply their errors at the sum of costs by conditioning on the other draws, putting their product into \(F\).

For independent draws from two laws satisfying (8), take independent banks of odd sizes \(k\le l\), one per law. Their strict majorities (multilinearized truth tables) satisfy (8) at cost \((k+l)q\) and error \(2^k(4\delta)^{(k+1)/2}\). Indeed on disagreement some \(t=(k+1)/2\) positions of the first bank can be matched to opposite bits in the second by a uniform injection with probability at least \(4^{-t}\). For \(u=(l+1)/2\), the geometric mean of the first \(t\) ratios \((u-i)/(l-i)\) is at least that of all \(u\), whose product is \(1/\binom lu\ge4^{-u}\). To transfer this cover to rank, decompose \(F\) into the stack of \(F\) times all pattern indicators. An event substack has exactly the rank of \(F\) times its event bit, by summation and multiplication by each indicator at degree at most \(2a\) on \(Z\). Select a row basis of the disagreement substack. Every matching event includes the selected rows it covers. Sum their counts over choices of positions and average over injections. The rank bound follows by multiplying errors for disjoint pairs and using \(\binom kt\le2^k\).

At each OR \(H\) let \(H_i\) be the distinct next ORs reached below it through affine gates, stopping at the first on each path. Write \(s_H=1+\sum_i s_i,\ s_i=s_{H_i}\). Disjoint representatives show \(s_H\le S\). Each child of \(H\) is affine in leaves and these frontier values. Put \(\delta=2^{-16}\), and take \(k_i\) the least odd integer at least \(10+\log_2\min(M,s_H/s_i)\). In a trial at \(H\) recursively draw independent banks of \(k_i\) trials for the frontier, use each majority for every occurrence of that index, and take (5) with 128 combinations. All independent trials use fresh randomness. Set
\[
 q_H=256\max(\{1\}\cup\{k_i q_{H_i}\}),\qquad Q=\max_H q_H.
\]
If \(Q\le a\), two independent trials agree in the sense of (8) at cost \(q_H\), error \(\delta\). Inductively witness disagreement by both intrinsic stacks \((F(1+B)u_i)_i\) of immediate children and all \(F\)-weighted discrepancies between frontier majorities. In their common kernel the children agree on each output component of \(F\). Then \((1+B)u_i'\) vanishes there, giving \((1+B)B'=0\) there by (5). Reverse and add. Thus ranks add as an upper bound. The two intrinsic costs contribute at most \(2(3/4)^{128}\) by (6) and each frontier cost at most \(2^{-6k_i}\) by the majority bound. The latter sum is at most \(2^{-60}\sum_i(s_i/s_H+1/M)\le2^{-59}\). All products fit \(\deg F+3q_H\le3a\) on \(Z\) and the cost in (8) covers both banks. Along a maximizing path pad to \(h\) factors with ratios one. The log ratios telescope to at most \(\ln S\), so arithmetic-geometric mean gives \(Q\le[C(1+\ln(S)/h)]^h\).

Let \(l\) be the least odd integer at least \(128\ln(2M+2)\), hence at least every \(k_i\). Suppose \(100l^3Q\le a\). Give every OR the canonical majority of \(l\) independent trials. For each gate also draw \(l\) independent reference trials, using \(l\) ordinary trials per frontier bank and \(l\) combinations at the top. These read fresh banks independent of the canonical draws. An ordinary and an independent reference trial have error at most \(\delta\) at cost \(4l^2Q\), by the very same witness proof with unequal bank sizes \(k_i,l\) and intrinsic costs \((3/4)^{128}+(3/4)^l\). The bank comparison costs \((k_i+l)q_{H_i}\) and reference degree is at most \(l^2Q\).

Impose equality of each canonical bit to the majority of its references, vanishing of each reference intrinsic stack, and equality of each reference frontier majority to the corresponding canonical bit. Expected relative ranks are at most \(2^{-6l},(3/4)^l,2^{-6l}\), respectively, by the majority estimate at cost at most \(8l^3 Q\) and (6). There are at most \(M+lM+lM^2\) conditions with stacks counted once, giving sum below one. Fix a common nonzero vector. All references of a gate agree there by the witness argument, since the immediate children agree there. Substitute their equal values into their majority one factor at a time at degree at most \(l^3Q\). Thus the canonical bit agrees there with the first reference. Its intrinsic errors and expansion (5), replacing its children by the canonical children, give (7) with \(A=l^3Q\), at most \(3l^2 Q\) additional degree beyond any multiplier. Deterministic replay contradicts this. This proves (1) with \(D_0\) in place of \(D\). If \(S\le N^K\) and \(h/\ln N\to0\), the logarithm of the second bound is \(o(\ln N)\) since \(x\ln(C(1+K/x))\to0\) as \(x\downarrow0\).

## 3. Polynomial clauses and two ways to pay for definitions

A line is a disjunction of truth bits of degree \(\le d\), \(d\ge1\), over \(\mathbb F_2\). The bit of \(H=0\) is \(1+H\). Inputs use literal bits. For any inference from at most two parents require, for every pair of parent bits \(a',b'\), a degree-\(2d\) polynomial calculus derivation of \(a'b'=0\) from the individual equations \(u_i=0\) on the conclusion bits. A missing parent contributes one bit equal to 1. Use Boolean axioms \(x^2+x=0\), linear combinations, and multiplication by a variable, bounding degree before reduction. Equivalently for our proof, multiplication can reduce squarefree immediately after charging the displayed degrees. Extra unused variables are set to zero. End with the empty line.

This includes weakening, reordering, contraction, deletion of false constants, logical true and complementary-variable axioms, and ordinary syntactic combination and multiplication of equations. For a retained bit multiply by the opposite parent bit. For pivots \(H,J\) the product \((1+H)(1+J)\) is \(1+\alpha H+\beta J\) times, respectively, \(1+J,1+H,1+H,(1+H)(1+J)\) for \(10,01,11,00\), after Boolean reduction. For multiplication use \((1+H)(1+HG)=1+H\) with the new equation already of degree at most \(d\). Boolean reductions of displayed products use at most \(2d\), by cancelling a repeated variable with a monomial multiple of its axiom. The complementary pair sums to 1. These certificates distinguish the system from arbitrary semantic implications.

Define \(y_j=\bigvee_i u_{ji}\) by \(\neg y_j\vee\bigvee_i u_{ji}\) and \(y_j\vee\neg u_{ji}\) for each test. The tests can use original and earlier variables at degree at most \(d\). These clauses are additional inputs.

**Replay on a slice.** With definitions specialized to constants, suppose each defining clause has some bit acting as one on \(\xi\ne0\), and the original inputs hold there. Suppose every line has (5) with \(P_L u_i\xi=0\) for all its bits. Evaluation through \((2t+6)d+w\) at \(\xi\) suffices. Induct that \(P_L\xi=0\). This follows for definitions from the fixing bit, and for ordinary inputs by multiplying by the exact falsity product and removing each complement factor using the error equations. At an inference replay the certificates at \(P_L\xi\), giving \(P_La'b'\xi=0\). For fixed \(a'\) multiply by the coefficients (5) for the second premise and sum to get \(P_La'(1+P_B)\xi=0\), hence \(P_La'\xi=0\) by induction. Repeat for the first premise to obtain \(P_L\xi=0\), skipping missing parents. Maximum degree for these eliminations is \((2t+1)d\), and for certificates \((t+2)d\). The final empty product is 1.

To fix a definition at a nonzero vector, if some test after earlier specializations gives a nonzero vector, apply it and set the bit to one. Otherwise keep the vector and set the bit to zero. The former test now fixes the vector by idempotence. Earlier equalities persist by commutation. This consumes at most \(gd\) degree plus room for checking the fixing factors.

* At half density take \(a=d,\ R=2,\ t=\lceil4\ln(2^{g+1}L_0)\rceil\). Draw (5) separately for each line on every slice. If \((2t+g+10)d+w\le D_0\), (6) gives expected total error rank at most \(\dim Z/2\). Take a common nonzero kernel vector and then fix definitions. All errors on the chosen slice persist. Replay gives a contradiction. This proves the first bound of (2) after adjusting constants.
* Suppose instead the input bits have a local representation as bit polynomials of degree \(\le p_0=O(1)\) in \(m_0=O(B)\) underlying Boolean operators on a finite-dimensional space through \(\lambda B\), with \(\lambda>0\) fixed, and input width satisfies \(p_0 w\le \lambda B/8\) (automatic for fixed \(w\) and large \(B\)). Precisely, underlying Boolean identities hold on a nonzero vector through this degree, and substituted input falsities annihilate it. Fix definitions **on this vector first** at cost \(p_0gd\le\lambda B/4\). If \(p_0d>\lambda B/100\) the claimed bound \(d(1+\ln L_0)\ge cB/C^d\) holds trivially. Otherwise put \(j=\lfloor\lambda B/4\rfloor\) and span all underlying words through \(j\) on the resulting vector. The fixed bits of the defining clauses, the original inputs (using \(p_0w\le\lambda B/8\)) and the Boolean identities persist on that span through the remaining budget, by commutation.

  Write \(H_i\) for the dimension at length \(i\) from this single vector. Order squarefree monomials by degree then lexicographically, retaining successive independent images. The retained sets are downward closed through the available degree. Indeed a discarded relation can be multiplied by any new letter, and smaller monomials either drop a degree relative to the new one or preserve the strict order. Thus each retained set at level \(i\) has \(i\) retained predecessors and each predecessor at most \(m_0\) successors. Hence \(H_i\le(1+m_0/i)H_{i-1}\) for \(i\ge1\). Growth of the **input** operators through \(d\) is at most \(H_{j+p_0d}/H_j\le C^d\). Use (6) on this span with \(a=d,\ t=\lceil2C^d\ln(2L_0)\rceil\). No slice union is needed. If \(p_0((2t+10)d+w)\le\lambda B/2\), replay again contradicts nonzero survival. This proves the second bound of (2) and (3) once their respective representations are supplied. In this argument the available degree is measured from the original vector, including all appended words. When a specialized input polynomial is viewed as a Boolean bit, its square reduces to itself within twice its degree since its coefficients are binary.

### A consequence for unrestricted formula syntax

Call an OR subformula internal if it has an occurrence strictly below another OR anywhere in the proof. Count distinct syntax, identifying singleton ORs with their child. Choose any set of \(g\) internal ORs to mark. On any path strictly below an OR, multiply fan-ins of consecutive **unmarked** ORs, ignoring intervening affine operations and starting a new product at a mark. Include all subpaths and use factor one for the empty OR. Suppose all these products are at most \(d\ge1\). Thus no condition is placed on the fan-in of an OR that is never internal. With the representation hypotheses of the second part of §3, every refutation satisfies
\[
       dg\le c_0 B\quad\Longrightarrow\quad
                 d(1+\ln(M+1))\ge c B/C^d .                  \tag{F}
\]
In particular on the random formulas of §4 take \(B=n\). At \(d=1\) marking all internal ORs shows the claimed linear lower bound for polynomial written size, even for polynomial \(M\). At \(d\le\epsilon\ln n\) for small fixed \(\epsilon>0\), any marking achieving the path condition costs \(\Omega(n/d)\) marks at polynomial \(M\). This does not bound the number of internal ORs available to a general depth-two proof from above.

To prove (F), traverse internal ORs bottom up, implementing unmarked ones by the exact complement product and marked ones by fixing a definition as above. All exact internal gate polynomials and the immediate children of marks have degree at most \(d\), by the path hypothesis and the maximum rule under affine operations. At a mark set to one some child fixes the resulting vector. At a mark set to zero every child kills it. These facts persist through subsequent choices and the cyclic span constructed in §3. They imply (7) on that span for the constant output of each marked gate. Indeed if a multiplier kills every child, it kills a fixing child's value and therefore kills the vector in the one case. The zero case of that implication is automatic. Unmarked exact gates satisfy (7) by the product identity. The remaining ORs have only affine ancestors and immediate child degrees at most \(d\). Draw (5) once per such gate at \(t=\lceil2C^d\ln(2M+2)\rceil\). The same growth calculation and (6) yield a common vector satisfying (7). In detail take \(a=d\), \(A=td\), and require \(p_0((60t+10)d+2w)\le\lambda B/2\), leaving room for the span, rank estimate, fixing factors and §2 replay. Then all gate degrees are at most \(A\), since no sampled gate is under another OR, and replay gives a contradiction. Failure of this budget, or the trivial large-\(d\) case in §3, proves (F). This uses the same polynomial at every occurrence, also when an internal OR occurs elsewhere at the top.

## 4. Random CNFs and the dimension obstruction

Choose small constant \(\gamma>0\), \(s=\lfloor\gamma n\rfloor,\ T=\lfloor\gamma n/4\rfloor\), with \(\gamma<1/8\). With high probability every set \(A\) of at most \(2s\) clause indices has variable neighborhood \(|N(A)|\ge3|A|/2\). Indeed for \(r=|A|\ge1,\ l=\lfloor3r/2\rfloor\), the union bound is
\[
 \binom mr\binom nl(l/n)^{kr}
 \le [C_{k,\Delta}(r/n)^{k-5/2}]^r
\]
using \(\binom xy\le(ex/y)^y\) by the binomial theorem. Sum to \(\sqrt n\) with ratio tending to zero and above that with ratio at most \(1/2\) by choosing \(\gamma\) small. Satisfiability has probability at most \(2^n(1-2^{-k})^m\le(2/e)^n\). The deterministic lower bounds use only the neighborhood property.

For \(|I|\le T\), maximize \(d_I(A)=|A|-|N(A)\setminus I|\) over \(|A|\le2s\). All maximizers have \(|A|\le2|I|<s\), comparing to the empty set. Neighborhood size is submodular, so unions and intersections of two maximizers are admissible and maximize too. Denote the largest by \(A_I\). The following details will also be needed for growth.

1. If \(I\subseteq J\) then \(A_I\subseteq A_J\). The difference \(d_J-d_I\) increases under inclusion, so \(d_I(A_I)+d_J(A_J)\le d_I(A_I\cap A_J)+d_J(A_I\cup A_J)\). Both right terms attain their maxima.
2. For \(|J|\le T,\ J\subseteq I\cup N(A_I)\), one has \(A_J\subseteq A_I\). Writing \(A=A_I,B=A_J\), we have \(0\le d_J(B)-d_J(A\cap B)\le d_I(A\cup B)-d_I(A)\), by subtracting neighborhoods. A proper enlargement contradicts largest maximality.
3. For \(A=A_I\subseteq B,\ |B|\le2s\), the clauses in \(B\setminus A\) can be matched to distinct variables outside \(I\cup N(A)\). Every subcollection \(J\) has at least \(|J|\) such neighbors by maximality against \(A\cup J\). In a maximum matching an unmatched clause would reach, by alternating paths, either a free variable permitting augmentation or fewer neighboring variables than reached clauses. Both are impossible. Set each matched variable to satisfy its own clause.

In the multilinear Boolean ring take \(J_B\) the ideal of the falsity polynomials in \(B\). A monomial is reducible if it leads a nonzero ideal element in degree-then-lex order. Successive cancellation gives a unique remainder \(R_B\) on irreducibles, since a difference of remainders cannot lead an ideal element. It is linear and degree nonincreasing. Reduction needs only the starting variables and \(N(B)\), by setting other variables to zero in witnesses of reducibility. For \(A=A_I\subseteq B\) as in item 3, on polynomials supported on \(I\cup N(A)\) the two remainders agree. A leading term there remains leading under the matched restriction, sending \(J_B\) into \(J_A\). This proves agreement of reducibility, and support locality gives equality of remainders.

Define \(R(x_I)=R_{A_I}(x_I)\) and extend linearly through \(T\). For a clause on \(I\), adding it would raise deficiency if absent, so it belongs to \(A_I\). By item 1 and agreement, its whole falsity polynomial reduces to zero. For \(|I|<T,\ I'=I\cup\{i\}\), every monomial in \(x_i R(x_I)\) is supported on \(I'\cup N(A_{I'})\). By item 2 and agreement it may be reduced with \(A_{I'}\), giving
\[
                 R(x_iR(x_I))=R(x_i x_I).
\]
The same argument without \(x_i\) shows \(R^2=R\) and that individual surviving monomials are fixed. Since \(A_\varnothing=\varnothing\), \(R(1)=1\). On the span of fixed monomials let \(T_i f=R(x_i f)\) on degrees below \(T\), extending linearly in any way on the remaining basis. From 1 this gives local evaluation through \(T\). This proves (3) by §3 with \(B=n,p_0=1\), and the path-product bound by §2.

**Why minimizing growth inside this space fails.** Let \(x_I\) be fixed, \(|I|<T\), and take any \(i\notin I\cup N(A_I)\). The old maximum remains a maximum for \(I'\). Indeed \(A_{I'}\) contains \(A_I\), any proper enlargement formerly lost at least one, and adding \(i\) gains at most one. Thus the matching proof in item 3 still applies with old \(A_I\) and enlarged forbidden set \(I'\cup N(A_I)\), even if there is now a tie. Modulo \(J_{A_I}\), \(x_i x_I\) is irreducible. Otherwise extract the coefficient of \(x_i\) in a leading witness, by adding its restrictions at 0 and 1. This stays in the ideal since the generators omit \(i\), and leads with \(x_I\). Agreement now shows \(R(x_i x_I)=x_i x_I\). There are at least \(n-3|I|\) choices since \(|N(A_I)\setminus I|\le|A_I|\le2|I|\).

Choose echelon leading monomials for any subspace through degree \(j\). For every fresh choice above, multiplying the corresponding basis vector produces the indicated leading successor. Other terms stay lower or lose degree and reduction never increases the order. At most \(j+1\) predecessors give the same successor. Distinct leading successors are independent, proving (4) by iteration, also with a summand index as a tie break. Conversely the fixed monomials form a down-set through \(T\), by the multiplication identity and the same order argument as in §3. The full filtered start through \(j\) reaches the full filtration through \(j+a\), by splitting monomials. Its growth is at most \(\prod_{i=j}^{j+a-1}(1+n/(i+1))\). This proves the stated exponential order. In particular, merely optimizing the starting space within any \(j\le T-a\) cannot make (6) use a constant growth bound at diverging \(a\). The argument does not control arbitrary extensions acting at the degree boundary.

### Theorem D. A second obstruction for high-density random 3-CNF

Fix \(\Delta\ge15\). With high probability there is a **constant** \(t=t(\Delta)\) such that no model of the following kind exists, even allowing the odd prime \(q\) to depend on the instance. Each Boolean variable is a unary decoding of a coordinate in \(\mathbb F_q\). On each set of at most \(t\) coordinates the possible labels form a nonempty affine coset, projecting **onto** the prescribed coset of every subset. All clause triples must be satisfied on their cosets. Neither large alphabets nor arbitrary pair identifications save this model.

Use the preceding neighborhood estimate with \(19/10\) in place of \(3/2\), reducing \(\gamma\) as needed. Its exponent for \(k=3\) becomes \(1/10\). Also every assignment violates more than \(10n/19\) clauses with high probability. For fixed assignment the number \(Y\) of violations has \(\mathbb E4^{-Y}=(29/32)^m\). The union bound on \(Y\le10n/19\) is at most \([2^{39/19}(29/32)^{15}]^n=o(1)\), since \(2^{39}29^{285}<32^{285}\). Both events are uniform over the models.

Among nonfixed coordinates each pair is full or an affine bijection. Bijections form equivalence classes by triple consistency. If any class has at least \(\gamma n\) members, fix one of its coordinates to a possible label and condition every smaller-set coset by adjoining that coordinate, imposing its value and projecting back. The projected cosets are nonempty and consistent by surjectivity, remain affine, and at least \(\gamma n\) more coordinates are fixed. This consumes one level. Repeat at most \(\lfloor1/\gamma\rfloor\) times, starting at \(t=3+\lfloor1/\gamma\rfloor\). All remaining classes are small.

Choose for every coordinate the majority decoded bit under its uniform marginal. On every triple except possibly three members of the same nonfixed class, these three bits occur jointly. Indeed with three pairwise full projections, condition on one value giving its majority. The other two coordinates remain individually uniform on the conditioned affine coset, so their two strict-majority events intersect. For two linked coordinates, their majority events intersect on the bijection, and a third independent coordinate can take any label jointly by its full pair projection with the first. Fixed coordinates and smaller sets are immediate. The exception matters, for example the three singleton indicators of a shared trit always satisfy their positive clause but their individual majorities are zero.

Consequently every violated clause is internal to one small class. A class of size \(l<\gamma n\) has at most \(10l/19\) internal clauses, since otherwise \(\lfloor10l/19\rfloor+1\le2s\) of them contradict expansion. Summing contradicts the uniform violation bound.

**Operator implication.** This excludes in particular unary decodings of scalar monomial shifts from even one good coordinate start. The precise hypothesis is that on the start, words on each set of at most \(t\) coordinates give a local \(\mathbb F_q^I\) action (commuting exponents reduced modulo \(q\), including the products of two such words), sending the starting basis vector to a nonzero scalar times the basis vector translated by a linear map \(L_I z\). Use compatible words on subsets. Work over a characteristic-two field containing a primitive \(q\)-th root \(\omega\). The decoded bit is the sum of Fourier projectors for its accepting labels, and inputs annihilate the start. On the kernel of \(L_I\) the scalars form a character by multiplication, say \(\omega^{\ell(z)}\) with \(\ell\) linear. In the Fourier projection for label \(j\), collecting each fiber of \(L_I\) gives zero unless \(j\cdot z=\ell(z)\) on the kernel. When this holds, each fiber contributes a nonzero coefficient since its size is the odd integer \(q^r\). These labels form a nonempty affine coset by basis extension. Distinct surviving label vectors are simultaneous eigenvectors of the shifts with different joint characters, hence independent by applying the corresponding Fourier projectors. A subset projector is the sum over extensions, proving exact projection consistency. The clause condition forces satisfaction on every surviving label by the same orthogonality. This does not exclude several field coordinates per bit, matrix fibers with internal multiplicities or arbitrary operators.

### Theorem E. An intrinsic growth test for pigeonholes

Let \(m>n\) pigeons have hole indicators \(P_{ij}\) given by binary polynomials of degree at most \(e\). On local vectors assume different pigeons at the same hole have product zero. Suppose on vectors after fewer than \(a\) selections the \(n\) indicators of any one pigeon have zero common kernel. Then, with sufficient budget for the products below,
\[
           \frac{\dim\mathcal M_{ae}U}{\dim U}
             \ \ge\ \frac{(m)_a}{(n)_a},\qquad
           (u)_a=u(u-1)\cdots(u-a+1),\quad 1\le a\le n.       \tag{P}
\]
In bit PHP (\(n=2^\ell\)) use the usual \(\ell\)-literal equality products, one forbidden joint tuple per collision, \(e=\ell,\ D_0\ge2ae\). The products partition unity by distributivity. In unary or graph PHP use the row bits, zero for missing edges, \(e=1,\ D_0\ge 2a+w\) for maximum row width \(w\). Here the positive row clause gives the zero common kernel since a vector killed by every row bit is fixed by the entire row falsity product, which vanishes by commuting with the prefix. No row functionality is needed.

Sum ranks on \(U\) of products indexed by an \(a\)-set of pigeons and injections of that set to holes. For each pigeon set the stacked products are jointly injective on \(U\). From a nonzero vector one can successively select nonzero images, necessarily at distinct holes by the collision constraints. Thus the rank sum is at least \(\binom ma\dim U\). For each fixed \(a\)-set of holes, different injections onto it differ at some hole, so their products kill one another's images and fix their own by the Boolean identities through \(2ae\). Their image spaces are in direct sum in \(\mathcal M_{ae}U\), giving the opposite bound \(\binom na\dim\mathcal M_{ae}U\). This proves (P). In particular \(m\ge(1+\epsilon)n\) forces growth at least \((1+\epsilon)^a\) even for arbitrary representations. Thus constant growth allows only boundedly many selections there. At \(m=n+1\) the factor is only \((n+1)/(n+1-a)\), leaving the main small-excess case open. This is an obstruction to the method, not a lower bound on proofs.

## 5. Ordered words, the expander pitfall and short proofs

Use composition rightmost first. The even permutations of five letters have class sizes \(1,15,20,12,12\). Indeed the nonidentity types are double transpositions, 3-cycles and 5-cycles, counted by choosing the moved sets and cycles. The first two centralizers in the symmetric group contain an odd permutation, so their symmetric classes do not split. A 5-cycle has just its powers in the centralizer, giving two classes of size 12. No proper nontrivial sum of these sizes including 1 divides 60, proving simplicity by coset counting. The group is noncommutative so its commutator subgroup is the whole group. A subgroup with elements of orders 3 and 5 would have order divisible by 15. Index 2 or 4 would give a nontrivial action on at most four cosets, impossible by simplicity and \(4!<60\). Thus the charged stars generate the group. There is no common abelian subgroup or nontrivial abelian quotient explaining the conflict.

For a vertex allow a nonempty union \(X\) of conjugacy classes. Cyclic shifts of a product preserve membership. Contract a nonloop edge with outward letter \(z\) at one end. From
\[
                  zU\in X,\qquad z^{-1}V\in Y
\]
the exact residual condition is \(UV\in XY\), another conjugacy-invariant set. Indeed \(UV=(Uz)(z^{-1}V)\), and given \(UV=xy\) set \(z=U^{-1}x\). This eliminates the edge with its two letters, concatenating the remaining words **in order**. Contract a spanning tree. In the one remaining circular word each non-tree letter occurs once in each sign. If two pairs alternate, set all other letters to identity and one can realize every commutator, up to cyclic shift. All elements of \(A_5\) are commutators. For verification, in one-line permutation notation the following pairs give representatives of each nontrivial symmetric type under \(xyx^{-1}y^{-1}\):
\[
 (13254,21354)\mapsto23145,\quad
 (13425,31245)\mapsto21435,\quad
 (12453,43152)\mapsto23451 .
\]
Conjugating the pair even by an odd permutation stays in \(A_5\) and covers both 5-cycle classes. Hence an alternating pair implies satisfiability, by reversing contractions. The two-loop word \(xyx^{-1}y^{-1}\) itself absorbs a nonidentity charge. A loopless example subdivides each loop into a triangle, putting identity at new vertices.

If there is no alternating pair, choose an innermost pair and erase adjacent inverses repeatedly. The final product is one. Thus inconsistency is exactly failure of the final allowed set to contain one in this case. For the grid the no-alternation property can be seen by counting cycles. On the set of signed edge occurrences compose the involution swapping the two occurrences of each edge with the successor permutation at vertices, applying the involution first. The cycles go around the unit squares and the exterior, so number \((b-1)(2b-1)+1=|E|-|V|+2\). Contracting a tree edge splices the two vertex lists and just deletes its two occurrences from these traversal cycles. Indeed arriving at a deleted occurrence sends the traversal next to the successor of its mate. No cycle disappears, since a cycle consisting only of the two deleted occurrences would require a component consisting of that single edge, impossible with the grid's remaining non-tree edges. At the end there are \(r=|E|-|V|+1\) pairs and \(r+1\) traversal cycles. Begin with the single circular successor permutation and right-multiply by the \(r\) disjoint transpositions in any order. Each splits one cycle or joins two, as seen by exchanging successors. If two pairs alternated, applying them first would split and then rejoin, making \(r+1\) cycles impossible. For our grid the final set is the product of the two classes, excluding one by unequal orders. Removing any vertex requirement permits the entire group there, and the final product set becomes the whole group. This also explains why just replacing charges on an arbitrary rotation system need not produce a contradiction.

### Proof cost in the specified syntax

We give details since associativity of long products is not an inference rule. A valid group register has exactly one true indicator, checked by a fixed Boolean template. Inversion permutes coordinates. For \(f\ge2\) valid registers, form each output coordinate by the odd test of the list of conjunctions selecting input tuples with that ordered product. Every conjunction is a De Morgan OR with at most \(f\) children. Exactly one tuple is selected. This adds one OR layer and one modular layer and costs \(\exp(O(f))\) outside the registers. Use the identity register for an empty word (constants from excluded middle and its negation). Recursively split a word of length \(m\ge2\) into \(\min(f,m)\) nonempty consecutive blocks of lengths differing by at most one, longer first. This gives a canonical register at OR depth \(\le\lceil\log_f m\rceil+O(1)\).

We use a local truth-table derivation. Given true template premises implying a template conclusion on \(r\) atoms of total template size \(T'\), substitute formulas for the atoms. The cost is \(2^r\operatorname{poly}(T'+r+1)\) lines and new distinct ORs outside substitutions, with additive depth at most the template depth plus a constant. In fact, for each atom assignment keep a flat disjunction context of literals excluding that assignment. Excluded middle and weakening give all correct signed atoms in context. Evaluate up the template. A negation needs at most a cut with excluded middle on the negated child for double negation. A true OR follows by weakening and merging from a true child. For a false OR unmerge its excluded middle and cut away the children with their negative signs, also for the empty set. For modular tests compute signed tests for both residues on successive prefixes, using the empty axioms and two cuts with the appropriate recurrence clause on the appended bit and the signed old test. If the conclusion is false, cut a false premise's negative against the given premise and weaken. Finally cut away assignment contexts in pairs. Context overlaps can be restored by weakening and merging permits overlapping sets. All of this commutes with substitution, including set contraction. Only sibling lists, prefixes and contexts are added, proving the size and depth estimates. For bounded templates all extra fan-ins are bounded.

For all intermediate words of length \(O(N)\) used below include their contiguous intervals. There are polynomially many even allowing a new rotation for every contraction or erasure. Derive validity of all canonical registers bottom up by local templates from edge axioms. For every split of an interval derive that its register equals the ordered product of the two subinterval registers. Induct on length, with trivial end splits. Split the one straddled root block, if any, by the shorter-length claim. Each side is a list of at most \(f+1\) pieces. Its product equality with that list follows by successive shorter-length splits of the side, keeping the partial interval registers as atoms in the local template. Together with the root definition these imply the desired equality on \(O(f)\) registers by associativity. Relations about a product of \(O(f)\) registers are written by enumerating tuples, at constant extra depth and \(\exp(O(f))\) size. This explains why no recursive comparison formula is substituted into a data register.

From the original bounded stars derive membership of each canonical word register in its allowed set by the local clauses and validities. Split equalities justify rotations by conjugacy, then each contraction by the displayed implication on a constant number of registers. In the final word rotate and delete adjacent inverse pairs by the same split equalities, retaining membership. The identity outside the final allowed set gives false. For fixed \(f\) every written register has size at most \(\exp(O(f)(1+\log_f N))\), proving the polynomial-size ordinary logarithmic-depth upper bound. For \(f=\lceil\ln N\rceil\) the number of distinct ORs is polynomial since the polynomial interval table costs \(\exp(O(f))\) per entry or split. The OR depth is at most \((1+o(1))\ln N/\ln\ln N\). This proves the upper claims of B, component by component if necessary.

### An upper bound on every local radius

Scan the rectangular grid by columns, breaking ties within a column by row. At any step at most \(b+1\) edges cross the cut. In a purported evaluation of degree \(> 2(b+1)+4+120\), take any nonzero starting vector. Products of selected indicators on a cut sum to the identity there. This follows from the positive clause and exclusions on each edge, reducing its degree-60 complement product to \(1+\sum_g x_{e,g}\), also after multiplying by the other selected indicators. Inductively every nonzero cut product corresponds to a partial labeling satisfying all scanned vertices. For a new cut product insert the sums for the incident edges disappearing from the old cut. Some extended product is nonzero. Its old-cut subproduct is nonzero by commuting, and its star tuple cannot be forbidden by the input equations. Thus one can extend the partial labeling. At the final empty cut this would satisfy the impossible CNF. This proves \(O(b)\) even for non-transport operators.

## 6. Two cyclic transports and a genuinely noncommutative face action

### A terminal version of transport

For \(q=3,5\) work in a field containing primitive \(q\)-th roots \(\omega_q\) in characteristic two, for example the splitting field of \(x^{15}-1\) (all roots simple, and each prime-order factor gives primitive roots). For a connected oriented graph write \(\nabla r\) for tail minus head and \(\partial=\nabla^\top\). Use edge labelings \(c\in\mathbb F_q^E\) modulo gradients, with classes \([c]\) indexing a basis of \(V_q\). Mark \(b\) terminals and a charged terminal \(o\). Suppose \(s(c)\in\mathbb F_q^b/\langle{\bf1}\rangle\) transforms under \(c\mapsto c+\nabla r\) by addition of the terminal restriction of \(r\) modulo constants. Write \(\nu\) for a minimum-support representative with fixed ties and \(|\cdot|_*\) for its support size. Below \(b/2\) the representative is unique since two such representatives agree somewhere. For a good start require
\[
      |s(c+z)-s(c)|_*\le b/20\quad(|\operatorname{supp}z|\le D_0).
                                                                  \tag{9}
\]
Define shifts and Fourier projectors by
\[
 X_e e_{[c]}=\omega_q^{\,\nu(s(c+\delta_e)-s(c))_o} e_{[c+\delta_e]},
 \qquad T_{e,j}=q^{-1}\sum_{k=0}^{q-1}\omega_q^{-jk} X_e^k .
\]
Here \(\delta_e\) is a unit edge vector. These are well defined on classes. On a walk confined to any \(D_0\) edges from a good start, let \(d(z)=\nu(s(c+z)-s(c))\). Each exponent is the charged coordinate of \(d(z+\delta_e)-d(z)\) by uniqueness, since the latter has support at most \(b/10\). Exponents telescope. Thus powers commute and reduce modulo \(q\) on such starts, regardless of repetitions on that set. Geometric summation gives orthogonal idempotents summing to one on each edge, with eigenvalues \(\omega_q^j\) for the corresponding shift.

For a vertex set \(I\) with at most \(b/20\) terminals and boundary in the tested edge set, shifting by \(\nabla1_I\) returns with phase \(\omega_q^{1_{o\in I}}\) by equivariance and uniqueness. On a selected edge tuple this same shift has eigenvalue \(\omega_q^{\sum_{v\in I}(\partial j)_v}\), using only boundary labels. Commuting the shift with the projector forces zero for a mismatch. In particular single stars enforce unit charge at \(o\) and zero elsewhere. The transport statement uses **only terminal coordinates**.

### The grid and its exact support

In each square take the diagonal vertices \((i,i)\) as terminals. Section 7 gives (9) for a fraction at least \(4/5\) of starts in each square at \(D_0=D\). Tensor the two spaces and their good starts. Embed a selected label \(j\) in its square as \(a_q^j\), \(a_3=(123),a_5=(12345)\), giving the corresponding indicator operator and zero for other group values. Set the joining edges to identity. The ungauged operators already satisfy all stars on the product starts, since each vertex uses only one cyclic group and identities.

For each primal oriented edge let \(L,R\) be the two adjacent faces (include the exterior), ordered so outward letters run as consecutive dual steps in clockwise order about a vertex. Take **every** assignment \(h\) of group elements to faces, and in its own summand permute the indicators by
\[
                          g_e\mapsto h_L^{-1}g_e h_R .         \tag{10}
\]
Reversal inverts the letter. Intermediate factors telescope and the star product is conjugated. Take the direct sum of these representations and starts. Thus all Boolean and input conditions hold, with density at least \(16/25\). The collection of summands carries the full face action by permutation. No division by the even group order is involved.

Here is a proof of the support assertion. Call a labeling punctured at \(r\) if only that vertex's requirement is omitted. For \(S_0\) a set of at most \(D\) queried edges, in either square the intact rows and columns (no deleted edge along them) are at least \(b-D\) each and form a connected set. The two such sets are linked through an intact row of both squares with surviving joining edge, since at most \(3D\) rows are excluded. This determines the unique giant, with more than half the vertices. Each other component in a square has at most \(D\) terminals. For any nonzero ungauged tuple, in each square the boundary sums for every component outside its intact network are therefore correct, by (9). Extend the selected values in each square to satisfy all charges except one chosen vertex in its intact network. Indeed for each component solve the remaining additive equations on a spanning tree, putting other free edges at zero and eliminating leaves. Root balance holds by the boundary sum, or is omitted at the selected vertex. This yields a full group labeling with at most two exceptions, both in the giant, agreeing with the tuple.

We need the following orbit fact. All restrictions to \(S_0\) of labelings satisfying the vertex requirements outside the giant form **one** orbit under (10). For clarity, requirements inside the giant may all be omitted here. Consider one connected edge component \(H\) of the dual queried graph, ignoring isolated vertices. On deleting just its primal edges, at most one charged vertex is outside the component containing the original giant. If \(H\) meets the exterior, its edges are all within \(D+1\) of the boundary by following dual paths from that face. Both centers can reach intact rows in the inner rectangle. Otherwise the edge endpoints lie in a rectangle of side lengths at most \(2D+2\), by dual connectivity. At least one center lies outside the rectangle and its full row or column avoids the rectangle, meeting the original intact network. This uses \(D=o(b)\).

Choose a dual spanning tree containing a spanning tree of \(H\), and use (10) recursively to normalize the dual tree labels to identity. Its complementary primal edges form a spanning tree. Indeed they number \(|V|-1\) by the rectangular grid counts, and disconnection would put a nonempty primal cut in the dual tree, impossible since every face has an even number of cut crossings. Write \(J\) for the edges of \(H\) outside the dual tree. Deleting \(J\) in the primal tree gives the same components as deleting all of \(H\) in the grid. To see this, each dual tree edge outside \(H\) defines a fundamental dual cut avoiding \(H\), because the chosen tree connects \(H\) internally. The primal edges of that cut have even degree at each vertex by going around its faces. Other than the chosen edge they are primal tree edges outside \(J\), hence connect its endpoints by parity. Adding it back cannot join components.

After normalization, the primal tree carries all nonidentity letters. Contract its components after removing \(J\). The resulting tree of \(J\)-edges has at most one non-root vertex with nonidentity charge, taking the giant component as root. Each non-root contracted constraint is as in §5, with any omitted vertices confined to the root. Leaf elimination forces identity off the path from that charge to the root and a single common group value with consistent orientations on the path, up to conjugacy at the charge. With no charge outside the root everything is identity. Thus on \(H\) the normalized restrictions differ at most by simultaneous conjugation. Undo normalization on \(H\) alone. Different components \(H\) have disjoint dual vertex sets, so the transformations can be prescribed simultaneously. This proves the orbit fact.

For any specified puncture in the giant there is a labeling by §5. It belongs to this orbit. There is also some nonzero ungauged tuple by the partition of unity, and every such tuple lies in the orbit by the extension argument. Taking all summands gives exactly the orbit, which equals the restrictions from that puncture since gauge transformations preserve all its required stars. This proves exact support. For one star the remaining grid minus that vertex is connected and the incident dual edges form its face cycle (two parallel edges at a corner). Any two tuples with conjugate products are related by (10), by solving successively around the cycle. Hence every allowed star tuple occurs. The argument also gives simultaneous full star support at the two separated centers since the two dual cycles are disjoint.

### A second construction for linear side-length radius

For later use we supply bounded-degree edge expanders on \(u=\Theta(b)\) vertices with at most \(b/4\) edges and at most \(b/2\) ports. Take \(r=32\) independent uniform permutations on \(u=\lfloor b/(4r)\rfloor\) points, keeping each directed pair as an undirected edge with multiplicity and deleting loops. For a set of size \(i\le u/2\), fewer than \(i\) boundary edges would require at least \((r-1)i\) internal images among its \(ri\) outgoing slots. A prescribed list of that many slots has probability at most \((i/u)^{(r-1)i}\) by sampling without replacement per permutation. Summing over sets and omitted slots costs at most
\(\sum_i [e^2 r(i/u)^{r-2}]^i=o(1)\)
by splitting at \(\sqrt u\). Fix a successful graph. It is connected and has degree at most \(2r\).

Use all its vertices as terminals, with a single unit charge. Choose a minimum-edge-weight representative for each class, and let \(s(c)\) be the potential of the difference from that representative. For a gradient of weight \(j<u/2\), a level set of the potential has more than half the vertices, since otherwise summing level boundaries gives \(2j\ge u\). Subtract this majority level. Expansion of its complement bounds the support by \(j\). For the zero start any edit through \(\lfloor u/100\rfloor\) gives a gradient of weight at most twice the edit weight, proving (9) with \(u\) terminals. Moreover all starts of minimum weight at most \(\lfloor u/200\rfloor\) work, using twice the sum of the weights instead. The balls of classes of weight \(\le j\) grow by a factor at most \(1+(q-1)|E|/j\) per step for \(j\ge1\). Each class at weight \(j\) has \(j\) predecessor moves by erasing entries of a minimal representative, and a predecessor has at most \((q-1)|E|\) reverse moves. Therefore word growth from the indicated ball is at most \(C^a\) through length \(a\).

Route one copy in each square. On its middle row allocate one distinct column to each port, in consecutive blocks by vertex, with a chosen port of the charged vertex at the square center (order the charged block first and start that block at the center). Use a chosen port in each block as the vertex. Route each oriented edge from its vertex along the middle row to its port, vertically down to a private row, horizontally to the other port column, then up and along the middle row to the other vertex. The row and column counts fit. Each grid edge carries a signed sum of at most \(2r\) flow values. Its indicator is the sum of the tuple products for the indicated residue, of degree \(\le2r\) in the underlying bits. Distinct paths can meet. Internal contributions cancel at each grid vertex, leaving the prescribed divergences at the chosen ports.

More explicitly, on any bounded set of path variables within budget the edge tuple projectors partition unity and are orthogonal. Substituting the grid indicators into a word expands it as the sum over the underlying tuples selecting that word, by these identities. Repeated tests and reordering thus work through a sufficiently small constant times \(b\). For a forbidden star include all paths through incident edges and, at a represented vertex, its incident expander edges. The only tuples that could give the forbidden product violate the expander star and vanish. This also verifies the substituted input hypothesis of §3. Tensor the two underlying systems and use the identity on joining edges. Growth on the product ball after \(a\) grid tests is at most \(C^{a}\) by the two ball bounds at length \(2ra\). This proves the second construction, gives (2) via §3 with \(B=b,\ p_0=2r\) and \(O(b)\) underlying bits, and completes the radius claims together with §5.

## 7. Stable terminal potentials for one square

We prove (9) for \(q\in\{3,5\}\) and \(D=\lfloor c b^{1/3}/L\rfloor,\ L=\ln b\). The diagonal terminals avoid a long-walk congestion estimate. For ordered terminals \(i,j\) take the path along row \(i\) to column \(j\), then along that column to \((j,j)\). Use the empty path for \(i=j\). Let \(h_{ij}(c)\) be its signed edge sum. A gradient adds \(r_i-r_j\) in terminal notation. Each edited horizontal edge can affect only paths with one specified first index, each vertical edge only paths with one specified last index.

### Gaussian arrays and their transformation

Let \(\zeta=\exp(2\pi i/q)\). For \(i<j\) set \(A_{ij}=b^{-1/2}g_{ij}\zeta^{h_{ij}(c)}\), with independent standard complex normals (real and imaginary variances \(1/2\)), complete by conjugation, and use real normal diagonal of variance \(1/b\). Independently take an order-\(q\) tensor with entries
\[
       T^0_{i_1\ldots i_q}
       =g'_{i_1\ldots i_q}\zeta^{-\sum_{\ell<q}h_{i_\ell i_q}(c)}
\]
using independent standard complex normals. Let \(T\) be its symmetrization, as a complex multilinear form. The same raw variables are used at every labeling. At each fixed one we have normalized GUE and an independent standard tensor before symmetrization. A gradient sends \(A\) to \(E_r A E_r^*\), \(E_r=\operatorname{diag}(\zeta^{r_i})\), and \(T'[E_rx_1,\ldots,E_rx_q]=T[x_1,\ldots,x_q]\), since \(q r_{i_q}=0\) in the exponent.

For a top unit eigenvector \(v\) put \(H=T[v^q]\), with exponents inside brackets indicating repetitions, and
\[
                      F=(\overline H/|H|)v^{\otimes q}.
\]
Almost surely the eigenline is unique and \(H\ne0\) for every labeling, by the discriminant and the independent continuous normal, over a finite family. This tensor is phase independent, transforms by \(E_r^{\otimes q}\), and represents \(v\) rotated to make \(H\) positive, up to a common \(q\)-th root.

### A weighted unitary estimate

Use profiles \(p=e_i\) (coordinate vectors) and \(p=(L/b){\bf1}\), and \(D_p=\operatorname{diag}(\sqrt{p_i})\). For \(1\le t\le q\), a fixed symmetric complex \(t\)-tensor \(Y\) and a Haar unitary \(U\),
\[
  \|(\bigotimes_{\ell=1}^t D_{p_\ell}) U^{\otimes t}Y\|_2
           \le C_A(L/b)^{t/2}\|Y\|_2                         \tag{11}
\]
except with probability \(b^{-A}\) for any fixed \(A>0\). Norms on tensors are Euclidean. Here are details for the repeated frame.

For \(G\) with independent standard complex entries divided by \(\sqrt b\), the squared ratio \(b\|D_p Gy\|^2/\|y\|^2\) for fixed nonzero \(y\) is a sum of independent mean-one exponentials weighted by \(p_i\), by planar polar integration. Its exponential moment at \(1/2\) is \(\le\exp(\sum p_i)\le e^L\), since \(-\ln(1-p_i/2)\le p_i\). Hence at \(m=\lceil L\rceil\) the \(2m\)-norm of \(\|D_p Gy\|\) is at most \(C\sqrt{L/b}\|y\|\), using \(x^m\le m!2^m e^{x/2}\). The triangle inequality for the \(m\)-norm of the sum of squared column norms allows other tensor slots. Iterate conditionally for independent copies \(G_1,\ldots,G_t\). To repeat a single matrix condition on \(G=t^{-1/2}\sum G_i\). Residuals \(G_i-G/\sqrt t\) are jointly circular Gaussian independent of \(G\), by orthogonal projection in copy space. Common phase rotation kills every positive-degree holomorphic product of residual entries in expectation. Thus \(\mathbb E[\bigotimes G_i\mid G]=t^{-t/2}G^{\otimes t}\), costing a fixed factor by Jensen.

In polar form \(G=UR\) the positive part \(R\) is invariant under conjugation, the unitary is uniform and independent of \(R\), by left and right unitary invariance (multiply on the left by an independent uniform unitary). Nonsingularity holds by the determinant polynomial. On symmetric tensors \(\mathbb E R^{\otimes t}=\gamma I\). Commutation with diagonal phases first makes \(e_1^{\otimes t}\) an eigenvector, unitary invariance transfers the eigenvalue to all pure powers, and coefficient extraction in a power of a linear combination shows they span. Moreover \(\gamma=\mathbb E R_{11}^t\ge(\mathbb E\operatorname{tr} R/b)^t\ge c_t>0\). Indeed \(\operatorname{tr}R^2\) has mean \(b\) and variance 1, while \(\mathbb E\operatorname{tr}R^4=2b\) by summing squared column inner products (expectations \(1/b\) for distinct columns and \(1+1/b\) for equal ones). With constant probability the former trace is at least \(b/2\) and the fourth trace at most \(8b\). Hölder gives \((\operatorname{tr}R^2)^3\le(\operatorname{tr}R)^2\operatorname{tr}R^4\). Jensen conditional on the unitary now gives the same moment estimate up to constants. Markov with a sufficiently large constant proves (11). This works for the conjugate frame too, and for a single uniform direction off one coordinate with dimension \(b-1\).

### Typical endpoints

Write \(\eta=b^{-2/3}\), with eigenvalues \(\lambda=\lambda_1>\lambda_2\ge\cdots\) and orthonormal columns \(v=v_1,v_j\). Put
\[
  G_s=\sum_{j>1}\frac{v_jv_j^*}{\lambda+s-\lambda_j},\qquad
                    G_{s,i}=G_s e_i .
\]
With fixed sufficiently small \(a_0>0\) and sufficiently large constants, at any fixed labeling all of the following hold with probability at least \(0.98\).

* \(|\lambda-2|\le C\eta,\ \lambda-\lambda_2\ge4a_0\eta,\ \sum_{j>1}(\lambda-\lambda_j)^{-2}\le C b^{4/3}\), and \(|H|\ge a_0\).
* \(\sum_i p_i |v_j(i)|^2\le CL/b\) for every profile and eigenvector. All but \(b/1000\) indices are regular, meaning \(a_0/\sqrt b\le|v(i)|\le C_1/\sqrt b\) and \(\|G_{0,i}\|\le C_1 b^{1/6}\).
* For regular \(i\), every profile and all real \(|s|\le a_0\eta\),
\[
             \sum_{j\ne i}p_j |(G_s)_{ij}|^2
                             \le C b^{1/3} L/b .              \tag{12}
\]
* For all such \(s\), \(1\le t\le q\) and every profile list,
\[
 \sum_{i_1,\ldots,i_t}\prod_{\ell=1}^t p_\ell(i_\ell)
 |T[G_{s,i_1},\ldots,G_{s,i_t},v^{q-t}]|^2
                         \le C(b^{4/3}L/b)^t .                \tag{13}
\]

For the spectral input, the density of \(A\) is proportional to \(\exp(-b\operatorname{tr} A^2/2)\). At a simple diagonalization the differential has the eigenvalue differentials on the diagonal and \((\lambda_j-\lambda_i)K_{ij}\) off diagonal for skew Hermitian angular differential \(K\) modulo column phases. The real Jacobian has the squared Vandermonde, with frame independent and uniform after taking independent column phases. Hence \(\sqrt b\,\lambda_j\) have density (1.1) of [Ramírez, Rider and Virág v4](https://arxiv.org/pdf/math/0607331v4) at Hermite parameter 2. We use Theorem 1.1 with fixed \(k=2\) and Proposition 3.5, specifically joint convergence of \(b^{1/6}(2\sqrt b-\sqrt b\,\lambda_j)\), \(j=1,2\), to finite almost surely distinct ordered limits. This gives the location and first gap bounds with arbitrarily small constant failure.

For the squared inverse gaps put \(z=2+i\eta,\ f(x)=1/(x-z),\ u=b^{-1}\sum f(\lambda_j),\ \mu=\mathbb E u\). Integration by parts in the unordered density gives
\(\mathbb E u^2+z\mu+1=0\), since \(f'=-f^2,\ xf=1+zf\) and pairs give \(2(f(x)-f(y))/(x-y)=-2f(x)f(y)\). Gaussian tails remove boundary terms. Also \(\mathbb E|u-\mu|^2\le\operatorname{Im}\mu/(b\eta)\). To verify it, orthonormalize monomials through degree \(b-1\) with weight \(e^{-b x^2/2}\,dx\), multiplying the resulting functions by \(e^{-b x^2/4}\) to obtain \(\phi_j\). The density is \(\det(\phi_i(x_j))^2/b!\) by Vandermonde and orthogonality. For \(K(x,y)=\sum\phi_i(x)\phi_i(y)\), the one-point and ordered distinct two-point sum densities are \(K(x,x)\) and \(K(x,x)K(y,y)-K(x,y)^2\). Expanding both determinants and integrating forces matching indices except for the identity or interchange on the two free coordinates. The variance of \(\sum f\) is therefore \(\int |f|^2 K(x,x)\,dx-\sum_{ij}|\int f\phi_i\phi_j|^2\), giving the bound. Thus
\[
             |\mu+z/2|^2\le 2\eta+b^{-1/3}|\mu+z/2|.
\]
In particular \(\operatorname{Im}\mu=O(b^{-1/3})\) and \(\mathbb E\sum|\lambda_j-z|^{-2}=O(b^{4/3})\). Markov and \(|\lambda_j-z|\le(\lambda-\lambda_j)+(C+1)\eta\) with the gap give the required estimate.

Equation (11) applies to all eigenvectors and profiles. A uniform direction is a standard Gaussian vector divided by its norm, whose square is in \([b/2,2b]\) with high probability by the variance. The expected fraction of too-small entries is at most \(2a_0^2+o(1)\), so Markov suffices. The two large-value exceptions are controlled by \(\|v\|^2=1\) and \(\|G_0\|_F^2\le Cb^{4/3}\). Regular columns have \(\|G_{s,i}\|\le2C_1 b^{1/6}\). At each fixed offset the off-axis column direction, when nonzero, is uniform by invariance fixing that axis, before restricting to regular indices. Apply (11) and Hermitian symmetry for (12).

In the eigenframe, \(T^0\) still has independent standard complex entries independent of the frame and spectrum by unitary invariance. Thus \(H\) is standard complex normal. For (13), in that frame the symmetric tensor has its last \(q-t\) indices fixed at 1, the first \(t\) restricted to \(j>1\), and entries divided by the corresponding shifted gaps. At \(s=0\) its mean squared norm conditional on the spectrum is at most \((\sum_{j>1}(\lambda-\lambda_j)^{-2})^t\) by convexity. Markov and the gap give norm \(\le C b^{2t/3}\) simultaneously in \(s\), as shifted gaps change by bounded ratios. Returning to physical column indices applies the conjugate eigenframe in every slot. Conditional on the eigenbasis coefficients and spectrum this frame is uniform, so (11) gives (13).

For the two uniform claims take a mesh of spacing at most \(b^{-30}\) with \(O(b^{30}+1)\) points. Use (11) with \(A=60\) over this mesh, at most \((b+1)^5\) profile lists and at most \(b\) rows. Interpolate by \(\|G_s\|\le C b^{2/3},\ \|G_s'\|\le C b^{4/3}\), and \(\|T\|_F\le b^4\) except with probability \(O(b^{-3})\) by second moment. The derivative of the array norm difference is bounded via the product rule by \(C b^4 b^{4/3}(b^{2/3})^4\) for the tensor, and the row estimate is immediate from the derivative norm. Choosing constants successively with each fixed loss below \(1/1000\) gives the typicality claim. Its conditions are invariant under gradients by the phase transformations.

### Masked changes between two typical arrays

A set of at most \(2D\) edits determines a terminal set \(B\) consisting of the affected row or column indices, \(d_1=|B|\le2D\). Mask every raw matrix or tensor coordinate with at least one index in \(B\). The other coordinates are unchanged. For \(d_1>0\) set
\[
 W_i=1_{i\in B}+d_1L/b,\qquad X=\sqrt{d_1 L}\,b^{-1/3}.
\]
Consider **any** pair of typical arrays on a fiber of the unmasked standard Gaussian coordinates. Use the same construction of the arrays from the coordinates, absorbing phases into the coordinates. Let \(\Delta_0\) be Euclidean distance on the mask in independent real standard units, \(E=A'-A\), and \(w'\) the new top unit vector aligned to \(\alpha=v^*w'\in[0,1]\), with eigenvalue \(\lambda+s\). Cauchy–Schwarz gives
\[
 |s|\le C\Delta_0\sqrt{d_1 L}/b,\quad
 \sum_i |(Ew')_i|^2/W_i\le C\Delta_0^2/b,\quad
 |(T'-T)[(w')^q]|\le C\Delta_0\sqrt{d_1 L/b}.                \tag{14}
\]
Indeed for either top vector the total squared mass on \(B\) is \(O(d_1L/b)\). Test the two Rayleigh quotients at the opposite top vectors, using squared coefficient norm \(O(d_1L/b^2)\) on the mask. For row \(i\) the squared coefficient norm is \(O(W_i/b)\). Sum the squared row distances, counting conjugate entries at most twice. For the last inequality use the original tensor and sum squared mass over the \(q\) choices of masked slot.

Let \(x=X\Delta_0\). For \(x\) below a sufficiently small constant, (14) puts \(s\) in the resolvent interval. With \(z=Ew'\) the eigenvector equation gives \(w'=\alpha v+G_s z\). Then
\[
 \|G_s z\|\le C(\Delta_0/\sqrt b)
              \Big(\sum_i W_i\|G_{s,i}\|^2\Big)^{1/2}
          \le C(\Delta_0/\sqrt b)(d_1L b^{1/3})^{1/2}=Cx .
\]
The second bound sums the eigenvector profile estimates against inverse squared gaps. In particular \(1-\alpha\le Cx^2\). Expand \(W\) as a sum of \(2d_1\) profiles with multiplicity. Weighted Cauchy–Schwarz in all slots and (13) give
\[
 |T[(G_s z)^t,v^{q-t}]|
       \le C(\Delta_0/\sqrt b)^t(d_1L b^{1/3})^{t/2}=Cx^t .
\]
Thus \(|T'[(w')^q]-\alpha^q H|\le Cx\). Comparing the two normalized phases costs \(O(x)\) since \(|H|\ge a_0\) and \(\alpha\ge1/2\). For an index regular at both endpoints, (12) off axis and the column norm bound on axis yield
\[
 |w'(i)-v(i)|\le C\left[x^2/\sqrt b+
     (\Delta_0/\sqrt b)\sqrt{b^{1/3}(d_1L/b+W_i)}\right]
 \le C\Delta_0(X/\sqrt b+b^{-1/3}\sqrt{W_i}).
\]
Consequently each real or imaginary component \(F_I\), \(I=(i_1,\ldots,i_q)\), restricted to the typical points regular at its indices, has pairwise Lipschitz bound
\[
 l_I=C\left[Xb^{-q/2}
     + b^{-(q-1)/2-1/3}\sum_{i\in I}\sqrt{W_i}\right],
            \qquad \sum_I l_I^2\le C X^2 .                   \tag{15}
\]
Use multiplicities in the sum. Expand one slot at a time, bounding the other regular entries by \(C_1/\sqrt b\). For \(x\) above the small constant the first term suffices by the endpoint bounds. This is a pairwise estimate without typicality on intervening points.

### Uniformity and rounding

For a real \(l\)-Lipschitz function of standard Gaussians the two-sided tail at \(lu\) about its mean is at most \(2e^{-2u^2/\pi^2}\). Indeed for independent standard vectors \(X_0,Y_0\) integrate the derivative along \(X_0\cos t+Y_0\sin t\) from 0 to \(\pi/2\). Velocity is independent standard Gaussian at each fixed position time. Jensen bounds the centered exponential moment first by that for an independent difference, then by the average of the exponentials of the derivatives times \(\pi/2\). Conditioning on position bounds it at parameter \(s\) by \(e^{\pi^2 l^2 s^2/8}\). Exponential Markov and optimization give the claim. Smooth by convolution at vanishing scale for general Lipschitz functions, preserving the bound and approximating uniformly in each fixed dimension.

Fix a start and a prescribed edit. Conditional on unmasked coordinates the two masked arrays have the same Gaussian marginal, being related by deterministic rotations. For each component extend the restricted function of (15) by the infimum of \(f(y)+l_I\|x-y\|\) over its domain in that fiber, using zero for empty domain. The triangle inequality gives agreement and the Lipschitz bound. One extension works for both marginals. Comparing to its common mean bounds the probability that both are in the domain yet differ by more than \(2l_I u\) by \(4e^{-2u^2/\pi^2}\). Only the measurable endpoint event needs to be integrated over the unmasked variables. With \(u=C_2\sqrt{DL}\) and \(C_2\) sufficiently large take a union bound over \(2b^q\) components and at most \((1+q|E|)^{2D}\) edits. With probability \(1-o(1)\) for the fixed start, for every typical pair of endpoints with common regular set \(J\),
\[
             \|(F'-F)|_{J^q}\|_2\le CX\sqrt{DL}
                         \le C D L b^{-1/3}\le Cc .           \tag{16}
\]
A zero edit is automatic. Individual typicality failures were not union bounded.

Orient both top vectors to positive tensor evaluation, restrict to \(J\) and normalize. Each restricted vector before normalization has norm at least \(a_0\sqrt{1-2/1000}\), so tensor normalization costs a fixed factor in (16). For the resulting unit vectors \(v',w''\), multiply the second by a \(q\)-th root so their inner product is \(re^{i\theta}\) with \(|\theta|\le\pi/q\), taking any root for zero. Then
\[
 \|v'-w''\|^2=2(1-r\cos\theta)\le2(1-r^q\cos(q\theta))
               =\|(v')^{\otimes q}-(w'')^{\otimes q}\|^2
\]
because \(\cos\theta\ge0\) and \(\cos(q\theta)\le\cos\theta\).

Rotate each terminal coordinate by an independent uniform phase shared across labelings and round to the nearest \(q\)-th root. Record exponents modulo constants. There are almost surely no zeros or ties on the finite family. The rule is equivariant. At a fixed typical start the expected fraction within angle \(\tau\) of a boundary is at most \(q\tau/\pi\). Choose \(\tau>0\) so Markov gives at most \(b/1000\) exceptions with failure at most \(0.01\). On the other indices in \(J\) a changed sector after the common root alignment costs at least \(a_0\sin(\tau)/\sqrt b\) in Euclidean distance, by distance to its boundary. By (16) choose \(c\) so at most \(b/1000\) such changes occur. Including omitted indices leaves fewer than \(b/20\) changes for all typical endpoints within \(2D\).

Averaging fixes the arrays and rotations with more than \(4/5\) of starts typical and successful, since each start succeeds with probability at least \(0.98-0.01-o(1)\). For each labeling take a nearest typical labeling in edge Hamming distance, itself when typical. Make this choice once per gradient orbit and translate, well defined since the translating gradient is unique and typicality is invariant. Define \(s\) by rounding at the chosen point. Every edit within \(D\) of a successful start is sent to a typical point within \(2D\) of it because the start itself was eligible. This proves (9). Goodness is constant on classes, completing A and hence B.

## 8. Scope of the wall

For this ordered class system the obstruction to superlogarithmic lower bounds is an actual proof upper bound. The rotation system can also destroy the contradiction entirely. This is separate from the limitation of (1) as a general method. On \(n\) bits any local Boolean evaluation of an unsatisfiable width-\(w\) CNF has degree below \(n+w\). Otherwise split the identity on a nonzero vector into the \(2^n\) full assignment projectors. Every projector is a multiple on the cube of a violated input product and hence zero in that budget, impossible. Thus the rank transfer with a degree cost already exponential in depth cannot by simply increasing the radius force superlogarithmic depth. For the present grid §5 improves that ceiling to linear side length. The statements above yield no unrestricted Frege or \(\mathbf{NC}^1\)-Frege lower bound, no general extension-system lower bound and no complexity-class separation.


## 9. Finite verification

The adjacent `probe_seam46q.py` checks algebraic identities and finite examples. It does not certify the asymptotic estimates.

* The rank test uses degree-three and degree-four Boolean evaluation spaces of dimensions 42 and 57 on six bits. The larger one still grows. It averages over every pair of linear combinations with three different multipliers and checks weighted unequal-bank ranks for two different laws. Three imposed error stacks have individual ranks 12 and joint nullity 29. Dropping each permits a displayed-degree witness to violate it. The inference test separately checks parent necessity on the free cube, all four pivot/context certificates and a degree-six semantic conjunction. Nine necessary clauses implement three chained definitions with all eight slices populated.
* A signed sunflower checks the matching closure and fresh directions, all 15 nonzero subspaces of a mixed three-dimensional start through three multiplications, and a separate nonlinear start for which dropping **each** variable operator loses a direction. For affine starts the Boolean relation \(f^2=f\) can make individual generators redundant. The second experiment avoids confusing that with a growth test. The odd-prime check covers all nonconstant affine planes in graph form over fields of orders three and five, all minimal majority subsets, and the dependent triple exception.
* The group test enumerates commutators, generation and both directions of the contraction criterion. On a 98-vertex grid it checks deletion of every individual star, a complete contraction and erasure, and 54 gauge comparisons of local restrictions with different punctures. Global gluing fails. Corrupting the product on either charged cycle obstructs equivalence, and deleting any one edge restores it. The Fourier tests use \(\mathbb F_{16}\) on the actual two-adjacent-star quotient with five free shifts. They check every star tuple, the joint projector, a conflicting second read, and the necessity of each star conditional on every shared label. Separate terminal-path tests check the phase rule of the order-three and order-five tensors and distinct essential edit masks. The small gauge comparison instances are direct finite tests, with no assumption that the asymptotic radius estimate is positive at those sizes.
* For eight pigeons into seven holes, the probe uses partial matchings through degree four with **row sum relations** and conflicting cells set to zero. This tests the hypotheses of (P) for two selections, without asserting evaluation of width-seven positive clauses through degree four. Elimination verifies that closure through four introduces no new relations through degree three. Thus one-cell multiplication descends there, since a row relation multiplies to another such relation or zero. The empty matching survives. Each fixed pigeon-pair partition sums to it and each fixed hole-pair family is independent. Every row and every forbidden collision has an explicit assignment violating just that condition.

Run from the repository root

```sh
p=rhofloor/sketches/blueprints/seam_46q_nonabelian_and_random_cnf_ac0_2_frege_toward_nc1/probe_seam46q.py
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B "$p")
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -O -W error -B "$p")
```
