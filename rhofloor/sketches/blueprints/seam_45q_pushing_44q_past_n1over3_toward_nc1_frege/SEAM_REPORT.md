# Seam 45Q · Logarithmic OR depth at polynomial written size

Stage 1 research argument, 17 December 2026. No formalization. The two new arguments most in need of independent review are the rank amplification in §3 and the weighted perturbation estimate in §6.

## 1. Statements and scope

Use mod-three Tseitin on any connected loopless edge expander of bounded maximum degree. Write \(b\) for the number of vertices, \(m\) for the number of edges and \(n=3m=\Theta(b)\) for the number of bits. Orient the edges. Each edge has indicators \(x_{e,j}\) for \(j\in\mathbb F_3\), with one positive clause and three pairwise exclusions. At vertex \(v\) forbid each incident tuple with signed sum (out minus in) different from \(\beta_v\), by a clause of negated indicators. Require \(\sum\beta_v\ne0\). The sum of actual signed sums is zero, so this is inconsistent. Size is linear, width is constant, and §9 supplies an explicit simple cubic family of width three. Constants may depend on degree and edge expansion.

**Theorem 1 (written formulas).** In the syntactic system of [Mingkun Xiao v1, §2.2](https://arxiv.org/pdf/2612.22450v1), at \(p=2\), let \(S\) count all written tree nodes, \(M\) count distinct OR subformulas, and \(h\ge1\) be maximum OR depth. For each OR \(H\) take as successors the distinct next ORs \(H_i\) reached below it through arbitrary affine operations, stopping at the first OR on each path. Put \(s_H=1+\sum_i s_{H_i}\) and \(s=\max_H s_H\). Thus \(s\) is bounded by the largest written tree size and may be much smaller. Arbitrary fan-in, free negation and parity depth, fresh variables and arbitrary reuse of proof lines are allowed. Put \(D=\lfloor c n^{1/3}/\ln n\rfloor\). For large \(n\),
\[
 D\ \le\ \min\left\{[C\ln(2M+2)]^h,\quad
 C\ln^3(2M+2)\,[C(1+\ln(s)/h)]^h\right\}.                 \tag{1}
\]
In particular for each fixed \(K\), \(S\le n^K\) implies \(h\ge c_K\ln n\) for some \(c_K>0\). Indeed \(\theta\ln(C(1+K/\theta))\to0\) as \(\theta=h/\ln n\to0\), while \(\ln D/\ln n\to1/3\). Equivalently \(h=o(\ln n)\) forces superpolynomial written size. No bound on the depth of the sequence of inferences is involved. The second inequality works with any polynomial-power local radius of half density, including Xiao's original one on his graphs. It charges the number of ORs in the tree obtained by unfolding the distinct-successor graph of a single gate. Reusing a proof line does not enlarge this tree.

**Theorem 2 (bounded OR fan-in).** If OR gates have at most \(f\ge2\) children then \(f^h\ge c' n\), with **no size restriction**, still allowing arbitrary parity gates. More precisely the maximum product of the OR fan-ins along a path, replacing zero by one, is at least \(c'n\). This uses linear radius on a single starting vector. Thus \(h\ge\log_f n-O(1)\) at fixed fan-in. For growing \(f\) combine this tradeoff with (1).

**Theorem 3 (polynomial clauses).** For syntactic DAG resolution on equations of degree \(\le d\) over \(\mathbb F_2\), even with the binary certificates and \(g\) chained definitions in §4, the number \(S_L\) of lines satisfies
\[
 d(1+g+\ln S_L)\ \ge\ c''\max\{n/C^d,\ n^{1/3}/\ln n\}.       \tag{2}
\]
For \(g\le c'' n^{1/3}/(2d\ln n)\) the second term forces diverging log size when \(d=o(n^{1/3}/\ln n)\) and superpolynomial size when \(d=o(n^{1/3}/\ln^2 n)\). In particular the fixed power range is still every \(\epsilon<1/3\) for \(d\le n^\epsilon\).

**Theorem 4 (radius window).** §6 gives half-density stable equivariant potentials through \(D\). §7 proves the upper bound \(D=O(\sqrt{n\ln n})\) at half density for **any** such potentials, even with different rounding, and for a larger class of invertible transports between fibers. Even for arbitrary starting subspaces of the scalar shift construction, (21) forces exponential growth \(\exp(\Omega(aD/n))\) through lengths \(a\le D\) once \(D\) exceeds a large constant times \(\sqrt{n\ln n}\). A near-linear radius with constant growth through a fixed fraction of that radius is impossible in this model. This leaves open the power interval from \(1/3\) to \(1/2\), and leaves open different local evaluations.

**Matching upper bounds.** §8 constructs polynomial written-size proofs of bounded fan-in and \(O(\ln n)\) depth, and polynomial-\(M\) proofs at OR depth \((1+o(1))\ln n/\ln\ln n\) with unbounded fan-in. Both depth orders are therefore tight on this family.

**Attribution.** Xiao, [v1, 14 December 2026, Theorem 1.1](https://arxiv.org/pdf/2612.22450v1), already proved the fixed-depth syntactic \(\mathrm{AC}^0[p]\)-Frege lower bound, for every prime, with exponent \(1/(200h)\) in the variable count at ordinary depth \(h\) on stretched complete graphs. His Definition 3.1, Lemmas 3.3–3.5 and §§4–5 give the local evaluation, minimum growth, rank reduction and potential framework. Seam 44Q §§2–5 gave the expander version at \(p=2\), with \(n^{1/3}/\ln^4 n\). Here the fixed OR-depth consequence is \(\ln M=\Omega_h(n^{1/(3h)}/\ln^{1/h}n)\), a three-log improvement **in radius** over 44Q, with the same power. The new written-size bound changes the polynomial-size depth conclusion from \(\Omega(\ln n/\ln\ln n)\) to \(\Omega_K(\ln n)\). The formula idea is inspired by [Rossman and Srinivasan, Separation of AC⁰[⊕] Formulas and Circuits](https://arxiv.org/abs/1702.03625). A pointwise probabilistic polynomial theorem alone does not give a rank estimate on a subspace. We prove the required replacement below. No proof-complexity lower bound is imported.

## 2. A rank estimate with an arbitrary multiplier

Work over \(\mathbb F_2\) with operator scalars extended to \(\mathbb F_4\). A local evaluation consists of operators on finite-dimensional \(V\) and \(0\ne U\subseteq V\). On \(U\) words through length \(D\) depend only on their set of variables, and each input falsity product annihilates \(U\). Thus polynomial identities on the Boolean cube may be used within this degree budget, by uniqueness of multilinear reduction (evaluate on subsets in increasing order). Charge total degree before reordering. A zero may always be multiplied on the left. Moving a multiplier across another factor needs the budget again.

Let \(\mathcal M_a\) be words through length \(a\), including identity, and use juxtaposition for the span of their images. Assume \(\dim\mathcal M_a U\le R\dim U\). Minimize \(\rho=\dim\mathcal M_a W/\dim W\) on nonzero \(W\subseteq U\), and set \(Z=\mathcal M_a W\). For a stack \(F\) of polynomial maps of maximum degree \(\le D-a\),
\[
 r(F):=\operatorname{rank}(F|_Z)\le \rho\operatorname{rank}(F|_W).
\]
Indeed the kernel on \(Z\) contains \(\mathcal M_a\ker(F|_W)\) by commutation, with dimension at least \(\rho\dim\ker(F|_W)\). Also \(1\le\rho\le R\), and evaluation on \(Z\) works through \(D-a\). Multiplication of a stack by a scalar polynomial acts on every component. Ranks of stacked maps are subadditive by kernel intersection.

For Boolean polynomials \(u_i\) of degree at most \(a\), take independent uniform binary combinations \(Q_l\) of the whole list and write
\[
 P=\prod_{l=1}^t(1+Q_l),\qquad B=1+P=\sum_i V_i u_i ,
 \qquad \deg V_i\le (t-1)\max_i\deg u_i .                      \tag{3}
\]
The representation follows by telescoping the successive products. Empty lists give \(B=0\). With \(e\le a\) an upper bound on child degrees and \(\deg F+te+5a\le D\),
\[
 \mathbb E\,r((FPu_i)_i)\le (1-1/(2R))^t r(F).                 \tag{4}
\]
Here \(F\) is arbitrary and fixed independently of the fresh choices. To prove this, at an intermediate product let \(J=(FPu_i)_i\). Initially \(r(J)\le r(F)\). On \(Y=JW\) the componentwise \(u_i\) commute pairwise, are idempotent, and have zero common kernel since \(u_i\) fixes the block indexed by \(i\). Invariance of \(Y\) is unnecessary. Define \(Y_j=Y\cap\bigcap_{i<j}\ker u_i\). Expose the coefficients from last to first. The two possible tails \(Q_0,Q_0+u_j\) agree on \(Y_{j+1}\) with image in \(\ker u_j\). After applying \(u_j\) on \(Y_j\) their difference has rank \(\dim Y_j-\dim Y_{j+1}\). Thus their *average* rank on \(Y_j\) is at least the rank of the common restriction plus half this drop. Summation gives \(\mathbb E\dim QY\ge\dim Y/2\). The new kernel on \(Z\) contains the old one and \(QW\subset Z\) by \(Q(1+Q)=0\). Modulo the old kernel this gains \(\dim JQW=\dim QY\), of expectation at least \(r(J)/(2R)\). All commutations, including two child factors on \(Y\) and an appended word on \(Z\), fit the displayed budget. This proves (4).

Throughout §3 use \(R=2,\ a=\lfloor D/10\rfloor\) and take \(D\) sufficiently large. The input width \(w\) is fixed. A cost bound \(q\) for a pair of random polynomials \(A,A'\) with error \(\delta\) will mean degrees \(\le q\) and
\[
            \mathbb E r(F(A+A'))\le\delta r(F)
        \quad\text{for every fixed stack with }\deg F+q\le a.   \tag{5}
\]
In particular one can multiply discrepancies of independent pairs at the sum of their costs, obtaining the product of their error bounds. Condition on all the other pairs and use (5) with their product folded into \(F\), then iterate. Only the polynomial draws need to be independent. Their images may overlap.

## 3. Amplifying consistency instead of correctness on assignments

### 3.1. Comparing majorities of unequal sizes

Use the multilinear polynomial of strict majority on an odd number of bits, of degree at most the number of bits. Suppose an independent draw from each of two laws of degree \(\le q\) satisfies (5) with error \(\delta\) at cost \(q\). The laws may coincide. Take a bank of \(k\) iid samples of the first law and a bank of \(l\) iid samples of the second, with **all** samples mutually independent, \(k\le l\) and both sizes odd. Their two majorities satisfy (5) at cost \((k+l)q\) with error
\[
              2^k(4\delta)^{(k+1)/2}.                          \tag{6}
\]

Here is the rank detail that permits different bank sizes. Write \(t=(k+1)/2\). On a Boolean pattern with different majorities, some \(t\) positions of the first bank are opposite to at least \((l+1)/2\) positions of the second. A uniform injection from those \(t\) positions into the second bank matches only opposite bits with probability at least \(4^{-t}\). In fact for \(u=(l+1)/2\), the product of the first \(t\) ratios \((u-i)/(l-i)\), \(0\le i<t\), has geometric mean at least that of all \(u\), whose product is \(1/\binom lu\ge4^{-u}\).

To transfer this covering inequality, split \(F\) into the stack of \(F\) times all Boolean pattern indicators of the two banks. The substack for a Boolean event has the same rank as \(F\) times its event bit. Summing the components gives one kernel inclusion. For the other, multiply the event bit by a pattern indicator, using total degree at most \(\deg F+2(k+l)q\le 2a\) on \(Z\). Take independent rows forming a row basis for the disagreement substack. Any matching event contains all selected rows whose patterns it covers. Its rank is at least their count. Summing over the choices of \(t\) first positions and averaging over injections therefore bounds the disagreement rank by \(4^t\) times this sum of average ranks. Each matching event is a product of \(t\) independent pair discrepancies. Apply (5) successively and use \(\binom kt\le2^k\). This proves (6) without simultaneous diagonalization on \(Z\).

The injection step matters even when \(k=l\). For instance \(110\) and \(100\) have different majorities with only one discrepancy in the displayed pairing. The proof needs the bound for independent draws across the two banks, allowing **every** injection, and uses no fixed-pair majority implication.

### 3.2. One low-accuracy law per OR tree

A formula uses leaves, NOT, disjunction of a set, and the two tests of a multiset sum modulo two. Use the child for a singleton OR, empty OR for false, and De Morgan for AND. Fresh leaves are set to zero. Between ORs all operations are affine, with NOT acting by \(1+x\) and the modular test of residue \(j\) by \(1+j+\sum x_i\). At each OR tree \(H\), stop at the next OR occurrences \(H_i\) below it. Keep one index per distinct frontier OR and write \(s_i=s_{H_i}\). By definition \(\sum s_i=s_H-1\). Choosing one written occurrence of each gives disjoint subtrees, proving inductively that \(s_H\) is at most the written size of \(H\). Each immediate child of \(H\) is an affine expression in frontier values and leaves. We keep a fixed written representative for identical syntax, including a fixed convention for ordering sets. No expansion of shared **proof lines** is required.

Let \(\delta=2^{-16}\), \(t_0=128\), and let \(k_i\) be the smallest odd integer at least \(10+\log_2\min(M,s_H/s_i)\). Recursively sample independent banks of \(k_i\) low-accuracy samples of \(H_i\), put their majorities into the affine expressions, and use (3) with \(t_0\) fresh combinations at \(H\). Use the same majority for all occurrences of a given frontier index in this trial. Draws for different indices and different trials use disjoint randomness, even when they descend to a common deeper OR. This defines a law for a bit polynomial \(A_H\). Define
\[
 q_H=256\max(1,\max_i k_i q_{H_i}),\qquad Q=\max(1,\max_H q_H).
\]
Take the maximum over an empty frontier to be zero. For \(Q\le a\), two independent samples of \(A_H\) satisfy (5) with error \(\delta\) at cost \(q_H\).

For the induction take \(\deg F+q_H\le a\). The degree claim follows by composition. Include as witnesses the intrinsic OR error stacks of both trials multiplied by \(F\), and the \(F\)-weighted discrepancies at the frontier majorities. On their common kernel each component \(y\) of the output of \(F\) has the same child values under both trials, and \((1+B)u_i y=(1+B')u'_i y=0\) for the respective outputs \(B,B'\) and immediate children. Then \((1+B)u'_i y=0\) as well, so (3) gives \((1+B)B'y=0\). Reverse the roles and add to get \((B+B')y=0\). All these expressions use at most \(\deg F+3q_H\le3a\) on \(Z\). Thus the desired rank is bounded by the sum of witness ranks. By (4), conditioning on the children, the two intrinsic errors cost at most \(2(3/4)^{128}r(F)\). By (6) each frontier term costs at most \(2^{-6k_i}r(F)\), since \(2k_iq_{H_i}\le q_H\). Their coefficients sum to at most \(2^{-60}\sum_i(s_i/s_H+1/M)\le2^{-59}\) because there are at most \(M\) indices. The cap by \(M\) thus fits the same error budget. This proves the claim using only the agreement of independent draws. The argument never needs a Boolean assignment satisfying the CNF.

Expanding the maximum along one path, every factor is bounded by \(C(1+\ln(s_H/s_i))\), including a constant at the bottom. Pad to \(h\) factors by using ratios one. Their log ratios sum to at most \(\ln s\), whence arithmetic-geometric mean gives
\[
                         Q\le[C(1+\ln(s)/h)]^h.               \tag{7}
\]

### 3.3. Enforcing all the gates on one vector

Let \(l\) be the smallest odd integer at least \(128\ln(2M+2)\), hence at least every \(k_i\). Suppose \(100 l^3 Q\le a\). Assign to each distinct OR \(H\) the canonical polynomial \(B_H\) given by the majority of \(l\) independent samples of \(A_H\). Use these canonical values and exact affine operations throughout the proof.

For each of those \(l\) samples make a **fresh** reference trial \(R_j\) at \(H\), replacing each frontier bank size by \(l\) and the final number of combinations by \(l\). Its frontier banks consist of low-accuracy samples, without recursion of the reference construction. Use independent randomness across trials and from the canonical samples. In particular the reference does not read the canonical children. Comparison of **any** low-accuracy sample with **any** independently generated reference at this gate satisfies (5) with error \(\delta\) at cost \(q_*=4l^2Q\). Indeed the same witness argument as in §3.2 uses (6) for \(k_i,l\) at cost \((k_i+l)q_{H_i}\), and intrinsic errors \((3/4)^{128}+(3/4)^l\). The reference degree is at most \(l^2 Q\), so all of (4) and the kernel argument fit with this cost.

Impose the following zero conditions on a vector of \(Z\).
* For every \(H\), impose \(B_H+\operatorname{Maj}_j R_j=0\). The expected relative rank is at most \(2^l(4\delta)^{(l+1)/2}\le 2^{-6l}\) by (6) for the two independent laws with \(k=l\) and \(2l q_*\le a\).
* For every reference trial impose its intrinsic OR error stack equal to zero. By (4) the expected relative rank is at most \((3/4)^l\).
* For each distinct frontier index in each reference impose equality of its bank majority with the canonical \(B_{H_i}\). These are independent banks of the same law, so (6) gives at most \(2^{-6l}\).

There are at most \(M+lM+lM^2\) conditions counting stacks once, irrespective of parity fan-in or the number of proof lines. Their expected rank sum is less than \(\dim Z\) by the choice of \(l\) (use \((3/4)^l\le e^{-l/4}\)). No independence across conditions is used. Fix choices and a common nonzero \(\xi\in Z\). Write \(\simeq\) for equality on \(\xi\). All reference trials of a gate now have the same immediate child values there, equal to the canonical ones. As in §3.2, their outputs agree there, using the intrinsic errors and (3). Substituting one factor at a time in the majority polynomial therefore gives \(B_H\simeq R_1\). The identity \(\operatorname{Maj}(R_1,\ldots,R_1)=R_1\) holds on Boolean inputs. The degree here is at most \(l^3Q\) for the substituted majority, and the previous pairwise equalities can be reused at their displayed degrees. Consequently for canonical immediate children \(u\) we have
\[
 (1+B_H)u\simeq0,\qquad
 [Pu\simeq0\text{ for every child}]\ \Longrightarrow\ PB_H\simeq0
                                                               \tag{8}
\]
for multipliers \(P\) of degree \(\le 20 l^3Q+w\). For the latter implication replace children by those of the first reference and use its telescoping representation. This needs at most \(\deg P+3l^2 Q\) on \(Z\). The hypotheses on \(D,a\) give ample room. Empty and singleton interpretations satisfy (8) directly. The construction uses the same canonical polynomial at every syntactically identical occurrence.

### 3.4. Checking the calculus and the other degree budgets

Here are the details of the final syntactic argument. For the preceding construction use \(A=l^3Q\). In general use any \(A\ge1\) bounding the degrees of assigned polynomials, with (8) for multipliers through \(20A+w\) and evaluation through \(50A+2w\) at \(\xi\), with inputs annihilating it. Inputs annihilate \(Z\) above by commuting each input through the appended word. For an OR of at most three children put \(J=\prod(1+u)\). Then \(1+B_H\simeq(1+B_H)J\) by the first part of (8), while \(JB_H\simeq0\) by the second. Thus \(1+B_H\simeq J\). This also works on input clauses of width \(w\) since their children have degree one. Hence input clauses act as one, binary AND acts by multiplication, and excluded middle holds by idempotence.

The signed empty modular axioms hold literally. Write \(X,Z'\) for tests of a list for residues \(j,j-1\), and \(Y\) for the test for \(j\) after appending \(B\). Their polynomials satisfy \(Z'=1+X,\ Y=X+B\), so \(Y\) equals the multiplexer \((X\wedge\neg B)\vee(Z'\wedge B)\). This proves the biconditional and the four clauses of Xiao (2.1)–(2.2), which impose \(Y=X\) at \(B=0\) and \(Y=Z'\) at \(B=1\). Expand the biconditional as the conjunction of the two implications. Treating \(X,Y,Z',B\) as atoms yields ten occurrences. One can substitute the small connective equalities successively with at most nine extra factors per substitution.

Induct that every line acts as one. Under either weakening the new complement kills the old disjuncts and thus the old line by (8), or directly kills the old line as one child. In cut let \(P\) be the conclusion's complement. It kills all side disjuncts. Thus \(P(1+B)\) kills every disjunct of the premise containing the cut formula \(B\), hence that premise and therefore \(P(1+B)\simeq0\). The other premise gives \(PB\simeq0\). For merging in either direction compare an OR of \(G=\bigvee\Gamma\) and context \(\Delta\) with the flat OR of \(\Gamma\cup\Delta\). The flat complement kills \(G\) by (8) and thus the nested OR. The nested complement kills \(G\), so it kills each \(u\in\Gamma\) using \(Gu\simeq u\), and hence kills the flat OR. The outputs agree. These are whole-line rules, with no reassociation assumed inside other gates. Singleton contexts work by idempotence. The empty OR cannot act as one. This contradiction proves the second part of (1) using (7).

For the first part, put \(t=\lceil4\ln(4M+4)\rceil\). If \(D\ge1000t^h+10w\), assign (3) just once at each distinct OR in bottom-up order with \(t\) combinations, exactly evaluating affine gates. The degree is at most \(A=t^h\). Conditional on previous choices (4) bounds the expected sum of intrinsic ranks by \(M(3/4)^t\dim Z<\dim Z\). The common vector satisfies (8) by (3), and the preceding contradiction applies. Empty OR as a final line guarantees \(h\ge1\) under our convention.

For Theorem 2 use the linear radius on \(U\) from §5. Evaluate OR by the exact complement product. Degree is at most the path product bound by induction, and (8) follows from Boolean identities and telescoping. If that bound were below a sufficiently small constant times \(n\), any nonzero vector of \(U\) would give the contradiction just proved. Neither this step nor the rank argument uses semantic implication as an inference rule.

## 4. Polynomial clauses and dependent definitions

A line lists truth bits \(u_i\) of multilinear degree \(\le d\), \(d\ge1\), and asserts that some bit is one. An equation \(H=0\) has truth bit \(1+H\). For a conclusion \(L\) from two parents require, for each pair \(a',b'\) of parent truth bits, a degree-\(2d\) polynomial calculus derivation of \(a'b'=0\) from the zero tests \(u_i=0\) of \(L\), with a missing parent contributing truth bit 1. Use Boolean axioms, linear combinations and multiplication by variables, bounding degree before reduction at each multiplication. A polynomial multiplier is implemented one monomial at a time.

This covers the ordinary syntactic rules. A retained context factor is multiplied by the other parent bit. In linear combination of equations \(H,J\) the pivot product \((1+H)(1+J)\) is a multiple of \(1+\alpha H+\beta J\). For coefficients \(10,01,11,00\) take respectively \(1+J,1+H,1+H,(1+H)(1+J)\), using \(H^2=H\). For multiplying an equation use \((1+H)(1+HG)=1+H\). These certificates use multilinear truth bits of degree \(\le d\) for both old and new equations. Weakening, contraction, reordering and deletion of a false bit are immediate. A true constant or complementary variable pair gives a logical axiom by a constant or a sum. This specifies the syntactic scope independently of names for the system.

Definition \(y_j=\bigvee u_i\) can use input and earlier bits, with degree-\(d\) truth tests. Supply clauses \(\neg y_j\vee\bigvee u_i\) and \(y_j\vee\neg u_i\) for every test. Specialize unused fresh variables to zero. Use §2 with \(a=d\) and
\[
              t=\lceil 2R\ln(2^{g+1}S_L)\rceil .
\]
If \((2t+g+8)d+w\le D\), choose (3) separately for every line on every one of the \(2^g\) slices. By (4) their expected error rank sum is at most \(\dim Z/2\). Fix choices and a common nonzero vector. Assign definitions in order. If some test on the current vector is nonzero, apply that test to the vector and set \(y_j=1\). Otherwise set \(y_j=0\). This uses only already assigned bits. At the end \(\xi\ne0\) has at most \(gd\) appended degree, and the chosen slice's error equations \(P_Lu_i\xi=0\) still hold by commutation. Every definition clause has a bit fixing \(\xi\), by idempotence or the zero tests, preserved through later multiplications.

Now \(P_L\xi=0\) on definitions by the fixing bit. For an input multiply \(P_L\) by the exact falsity product, which kills \(\xi\) by commutation. Removing each literal failure factor preserves the value by the error equations. At an inference replay each certificate at \(P_L\xi\), obtaining \(P_La'b'\xi=0\). Fix \(a'\), multiply by the coefficients in (3) for the second premise and sum to obtain \(P_La'(1+P_B)\xi=0\). Since \(P_B\xi=0\) by induction, \(P_La'\xi=0\). Repeat for the first premise to get \(P_L\xi=0\), omitting missing parents. This uses at most \((2t+1)d\) on \(\xi\) for the eliminations, \((t+2)d\) for replay and \(td+w\) on inputs, all within \(D-d-gd\). The empty product at the end is 1. Therefore \(D<(2t+g+8)d+w\). Use this once with \(R=2\) and once with the linear-radius \(R=C^d\) below, absorbing the fixed width for large inputs. If \(d>D\) the corresponding bound is trivial. This proves (2).

## 5. Edge transport and the inexpensive linear-radius case

Let \(\partial\) be signed incidence over \(\mathbb F_3\), \(\nabla=\partial^\top\), and \(\Omega=\mathbb F_3^m/\operatorname{im}\nabla\). Vertex potentials are modulo constants. Write \(\nu\) for a minimum-support representative with fixed tie breaking and \(|\cdot|_*\) for its weight. Representatives of support below \(b/2\) are unique since two agree somewhere. We seek \(s(c+\nabla r)=s(c)+[r]\) and call a start \(c\) good if
\[
          |s(c+z)-s(c)|_*\le b/20 \qquad (|\operatorname{supp}z|\le D).   \tag{9}
\]
Goodness is constant on classes. Use \(V=\mathbb F_4^\Omega\), \(U\) spanned by any chosen good classes. With \(\omega^2+\omega+1=0\) and \(\delta_e\) an edge unit, put
\[
 X_e e_{[c]}=\omega^{\beta\cdot\nu(s(c+\delta_e)-s(c))} e_{[c+\delta_e]},
 \quad T_{e,j}=3^{-1}\sum_{k=0}^2\omega^{-jk}X_e^k .
\]
This is well defined by equivariance. From a good start write \(d(z)=\nu(s(c+z)-s(c))\). Along any walk supported on a fixed set of at most \(D\) edges the exponent at a step is \(\beta\cdot(d(z+\delta_e)-d(z))\) because the difference has support at most \(b/10\). The exponents telescope. Thus \(X_e^3=I\) locally and order is irrelevant, even for repeated shifts on that set. Summing the three roots gives three orthogonal idempotents adding to identity on each edge, with \(X_e T_{e,j}=\omega^j T_{e,j}\). This proves Boolean evaluation, including the edge clauses. A shift by \(\nabla 1_v\) on the star returns with phase \(\omega^{\beta_v}\), since \(d(\nabla 1_v)=1_v\). On an incident tuple projector the same shift gives the phase of its signed sum, so a forbidden tuple kills the vector. Here \(D\) exceeds the maximum degree.

Suppose edge expansion is \(\kappa\in(0,1]\), meaning that every boundary has size at least \(\kappa\) times the smaller side. A gradient of weight \(j<\kappa b/2\) has a representative of weight \(\le j/\kappa\). Otherwise, if all level sets have size at most half, summing their boundaries gives \(2j\ge\kappa b\). With a majority level, apply expansion to the complement and subtract the majority. For each class select a minimum edge-weight representative. Let \(s(c)\) be the potential of the difference from this representative, well defined by connectivity. With \(K=D_0=\lfloor\kappa b/100\rfloor\), every class of weight \(\le K\) is good through \(D_0\), since the gradient of the potential change has weight \(\le2K+2D_0\).

If \(B_j\) denotes the classes of weight at most \(j\), a class of weight \(j\) has \(j\) moves to weight \(j-1\) by erasure, counting moves with their edge and value. Each predecessor admits at most \(2m\) reverse moves. Thus \(|B_j|\le(1+2m/j)|B_{j-1}|\). For \(U\) on \(B_K\), \(\mathcal M_d U\) is supported on \(B_{K+d}\), giving \(R=C^d\). In contrast (9) on half the classes gives \(R\le2\) for every \(a\).

## 6. A sharper half-density radius

Write \(L=\ln b\). We prove (9) on at least half the classes for
\[
                         D=\lfloor c_* b^{1/3}/L\rfloor .        \tag{10}
\]
Constants below are independent of \(0<c_*\le1\). We use a Gaussian sum over walks for each entry. This gives a deterministic variance bound on edited entries. Weighted norms then replace uniform maxima of individual eigenvector coordinates and tensor contractions. Only the **final** coordinate concentration uses a union over edits.

### 6.1. Fractional routing and the two Gaussian arrays

Take the symmetric lazy walk \(P=I-\mathcal L/(2k)\) with graph Laplacian \(\mathcal L\) and maximum degree \(k\). It has spectrum in \([0,1]\) by the sum-of-squares formula. For \(f\ge0\) supported on at most half the vertices, integration over level sets of \(f^2\) and Cauchy–Schwarz give
\[
 \kappa\sum f_i^2\le\sum_{ij\in E}|f_i^2-f_j^2|
 \le \left(\sum_{ij\in E}(f_i-f_j)^2\right)^{1/2}
      \left(2k\sum f_i^2\right)^{1/2}.
\]
Apply to the positive and negative parts after subtracting a median. Their energies sum to at most the original energy, and their squared norms sum to at least the centered squared norm. Thus on mean-zero vectors \(\|P\|\le1-\kappa^2/(4k^2)\). Choose an odd \(l=O(L)\) so that \(P^t_{ij}\in[1/(2b),2/b]\) whenever \(t\ge(l-1)/2\), by this norm bound.

For endpoints \(i,j\) use the length-\(l\) walk from \(i\) conditioned to end at \(j\), with individual parallel edges distinguished. For \(i=j\) we may instead use the constant walk. For an undirected edge \(a=xy\) define the profile
\[
 p_a(i)=4\sum_{t=0}^{l-1}(P^t_{ix}+P^t_{iy}).
\]
The probability of touching \(a\) is at most \(p_a(i)+p_a(j)\). Indeed in the bridge probability for a traversal at step \(t+1\) divide by \(P^l_{ij}\), discard the transition probability, and use mixing on the longer of \(t,l-1-t\), then sum over directions and steps. We have \(\sum_i p_a(i)=8l\) and \(\max_i p_a(i)\le C\) by summing \(1/b+(1-\kappa^2/(4k^2))^t\). Add the constant profile \(p_0(i)=L/b\) to the family.

Let \(\zeta=e^{2\pi i/3}\), \(h_\gamma(c)\) the signed label sum along a walk and \(\pi_\gamma\) its conditional probability. A standard complex normal has independent real and imaginary parts of variance \(1/2\). For \(i<j\) take independent standard complex normals \(g_{ij\gamma}\) and set
\[
 A_{ij}(c)=b^{-1/2}\sum_{\gamma:i\to j}\sqrt{\pi_\gamma}\,
                    g_{ij\gamma}\zeta^{h_\gamma(c)} .
\]
Complete by conjugation and take independent real normal diagonal entries of variance \(1/b\). Independently, for every ordered triple use independent standard complex normals to form
\[
 T^0_{ijk}(c)=\sum_{\gamma:i\to k,\ \gamma':j\to k}
     \sqrt{\pi_\gamma\pi_{\gamma'}}\,g'_{ijk\gamma\gamma'}
                      \zeta^{-h_\gamma(c)-h_{\gamma'}(c)} .
\]
Use the symmetrization \(T\) of this trilinear form, so diagonal evaluations are unchanged. All labelings use the same raw variables. At any fixed labeling the matrix is normalized GUE and the unsymmetrized tensor has iid standard complex entries independent of it. A gradient sends \(A\) to \(D_r A D_r^*\), \(D_r=\operatorname{diag}(\zeta^{r_i})\), and \(T'[D_rx,D_ry,D_rz]=T[x,y,z]\) since \(2r_k=-r_k\) modulo three.

For top unit eigenvector \(v\), let \(H=T[v,v,v]\) and
\[
                        F=(\overline H/|H|)v^{\otimes3}.
\]
This is independent of the phase of \(v\), transforms by \(D_r^{\otimes3}\), and specifies the top vector rotated to make \(H\) positive, up to a cube root. We need only nonzero \(H\) and simple top eigenvalue, simultaneous almost surely over the finite family.

### 6.2. A weighted Haar estimate

For any one of our profiles \(p\) put \(D_p=\operatorname{diag}(\sqrt{p_i})\) (distinct from the phase notation \(D_r\) above). If \(U_0\) is Haar unitary in dimension \(b\), \(1\le r\le3\), and \(Y\) a fixed symmetric complex \(r\)-tensor, then for any fixed \(A_0>0\), with failure at most \(b^{-A_0}\),
\[
 \|(\bigotimes_{j=1}^r D_{p_j}) U_0^{\otimes r}Y\|_2
           \le C_{A_0}(L/b)^{r/2}\|Y\|_2 .                     \tag{11}
\]
All tensor norms are Euclidean. We give details because the same unitary in all slots creates correlations.

First for \(G\) with iid standard complex entries divided by \(\sqrt b\), and a fixed vector \(y\), \(b\|D_p Gy\|^2/\|y\|^2\) for nonzero \(y\) has the law of \(\sum p_i E_i\) for independent mean-one exponentials, by polar integration. Its moment generating function at a small fixed \(t>0\) is at most \(\exp(2t\sum p_i)\) by \(-\ln(1-tp_i)\le2tp_i\). For \(q=\lceil L\rceil\), using \(x^q\le q!t^{-q}e^{tx}\) gives \(L^{2q}\) norm of \(\|D_p Gy\|\) at most \(C\sqrt{L/b}\|y\|\). This includes vector-valued columns by the triangle inequality in \(L^q\) on the sum of squared column norms. Applying this conditionally in successive slots proves the moment estimate for independent matrices \(G_j\). To repeat one Gaussian matrix, condition on \(G=r^{-1/2}\sum G_j\). The residuals \(G_j-G/\sqrt r\) are jointly circular centered Gaussian independent of \(G\), by orthogonal decomposition in the copy index. Every nonconstant homogeneous holomorphic product of residual entries has mean zero by common phase rotation. Thus the conditional expectation of \(\bigotimes G_j\) is \(r^{-r/2}G^{\otimes r}\). Jensen costs only a constant.

Finally write \(G=U_0 R\) in polar form. It is invertible almost surely by the determinant polynomial. Its left and right unitary invariance give a uniform \(U_0\) independent of \(R\), with \(R\)'s law invariant by conjugation. For clarity, the polar unitary has both invariances, and multiplying by an independent copy on the left makes the unitary conditionally uniform without changing the joint law. On symmetric tensors \(\mathbb E R^{\otimes r}\) is a scalar \(\gamma I\). Indeed commutation with diagonal phases makes \(e_1^{\otimes r}\) an eigenvector, unitary conjugation gives the same eigenvalue for every pure power, and pure powers span by expanding in scalar indeterminates. Moreover \(\gamma=\mathbb E R_{11}^r\ge(\mathbb E\operatorname{tr}R/b)^r\ge c_r>0\). To check the last bound, \(\operatorname{tr}R^2\) has mean \(b\) and variance 1, and \(\mathbb E\operatorname{tr}R^4=2b\) by summing squared inner products of columns (distinct pairs have expectation \(1/b\), identical ones \(1+1/b\)). With probability bounded below \(\operatorname{tr}R^2\ge b/2,\ \operatorname{tr}R^4\le8b\). Hölder gives \((\operatorname{tr}R^2)^3\le(\operatorname{tr}R)^2\operatorname{tr}R^4\). Jensen conditional on \(U_0\) now transfers the moment bound to \(U_0^{\otimes r}\) at cost \(1/\gamma\). Markov at a sufficiently large constant multiple proves (11). The same proof works for \(\overline U_0\). For a uniform unit direction off a single coordinate the \(r=1\) estimate works with that coordinate deleted, dimension \(b-1\) and unchanged profile bounds.

### 6.3. Typical endpoints

Let \(\eta=b^{-2/3}\), \(\lambda=\lambda_1>\lambda_2\ge\cdots\), with orthonormal eigenvectors \(v_j,\ v=v_1\). With probability at least \(0.98\) we may impose all conditions below at a fixed labeling, for sufficiently small fixed \(a_0>0\) and large fixed constants. Put
\[
 G_s=\sum_{j>1}v_jv_j^*/(\lambda+s-\lambda_j),\quad
 |s|\le a_0\eta,\qquad G_{s,i}=G_s e_i .
\]
* \(|\lambda-2|\le C\eta,\ \lambda-\lambda_2\ge4a_0\eta,\ \sum_{j>1}(\lambda-\lambda_j)^{-2}\le C b^{4/3}\).
* \(|H|\ge a_0\). For every profile and eigenvector \(\sum_i p_i |v_j(i)|^2\le CL/b\). At most \(b/1000\) indices fail the regularity conditions
\[
  a_0/\sqrt b\le |v_i^{\rm top}|\le C_1/\sqrt b,\qquad
                  \|G_{0,i}\|\le C_1 b^{1/6},                 \tag{12}
\]
where \(v_i^{\rm top}\) denotes the \(i\)-th entry of \(v\).
* For every regular \(i\), every profile and every such real \(s\),
\[
              \sum_{j\ne i}p_j |(G_s)_{ij}|^2
                            \le C b^{1/3} L/b .                \tag{13}
\]
* For each \(r=1,2,3\) and any \(r\) profiles, uniformly in \(s\),
\[
 \sum_{i_1,\ldots,i_r}\prod_{\alpha=1}^r p_{\alpha}(i_\alpha)
  |T[G_{s,i_1},\ldots,G_{s,i_r},v^{\,3-r}]|^2
                       \le C (b^{4/3} L/b)^r .                \tag{14}
\]
Repeated arguments are indicated by exponents here.

We justify the spectral input explicitly. The density is proportional to \(\exp(-b\,\operatorname{tr}A^2/2)\). Repeated spectra have measure zero by the discriminant. Differentiating diagonalization gives the eigenvalue differentials on the diagonal and \((\lambda_j-\lambda_i)K_{ij}\) off it for skew Hermitian \(K\) modulo diagonal phases. The complex entries contribute the squared Vandermonde, with angular measure independent of eigenvalues by invariance. Hence \(\sqrt b\,\lambda_j\) have law (1.1) of [Ramírez, Rider and Virág v4, Theorem 1.1 and Proposition 3.5](https://arxiv.org/pdf/math/0607331v4) at parameter \(2\). We use only the case of this Hermite ensemble with fixed \(k=2\), in which the two ordered values \(b^{1/6}(2\sqrt b-\sqrt b\,\lambda_j)\) converge jointly in distribution to finite, almost surely distinct limits. Thus the location and first gap conditions have probability arbitrarily close to one with fixed constants.

For the inverse-square sum set \(z=2+i\eta,\ f(x)=(x-z)^{-1},\ u=b^{-1}\sum f(\lambda_j),\ \mu=\mathbb E u\). Integration by parts in the unordered density gives \(\mathbb E u^2+z\mu+1=0\), since \(f'=-f^2,\ xf=1+zf\) and each pair contributes \(2(f(x)-f(y))/(x-y)=-2f(x)f(y)\). Gaussian decay removes boundary terms. The variance satisfies \(\mathbb E|u-\mu|^2\le\operatorname{Im}\mu/(b\eta)\). Indeed orthonormalize monomials through degree \(b-1\) in weight \(e^{-bx^2/2}\,dx\) and multiply by \(e^{-bx^2/4}\) to obtain real \(\phi_i\). The density is \(\det(\phi_i(x_j))^2/b!\) by the Vandermonde formula and orthogonality. Writing \(K(x,y)=\sum\phi_i(x)\phi_i(y)\), the one-point and ordered distinct two-point sum densities are \(K(x,x)\) and \(K(x,x)K(y,y)-K(x,y)^2\). Expanding both determinants forces matching indices at integrated coordinates, leaving identity and interchange on two free coordinates. Thus the variance of \(\sum f\) is \(\int |f|^2 K(x,x)\,dx-\sum_{ij}|\int f\phi_i\phi_j|^2\), proving the claim. It follows that
\[
 |\mu+z/2|^2\le 2\eta+b^{-1/3}|\mu+z/2|.
\]
So \(\operatorname{Im}\mu=O(b^{-1/3})\), giving \(\mathbb E\sum|\lambda_j-z|^{-2}=O(b^{4/3})\). Markov, the location bound and the first gap give the stated inverse-square sum since \(|\lambda_j-z|\le(\lambda-\lambda_j)+(C+1)\eta\) for \(j>1\).

Take independent uniform phases on the eigenvectors, making their frame Haar independent of the eigenvalues by unitary invariance. Apply (11) at \(r=1\) for all profiles and columns. The top vector is a standard complex Gaussian vector divided by its norm by rotational invariance. The squared norm lies between \(b/2\) and \(2b\) with probability tending to one by variance. Hence the expected fraction below \(a_0/\sqrt b\) is at most \(2a_0^2+o(1)\), so Markov suffices. The large-entry and large-column exceptions in (12) are bounded by the sums \(1\) and \(\|G_0\|_F^2\le C b^{4/3}\), choosing \(C_1\) large. For regular \(i\), \(\|G_{s,i}\|\le 2C_1 b^{1/6}\) by the gap. Before imposing other typicality conditions, the column off axis \(i\) is rotation invariant there at each fixed offset by conjugation fixing that axis. Applying (11) to its direction gives (13), since \(G_s\) is Hermitian. A zero column requires no direction estimate.

In the random eigenbasis the unsymmetrized tensor still has iid standard complex entries independent of the frame and spectrum, by unitary invariance on the tensor space. Thus \(H\) is standard complex normal. Before applying the frame, the tensor in (14) has coefficients given by the symmetrized tensor in that basis with last \(3-r\) indices 1 and first \(r\) indices \(j>1\), divided by their respective gaps shifted by \(s\), and zero elsewhere. At \(s=0\) its expected squared norm conditional on the spectrum is at most \((\sum_{j>1}(\lambda-\lambda_j)^{-2})^r\) by convexity. Markov and the gap bound give norm \(\le C b^{2r/3}\) simultaneously for all \(s\), since the denominators change by bounded ratios. The coefficient array is symmetric in those \(r\) slots. Returning to the column indices applies \(\overline U_0^{\otimes r}\) for the eigenframe \(U_0\), so (11) proves (14) at each fixed offset.

For both uniform estimates use a deterministic mesh of offsets of spacing at most \(b^{-20}\) with \(O(b^{20}+1)\) points and (11) with \(A_0=40\). There are \(O(b^3)\) profile tuples and at most \(b\) rows in the other estimate. Interpolation follows from \(\|G_s\|\le C b^{2/3},\ \|G_s'\|\le C b^{4/3}\), bounded profile maxima and \(\|T\|_F\le b^2\) except with probability \(O(1/b)\) by the second moment. For instance the derivative of the weighted tensor has norm at most \(C b^2 b^{4/3}(b^{2/3})^2\). Taking the fixed probability losses each below \(1/1000\) by successive choices establishes the claimed event. It is gradient invariant since each column transforms by \(D_r\) up to a scalar phase, as does the top line.

### 6.4. Two typical endpoints on an edit mask

Fix a set of \(d_0\) edited edges, \(1\le d_0\le2D\), and in the raw Gaussian coordinates mask every term with a walk touching that set. Write
\[
 P_i=\sum_{a\ {\rm edited}}p_a(i),\qquad
 W_i=P_i+d_0 L/b,\qquad X=\sqrt{d_0 L}\, b^{-1/3}.
\]
Thus \(\sum W_i=O(d_0L)\). Consider **arbitrary** two typical arrays on one fiber of unchanged raw coordinates, using the same linear summation of raw variables. Let \(\Delta\) be their Euclidean distance in independent standard real normal coordinates on the mask. Use \(E=A'-A\), \(w\) for the new top vector aligned so \(\alpha=v^*w\in[0,1]\), and \(\lambda+s\) for its eigenvalue. The variance fractions masked in an entry are at most \(P_i+P_j\) for the matrix, \(P_i+P_j+2P_k\) for the raw tensor, by the walk bound. Cauchy–Schwarz on the raw coordinates gives
\[
 |\lambda'-\lambda|\le C\Delta \sqrt{d_0L}/b,\qquad
 \sum_i |(Ew)_i|^2/W_i \le C\Delta^2/b .                     \tag{15}
\]
For the first inequality test both Rayleigh quotients at the opposite top vector. For either unit vector \(y=v,w\) the squared coefficient norm of \(y^*Ey\) is bounded by \(C b^{-1}\sum_{ij}(P_i+P_j)|y_i y_j|^2\le C d_0 L/b^2\) using the profile estimate. For the second, the squared row coefficient norm is at most \(C b^{-1}\sum_j(P_i+P_j)|w_j|^2\le C W_i/b\). Sum the squared raw distances by rows, charging each independent entry at most twice. Likewise
\[
            |(T'-T)[w,w,w]|\le C\Delta\sqrt{d_0L/b}.           \tag{16}
\]
The tensor can be used unsymmetrized here.

Write \(x=X\Delta\). For \(x\) below a sufficiently small constant, (15) puts \(s\) in the stated resolvent interval since \(\Delta\sqrt{d_0L}/b=x\eta\). The exact eigenvector equation on the orthogonal complement of \(v\) yields
\[
                  w=\alpha v+G_s Ew.
\]
With \(z=Ew\), Cauchy–Schwarz and the eigenvector profile bounds give
\[
 \|G_sz\|\le C(\Delta/\sqrt b)
      \left(\sum_i W_i\|G_{s,i}\|^2\right)^{1/2}
 \le C(\Delta/\sqrt b)(d_0 L b^{1/3})^{1/2}=Cx .
\]
Indeed sum the weighted squared coordinates for each eigenvector times its squared inverse gap. Thus \(1-\alpha\le C x^2\). Expanding \(W\) as the sum of at most \(2d_0\) profiles with multiplicity, (14) and weighted Cauchy–Schwarz in all \(r\) indices yield
\[
 |T[(G_sz)^r,v^{\,3-r}]|
       \le C(\Delta/\sqrt b)^r(d_0 L b^{1/3})^{r/2}=C x^r .    \tag{17}
\]
Consequently \(|T'[w,w,w]-\alpha^3 H|\le Cx\) by (16). Compare the **normalized phases** of these scalars, at cost \(O(x)\) since \(\alpha\ge1/2\) and \(|H|\ge a_0\). This avoids any upper bound on \(|H|\).

For an index regular at both endpoints, (13) off the diagonal and the column norm bound on the diagonal give
\[
 |w_i-v_i^{\rm top}|
 \le C\big[x^2/\sqrt b+(\Delta/\sqrt b)
               (b^{1/3}(d_0 L/b+W_i))^{1/2}\big]
 \le C\Delta(X/\sqrt b+b^{-1/3}\sqrt{W_i}).
\]
Thus on the subset where \(i,j,k\) are regular, each real component of \(F_{ijk}\) has pairwise Lipschitz bound
\[
 l_{ijk}=C\left[X b^{-3/2}
       + b^{-4/3}(\sqrt{W_i}+\sqrt{W_j}+\sqrt{W_k})\right],
        \qquad \sum_{ijk}l_{ijk}^2\le C X^2 .                  \tag{18}
\]
Expand the triple product one coordinate at a time, using (12) on the other factors. If \(x\) exceeds the small constant, the first term already suffices by (12) at both ends. In particular no assumptions are made along the joining segment. The domain restriction in (18) depends on the coordinate triple.

### 6.5. Concentration, restriction to common coordinates and rounding

For a real \(l_0\)-Lipschitz function of standard Gaussians, \(l_0>0\), the tail beyond \(l_0 u\) from the mean is at most \(2e^{-2u^2/\pi^2}\). Indeed for independent Gaussian vectors \(X_0,Y_0\) interpolate by \(X_0\cos t+Y_0\sin t\) from 0 to \(\pi/2\). Its derivative is an independent standard Gaussian at each fixed time relative to its position. Jensen bounds the centered exponential moment first by that of the independent difference, then by the average exponential of the directional derivatives times \(\pi/2\). Conditioning at each time gives \(\exp(\pi^2 l_0^2 s^2/8)\) at parameter \(s\). Optimize exponential Markov and use both signs. Convolution at arbitrarily small Gaussian scale justifies this proof for nonsmooth functions by uniform approximation in each fixed dimension, preserving the Lipschitz bound.

Fix a start \(c\) and one edit \(z\) with the specified support. Absorb the start phases into the raw complex coordinates. Conditional on the unchanged coordinates the two masked inputs have the same standard Gaussian marginal, being related by fixed planar rotations. For each real component extend the function from the typical subset of this fiber where its three indices are regular, by the infimum of \(f(y)+l_{ijk}\|x-y\|\) over that subset, or zero if empty. The triangle inequality gives agreement and the same Lipschitz bound. **One** extension works for both marginals. Thus the probability that both endpoints are in this domain but the component differs by more than \(2l_{ijk}u\) is at most \(4e^{-2u^2/\pi^2}\), by comparison with the common mean. Only the measurable endpoint event is integrated over the other coordinates.

Take \(u=C_2\sqrt{DL}\) and union over the \(2b^3\) components and at most \((1+3m)^{2D}\) edits, with \(C_2\) large. With probability \(1-o(1)\), whenever both endpoints are typical and \(J\) is their common regular index set,
\[
       \|(F(c+z)-F(c))|_{J^3}\|_2
           \le C X\sqrt{DL}\le C D L b^{-1/3}\le C c_* .       \tag{19}
\]
A zero edit needs no estimate. No union bound over individual typicality failures was used. The surviving set has size \(\ge(1-2/1000)b\). Each top vector restricted to \(J\) has norm at least \(a_0\sqrt{1-2/1000}\). Orient each full vector to have positive tensor value and normalize the restrictions to unit vectors \(v',w'\). Normalizing the two restricted tensors in (19) costs a fixed factor, since their norms are the cubes of these lower-bounded norms. Choose a cube root multiplying \(w'\) so that \(\langle v',w'\rangle=re^{i\theta}\) has \(|\theta|\le\pi/3\) (any choice if zero). Then
\[
 \|v'-w'\|^2=2(1-r\cos\theta)\le 2(1-r^3\cos(3\theta))
            =\|v'^{\otimes3}-w'^{\otimes3}\|^2 ,
\]
using \(\cos\theta\ge0,\ \cos(3\theta)\le\cos\theta\).

Round the phases of oriented full vectors after independent uniform rotations per vertex shared by all labelings to the nearest cube root, recording exponents modulo global constants. There are almost surely no zeros or ties in the finite family. This is equivariant by the transformation of \(F\). For a fixed typical start the expected fraction within \(\tau\) of a boundary is at most \(3\tau/\pi\). Choose fixed \(\tau>0\) so that except with probability \(0.01\) there are at most \(b/1000\) such indices, by Markov. Normalization on \(J\) does not change phases. After the single common cube rotation a remaining changed index in \(J\) costs at least \(a_0\sin(\tau)/\sqrt b\) in the distance of normalized vectors, by distance to the sector boundary. By (19) a sufficiently small \(c_*\) allows at most \(b/1000\) such changes. Adding the omitted indices gives fewer than \(b/20\) changes simultaneously for every typical endpoint within \(2D\).

The probability of success for any fixed start is at least \(0.98-0.01-o(1)\). Averaging fixes the arrays and rotations with more than half of all starts typical and successful. For every labeling choose a nearest typical labeling in edge distance, choosing itself if typical. Make the choice once per gradient orbit and translate, which is well defined since the translating edge gradient is unique and preserves distance and typicality. Define \(s\) using the chosen labeling's rounded potential. For a successful start and every edit of size \(\le D\) the chosen typical endpoint is within \(2D\) of the start, since the start itself was eligible. This proves (9) and (10), as the classes have equal size.

The residual power loss in this argument is visible in (17)–(19). The inverse-square trace \(O(b^{4/3})\) produces \(X=\sqrt{d_0L}\,b^{-1/3}\), and the simultaneous edit bound still costs \(\sqrt{DL}\). The weighted estimates remove three logarithms from the earlier radius calculation. They do not replace the soft-edge power.

## 7. A ceiling for transport on the edge cube

There is a separate obstruction, independent of eigenvalues. Put any nonzero finite-dimensional fibers over the classes \(\Omega\), with invertible maps \(X_e\) carrying each fiber to the next one by \(+\delta_e\). Suppose that from every good start all positive words of length at most \(D\) with the same net shift in \(\mathbb F_3^m\) give the same transport, and the positive word for each star (replace minus by two plus steps) acts by \(\omega^{\beta_v}\). If the good classes have density \(\gamma>0\), then
\[
          D\ \le\ 2k+2+
     2\left\lceil\sqrt{2m\ln(1/\gamma)}+
                   \sqrt{2m\ln(2(10m^2+3m+1))}\right\rceil .  \tag{20}
\]
Here \(k\) is the maximum graph degree, and the fibers and maps are over \(\mathbb F_4\). In particular this applies to every equivariant potential satisfying (9) with \(D\ge k\), by the telescoping proof of §5, which in fact works by support. The ceiling also applies to non-scalar invertible transports obeying these local identities.

To see this, lift the good set to the full uniform ternary cube and let \(f\) be Hamming distance to it. The successive conditional expectations on exposing coordinates form a martingale with increments of absolute value at most one, by coupling the remaining coordinates identically. For a conditionally centered increment in \([-1,1]\), convexity bounds its conditional exponential moment by \(\cosh t\le e^{t^2/2}\) by series. Multiplication and exponential Markov give either one-sided tail at distance \(u\) bounded by \(e^{-u^2/(2m)}\). Since \(\Pr(f=0)=\gamma\), the mean is at most \(\sqrt{2m\ln(1/\gamma)}\). Thus the ceiling integer \(r\) inside (20) suffices to put any **fixed** list of at most \(10m^2+3m+1\) cube points simultaneously within \(r\) of good starts after some common translation. Each translated point is uniform under a uniform translation and the union bound costs at most \(1/2\).

Concatenate the positive star words in vertex order, of total length \(3m\) since each edge appears three times. Sort the letters by adjacent swaps, using at most \(\binom{3m}2\) swaps. Erase the \(m\) consecutive triples in sorted order. Record the prefix shift at each original star start, at each swap position at its own stage, and at each triple erasure. This list fits the bound since \(b\le m+1\). Translate as above. From a good point to each recorded point use a positive word of length \(\le2r\). If \(D\ge 2r+2k+2\), append the two words for a swap or a triple and its empty alternative. Equality of transport follows there by cancellation of the invertible prefix map. For a star at a recorded point, compare prefix-then-star with star-then-prefix from the good point. Again cancel the prefix, now obtaining the prescribed scalar at the recorded point. The original concatenation therefore acts by \(\omega^{\sum\beta_v}\ne1\) on the translated starting fiber. Every swap and erasure preserves this map, while the empty word acts by identity. This contradiction proves (20). Arbitrary local evaluations on a general subspace need not have such fibers or invertible prefixes.

### 7.1. Paying for a sparse set by dimension growth

Here is a stronger limitation of the scalar construction. Suppose the maps \(X_e\) are invertible scalar shifts on \(\Omega\) as in §5 and use exactly the three Fourier maps \(T_{e,j}\) there. Let \(U\) be **any** nonzero subspace on which they give a local evaluation through \(D\). It need not be a coordinate space. For absolute \(C,c>0\),
\[
 D\ge C(k+\sqrt{m\ln(2m)})\quad\Longrightarrow\quad
 \ln\frac{\dim\mathcal M_a U}{\dim U}
            \ \ge\ c\,\min(a,D)\,D/m\qquad(a\ge1).             \tag{21}
\]
In particular constant growth through a fixed fraction of the radius also forces \(D=O(k+\sqrt{m\ln(2m)})\). At linear radius and bounded degree the exponential dependence on \(a\le D\) in §5 is unavoidable for this model.

First, the support of \(U\) consists of good starts in the **transport** sense of §7. Fourier inversion gives \(I,X_e,X_e^2\) as linear combinations of the \(T_{e,j}\) everywhere, without any cubic relation. On \(U\) the \(T_{e,j}\) are idempotent and pairwise orthogonal through the budget, using the pairwise exclusions, and sum to \(I\) everywhere. Thus \(X_e^3=I\) on \(U\) and commuting and reducing words of length at most \(D\) is valid there. More explicitly, reorder first and reduce a triple at the far right using its local identity, iterating on shorter words. For each star expand its word using the Fourier linear combinations for the powers 1 and 2. Tuple projectors of wrong charge vanish there, and the sum of all the projectors is identity, so the required scalar is obtained. Two words of equal net shift have the same underlying permutation, as do a star and identity on the quotient. Hence equality on \(U\) forces equality separately at every supported coordinate, since contributions from distinct coordinates land at distinct coordinates. This proves the support assertion.

Write \(A_j\) for the Hamming \(j\)-neighborhood of any nonempty subset of that support, lifted to the ternary cube. Every point of \(A_j\) satisfies the transport identities through \(D-2j\) when \(D-2j\ge2k\), by prepending a word of length \(\le2j\) and cancelling as in §7. By (20), for \(0\le j\le D/4\) the uniform density \(p_j\) satisfies
\[
                        \ln(1/p_j)\ge c_1 D^2/m                \tag{22}
\]
when \(C\) is sufficiently large. In particular \(p_j\le1/2\).

We give the needed one-step isoperimetry. On the uniform ternary product, put \(J(x)=x(1-x)\sqrt{\ln(e/x)}\), \(J(0)=0\). For \(f\) taking values in \([0,1]\), put \(d_i f(x)=\max_{y:\,y_{-i}=x_{-i}} f(y)-f(x)\). Then for some numerical \(B\),
\[
 J(\mathbb E f)\le\mathbb E\sqrt{J(f)^2+B\sum_i (d_i f)^2}.    \tag{23}
\]
For one coordinate let \(u\) be the minimum and \(r>0\) the range (constants give equality). Write \(s(x)=\sqrt{\ln(e/x)}\). For any \(u>0\), the gap \(J(\mathbb E f)-\mathbb E J(f)\) is at most \(C_2 r^2/(u s(u))\) by Taylor's theorem. Indeed \(x s(x)\) is increasing and
\[
 J''(x)=-2s(x)+(3x-1)/(2xs(x))-(1-x)/(4x s(x)^3)
\]
has modulus at most \(4/(xs(x))\) since \(xs(x)^2\le1\). If \(u<r\), put \(v=u+r\). Subtract the linear minorant \(x(1-v)s(v)\) on \([0,v]\). The remainder is at most \(v^2s(v)+x\sqrt{\ln(v/x)}\le2v\le4r\), by continuity at zero and \(t\sqrt{\ln(1/t)}\le1\). In either case the extra contribution at a minimum alone suffices for large \(B\). Indeed it is at least
\[
 \tfrac13(\sqrt{J(u)^2+B r^2}-J(u))
       \ \ge\ \frac{B r^2}{3(2u s(u)+\sqrt B r)}
\]
with \(u s(u)=0\) at zero. For \(0<u<r\) use the smaller of \(4r\) and \(C_2 r^2/(u s(u))\). Splitting at \(u s(u)=\sqrt B r\) proves the one-coordinate inequality, since in the case \(u\ge r\) the Taylor bound is already \(O(r)\).

For induction apply this one-coordinate inequality to the means of the slices in the remaining coordinates. Bound the \(J\) of each slice mean by induction, and the one-coordinate difference of means by the mean of the corresponding one-coordinate differences, by taking the maximum inside. The triangle inequality for the Euclidean norm of the two components gives (23). Applying it to a set indicator of density \(p\), only the outer one-neighborhood contributes to the right, at most \(\sqrt{Bm}\) per point. Thus the density increases by at least \(J(p)/\sqrt{Bm}\) in one step. With (22) this gives a ratio at least \(1+c_3D/m\) per step up to \(\lfloor D/4\rfloor\). Taking logs loses only a constant since (22) and \(p_j\ge3^{-m}\) imply \(D=O(m)\). The same expansion ratio holds for the cardinalities of the sets of classes by equal fiber sizes.

Finally for any subspace \(Y\) define \(w_Y(x)\) as the probability that coordinate \(x\) raises the rank of the restricted coordinate functionals on \(Y\) in a uniformly random ordering of \(\Omega\). The sum of these weights is \(\dim Y\). They are monotone for inclusion of spaces, since independence from the preceding coordinates persists on a larger space. Invertible scalar shifts translate these weights exactly by permutation symmetry and nonzero rescaling. For \(t=\min(a,\lfloor D/4\rfloor)\), \(\mathcal M_a U\) contains the translated image of \(U\) for each shift supported on at most \(t\) edges, using one Fourier combination per nonzero edge value. Hence for every threshold \(\theta\in[0,1]\), the set where \(w_{\mathcal M_a U}>\theta\) contains the \(t\)-neighborhood of \(\{w_U>\theta\}\). The latter set before enlargement is contained in the support. Integrating the cardinality inequality over \(\theta\) proves (21), including arbitrary mixtures of basis vectors. This argument concerns scalar shifts. Equation (20) already covers full good fibers of higher rank.

## 8. Matching the two depth orders on the same CNFs

**Theorem 5.** There are polynomial written-size refutations of these formulas in the same calculus with bounded fan-in and \(O(\ln n)\) depth. If only distinct OR subformulas are charged, there are refutations with \(M=n^{O(1)}\) and \(h\le(1+o(1))\ln n/\ln\ln n\). Thus the two polynomial-budget depth orders are sharp. In particular this family itself admits short logarithmic-depth proofs.

Here is a syntactic construction. We first justify a local truth-table argument with large substituted formulas. Suppose templates in \(r\) atoms, of total tree size \(T\) and OR depth at most \(u\), express a Boolean implication from a list of premises to one conclusion. Substitute arbitrary formulas of OR depth at most \(v\) for the atoms. Given the substituted premises as lines, we can derive the substituted conclusion in \(2^r\operatorname{poly}(T+r+1)\) lines of OR depth at most \(v+u+O(1)\). The number of new distinct ORs outside the substituted atoms obeys the same bound, and each line outside the atoms has polynomially many nodes in \(T+r+1\).

Indeed, fix an assignment to the atoms and let \(D'\) be the set of literals excluding it, one per atom. Use a flat disjunction of this context and a desired signed formula. Excluded middle and weakening give each assigned atom with its correct sign in context. Compute signed subformulas bottom up. For NOT use the already obtained negative literal when it suffices, or cut the positive literal \(A\) against \(\neg A\vee\neg\neg A\). For a true disjunction weaken from a true child by the sibling disjuncts and merge the children. For a false one unmerge its excluded middle into its children and its negation, and cut the children away with their negative literals. Empty OR works by the same unmerging. For a modular test compute both signed residue tests on successive prefixes. Start from the empty axioms. If the appended bit is false, its negative literal and the signed old test for residue \(j\) give the signed new test by two cuts with the appropriate clause of Xiao (2.2). If true use the positive bit and the old test for \(j-1\) with the other pair of clauses. All these prefixes use only existing children. Contexts may be restored by weakening after a cut if disjuncts coincide. Set contraction causes no problem in merging because the rule allows overlapping sets.

For each assignment either the signed conclusion is positive or some premise is negative. In the latter case cut against the given premise to obtain the excluding context, then weaken by the conclusion. Finally eliminate the atom assignments in pairs by cuts, obtaining the conclusion alone. This reasoning is performed on the templates and then substituted, since every displayed rule commutes with substitution, including contraction of repeated disjuncts. One may retain the singleton OR notation during substitution. The largest extra disjunction is a context and a list of siblings or a constant number of signed formulas. The only new modular tests are prefixes, so the stated bounds follow by counting the gates, their children and prefix lengths. If \(r,T\) and the template fan-ins are bounded, all added fan-ins are bounded. Ordinary depth including modular gates likewise increases by at most the ordinary template depth plus a constant.

Choose an integer \(f\ge\max(3,k)\), where \(k\) bounds vertex degrees. A trit is represented by three indicators. Validity means exactly one is true, expressed by a fixed formula. Use the three literals \(x_{e,\sigma j}\) indexed by \(j\in\mathbb F_3\) for the incidence of sign \(\sigma\), so they encode its signed contribution. A padding zero uses an excluded middle and two copies of its negation. For \(f\) valid input triples, the output indicator for residue \(j\) is the odd-parity test of the list
\[
           \left(\bigwedge_{i=1}^f u_{i,t_i}\right)_
                    {t\in\mathbb F_3^f,\ \sum_i t_i=j}.
\]
Exactly one tuple is selected across all three outputs. This adds **one** OR layer by De Morgan, one modular layer and \(O(f3^f)\) nodes before substitution. The implication from input validities to output validity uses \(3f\) atoms and size \(\exp(O(f))\), so the preceding construction proves it in \(\exp(O(f))\) lines with constant extra OR depth. Its other uses below have the same bounds.

Take the least \(d\) with \(N=f^d\ge f\max(b,m)\), and use a complete ordered \(f\)-ary sum tree on \(N\) leaves. In one order put the incidences of each vertex together in one bottom block, padding by zeros. In another order put both incidences of each edge in one bottom block, also padding. Fill unused blocks with zeros. The two sequences are permutations of the same leaves. In both trees derive leaf validities from edge clauses or the padding tautology and derive validity at every internal node. In the vertex order the bottom block value is the vertex charge, by the local input clauses and the truth-table argument on the incident bits. In the edge order it is zero by opposite signs. Empty blocks give zero. Going up, derive the specified residue indicator of every node from its children's specified residues and validities by the same local argument. The two root indicators thus specify different values.

Pass between orders by at most \(N^2\) adjacent swaps, deriving validities for each intermediate tree. For each swap call the two original leaf triples \(U,V\). For every subtree position compare the old and new output triples \(A,B\) by the fixed predicate
\[
        \operatorname{val}(B)-\operatorname{val}(A)
           =\sigma(\operatorname{val}(V)-\operatorname{val}(U)) \pmod 3,
\]
where \(\sigma\) is the indicator that the first exchanged position is inside minus the indicator for the second. Express this by a constant-size disjunction over the allowed quadruples of residues, using conjunctions of selected indicators. Leaf comparisons follow from validities and the actual substitutions at the leaves. At an internal node the \(f\) comparisons imply the parent comparison because the signs sum to its sign and the group addition is exact on valid triples. Use as atoms the bits of the old and new child triples and the two exchanged leaves, taking their validities as premises. This is an implication on \(O(f)\) bits of template size \(\exp(O(f))\), even when some substitutions coincide. At the root the sign is zero. Propagate the original root residue along the swaps using the comparisons and validities, then derive the empty OR from the two incompatible indicators and final validity using the truth-table construction.

All newly written lines are local template instances over data subtrees of OR depth at most \(d+O(1)\). Previously derived comparisons and validities serve as lines and are never nested recursively into the data triples. Across the trees there are polynomially many node positions in \(N\), each contributing \(\exp(O(f))\) new distinct ORs, including the local derivations and modular prefixes. For fixed \(f\), each written data tree has size at most \((C f3^f)^{d+1}=n^{O(1)}\), and all fan-ins are bounded, proving the written-size assertion. For \(f=\max(k,3,\lceil\ln n\rceil)\), \(N=O(f^2n)\), so \(M\le N^{O(1)}\exp(O(f))=n^{O(1)}\) and \(h\le d+O(1)=(1+o(1))\ln n/\ln\ln n\). The expanded trees in this second construction need not have polynomial written size. Thus a stronger lower bound at polynomial \(M\) alone cannot force logarithmic OR depth even by changing the local evaluation.

## 9. Explicit graphs, interpretation and checks

Here is a direct construction to avoid an expander existence assumption. Set \(q=2^{16}\), \(a=q^2\). On \(\mathbb F_2^{64}\) of size \(a^2\), take the lexicographically first list of \(q\) generators, repetitions allowed, on which every nonconstant sign character satisfies \(|q^{-1}\sum_j\chi(g_j)|\le1/16\). For uniform independent generators these signs are fair. By the exponential moment used in §7 the two-sided union bound is \(2a^2e^{-q/512}<1\). Their symmetric Cayley walk \(H\) has mean-zero norm at most \(1/16\) by orthogonality of the sign characters (pair opposite signs). The finite search is a fixed constant.

Start with the uniform looped complete walk of degree \(a\) on \(a\) vertices, with ports paired by reversal. For a current walk \(G\), use the \(a^2\) ordered length-two port choices at each vertex. The permutation \(P\) reversing a two-step walk including its ports is an involution. On vertex-port pairs form the new walk \((I\otimes H)P(I\otimes H)\), with the two generator choices as ports, reversed on return. Degree remains \(a\) and size multiplies by \(a^2\). On port-constant vectors the compression of \(P\) is \(G^2\). For a mean-zero unit input the first small walk gives a port-constant part of norm at most one and an orthogonal part of norm at most \(1/16\). Thus if the previous mean-zero norm is at most \(1/2\) the new absolute quadratic form is at most \(1/4+2/16+1/256<1/2\), proving the induction by symmetry.

Take the bipartite double cover to remove loops. Its eigenvalues are \(\pm\lambda_i(G)\) by adding and subtracting the two sheets, so the second largest is at most \(1/2\). The quadratic form of identity minus the walk on a set indicator is its boundary divided by degree. Subtracting the mean proves expansion at least \(a/4\). Replace each vertex by a cycle of its \(a\) ports and connect the paired ports externally. This is simple cubic even with parallel base edges. For a cut of smaller side \(s\) and boundary \(j\), at most \(j/2\) cycles are partial. Rounding each to majority changes at most \(aj/2\) ports. For the smaller number \(u\) of cycles on the two rounded sides, \(au/4\le j+aj/2\) by base expansion, and \(s\le au+aj/2\) using that side before rounding. This proves constant expansion. All steps run in polynomial time in output size with fixed constants. Orient by enumeration and take a single unit charge.

**Interpretation.** Equation (1) excludes polynomial written size at sublogarithmic OR depth, including unbounded parity and OR fan-in. With \(S\le n^K\) the constant in the logarithmic lower bound can depend on \(K\). It does not exclude all \(O(\log n)\)-depth polynomial-size proofs. When only \(M\) is charged, telescoping the ratios of the unfolded sizes in (7) does not guarantee polynomial \(s\) from polynomial \(M\). By §8, the first inequality of (1) gives the correct order \(\ln n/\ln\ln n\) for polynomial \(M\). For bounded fan-in the unconditional path-product obstruction is linear in the number of variables, and §8 gives polynomial-size proofs at sufficiently large logarithmic depth. These are syntactic results. Semantic binary inference can conjoin input clauses and infer false. No unrestricted \(\mathbf{NC}^1\)-Frege or Frege lower bound, extended resolution bound, or complexity-class separation follows here.

**Verification.** The adjacent probe checks finite identities independently of the asymptotic estimates. The rank tests use non-invariant spaces of dimensions 42 and 57, unequal banks and different laws, and include the fixed-pair counterexample. An 80-level dependency graph exercises both cases of the cap in §3.2. The chained test builds four definitions in order and checks the free cube as well as the surviving slices. A separate semantic contrast derives 32 local units by branching on the actual bits of \(K_4\), checking every line on all \(2^{18}\) Boolean assignments. For the units it uses the degree-two split of Seam 44Q §6.1, with no assumption of valid trits at the leaves. The sum-tree check tests 41 adjacent swaps on the 729 valid assignments. On \(K_6\) it checks local shift telescoping, star-projector annihilation and an actual failed global commutation. Other checks cover rank increments under shifts, rational walk bridges, a shifted resolvent identity and weighted tensor contractions. The probe uses integer bitsets, rational arithmetic and explicit finite-field and Eisenstein arithmetic. The asymptotic estimates rely on the proofs above. Run from the repository root

```sh
p=rhofloor/sketches/blueprints/seam_45q_pushing_44q_past_n1over3_toward_nc1_frege/probe_seam45q.py
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B "$p")
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -O -W error -B "$p")
```
