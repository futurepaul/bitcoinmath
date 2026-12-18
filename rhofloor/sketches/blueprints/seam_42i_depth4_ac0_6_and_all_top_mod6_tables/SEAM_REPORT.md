# Seam 42I · Depth four, gate polarity and the 18 exceptional tables

Stage 1, 17 December 2026. [Exact probe](probe_seam42i.py). All logs are binary except \(\ln\). We write products of matrices for **entrywise** products unless otherwise specified.

## Results

On \(2m\) fair independent bits let
\[
 W(x,y)=\sum_{i=1}^m x_i y_i\bmod5,\qquad F_D=[W\in D],
 \qquad \varnothing\ne D\subsetneq\mathbb F_5,\quad \alpha=|D|/5 .
\]
Five running states suffice on the pairs. In particular the zero test is in P.

1. **Unrestricted depth four for two gate conventions.** In
   \[
     \mathrm{AND}\circ \mathrm{MOD}_6^{=}\circ\mathrm{AND}\circ\mathrm{MOD}_6^{\rm any}
     \quad\text{and}\quad
     \mathrm{OR}\circ\mathrm{MOD}_6^{\ne}\circ\mathrm{AND}\circ\mathrm{MOD}_6^{\rm any}
   \]
   exact computation needs \(s=2^{\Omega(\sqrt m)}\) distinct ANDs **in the inner AND layer alone**. Both modular layers and every fan-in can be arbitrarily large. There are no bank, rank, wire, or width hypotheses. The same holds below uniform error \(\min(\alpha/2,1-\alpha)\) for AND and \(\min(\alpha,(1-\alpha)/2)\) for OR by any fixed positive gap. For \(D=\{0\}\) the cutoffs are \(1/10\) and \(1/5\). This allows any CRT rectangles in place of equalities, and complements of rectangles in place of inequalities, respectively. The polarity matters. In particular the OR assertion does **not** give unrestricted OR of zero tests.
2. **A sharp criterion for the inference from the two marginals.** Form the full two-input Boolean table of the outer layers, including all their weights, on independently varying virtual vectors in \(\mathbb F_2^s,\mathbb F_3^s\). Suppose the accepting rows form a chain by inclusion. With \(t\) distinct rows, \(a\) nonempty and \(b\) nonfull among them, a nonconstant table gives
   \[
      \mathrm{err}\ \ge\
      \min\{(1-\alpha)/a,\ \alpha/b\}
        (1-O(t B)),\qquad B=\frac{\log(2m(s+1))}{\sqrt m}.        \tag{1}
   \]
   Thus \(t\log(2m(s+1))=\Omega(\sqrt m)\) for exact computation. This includes arbitrarily many successful zero tests in certain ORs as well as mixed polarities with one nested exception. The constant in front of \(1-O(tB)\) is optimal from identical marginal laws. Every nonchain table admits a perfect coupling with identical marginals. Here CRT refers to the Chinese remainder identification of a residue with its pair modulo two and three.
3. **All top tables and arbitrary polarities.** Even arbitrary Boolean processing of the \(s\) inner ANDs needs \(s=\Omega(m)\) below error \(\min(\alpha,1-\alpha)\) by a fixed gap, by an elementary argument in Loop 2. For exact AND or OR with arbitrary modular children, Loop 4 proves an additional tradeoff. If there are \(h>0\) mixed children, for **each** prime some mixed child must use a number \(k\) of terms in that projection satisfying \((1+k)\log(2+h)\log^2(2m(s+1))=\Omega(m)\). If \(h=0\) the grouped bound applies. All 18 nonchain single-gate tables can implement XOR of a binary and a ternary projection with at most quadratic overhead. A converse holds exactly for six and up to controlled average error for the other twelve. We prove a joint constraint on five restrictions. Even given the IP residue, every four of the five binary shares have to look uniform to any side test cheap over both fields. A joint distribution passes this test. We also prove exponential rank requirements in the opposite characteristic. No superpolynomial lower bound for these 18 unrestricted cases, OR of zero tests, or AND of nonzero tests follows here.
4. **Moving the AND to the bottom.** There is an explicit addressed IP function in P on \(N\) bits requiring \(\Omega(N^2/\log N)\) total gates in
   \(\mathrm{MOD}_6^{\rm nested}\circ\mathrm{AND}\circ\mathrm{MOD}_6^{=}\circ\mathrm{AND}\),
   and \(\Omega(N^2/\log^2 N)\) with arbitrary internal residue tables. With a single prime projection at the top and internal equalities the bound is \(\Omega(N^2)\). All these are exact bounds with unrestricted fan-in. We exhibit a width-two family that defeats low-rank approximation across the parity-block restrictions. A superpolynomial bound for this gate order remains open here.

The rigidity-based bounds use a mathematical preprint as an input, with **no complexity hypothesis**. As in 41I we have not independently verified the recent spectral existence theorem underlying it. These results are deductions using the cited version. No separation for unrestricted \(\mathrm{AC}^0[6]\) is claimed.

## Loop 1 · Identify which side of the gate can be grouped

A modular test reads an integer affine form modulo six and accepts a specified subset of residues. Constants, signs, literal complements, arbitrary integer weights and sharing are allowed. Coefficients reduce modulo six. The superscripts \(=\) and \(\ne\) mean one residue and its complement, with any shift. The AND/OR outputs are ordinary Boolean gates. There are no implicit free inversions changing the indicated accepting sets. A complemented bit entering a modular gate is absorbed into its affine form. A complement feeding an AND/OR counts by the resulting table. Empty conjunctions are true and empty disjunctions false. Lower layers can be bypassed by charging identity gates at the counted levels. Circuits are nonuniform. Average-error statements allow random circuits with the same resources and table hypotheses by fixing coins, with a common cutoff where applicable.

For the first order let
\[
 E_j=\bigwedge_i [L_{ji}(x,y)\bmod6\in A_{ji}],\quad 1\le j\le s,
 \qquad Z_g=c_g+\sum_j w_{gj}E_j\pmod6 .
\]
There is no limit on the number of \(i\)'s or \(g\)'s. Allow any \(A_{ji}\), including inequalities. Let \(u=(E_j\bmod2)_j,\ v=(E_j\bmod3)_j\). Evaluate the actual AND or OR of child tables on the two separately evaluated projected lists \(Z_g(u),Z_g(v)\) to define the virtual table \(T(u,v)\). The virtual domain is a device for proving upper bounds on rank. The actual inputs to that table are coupled.

For AND of zero tests, acceptance is precisely
\[
 [\,\forall g\ Z_g(u)=0\,]\ \land\ [\,\forall g\ Z_g(v)=0\,].
\]
This remains a rectangle for any rectangular children. OR of their complements gives its complement by De Morgan. The number of child gates disappears even from the rank estimate below. With successful zero tests under OR, the witnesses to the two projected ORs can have **different indices**. For example, residues \(4,3\) supply a binary zero and a ternary zero with no modular zero. The proposed regrouping would accept.

There is a second trap. Over \(\mathbb F_2\), a random linear form in the Boolean child outputs detects a nonempty OR with probability \(1/2\). Already a single child \(P(u)Q(v)\) requires the ternary test \(Q\) in that field. Randomizing the coefficients does not supply that rank bound. This is a genuine cost even for small circuits, as shown in Loop 5. We will use randomness only where the characteristic agrees, and in Loop 4 also test joint information.

### The sole rigidity input

For \(N_0=q^r,\ L=\log N_0\ge100,\ 1\le d\le\sqrt L/10\), a matrix of rank at most \(2^{d\sqrt L}\) over \(\overline{\mathbb F}_p\) differs from
\[
 H_q(u,v)=\theta^{u\cdot v},\qquad u,v\in\mathbb F_q^r
\]
on more than \(2^{-9d^2}N_0^2\) entries. Here \(q\) is prime, \(p\ne q\) is prime, and \(\theta\) has order \(q\). This is [Cao–Qi–Wang v1, Theorem 3.1 (5), pp. 9–10](https://arxiv.org/pdf/2612.21418v1#page=10), abbreviated CQW. The group order is a unit, the algebraic closure contains the roots, and testing unit vectors distinguishes all the characters. Scalar extension preserves rank by minors. We use \(q=5,\ p=2,3\) and only in a negative control also \(q=2,3,\ p=3,2\) respectively. We need no general two-by-two factor extension.

Here is a check on the numerical reduction, conditional on the [CQW rectangle rules, §2](https://arxiv.org/pdf/2612.21418v1#page=8). The log price of the tensor with coefficients \(M_{ij}\) on indices \((i,j,i,j)\) at a rectangle of height \(h\), width \(w\) is at most \(L(h+\sqrt{h^2+w^2})\), with equality for the character table. It is subadditive in the dimensions, with axis costs \(w\log\operatorname{rank}M\) and \(h\log|\operatorname{supp}M|\). At fixed dimensions the quantity \(2^{P_M(h,w)/(h+w)}\), where \(P_M\) is the log price, is subadditive under matrix addition, taking zero for the zero matrix. Put \(x=d/\sqrt L\le1/10\) and use \((1,2x)\). Subtract \(2L\) from all log prices. The target gains at least \(99d^2/50\) by rationalizing the square root. A putative rank part gains at most \(3d^2/2\) by splitting off \((0,x)\), using \(\sqrt{1+x^2}\le1+x^2/2\). An error part with the stated support gains at most \(-d^2/2\) by splitting off \((1/2,0)\). Dividing the sum rule by the target and using \(1+2x\le6/5\) would yield
\(1\le2^{-2/5}+2^{-31/15}<19/25+6/25=1\).
This check does not establish the geometric rules themselves.

### Common input law and a quantitative test

We record the reduction from 41I so that its use with many child gates and with side information is explicit. If \(C\) is Boolean of rank at most \(R\) over either field, on the independent fair input law
\[
 \Pr[C=1,W=j]=\Pr[C=1]/5+
           O\big(\log(2m(R+1))/\sqrt m\big).                     \tag{2}
\]
This also holds for a mixture with the same sample rank bound.

Use eight-bit masks in field order
\[
 X=(0,15,51,204,240),\qquad Y=(0,244,179,206,47).
\]
Their intersection counts have zero first row and column and remaining rows
\((1,2,3,4),(2,4,1,3),(3,1,4,2),(4,3,2,1)\), directly by counting set bits. Split into \(k=\lfloor m/8\rfloor\) blocks. A pair belongs to \(X\times Y\) with probability \(\lambda=25/2^{16}\). Draw these flags independently and let \(G\) be the event of at least \(r=\lfloor\lambda k/2\rfloor\) active flags. By variance \(\Pr[G^c]\le 4(1-\lambda)/(\lambda k)\). For large \(m\), \(r=\Theta(m)\) and \(\Pr[G]\ge1/2\).

For field inputs \(u,v\) of length \(r\), use the first \(r\) active blocks on \(G\), putting \(X_{u_i+\rho_i},Y_{v_i+\tau_i}\) there with independent uniform masks in \(\mathbb F_5\). Fill surplus active blocks by uniform code pairs, inactive ones by uniform pairs outside the code product, and leftovers fairly. This gives the fair law conditional on \(G\) for **every** field input. Each fixed coin string maps rows and columns separately and
\[
 W=u\cdot v+\sigma,\qquad
 \sigma=\sum_i(\tau_i u_i+\rho_i v_i+\rho_i\tau_i)+c             \tag{3}
\]
with \(c\) from unused positions. The indicator \([\sigma=j]\) has rank at most five by grouping the row offsets. The phase \(\theta^{-\sigma}\) has rank one. Thus a fixed approximation to \(\theta^W\) at uniform error \(\epsilon\) yields an approximation to \(H_5\) at error at most \(2\epsilon\) without raising rank. Multiply the pullback by \(\theta^{-\sigma}\) and fix coins by averaging. We will use this stronger phase transfer too.

For (2) put \(\nu_j=\Pr[C=1,W=j\mid G]\), \(\Delta=\max\nu_j-\min\nu_j\). Conditioning costs \(O(1/m)\), so assume \(\Delta\ge1/m\). The five means of \(C[\sigma=j]\) are \(\nu_{w+j}\) for \(w=u\cdot v\). Distinct translates differ in sup norm by at least \(\Delta/4\), since a nonzero shift cycles through all five positions. Use \(M=\lceil2^{20}/\Delta^2\rceil\) independent trials conditioned on \(G\). Variance and a union bound put all normalized counts within \(\Delta/12\) of their means except with probability at most \(180/(M\Delta^2)<1/512\). The nearest translate decodes \(w\) there. All five counts then lie between \(M(\min\nu-\Delta/12)\) and \(M(\max\nu+\Delta/12)\), rounded outward and clipped to \([0,M]\), an interval of \(D_0=O(1/\Delta)\) steps.

On \(D_0+1\) consecutive nonnegative integers the functions \(\binom zi,\ 0\le i\le D_0\), form an invertible evaluation matrix in either characteristic. At zero start it is unit triangular, and shifting the start right-multiplies by a unit triangular matrix by the binomial convolution. Use integer binomials before reduction. On a count of bits these are elementary symmetric functions of degree \(i\). Tensor the five interpolations to output the decoded \(\theta^w\) throughout the box with arbitrary tie breaking. Each event matrix has rank \(\le5R\) because products multiply rank bounds by expanding outer products. Sums add them. Expanding the degree-\(5D_0\) polynomial gives rank at most \((1+25MR)^{5D_0}\) by choosing a constant or a rank-one piece at each slot. Fix coins by averaging over field inputs. CQW at \(d=1\) gives
\[
 \sqrt{r\log5}<5D_0\log(1+25MR)
             =O(\Delta^{-1}\log(2m(R+1))).
\]
This proves (2). Taking \(C=1\) gives near uniformity of \(W\). Conditional probabilities on a residue or on either label differ from the unconditional test probability by the same order since all conditioning masses stay bounded below.

## Loop 2 · Remove the two uncharged layers

**Attempt.** Random linear tests on failures in each inner AND cost a power of the number of bottom gates. Even a different constant-size approximation of every inner AND would accumulate too much error. We need the following uniform fact from 40I and 41I with its dependence on error.

**Repair at the bottom.** Each \(E_j\) has an underapproximation by an affine query tree of depth \(O(\log(1/\epsilon))\) at uniform error \(\epsilon\le1/2\), with absolute constants. A query reads a bit or a residue of an affine form modulo 2, 3 or 6. Here is the proof.

Split each bottom table into a table on at most one binary and one ternary affine reading, and an initially empty list of raw coordinates called guards. Remove true tables and end the branch with zero at a false one. Process types in descending lexicographic order of \((d,g)\), the numbers of readings and guards, separating the primes at \(d=1\). The successive guard bounds are 0, 40 and 60 as \(d\) goes from 2 to 0.

For a type, a witness of size \(h\) consists of \(h\) nonconstant tables with disjoint guard lists. For each present prime the \(h\) reading rows must have 20 disjoint invertible \(h\)-column minors, with all chosen columns disjoint also across primes and avoiding all guards. For \(d=0\) only guard disjointness matters. Subfamilies qualify by thinning each minor to a basis.

* Under the **original** fair law a fixed witness is satisfied with probability at most \(e^{-c_0 h}\) for an absolute \(c_0>0\). Each table has an independent chance at least \(2^{-g}\) that fixing its guards leaves some forbidden tuple. Retain the \(l\) such tables. For \(d>0\), write \(a_2,a_3\) for presence flags, \(Q=2^{a_2}3^{a_3}\), \(\gamma=\sqrt3/2\). Conditional on the guards, every joint tuple has probability at most
  \[
    Q^{-l}\left((1+\gamma^{20})^{a_2}
                 (1+2\gamma^{20})^{a_3}\right)^l .
  \]
  Indeed use the complex character expansion of the exact tuple indicator, obtained by summing geometric series. Each remaining bit where a prime frequency coefficient is nonzero contributes absolute expectation at most \(\gamma\), since the joint sixth root is nonidentity by coprimality. For the disjoint chosen columns of prime \(p\) the product is bounded by \(\prod_{i=1}^{20}\gamma^{\mathrm{wt}(z M_i)}\) for its frequency row \(z\) and thinned minors \(M_i\). Summing over \(z\) gives at most \((1+(p-1)\gamma^{20})^l\) by Hölder and invertibility of each \(M_i\). The disjoint choices let us multiply the two bounds. There are at most \((Q-1)^l\) allowable tuples. The resulting base is at most \((5/6)(18/17)(19/17)<1\), since \((3/4)^{10}<1/17\). For \(d=0\) a forbidden slice already fails. Averaging the bound over the independent guard events proves the claim.
* If no witness of size \(h\) exists, take a maximal smaller one. Query its guards, all minor column bits and all its readings at cost at most \(C_0 h\), say \(C_0=110\). Its own tables are fixed. Any other table sharing a guard with the queried bits loses that guard. Otherwise try extending each old minor in turn with its new row. Subtract the linear combination of old rows which agrees on the old minor. A nonzero residual on a fresh column extends the minor by elimination. Fresh columns avoid all queried bits, the new guards and already chosen extension columns. Success at every step contradicts maximality. On first failure the residual is supported on just the excluded bits. Thus the new reading is determined by queried values, its own guards and at most \(20d\) new guard bits. Absorb it into the table, lowering \(d\). Biases change only constants. With no readings, maximality alone hits all the remaining guards. These operations explain the guard bounds, and move every processed table to a later type or remove it.

For the fixed finite list of \(J\) stages, take
\[
 h_i=\left\lceil c_0^{-1}\left(\ln(J/\epsilon)+
                  C_0\ln6\sum_{j<i}h_j\right)\right\rceil .
\]
If a witness reaches this size, stop at zero. Otherwise simplify. After all stages answer the exact constant. At stage \(i\) there are at most \(6^{C_0\sum_{j<i}h_j}\) nodes. For each stopped node an omitted true input satisfies its fixed witness, even if we discard the conditions leading to that node. This permits the unconditional bound above and a union bound of \(\epsilon\). The depth is \(O(\log(1/\epsilon))\) since \(J\) is constant.

Every query answer has rank at most six in either field by grouping rows by partial residue. Expanding accepted paths gives rank at most \(36^d\) for depth \(d\). Choose \(\epsilon=\eta/(s+1)\) in every term. Outside a single set of measure at most \(\eta\), the approximate list agrees with the full list, with
\[
         \log(2+R_E)=O(\log((s+1)/\eta))                          \tag{4}
\]
for every approximate term in **both** fields. All approximants are Boolean on the whole cube.

**Elementary bound for arbitrary postprocessing.** The same tree gives an exact protocol of constant expected communication per conjunction. At a large witness, read all its guards and readings at additional cost \(O(h_i)\). If any of its tables fails, the whole conjunction is false on this branch. Otherwise declare this trial unresolved. Only the latter event costs error mass in the witness union bound, so its probability is at most \(\epsilon\). Run the trials with \(\epsilon=2^{-j}\) for \(j=1,2,\ldots\) until resolved. The \(j\)-th costs \(O(j)\) queries and for \(j>1\) is reached with probability at most \(2^{1-j}\), without conditioning any witness estimate on a previous trial. Once \(j>2m\) the unresolved set has size below one. Each query takes at most six communicated bits, since the parties can exchange their two partial residues. Both learn the answer.

Compute all \(s\) terms this way on the same data, then apply any fixed Boolean function to the resulting list. Expected communication is at most \(C s\). Truncate at \(\lceil C(s+1)/\delta\rceil\) bits at additional error at most \(\delta\) by Markov. A deterministic protocol of cost \(d\) partitions the inputs into at most \(2^d\) rectangles, since each message bit refines one side of the current rectangle.

For a complex primitive fifth root \(\omega\), let \(\rho\) be the maximum operator norm of \(\left(\begin{smallmatrix}1&1\\1&\omega^j\end{smallmatrix}\right)\) for \(1\le j\le4\). It is strictly below two since each matrix has Frobenius norm two and two positive singular values. On a rectangle the absolute normalized sum of \(\omega^{jW}\), with denominator \(4^m\), is at most \((\rho/2)^m\). Indeed its matrix is the \(m\)-fold tensor power, with operator norm at most \(\rho^m\), and the two indicator vectors have product of Euclidean lengths at most \(2^m\). Expanding \(F_D-\alpha\) by the geometric sums on five residues gives four coefficients of magnitude at most one. Thus on each leaf the error mass is at least the leaf mass times \(\min(\alpha,1-\alpha)\) minus \(4(\rho/2)^m\), whichever bit is output. Summing shows that error at most \(\min(\alpha,1-\alpha)-2\delta\) before truncation forces \(d=\Omega_\delta(m)\), hence \(s=\Omega_\delta(m)\). This is tight in order for arbitrary postprocessing by supplying the \(2m\) raw bits. It requires neither CQW nor a limit on the number of bottom tests.

**Repair at the top.** Fix one virtual input of \(T\), for example \(v=v_0\). Each child becomes a Boolean predicate of a single affine residue in the other field. Interpolation costs degree at most \(p-1\), using \(1-(z-c)^{p-1}\) for a singleton. Evaluate on the approximate list. For an OR use the vector \(z\) of child bits, and for AND the vector of their failures. For a uniform linear functional \(\ell\) over the native field,
\[
       \mathbb E_\ell [\,\ell(z)\ne0\,]=(1-1/p)[\,z\ne0\,].        \tag{5}
\]
This is exact as an identity of **real probabilities**. It follows by exposing one coefficient with nonzero multiplier last. Each sample is Boolean, a polynomial of degree at most \((p-1)^2\) in the approximate \(E_j\)'s. Its rank is at most \((1+sR_E)^{(p-1)^2}\) by the expansion in Loop 1. There is no child count in this bound. Apply (2) to the samples, divide by \(1-1/p\), complement if needed and set \(\eta=1/m\). For every fixed row or column of the virtual table evaluated on the opposite actual input,
\[
      \left|\Pr[\text{test}=1\mid F_D=i]-\Pr[\text{test}=1]\right|
                      =O(B),\qquad i=0,1 .                       \tag{6}
\]
The error of the common approximants costs \(O(\eta)\) on these labels. This argument needs no high-confidence polynomial for the outer OR and takes no union bound over its children.

## Loop 3 · Order the rows, then try to break the bound

Suppose the distinct row sets are \(R_0\subsetneq\cdots\subsetneq R_{t-1}\). Write \(I\) for the index selected by \(u\) and \(J\) for the least index accepting \(v\), or \(t\) if none. Thus acceptance is \(I\ge J\). For \(1\le i<t\), picking a virtual column in \(R_i\setminus R_{i-1}\) realizes the predicate \(I\ge i\). Picking a representative row realizes \(J\le i\) for \(0\le i<t\). These are exactly the fixed tests in (6). Summing tails shows that the two conditional means of \(I-J\) given the target labels differ by \(O(tB)\).

Let \(e_+\) be the chance of rejection on positives and \(e_-\) the chance of acceptance on negatives. Always \(-b\le I-J\le a-1\). Indeed the minimum possible \(J\) is one if the first row is empty and zero otherwise, and its maximum is \(t-1\) if the last row is full and \(t\) otherwise. On acceptance \(I-J\ge0\) and on rejection it is at most \(-1\). Hence
\[
                b e_+ + a e_- \ \ge\ 1-O(tB).
\]
The actual positive mass is \(\alpha+O(B)\) by (2), a relative \(O(B)\) perturbation of both label masses. This proves (1) for nonconstant tables. A constant table has the direct constant-label error. The same argument works for any larger virtual domains on which every fixed opposite-side test satisfies (6).

**Sharpness and converse for marginals.** Each nonempty row with index \(i\) has a column with \(J=i\), by strict inclusion (including index zero if it is nonempty). Take a uniform choice of those \(a\) rows. On positives pair each with its own such column. On negatives shift the column forward cyclically by one among them. Exactly one negative pair accepts, giving \((1-\alpha)/a\). Similarly on the \(b\) nonfull rows pair each on negatives with \(J=i+1\), which exists also when the last row is nonfull. Shift the columns backward once on positives. Exactly one positive pair rejects, giving \(\alpha/b\). Each construction has equal marginals across labels. For two incomparable rows pick columns in their two set differences. The uniform laws on the two diagonals of this checkerboard have identical marginals and opposite outputs. They can be used conditional on every residue. This proves both optimality and the exact limitation of the inference.

**Consequences.**

* A nondegenerate rectangle has \(a=1,b=2\), and its complement \(a=2,b=1\). Degeneracies only improve the corresponding cutoffs or give a constant. This proves Result 1. A single two-row nested table amid any number of complements of rectangles in an OR still gives a chain of at most three rows. Rows already accepted by the binary part are full, and the other two are enlarged by a fixed set of ternary columns. Dually one such exception amid rectangles in an AND gives at most three rows. The conditions are on actual gate tables, with no cap on either projected linear space.
* For OR of zero tests, divide arbitrary lists of binary affine predicates and ternary affine equalities into \(k\) levels each. Include every pair with binary level at least ternary level as a joint success child. Each pair is a single allowed zero test by CRT, since the two affine forms lift coefficientwise using \(3u+4v\). The row is determined by the highest successful binary level or absence of one. Thus \(t\le k+1\), with arbitrarily many independent predicates at every level. This gives a stretched-exponential bound even at \(k\le m^{1/2-\epsilon}\) for fixed \(\epsilon>0\), at exact computation. It does not apply to arbitrary incidence among the tests.
* For the **single** top gate over the ANDs, its CRT table has two rows on three columns. There are \(2\cdot3^3-2^3=46\) nested tables, since either inclusion direction gives three choices per column and equal rows were counted twice. Equation (1) treats all of them, with at least \(\min(\alpha,1-\alpha)/2\) as the limiting cutoff for nonconstant tables. The other 18 require both a column of type \(01\) and one of type \(10\), writing the two values in row order. Six have three switching columns, twelve have one constant column. For the set \(\{0,1\}\), the accepting diagonal of columns 0 and 1 uses residues 0 and 1, the rejecting diagonal 3 and 4.
* Already two ungrouped successful children suffice to select opposite diagonals on two Boolean shares. One tests \(U=0,V=1\), one tests \(U=1,V=0\), with \(U\) binary and \(V\) ternary taking values 0 or 1. Their OR is XOR. Their witnesses are disjoint, so even unique witnesses and no false positives are compatible with the perfect marginal coupling. Complement the children and the output for the AND obstruction. These are counterexamples to the inference alone.

## Loop 4 · Couple the two fields across five slices

**Direct simulation of mixed children.** Here all child tables and both outer gate choices are allowed. Call a child pure when its output as a function of virtual inputs depends on at most one prime. A pure predicate is evaluated by fixing the other virtual input arbitrarily and interpolating in the remaining residue. Assign constants to either pure list. Let \(h\) count the remaining mixed children. For \(q\in\{2,3\}\) let \(k_q\) be the maximum, over these children, of the number of nonzero coefficients of the terms \(E_j\) modulo \(q\), using zero for an empty list. The following tradeoff holds **separately for each** \(q\) for exact computation or below the corresponding grouped cutoff of Result 1 by a fixed gap.
\[
       (1+k_q)\log(2+h)\log^2(2m(s+1))=\Omega(m).               \tag{7}
\]
The maximizing children for the two primes need not agree. This is a conclusion on required resources of an unrestricted circuit. For a single mixed gate of polynomial size it forces \(\Omega(m/\log^2 m)\) terms with nonzero coefficients in each projection.

Fix \(q\) and work over \(p=6/q\). Use (4) on the shared list at \(\eta=1/m\). We adapt the centered lifts of 40L §6 only to the foreign part of mixed children. For each nonzero residue coefficient \(w\in[1,q-1]\), use \(w-q\) with probability \(w/q\) and \(w\) otherwise, independently. Include the bias as a coefficient of a constant. On each fixed Boolean list the lifted integer sum \(Z\) has mean zero, has the required residue, and satisfies
\[
       \Pr[|Z|>K]\le 2\exp(-2K^2/(q^2(k_q+1))).
\]
Indeed each summand has range at most \(q\). The second derivative of its log moment generating function is a variance under exponential reweighting, bounded by \(q^2/4\) by measuring squared deviation from the interval midpoint. The value and derivative start at zero. Integrate twice, add the bounds by independence and apply Markov at \(4K/(q^2(k_q+1))\) to both signs. Choose integer \(K=O_\tau(\sqrt{(1+k_q)\log(2+h)})\) large enough for simultaneous error at most \(\tau\) by the union bound, for any fixed small \(\tau>0\).

Read the centered representative of \(Z\) modulo the least \(P=p^b>2K\) and reduce it modulo \(q\). Each residue indicator modulo \(P\) has degree at most \(P-1\) over \(\mathbb F_p\). Reduce all weights modulo \(P\) and take that many copies of each bit. For the resulting nonnegative sum \(t=\sum t_i p^i\), the coefficient of \(X^{p^i}\) in
\((1+X)^t=\prod_j(1+X^{p^j})^{t_j}\) equals \(t_i\), and is elementary symmetric of degree \(p^i\) in the copies. Multiply the digit tests \(1-(t_i-c_i)^{p-1}\) for \(i<b\), giving degree at most \(P-1\). Repeated bits do not increase this estimate. Multiply by the native residue indicators and sum the accepted entries. Thus each whole mixed table is now a Boolean polynomial over \(p\) of degree \(O(K)\), including on failed samples.

Group these approximated children with all pure \(p\) children, and leave pure \(q\) children grouped separately. For each group (5) applies on the fixed sampled bits. After rescaling, (2) bounds deviations of each group's conditional acceptance probabilities from the unconditional one by
\[
 O_\tau\!\left(\frac{\sqrt{(1+k_q)\log(2+h)}\log(2m(s+1))}{\sqrt m}\right)
          +O(\tau+1/m).
\]
Indeed the native polynomial after the random linear test has degree \(O(K)\) in the common approximate list, giving rank \(\le(1+sR_E)^{O(K)}\). The unmixed group costs constant degree. The error bound transfers back to the actual groups by averaging the pointwise simulation over each label. The final AND or OR of those two group bits is a rectangle or its complement, so the potential argument of Loop 3 applies with \(t\le2\) and this deviation in place of \(O(B)\). Choosing \(\tau\) small compared with the gap proves (7). At linear or larger \(k_q\) the rank budget can already exceed the rigidity threshold.

**XOR reduction.** Let \(U\) be any affine binary combination of the \(E_j\)'s, and \(V\) any affine ternary combination followed by any Boolean ternary table. A Boolean table on one ternary residue has degree at most two. Thus \(V\) itself is a ternary affine combination of \(O((s+1)^2)\) old terms and their pairwise ANDs. A pairwise AND just concatenates two lists of bottom conditions. For any of the 18 exceptional tables send \(U\) to the binary row, and use a ternary affine function of the Boolean \(V\) to send its two values to two switching columns in the order making the answer \(U\oplus V\). Combine coefficients by CRT. This costs one modular output. With three switching columns the converse is exact, taking the column's value in row zero as \(V\). Two ordinary successful OR children also suffice by Loop 3. In particular, defeating even **one** of the 18 tables would defeat this XOR model up to a quadratic increase in size.

For the remaining twelve cases, now writing \(T\) for the two-by-three gate table itself, set \(U=Z\bmod2,\ V=T(0,Z\bmod3)\) using the single-gate table. The actual output equals \(U\oplus V\) unless the selected column is constant. If a constant column outputs \(c\), selection of that column on label \(1-c\) causes an error. Its indicator is a native ternary predicate. By (2), (4) with \(\eta=1/m\), and the constant label masses, its unconditional probability is \(O(\mathrm{err}+B)\). Thus the XOR has error \(O(\mathrm{err}+B)\). Dropping a constant column with **zero** loss would be unjustified.

**Joint test.** Take \(D=\{0\}\) and keep \(m-4\) bit pairs with residue \(w\). In the last four pairs put exactly the first \(j\) equal to \((1,1)\), the others \((0,0)\), for \(0\le j\le4\). Write \(U_j,V_j\) for the two shares and \(e\) for original uniform error. The sum of the five restricted errors is at most \(2^8 e\) by disjointness. Apply the constant-column argument on the shorter cubes. Except on a fraction \(O(e+B)\), simultaneously
\[
                (U_j\oplus V_j)_{j=0}^4=\mathbf e_{-w} .          \tag{8}
\]
Here \(\mathbf e_i\) is the unit bit vector. Constants in this loop are absolute.

Let \(P\) be any additional Boolean bit of rank at most \(R\) in **both** fields on the shortened partition. For \(S\subseteq\{0,\ldots,4\}\), \(1\le |S|\le4\), and a bit pattern \(z\) on \(S\), we claim
\[
 \Pr[P=1,\ U_S=z\mid w=l]=
     2^{-|S|}\Pr[P=1]+O\!\left(e+B+\frac{\log(2+R)}{\sqrt m}\right) .        \tag{9}
\]
The same holds for \(V_S\). To prove it, take a nonempty \(J\subseteq S\). The conditional expectations of \(P(-1)^{\sum_{j\in J} U_j}\) differ from the unconditional one by \(O(B+\log(2+R)/\sqrt m)\), uniformly in \(l\). Indeed split the expectation into two Boolean events and apply (2) in characteristic two to their approximants from (4), intersecting with \(P\) at a rank factor \(R\). Apply the same argument to \(V\) in characteristic three, where parity of at most four bits has an exact multilinear formula of degree at most four by its truth table. On each residue the two expectations agree up to the error from (8) and a sign \((-1)^{[-l\in J]}\). Both signs occur. Consequently both unconditional expectations are \(O(e+B+\log(2+R)/\sqrt m)\). Expand the pattern indicator as the product of the \((1+(-1)^{U_j+z_j})/2\) factors. The empty term uses (2) for \(P\), proving (9).

For example, suppose \(e+B+\log(2+R)/\sqrt m\) is sufficiently small. If a share \(U_j\) were low rank in both fields, (9) first with \(P=1\) gives near fairness. With \(P=U_j\) and pattern 1 it then gives a joint mass near one quarter instead of the required one half. More generally the estimate tests masks even against arbitrary rectangles. It is an absolute joint-mass estimate, with no promise on very rare conditioning events.

**Control against overclaiming.** Abstractly choose \(U\) uniformly on the 16 even vectors of length five, independently of \(w\) and the side information, and set \(V=U\oplus\mathbf e_{-w}\). Then \(V\) is uniform on the odd vectors for every residue. This realizes (8), the four-bit uniformity and the entire residue-independent separate vector laws exactly. It can use just the two switching columns in each table. This is a distributional obstruction. In particular it does not exhibit deterministic low-rank functions of the input with this behavior.

### Try moving the other field across the split

There is a stronger exact rank requirement. For the single top gate let \(R_{2\to3}\) denote the rank over \(\overline{\mathbb F}_3\) of the binary row bit. Let \(R_{3\to2}\) be the maximum rank over \(\overline{\mathbb F}_2\) of the three column indicators. For an **exact** circuit for any \(F_D\), for either of these costs \(R_*\),
\[
                  \log(s+1)+\log(R_*+1)=\Omega(m).                \tag{10}
\]
This is a rank tradeoff, with no small-rank premise. It also holds if \(R_*\) is replaced by the respective maximum approximating rank at uniform error \(2^{-c m}\) for a fixed \(c>0\), with a constant depending on \(c\).

Indeed in either field (4) provides the native residue indicators with error at most \(\eta\) simultaneously, at log rank \(O(\log((s+1)/\eta))\). Use the opposite-field matrices for the remaining indicators, complementing the binary bit if necessary. The six products and the sum specified by the gate table approximate \(F_D\) in that one field, with log rank at most
\(C(\log(s+1)+\log(R_*+1)+\log(1/\eta)+1)\)
and error at most \(\eta\) plus three times the foreign error. The estimates need no independence. For a single native prime predicate the same proof works without any foreign matrix, taking \(R_*=1\).

To prove (10), use the same five slices, now for general \(D\). Their exact bits \(F_j\) satisfy
\[
          \sum_{j=0}^4\theta^{-j} F_j
              =\theta^w\sum_{z\in D}\theta^{-z}.
\]
The second factor is nonzero in both characteristics. The orders of 2 and 3 modulo five are both four. A prime-field polynomial of degree at most four vanishing at \(\theta^{-1}\) therefore vanishes by Frobenius on every nonidentity fifth root and must be a multiple of \(1+X+X^2+X^3+X^4\). A nonempty proper indicator cannot be such a multiple. Divide by the factor. Rank costs at most five times the original and error is at most \(2^8\) times the original. Now (3) for the shortened size costs another factor two in error. Let \(L=r\log5=\Theta(m)\) for that transfer and take \(h=\lfloor c' L\rfloor\), \(\eta=2^{-h-12}\). Choose \(0<c'<9/100\) sufficiently small that any allowed foreign error is \(\le\eta\) for large \(m\). The final error is \(\le2^{-h}\). CQW at \(d=\sqrt h/3\) forces
\[
 C'(\log(s+1)+\log(R_*+1)+h+1)\ge\sqrt{Lh}/3 .
\]
Taking \(c'\) smaller if needed so \(C'c'<\sqrt{c'}/6\) proves (10). The same reasoning applies whenever the native approximants obey (4) with its simultaneous error guarantee, including the equality approximation used in Loop 6.

**Why (10) alone stalls.** Actual low-cost circuits can display both foreign ranks at once. On two disjoint groups of \(k\) bit pairs use the \(2k\) coordinate products, each an AND of two unary modular conditions. Read binary IP on the first group and ternary IP on the second via one CRT score. The binary sign over characteristic three is a full \(2^k\)-rank character table, so the binary bit has rank at least \(2^k-1\). Over characteristic two the ternary phase has factor \(\left(\begin{smallmatrix}1&1\\1&\theta\end{smallmatrix}\right)\) with nonzero determinant, hence rank \(2^k\) by tensoring. As a linear combination of three indicators it forces at least one rank \(\ge2^k/3\). Fix the unused group to see each lower bound. These scores do not compute the target. Thus promoting a native rank estimate to the other field, even for exactly these gate conventions, cannot finish the argument.

## Loop 5 · Move the AND below the modular gate

For the lower bounds in Loops 5–6 the top table has nested CRT rows, including either standard polarity. In this order write \(B_0\) for distinct bottom conjunctions of signed raw literals, \(H\) for ANDs immediately below the top score, and allow arbitrarily many internal modular gates. All weights, biases and sharing are as before. The new difficulty lies in the internal modular gates.

**Attack the target.** For binary IP put \(z=\sum_i x_i y_i\) over the integers. With \(h_j=[z\ge j]\) and \(d_j=[j\bmod5\in D]\), the score
\(d_0+\sum_{j=1}^m(d_j-d_{j-1})h_j=d_z\)
gives the linear-gate construction from 41L using width-two products. The \(h_j\) are **thresholds**. For instance \(z=0,6\) have equal residue and distinct \(h_1\). Thus the threshold construction gives no such modular upper bound. Conversely, any circuit for the symmetric MOD5 predicate on the product bits in the first three layers of this order would immediately handle binary IP by adjoining the width-two products.

**Try parity blocks.** Replace each bit by the parity of a length-\(l\) block. One live bit per block and arbitrary constants elsewhere leave the target as IP after separate bit flips. But the circuit may include all width-two products between every pair of blocks, leaving all live crossings. More sharply, for \(q=2,3\) include the \(q\) internal tests
\[
        \left[\,\sum_{i=1}^m\sum_{a,b=1}^l x_{ia}y_{ib}=j\bmod q\,\right],
                         \quad 0\le j<q.
\]
Each is a single mod-six equality after scaling by \(6/q\) and translating. Every one-live-bit restriction leaves the sum equal to \(\sum X_iY_i\) of the live bits plus affine row and column offsets and a constant. The offsets only multiply the associated phase by rank-one factors with nonzero entries. Subsequent row or column bit flips merely permute rows or columns.

These tests cannot all have low-rank approximations in the foreign characteristic \(p\in\{2,3\}\setminus\{q\}\), even at a small **constant uniform error**. To see this, form the phase by the sum with coefficients \(\theta^j\) and strip the offsets. For \(q=2\) this is \(H_2\) directly. For \(q=3\) use four-bit blocks in a two-by-two grid. Alice fills the first \(a\) rows and Bob the first \(b\) columns for \(a,b\in\{0,1,2\}\), so intersection is \(ab\). Apply the flag and mask argument (3) with \(q=3\), block length four and probability \(9/256\). The pullback has \(r=\Theta(m)\) and loses at most a factor two in error. If every test had a rank-\(R\) approximation with uniform error \(\le1/(1024q)\), the phase would have pulled-back rank \(\le qR\) at error \(\le1/512\). CQW gives \(qR>2^{\sqrt{r\log q}}\), using \(r=m\) for \(q=2\). This also rules out pointwise randomized approximations by averaging. The hard test may depend on the restriction. This refutes simultaneous low-rank replacement. It leaves the complexity of parity-block IP5 unresolved.

**First repair, no cap on internal fan-in.** Under one random live bit per block and independent fair fixed bits, a consistent bottom conjunction on \(w\) distinct coordinates survives with at least two live literals with probability at most
\[
          \binom w2 l^{-2}\left((1+1/l)/2\right)^{w-2}
             \le 64/l^2\qquad(l\ge2).
\]
For any prescribed pair, simultaneous liveness has probability at most \(l^{-2}\). Given it, any additional prescribed set of \(d\) positions is live with probability at most \(l^{-d}\) by sampling within blocks. Expand the product of \((1+[{\rm live}])/2\) over the other literals to bound survival. Sum the resulting binomial expression using \(\sum_{j\ge0}\binom{j+2}{2}(3/4)^j=64\). If \(B_0<m l^2/256\), some restriction has fewer than \(m/4\) such gates. For each such gate we can fix **one** of its remaining literals false, deleting the corresponding target pair by fixing its mate too. Process sequentially, skipping any gate already simplified. At least \(3m/4\) pairs remain, and all surviving conjunctions are unary or constant. Exactness permits these adversarial fixings. Absorb target offsets from deleted pairs into \(D\). The nested single-gate bound of Loop 3 gives \(H=2^{\Omega(\sqrt m)}\) or \(B_0=\Omega(m l^2)\). This global deletion spends entire target pairs. Average error need not survive the adaptive fixings.

For \(m=\lceil C\log^2 N\rceil,\ l=\lfloor N/(2m)\rfloor\) and sufficiently large fixed \(C\), the exponential alternative exceeds \(N^2\), giving an unrestricted \(\Omega(N^2/\log^2 N)\) total-gate bound. Unused bits can be fixed arbitrarily. The next loop improves the logarithm for internal equalities.

## Loop 6 · Choose the IP coordinates after the circuit is given

Use two data arrays of \(n\) bits and \(K=\lceil\log n\rceil^3\) slots. Each slot gives an enable bit and two \(\lceil\log n\rceil\)-bit zero-based indices. Disabled or out-of-range slots contribute zero. Output the zero test mod five on the sum of products addressed by enabled valid slots. This has \(N=2n+O(\log^4 n)\) bits and a direct polynomial-time algorithm. To define a family at all lengths take the largest \(n\) fitting and ignore leftover bits, so \(n=\Theta(N)\). The function and its slot count are independent of the size of the competing circuit.

**Keep selectors unset.** Ignore all selector literals in bottom conjunctions for the moment and remove duplicates and contradictions. Independently on each data bit leave it live with probability \(1/2\), otherwise fix a fair bit. A conjunction on \(w\) data bits avoids a false fixed literal with probability \((3/4)^w\). On the live vertices join every pair of live bits occurring together in any surviving conjunction. The expected number of edges is at most
\[
       B_0\sum_{w\ge2}\binom w2(3/4)^w=36 B_0.
\]
This bound counts whole supports before selecting any target pairs. Each side has at least \(n/3\) live vertices except with probability at most \(9/n\) by variance. Markov and a union bound give a restriction with both sides large and \(e\le144B_0\) edges for large \(n\) (trivial edge bound when \(B_0=0\)). Later assignments of selectors and data only remove edges.

**Arbitrary internal modular tables.** Take \(r=\lceil C\log^2 n\rceil\le K\) for large \(n\). If \(B_0<c n^2/r\) for sufficiently small absolute \(c\), select \(2r\) live vertices per side uniformly without replacement. The expected induced edge count is at most \(144B_0(6r/n)^2<r\), also for same-side edges by negative dependence. Some choice permits deletion of one endpoint per edge while retaining \(r\) vertices per side. Fix all others and set the slots for a bijection of these two lists, with the rest disabled. The target becomes ordinary binary IP5 on \(r\) pairs. All bottom ANDs now reduce to constants or literals. Loop 3 forces \(H\ge2^{c_1\sqrt r}\) for an absolute \(c_1>0\), exceeding \(n^2\) for suitable fixed \(C\). Otherwise the original \(B_0\) bound already gives \(\Omega(n^2/\log^2 n)\).

**Attack the logarithm.** It suffices to forbid cross edges if the internal modular tests are equalities. Then each surviving bottom AND is a function of only one side. Every internal test is \([P(x)=Q(y)]\) between residues by grouping the terms by side. Each of the \(H\) ANDs is equality of two potentially very long lists. Hash both lists by one uniform random function into \(\lceil1/\epsilon\rceil\) buckets. Equal lists never disagree and unequal ones collide with probability \(\le\epsilon\). Bucket equality is the sum of at most \(\lceil1/\epsilon\rceil\) rectangles, over either field. Taking \(\epsilon=\eta/(H+1)\) and fixing hashes by averaging gives (4) with \(H\) in place of \(s\), at aggregate uniform error \(\eta\). Therefore the nested bound of Loop 3 and the single-prime strengthening following (10) still hold. Negations of a whole inner AND **in the top score** are harmless. The equality argument does not allow complementing individual internal tests before that AND.

**Find an empty bipartite subgraph.** Denote the live sides by \(X,Y\). At least \(|Y|/2\) vertices of \(Y\) have cross degree at most \(2e/|Y|\). Choose \(r\le |X|/2\) distinct uniform vertices of \(X\). For each such low-degree vertex of \(Y\) the chance of avoiding all its neighbors is at least
\[
 \left(1-\frac{4e}{|X||Y|}\right)^r
       \ge \exp\!\left(-\frac{8er}{|X||Y|}\right)
       \quad\text{if }\ 4e/(|X||Y|)\le1/2 .
\]
This follows by exposing choices sequentially and \(\ln(1-z)\ge-2z\) on \([0,1/2]\). If \(B_0<c n^2(\ln n)/r\) with \(c\) small enough and \(r\ge\log n\), the displayed hypothesis holds and the probability is at least \(n^{-1/2}\), using \(e\le144 B_0\) and \(|X||Y|\ge n^2/9\). There are in expectation at least \(\sqrt n/6\) common nonneighbors, more than \(r\) at both parameter choices below. Select \(r\) of them. The chosen two sides now have no cross edge. Program their bijection exactly as above.

For nested composite top take \(r=\lceil C\log^2 n\rceil\). For a single prime predicate take \(r=\lceil C\log n\rceil\). The resulting lower bounds on \(H\) are \(2^{\Omega(\sqrt r)}\) and \(2^{\Omega(r)}\), respectively. Choosing fixed \(C\) large enough gives total sizes \(\Omega(n^2/\log n)\) and \(\Omega(n^2)\), as claimed. The proof counts distinct gates, including under sharing. One cannot simply drop the equality condition in the hashing step. For example many local bits \(x_i,y_i\) can be tested by \([x_i+y_i\ne2\bmod6]\) and conjoined, giving disjointness. Its accepting relation is not equality of two labels, since it has a two-by-two subtable with exactly three ones. The edge argument itself cannot force a superquadratic bound by forbidding all crossings, since the \(n^2\) data products already supply every cross edge.

## Comparisons, dependence and boundaries

* **40I** (`aa3ce51`, Loops 2–5) and **41I** (`1e467a3`, Loops 4–6) supply the unconditional-measure witness technique and the masked binary IP transfer. All steps used here are given above. In 41I the only composite outputs asserted for the unrestricted middle count are one singleton or its complement. Here the same charged count supports an entire uncharged outer modular layer for the grouped polarities. The symmetric MOD5 problem left by those methods is separate.
* **40L** (`ba654d0`, §§5–6) already groups AND of successful congruences and OR of failed congruences, charging the intervening gates and using probabilistic polynomials. Its polarity warning applies. The present proof uses a common approximation only for the inner ANDs, exact rescaling (5) for a whole layer, and order thresholds on virtual rows. **41L** (`10c9938`, Loops 1–4) already identifies 46 nested and 18 nonnested single tables. Its threshold construction and per-gate parity restrictions motivated Loop 5. The new global deletion and selector arguments use exactness and depend on the actual modular gate order. None asserts the addressed bound for real thresholds with arbitrary crossing inputs.
* [Tomar v5, Theorem 3.3, Remarks 3.4–3.5 and Corollary 3.6](https://arxiv.org/pdf/2612.00720v5#page=12) gives a truly exponential exact bound for IP at depth two with bounded integer linear-form bottom gates, including arbitrary residue tables at the bottom, and singleton or complementary top. The extension in Remark 3.5 permits arbitrary dependence on the other side. [Theorem 3.40](https://arxiv.org/pdf/2612.00720v5) treats the one-party modular setting. For example equality of two bit strings is a conjunction of unary pair comparisons. Its distinct rows cannot be specified by the linearly many values of one bounded-weight integer form on Alice's side. We neither extend that exponential estimate to arbitrary depth-four composite circuits nor use Tomar's geometric general-factor extension for the positive results.
* The external theorem is [CQW v1, (5)](https://arxiv.org/pdf/2612.21418v1#page=10), with the underlying Euclidean spectral results cited there. There is no independent foundational audit or priority claim. The probe checks finite identities and counterexamples only. The mathematical gaps left here are a circuit obstruction to the coupled XOR masks, the unrestricted union of successful CRT intersections and its dual, and a superpolynomial bound when crossings precede the internal modular layer.

## Reproduction

Both modes gave the same output, including 128,520 balanced comparisons, 186,624 CRT programs, 5,400 masked laws, 33,792 centered lifts, 4,374 support histograms and 1,536 graph averages. Run from this directory.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B probe_seam42i.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -O -W error -B probe_seam42i.py)
~~~
