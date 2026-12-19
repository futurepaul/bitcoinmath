# Seam 59X · Linear witness privacy and the limits of small intersections

Stage 1, Lane X, base `3fd5abf6ad1b69e997a63fb4f38d05ae20737238`. [Exact replay](probe_seam59x.py). All statements allow nonuniformity. Logs are binary unless written $\ln$. No priority claim.

* **C.** For every $t$, $\Theta(t)$ variables and clauses suffice for perfect adaptive privacy on a constant fraction of all clause records given a full witness, with every old witness fixed bit-for-bit on every upgrade. This uses [Anqi Li, Theorem 1.3 and the construction in Sections 3–4](https://arxiv.org/pdf/2612.16305v1), a recent preprint, as an external theorem. The codes on the two sides can differ. A sparse basis verifies the dual with a **unique** coefficient vector. No fast encoder is assumed. The cost is optimal in order and the privacy combines with the fixed-degree rejection-list result of 55X.
* **A.** On the actual balanced table distributions of 58X the relaxation to all small joint tests has worst-input value $\Theta(1/\log n)$. This remains true with a polynomial number of outputs per joint test and with auxiliary small formula tests of the word. The countermodel works on **all levels at once**, even with the tape fixed for the joint estimates. Its individual readers are unrestricted functions. This proves tightness for an inference from the table estimates, **not** for size-bounded formulas themselves.
* **A and B under an alternative hypothesis.** The old retained set can have exponentially many possible sizes. If on each comparison it has few connected components in a fixed forest, polynomial success decay follows at the 58X formula budgets. For depth two and three and arbitrary subpower-degree zero conjunctions the exponent is $1/(2+\beta/2)$ for at most $t^{\beta+o(1)}$ components. This beats $1/3$ for $\beta<2$. It does require structure.
* **B without restrictions on the output.** On the shortened ordered 56X XOR-of-majorities **distribution**, conjunctions of literals already isolate with inverse-polylogarithmic probability at every bulk level. This is a single strategy, including correct suppression of spurious levels. It goes beyond failure of a one-step correlation test. It does not handle adversarially chosen margins or arbitrary hard distributions.

I did not obtain the unrestricted polynomial-decay formula theorem or an unrestricted depth-two exponent above $1/3$. No general class separation follows.

## Experiment

Use the [58X experiment](../seam_58x_depth2_ac0p_past_third_and_superquad_formula_isolation/SEAM_REPORT.md). A tape independent of the description $C$ specifies a reader $R_x(C)$ at every full candidate $x$. Retain $x$ iff $C(x)\land R_x(C)$, with verification free. Success means exactly one is retained. Value is the supremum over randomized filters of minimum success on the family. Size bounds are per candidate and tape, with arbitrary different wiring. Count all auxiliary variables in $n$. Repeat literals to pad short clauses to width three.

In Loops 1–4 the first $j$ of $t$ tags are free, the rest forced to independent fair labels. Each position has two words with independent randomness given the labels, uniform on the appropriate fiber of a balanced status $f$, zero for legal, one for inactive. Guard two implications per selected input bit by its tag label to copy the chosen word to scratch. Compute $f$ there with unique binary gate outputs and pin zero. At most four clauses per binary gate forbid wrong tuples. Every varying description bit is a constant or a signed literal of the words, and readers can inspect the printed input signs. Each tag gives one trace if legal. Each local solution set has one or two points, so their product is affine. Replacing the next inactive word by a fresh active one keeps every old witness literally fixed. Conditional on the new data either child was equally likely to be old.

Let $s_j,q_j$ denote singleton and nonempty probabilities, $q'_j$ nonemptiness on the old candidates evaluated on the upgraded data. A singleton leaves one child empty. Thus $s_0=q_0$, $s_{j+1}\le2(q_{j+1}-q'_j)$, giving
\[
  2s_0+\sum_{j=1}^h s_j\ \le\ 2+2\sum_{j<h}(q_j-q'_j).
  \tag{1}
\]
For $h=t$ and losses $o(1/t)$ the upper bound is $(2+o(1))/t$. The matching constant strategy requires a uniform pattern of length $k$ on the first tags, with mass $1/(t+2)$ for each $0\le k<t$ and double mass at $t$. Payoff given $k$ is $[k\ge j]2^{j-k}$. Replacing $t$ by $h$ covers all levels through $h$. Finite laws can be rounded with negligible loss.

## Loop 1 · Nearly deterministic opposite outcomes with identical small marginals

One reader that usually succeeds on a specified fiber and almost never on the other would violate even the first moment estimate. Instead supply a vector of readers. We need most of one law at a singleton, most of the other at zero, and control on *joint* observations, including negative literals.

Take integers $d\ge1$, $b\ge 8$, $K=bd^2$. At $u_i=bi^2$, $0\le i\le d$, let $w_i$ be the Lagrange weights evaluating at $1$. The signed law
\[
             \nu=\sum_{i=0}^d w_i\delta_{u_i}-\delta_1
             \quad\text{annihilates degrees }0,\ldots,d .
             \tag{2}
\]
It does not annihilate degree $d+1$, by testing $\prod_i(X-u_i)$. For $i>0$,
\[
 |w_i|\le\frac{1}{bi^2}
             \frac{2(d!)^2}{(d-i)!(d+i)!}\le\frac2{bi^2},
 \qquad w_0=\prod_{i>0}(1-1/u_i)\ge1-2/b .
 \tag{3}
\]
The factorial ratio follows by separating $|j-i|$ and $j+i$ in the product. Use $\sum_{i\ge1}i^{-2}\le2$. Normalize the positive and negative parts separately by their common mass in $[1,1+4/b]$, calling them off and on respectively. Off gives zero with probability at least $1-6/b$, on gives one with probability at least $1-4/b$.

Given a count $Y$ choose a uniform subset of that size from $K$ indices. For $a$ specified ones and $q-a$ specified zeros, the probability conditional on $Y$ is $(Y)_a(K-Y)_{q-a}/(K)_q$ with falling factorials. Thus every $q\le d$ coordinates have exactly the same joint law. For a word of status $f$, supply two independent vectors conditional on $f$. Vector $f$ uses on, vector $1-f$ uses off. The **pair** has the same law on every set of at most $d$ queried coordinates across both vectors. Independence matters. Two fair bits with XOR $f$ pass every single-coordinate check and reveal $f$ together.

**Finite stress test.** For $d=2,b=2$ (outside the tail regime) the off law is $3/7,4/7$ at $0,2$, on is $48/49,1/49$ at $1,8$. At any two bits the full histogram in lexicographic order is $(36,6,6,1)/49$ on both sides. Three specified ones have probabilities $0,1/49$. This tests exactly where the agreement stops. [58X Loop 1](../seam_58x_depth2_ac0p_past_third_and_superquad_formula_isolation/SEAM_REPORT.md) supplied the quadratic interpolation nodes. The scalable near-singleton laws and the following simultaneous use are the relevant changes.

## Loop 2 · A sharp barrier on the 58X table experiment

Fix $0<\epsilon<1$, $\gamma=2$ for De Morgan or $1$ for full $B_2$, and $\delta=\epsilon/100$. Use [58X Loop 3](../seam_58x_depth2_ac0p_past_third_and_superquad_formula_isolation/SEAM_REPORT.md) as a lemma. For large powers of two $m$, $r=\lfloor m^\delta\rfloor$, there is a balanced word function $f(z,e)=e+\pi(P(Az))$ modulo two on $m+1$ bits with $O(mr^2)$ gates. Each formula of at most $m^{\gamma+1-\epsilon/2}$ leaves has conditional acceptance gap at most $2^{-r/6}$ between the two uniform fibers. That lemma uses [Tal, Theorem 1.2](https://eccc.weizmann.ac.il/report/2014/048/download/#page=3) for De Morgan shrinkage. Set $t=\lfloor m^{\delta/8}\rfloor$, $n=\Theta(tmr^2)$, $d=\lfloor m^{\delta/4}\rfloor$.

**Precise relaxation.** For every fixed tape and fixing of all but the changing word in an old-face comparison, impose the following condition, with no independent size bound on the readers. For any list of at most $d$ old readers, allow any Boolean function of their output vector $V$ and one bit $F$ computed by a formula on that word of size at most $\lfloor m^{\gamma+1-\epsilon/2}/2\rfloor$ in the indicated basis. Require
\[
 \left|\Pr[G(V,F)=1\mid f=1]-\Pr[G(V,F)=1\mid f=0]\right|
                          \le 2^{-r/8}.
 \tag{4}
\]
This is a consequence of the actual formula bounds per candidate of $n^{\gamma+1-\epsilon}$ leaves. Each specified joint pattern, including $F$, is a product of literals of the functions, of total size at most $m^{\gamma+1-\epsilon/2}$ since $d n^{\gamma+1-\epsilon}=o(m^{\gamma+1-\epsilon/2})$. Negations preserve size. Sum over at most $2^{d+1}$ patterns. In particular the following barrier also applies to a proof using just the small products. For those products alone the countermodel below even gives gap $2^{-\Omega(m)}$.

The value under (4) is $\Theta(1/\log n)$. For the upper bound use (1) through $h=\lfloor\log d\rfloor$ with the OR of the entire old face. For the lower bound put $b=100(t+2)^2$ and choose the least $h$ with
\[
                    2^h\ge(t+1)K^3 .
                    \tag{5}
\]
This new header length $h=O(\log m)$ is below $t$. Independently for every position, label and possible word string, draw the pair of vectors of Loop 1 from that string's status. A whole collection is one proposed tape. It is drawn before seeing the instance.

Interpret the first $h$ tags as an injective coding of $(g,a,b',c)$ with $h\le g\le t$ and three indices from $0$ through $K-1$, rejecting unused strings. Require zeros on positions $h+1$ through $g$. At $g$ require hits in vector zero of **both** labels' words at indices $a,b'$ respectively. If $g<t$, require a hit at $c$ in vector one of the word at $g+1$ opposite the candidate's tag there. For $g=t$ require $c=0$. There is no other suffix requirement.

On any fixed input, with probability at least $1-24t/b$ every on vector used by the $2t$ words has one hit and every off vector has none. If $j\ge h$, $g>j$ fails at $g$ and $g<j$ fails at $g+1$. For $g=j$ the suffix past $j$ is forced, the three indices are determined and the first $j$ tags are free. Exactly one full witness survives. By mixing equally with the prefix strategy through $h$, the payoff on **every** input is $\Omega(1/h)$.

**Why fixing the tape does not invalidate (4).** For each position, label, fiber, choice of at most $d$ vector entries and pattern on them, and each allowed auxiliary $F$ or its negation, average the product of the pattern indicator and $F$ over the $2^m$ strings on that fiber. Over proposed tapes these summands are independent in $[0,1]$. Their mean average is the common pattern probability times the fiber mean of $F$. By Hoeffding the empirical average misses that target by more than $2^{-m/4}$ with probability at most $2\exp(-2\cdot2^{m/2})$. The logarithm of the test count is polynomial in $m$ by encoding formula trees, entry indices and patterns. Discard all failing tapes at a total probability $o(1/t)$. For a particular fixing each reader uses at most one entry of this word's pair, gated by constants. Repeated entries pose no problem. On summing pattern errors and using the table lemma, the gap is at most
\[
               2^{d+1}(2^{1-m/4}+2^{-r/6})\le 2^{-r/8}.
               \tag{6}
\]
For constant $F$ omit the table error. For the prefix strategy all outputs on the old face are constants. The discard changes each fixed input's payoff negligibly. Even polynomial support suffices by sampling good tapes and using Hoeffding again with accuracy $1/(100(h+2))$ over $2^{O(tm)}$ possible instances.

**Boundary of the conclusion.** The table of vector entries in a reader can be exponentially expensive. The argument makes no claim that these functions have the prescribed leaf sizes. The construction allows arbitrary processing of the observed bits and respects old-candidate consistency at upgrades. Even on this geometry, (4) alone cannot imply polynomial decay. The same argument works for $t=\lfloor m^a\rfloor$, $d=\lfloor m^b\rfloor$ for any fixed $0<a,b\le\delta/4$ (rename the scale parameter in (5)). More generally the countermodel only needs $t,d$ polynomial in $m$, $t$ larger than the header and $d=o(r)$ for (6). A new use of the simultaneous small *descriptions* could still work.

## Loop 3 · A replacement for counting survivors

Here is a positive application for actual size-bounded readers. For each tape and fixing as in (4), put a forest on the $K=2^j$ old candidates **before seeing the changing word**. Its choice may depend on that fixing. Suppose the subgraph induced by the retained vertices on every old-side word has at most $B$ connected components. There is no requirement on the new side or on the size of a component. Write $Y$ for the number retained. Then
\[
            Z=\sum_v R_v-\sum_{uv\in E}R_u R_v
             =\#\text{components},\qquad [Z>0]=[Y>0] .
             \tag{7}
\]
This holds everywhere by removing leaves of each induced tree. It fails for a triangle with all vertices present, where the signed count is zero. Simply using $Z$ for the OR fails on two separated vertices.

For $B\ge2$ let $h=\lceil4\sqrt B\log(t+2)\rceil$, and use Chebyshev polynomials $T_h$ of the first kind. With $L(z)=(B+1-2z)/(B-1)$ put
\[
        Q(z)=T_h(L(z))/T_h(L(0)),\qquad P(R)=1-Q(Z)^2 .
        \tag{8}
\]
For $B=1$ take $Q(z)=1-z$, $h=1$. We have $P\le[Y>0]$ everywhere with equality at zero. On $1\le Z\le B$ the error for $B\ge2$ is at most $4v^{-2h}=o(1/t)$ where $v=(\sqrt B+1)/(\sqrt B-1)$. Indeed $|T_h|\le1$ on $[-1,1]$, $T_h(L(0))=(v^h+v^{-h})/2$ by the recurrence and $\ln v\ge2/\sqrt B$. There is no penalty for negative values on the new side.

The absolute coefficient sum in the reader variables is submultiplicative. For $Z$ it is at most $2K$, for $L(Z)$ at most $3+4K$. By $T_{i+1}=2XT_i-T_{i-1}$, $P$ has degree at most $4h$ and norm at most $1+(7+8K)^{2h}$, including the $B=1$ case. If $\eta$ bounds every product gap through that degree, then
\[
              q_j-q'_j\le o(1/t)+(1+2^{2h(t+4)})\eta .
              \tag{9}
\]
The old probability of nonemptiness is at most its expectation of $P$ plus the indicated error. The new probability is at least its expectation of $P$. Thus the component hypothesis is needed only on the old side. Products need not have disjoint inputs.

**Parameters.** In the formula experiment take $B\le t^c$ for fixed $c\ge0$, $t=\lfloor m^{\delta/(4(c+1))}\rfloor$. Then $(t+4)h=o(r)$ and $4h n^{\gamma+1-\epsilon}\le m^{\gamma+1-\epsilon/2}$ eventually, since $h=O(m^{\delta/8}\log m)$ and $n=O(m^{1+9\delta/4})$. The table lemma gives $\eta\le2^{-r/6}$, hence $(2+o(1))/t=n^{-\Omega_{\epsilon,c}(1)}$ by (1). Matching prefix constraints induce intervals in the order that reads tag one first, so a path suffices for the reverse bound.

For fixed prime $p$ use [58X Loop 2, product estimate](../seam_58x_depth2_ac0p_past_third_and_superquad_formula_isolation/SEAM_REPORT.md), with its parameter $H=4h$ and $T=(t+1)H$. Its input is [Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola, Theorem 1](https://eccc.weizmann.ac.il/report/2026/208/revision/1/download/#page=2), the $(4D/\sqrt\ell)^k$ correlation bound for Boolean-valued field polynomials against XOR of $k$ independent odd majorities of length $\ell$. The 58X lemma gives $\eta\le2^{-6T}$ for products of at most $2H$ polynomial-size depth-two or depth-three $\mathsf{AC}^0[p]$ readers on balanced words of cost $T^{1+o(1)}$. For arbitrary conjunctions of degree-$D_0$ zero equations the cost is $O_p(T(1+D_0)^2)$. In this last case the product is itself one system. Its indicator is one minus $p/(p-1)$ times the mean nonzero indicator of a uniform linear combination, of degree at most $(p-1)D_0$ after powering. Take $k=12T$ and odd $\ell$ just above $64(p-1)^2(1+D_0)^2$. This recovers the needed gap directly. All estimates apply to products before any interpolation on counts.

For $B=t^{\beta+o(1)}$, fixed $\beta\ge0$, and $D_0=t^{o(1)}$ the required exponent is therefore
\[
       n=t^{2+\beta/2+o(1)},\qquad
       \text{value}=(2+o(1))/t=n^{-1/(2+\beta/2)+o(1)} .
       \tag{10}
\]
Budgets can be rounded up and padded with pins. For fixed power choices one may take successive powers of two and a fitting smaller parameter, absorbing constant size factors in the slack. For subpower envelopes the exponent statement uses the displayed family sizes.

**Separation from a count cap.** At position $t$ use one fixed label's word. Assign tag prefixes of length $t-1$ to a center and groups of $1,2,\ldots,2^{t-2}$ leaves (successive powers of two). The center reads one word bit and each leaf reads the conjunction of that bit and its group's bit. Ignore the last tag. In every comparison the old candidates correspond to a subset of these prefixes with no repetition. At positions before $t$ their retained set is fixed in the changing word, so some path makes it connected or empty. At $t$ use the star. There are $2^{t-1}+1$ possible totals including zero when this fixed label is the inactive one. The table pad or a spare majority group permits every indicated bit pattern on the old side. These are even conjunctions of linear equations. Conversely a fixed forest cannot connect every two-element subset of three vertices, despite just one possible positive count. The hypotheses concern different properties.

## Loop 4 · Shortening the majority words allows actual singletons on the bulk distribution

Consider the ordered [56X Loop 3](../seam_56x_zero_conjunctions_subquad_witness_secrecy_and_formulas/SEAM_REPORT.md) family, with $k\ge1$ and parity bundle length $b\ge1$ both at most polylogarithmic in $t$. Each word is an XOR of $k$ odd-$\ell$ majorities, each vote the parity of its own bundle. Suppose $\ell\le t^{2-\xi}$ for some fixed $0<\xi<2$. We keep the independent uniform fiber laws. Set $s=2k$ and
\[
 w=\lceil 32s^2\sqrt\ell\rceil,\quad
 B=\lceil s^6\log^4(t+2)\rceil,\quad
 H=\lceil\log(t+1)\rceil+2Bs(wb+1)+B+4=o(t).
 \tag{11}
\]
There is **one randomized strategy** with success $\Omega(1/B^2)$ for each $H\le j\le t-B$, for every fixed pattern of forced labels, averaged over words and tape. In fact the bound over tape holds on a $1-o(1)$ fraction of such inputs at each level. It uses one conjunction of description literals or a constant per candidate. Thus uniform averaging over the levels on this distribution cannot give polynomial decay, even if one bypasses (1). Small levels are excluded from the pointwise-in-level claim.

**One trial at one position.** The XOR of the two statuses equals zero at a free position and one at a forced position. Guess the $s$ majority signs independently fairly. Reject if their XOR differs from the desired bit. In each group sample $w$ votes uniformly with replacement and require every sampled vote to equal the guessed sign. For each sampled occurrence, guess a uniform assignment of the entire bundle with the required parity and check it by literals. Even for repeated samples the conditional chance of guessing correctly is the product, since guesses are independent. For common bundle length $b$ this inserts a factor $2^{-sw(b-1)}$ per position.

Let $X_i$ be the absolute difference of the two vote fractions in group $i$, $a_i=((1+X_i)/2)^w$, $b_i=((1-X_i)/2)^w$. By expanding according to even and odd numbers of wrong sign guesses, the correct and incorrect target probabilities at a position are
\[
 p_\pm=2^{-sw(b-1)-s-1}
       \left(\prod_{i=1}^s(a_i+b_i)\ \pm\ \prod_{i=1}^s(a_i-b_i)\right).
 \tag{12}
\]
In particular $p_+>0$. Conditional on either specified status in each word, the margins have their original independent laws, since complementing all votes in a group toggles its sign while preserving its margin. The two words and all positions retain independent margins. This uses odd $\ell$.

A position is good if each $X_i\ge1/(16s\sqrt\ell)$. It is good with probability at least $3/4$. The largest binomial atom is at most $2/\sqrt\ell$ by the central binomial bound, and the number of possible signed differences $2a-\ell$ with $|2a-\ell|<u$ is at most $2u$ for $u\ge1$, zero for $u\le1$. Union bound over $s$. At good positions $b_i/a_i\le e^{-2wX_i}\le e^{-4s}$, so the ratio of the second product in (12) to the first is at least $1-2se^{-4s}\ge1/2$. Hence $p_-\le p_+/3$. Elsewhere $p_-\le p_+$.

**Why one comparison fails.** Even the *wrong* probability in one window can exceed the *right* probability elsewhere. With four groups of three, $b=1,w=3$, three unanimous groups and one 2-to-1 group give $p_-=1/432$, larger than $p_+=(8^4+6\cdot8^2+1)/(16\cdot27^4)$ for four 2-to-1 groups. We need uniform control of the correct baseline over many positions.

**Common normalization.** Clip margins above $u=\min(1,\sqrt{20\ln(t+2)/\ell})$ for this calculation only. With probability $1-o(1)$ no clipping occurs anywhere by the fair-sign Hoeffding bound. Let $\mu$ be the mean of the clipped $\log p_+$. It is independent of all labels and the level. The single all-correct guess gives the lower endpoint, and bounding all guesses by the best product gives
\[
 -s(wb+1)\ \le\ \log p_+\ \le\ -swb+sw\log(1+u)
 \quad\text{on clipped margins}.
 \tag{13}
\]
The range is $O(s^3\sqrt{\log(t+2)})$. By Hoeffding and a union bound, with probability $1-o(1)$ every window of length $2B$ has sum of logs within $B/8$ of $2B\mu$, and every window of length $B$ has at least $B/2$ good positions. Indeed the two error bounds are $O(t)\exp(-\Omega(B/(s^6\log(t+2))))$ and $O(t)\exp(-\Omega(B))$. Transfer back on no clipping. We now fix any such input.

**Simultaneous isolation.** Choose one uniform residue modulo $B$. Allow guesses $H\le g\le t-B$ in that residue. For each guess target free at $g-B+1,\ldots,g$ and forced at $g+1,\ldots,g+B$. Draw an integer $a$ uniformly from the nonnegative integers within $B/8+2$ of $-2B\mu$. The first $H$ tags encode $(g,i)$ with $0\le i<2^a$ using a fixed injection, rejecting unused strings. The bound (13) makes this fit. Require zeros from $H+1$ through $g$. For each header generate an independent trial on all $2B$ positions, requiring all checks to pass. **Use the identical trial on every suffix of this header.** Each candidate sees only a conjunction of literals once the tape is fixed. There is no tape-length bound. If needed, empirical averaging over polynomially many tapes preserves all input payoffs to within $o(B^{-2})$ by Hoeffding and a union bound over the $2^{O(tk\ell b)}$ possible descriptions.

With probability $1/B$ the true level $j$ is on the grid. Let $P_g$ be the product of the $2B$ trial probabilities in (12) for guess $g$, ignoring tag restrictions. It depends on the input and the guess alone. With conditional probability $\Omega(1/B)$, $a=\lceil-\log P_j\rceil$ by the window bounds. Thus $1\le2^a P_j<2$. At the true level each header has exactly one legal completion after the zeros. The probability of exactly one correct hit is $2^aP_j(1-P_j)^{2^a-1}\ge e^{-4}$ since $P_j\le1/2$ (already the XOR guess costs half). For any wrong grid guess the whole left or right half-window requests the wrong bit. Hence
\[
                2^a P_g\le 2^{1+B/4}\,3^{-B/2} .
                \tag{14}
\]
A union bound over at most $t$ guesses costs $o(1)$ even if a wrong header has exponentially many completions, because all use the same trial. Independence **between** correct headers is essential. Reusing one fair success bit twice gives zero probability of a singleton, versus $1/2$ for two independent bits.

The result is for the specified natural law. It is not a lower bound on minimum-input success. In particular near ties everywhere defeat the margin argument, and arbitrary free sets need not have the two ordered windows.

## Loop 5 · Two sparse checks in place of two fast transforms

Let $F=\mathbb F_{2^r}$ with binary basis $\beta_0=1,\ldots,\beta_{r-1}$, now of **constant** size. Let $A,B,C$ be linear codes of length $N$ over $F$. Assume
\[
       A*B\subseteq C,\qquad d_{\min}(C)\ge\Delta N,\qquad
       \operatorname{rank}(A|_I)=\operatorname{rank}(B|_I)=t ,
       \quad |I|=t .
       \tag{15}
\]
Here $*$ denotes span of coordinatewise products. Suppose the duals of $A,B$ have bases of bounded-weight rows, written $H_A,H_B$. Assume $N=O(t)$ and $\Delta>0$ constant. The set $I$ can be extended to an information set $J$ for $A$ by adding independent columns of a generator. Number the tag sites by $I$.

**Sparse verification.** Use a word $X$ constrained by $H_A X=0$, with $X_i=x_i\in\{0,1\}\subseteq F$ for $i\in I$ and zeros on $J\setminus I$. For each binary tag string $x$ there is exactly one such $X$. In the opposite direction, to check a site vector $W\in B^\perp$, introduce $u$ and require
\[
                          H_B^\top u=W .
                          \tag{16}
\]
The check has a solution exactly on the dual and that solution is unique, since the rows are independent. Both checks have linear total incidences. A column of $H_B$ may be dense. Sum its contributions by an XOR chain, charging each incidence once. Using every sparse row including redundant rows can give several witnesses for one tag. Taking a basis **from** the sparse rows preserves the incidence bound. There is no need to compute an inverse in the verifier.

**Description law.** At $i\in I$ choose either a free site $D_i=0$ or a forced site $D_i=1$ with legal label $y_i$. Set unused $y_i=0$ and take $D_i=y_i=0$ outside $I$. Write $X_{i\ell},y_{i\ell}$ for the basis bits. Independently sample
\[
 b\ \text{uniform on }C^\perp,\qquad
 a\ \text{uniform on }V=\{a\in F^{N\times r}:
                         (\textstyle\sum_\ell a_{i\ell})_i\in B^\perp\}.
                         \tag{17}
\]
At each site and basis bit print the two field constants
\[
 z_{i\ell c}=a_{i\ell}+\beta_\ell\big(c b_i+D_i(c+y_{i\ell})\big),
 \quad c=0,1.
 \qquad
 w_{i\ell}=z_{i\ell,X_{i\ell}},\quad W_i=\sum_\ell w_{i\ell}.
 \tag{18}
\]
The final check is (16). For any tag, $W$ is the sum of the aggregate offset, $b*X$ (coordinatewise here), and $(D_i(X_i+y_i))_i$. The first two are in $B^\perp$ by (17) and (15), since for any $v\in B$ the pairing of $b*X$ with $v$ equals the pairing of $b$ with $X*v\in C$. The last is supported on $I$, and the only such vector in $B^\perp$ is zero by the rank on $I$. Thus exactly the legal tags pass. In particular the two codes play different roles. Replacing $B$ by $A$ without checking the square containment would change the dual requirement.

**Clause implementation and upgrades.** Write one separate product wire for each bit of each $z_{i\ell c}$ gated by $[X_{i\ell}=c]$. For selector literal $s$, printed bit $p$ and wire $v$, impose $s\Rightarrow(v=p)$ and $\neg s\Rightarrow(v=0)$. A pair of guarded binary implications using a pinned literal with value $p$, then a single implication, suffice. Only the sign of that pinned variable varies. Sum the gated outputs afterwards. Public fixed field maps and all equality checks are binary linear operations of constant cost per incidence, with one output per gate. Use forbidden-tuple clauses for each binary operation. Do not force the ungated description digits into witness variables.

Keep the same masks on every upgrade and delete the forced term in (18). Every previously legal tag selected $c=y_{i\ell}$ at that site, so **all selected records** stay identical. Unselected products remain zero. Consequently even the partial sums, the unique dual coefficient vector, every check wire and the entire old full witness stay fixed. For fixed description the trace is affine over the binary tag face. The reason is that each bit of a product is a constant times a selector literal and all other operations, including the unique solution maps, are affine. There are $\Theta(N)$ binary variables and clauses. The masks in (17) are sampled by the instance maker, never given as additional witnesses.

**Full-witness law.** Fix any legal tag independently of the masks, conditional on the face. At this tag $w_{i\ell}=a_{i\ell}+\beta_\ell X_{i\ell}b_i$. This translation is in $V$ by (15). Hence $w$ is uniform on $V$, independent of $b$. The full trace determines $x,w$ and conversely is determined by them by the same fixed rule on every compatible face. The remaining records obey
\[
             z_{i\ell,1-X_{i\ell}}=w_{i\ell}+\beta_\ell(b_i+D_i).
             \tag{19}
\]
All coordinates of $b$ on fewer than $d_{\min}(C)$ sites are jointly uniform. A nonzero annihilator of a deficient projection of $C^\perp$ would extend by zero to a shorter nonzero word of $C$. This remains true conditional on the full witness. Therefore the entire records on any such set of sites, jointly with the trace, have a common law for every compatible face. Each varying clause reads at most one site. Fixing the sampler's coins and then a possible transcript fixes a set of queried clauses, including any repeats. Its probability is the fixed-set probability of exactly the prescribed answers. This proves the same result adaptively for a constant fraction of the **whole** clause budget.

The identity shift on every basis bit matters. In $\mathbb F_4$ with basis $1,z$, shifting only the first pair would give hidden differences $b+D,zb$ at a systematic site. Their known linear combination reveals $D$. Keeping both shifts yields only four possible pairs $(v,zv)$, equiprobably, for either flag. The proof uses no independence between bits of one site.

A uniform witness with independent fair forced labels has a uniform tag at every level, so the joint experiment hides the level as well. The promise concerns one description and one such witness, or conditioning on a fixed common legal tag. It does not cover a tag chosen after inspecting the masks, two reference descriptions, or arbitrary linear queries.

## Loop 6 · A constant alphabet, all tag lengths and simultaneous isolation

**External input.** Use the codes of [Li, *Good Multiplicative Locally Testable Codes from Coset Complexes over Matrix Algebras*, v1, Theorem 1.3](https://arxiv.org/pdf/2612.16305v1#page=3). Fix one sufficiently large power of two $s$, and $q=s^{64}$. The theorem gives three $\mathbb F_s$-linear codes $A,B,C$ on common lengths $N_m\to\infty$ with (15)'s multiplication and distance, common transitive permutation action and rate at least $\alpha=3/(4q^{15})$. Only these facts and the construction below are imported. In particular no claim about linear-time encoding, binary subfield subcodes, local test soundness or the minimum distance of $A*A$ is required. This is a dependence on a preprint, not an independent verification of its main theorem.

1. **Sparsity.** [Definitions 4.1–4.3](https://arxiv.org/pdf/2612.16305v1#page=19) impose linear local codes on the triangles incident to each edge, at most $q^3$ positions per edge. Extend local dual rows by zeros. Their common kernel is exactly the global code, so a maximal independent subset is the required sparse dual basis. This conclusion uses the actual local description.
2. **Joint systematic positions.** Take information sets $I_A,I_B$. The expected intersection $|I_A\cap gI_B|$ for a uniform group element $g$ is $|I_A||I_B|/N_m\ge\alpha^2N_m$. Each subset of this intersection has independent columns for both codes. This suffices without the stronger common information set in [Li, Remark 4.6](https://arxiv.org/pdf/2612.16305v1#page=20). Two fixed information sets can miss one another.
3. **Length gaps.** A sequence merely tending to infinity need not suffice. In [Definition 3.3, Lemma 3.4 and Section 3.4](https://arxiv.org/pdf/2612.16305v1#page=18), $N_m=|G_m|$, where $G_m$ consists of products of the indicated elementary $3\times3$ matrices over the truncated algebra $A_m$. The algebra quotient $A_{m+1}\to A_m$ induces a group surjection by mapping generators onto generators. The algebra kernel is spanned by words of length $m$ in the periodic string $zxzy\,zxzy\cdots$, at most four, one per starting phase. Each of nine matrix entries has at most $q^4$ lifts. Consequently
\[
         N_m\le N_{m+1}\le q^{36}N_m .
         \tag{20}
\]
Choose the first $m\ge3$ with $\alpha^2N_m\ge t$ and take $t$ common independent positions. Then $t\le N_m=O(t)$ with constants depending only on the fixed field, also for the finite initial range. This avoids losing relative privacy by concatenating many independent blocks.

Together these give the claimed linear cost and linear privacy radius. There must be at least $t$ variables at the all-free face. In this exact-face model all variables are fixed on the singleton face, so each variable must occur there, giving at least $t/3$ clauses. Constants from the theorem are enormous. This is an existence result.

**Simultaneous consequence.** For fixed prime $p$ and fixed degree $D$, take $D+1$ independent copies with a common tag, and separate auxiliary variables. At each forced position draw an independent uniform nonzero $(D+1)$-bit word for the inactive label. Legal labels carry all zeros. In copy $\ell$ set the flag precisely for a one at bit $\ell$ of the inactive word, using the forced legal label. Sample masks independently of each other and the words. The common solution face is exact and removing a forced label restriction means clearing that whole word. Conditional on any compatible private data and tag the copy laws factor, so the same radius in absolute records works, still a linear fraction for fixed $D$.

For clarity, allow readers accepting if **some** polynomial of total degree $\le D$ over $\mathbb F_p$ in the description bits is nonzero. Take random upgrade order and stop at $\lfloor t/2\rfloor$. Condition on the free set, labels and masks, leaving independent inactive words. Every old witness is fixed for all those words, even on setting the next one to zero. Each varying printed bit is a constant or signed projection of one source bit by (18). Thus the OR on the old face is a single list. For independent uniform field coefficients its value equals $p/(p-1)$ times the expected nonzero indicator of the linear combination. By the [55X puncture bound](../seam_55x_witness_hidden_3cnf_deg4_phase_and_ac0p_isolation/SEAM_REPORT.md), or [56X Loop 1, (2)–(4)](../seam_56x_zero_conjunctions_subquad_witness_secrecy_and_formulas/SEAM_REPORT.md), the sum of the absolute phase gaps over replacements by zero is $O_{p,D}(1)$ for that polynomial and each scalar multiple. Expand the zero indicator in characters and average over the next position. The same combination works for every position. Conditional on the upgraded data either old child is fair, since the cleared word contributes no dependence on its old label. Equation (1) gives
\[
                 q_j-q'_j\le O_{p,D}(1)/(t-j),\qquad
                 \text{value}=\Theta_{p,D}(1/t)=\Theta_{p,D}(1/n).
                 \tag{21}
\]
For the reverse direction choose a uniform length in $1,\ldots,t+1$ and independent fair affine binary hash rows on tags. At length $j+1$ the expected hit count is $1/2$, the expected ordered distinct hit pairs at most $1/4$ by pairwise independence. Their difference lower bounds singleton probability. These are constant tests at fixed candidates. The direction of the OR in (21) is essential. The conclusion does not extend by complementation to arbitrary per-candidate conjunctions of zero tests.

## Exact replay and pre-commit audit

I used the Lane X gauge, recall and join briefings, the [agent card](../../../../tools/AGENT_CARD.md), 58X's report, probe and P2 replay lesson, and the exact Lagrange, linear-system and small optimization tools in discovery. The standalone probe requires only Python's standard library. From the repository root run

```sh
p=rhofloor/sketches/blueprints/seam_59x_uncapped_poly_formula_and_depth2_ac0p_isolation/probe_seam59x.py
taskset -c 4 python3 "$p"
taskset -c 4 python3 -O "$p"
for seed in 59 159 259
do
  taskset -c 4 ./tools/mutate "$p" --seed "$seed"
  taskset -c 4 ./tools/mutate "$p" --seed "$seed" --core 4 --limit 10 --check-opt
done
```

Both baselines exited zero with empty stderr and identical 171 bytes. SHA-256 of stdout is `737c111a4e2b2ebf0be51fa8a8f727ba3d07a01bf7373b3941b6a853b6852310`, and of the probe source `c6ccde6376b0309b9f1249285a80786f3dd37b15552af0baf6cdcc29376ee24d`. There are **992,561 checks in 78 groups**. No check relies on Python assertions.

* The interpolation tests include individual hypergeometric probabilities, a complete two-bit histogram, the first separating moment and the inclusive tail boundary. The header experiment checks all 256 tags in its decoder, exact domain size and 120 unique completions. Connected components are also computed by traversal, with cycle and separated-vertex controls.
* The 8,320 trial probabilities are compared with direct counts of ordered vote samples. Additional histograms cover both separately conditioned status bits and repeated bundle guesses. Exact favorable and unfavorable windows test both directions of the comparison. Grid checks include both orderings and equality.
* The nine-position binary example has three repeated copies of the maps $(x,y,x+y)$ and $(u,v,u)$. It tests the two distinct checks, uniqueness and its failure on a redundant row, all slope projections up to the first leak at weight three, and 131,072 upgrades. At each of 36 tag/face pairs the entire joint law of the selected vector and the adaptive query indices and answers is checked. Each compatible pair has 512 outcomes of mass 16 out of 8,192 each, computed independently from uniform answer strings. Incompatible pairs have no outcomes. The selected vector and fixed tag determine all public checks and the dual proof. Separate $\mathbb F_4$ tests include the missing-shift leak. The allowed-word enumeration checks the truncation kernel bound through length nine.

**Final mutations.** All three default samples killed 4/4. The expanded samples, which include those edits, killed 10/10 per seed in each mode from 1,378 candidates, counting draws across seeds. Seeds 59 and 159 each gave ten exceptions. Seed 259 gave nine exceptions and a changed digest when a path edge changed from $i+1$ to $i-1$. An additional 30 targeted in-memory source edits failed in both modes. They changed interpolation signs and nodes, pattern indices, threshold equality, header bounds, label orientation, component signs, recurrence and trial constants, sample domains, bundle indices, grid endpoints, masks, dual checks, witness packing, adaptive indices, the slope distribution, upgrade logic and periodic words. In particular replacing every transcript by a constant or halving the sampled slopes failed the independent histogram test.

Earlier survivors included an extra unused sign in a lookup, an oversized inverse-header domain, a strict version of an inclusive inequality, and changed group counts or repetitions that left a coarse inequality unchanged. The replay now checks the domains, the exact boundary and the underlying probabilities. A disjoint-bit OR changed to XOR was equivalent, and the final implementation directly uses the binary sum. The audit samples mutations and checks finite identities. It cannot certify concentration asymptotics, external theorems or an unrestricted lower bound.
