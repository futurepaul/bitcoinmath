# Seam 42P · Tree evaluation with a rotating correction register

Stage 1, based at `ada3e3921c45f0387b31e65196559c6e8053cf0d`. [Exact finite checks](probe_seam42p.py). These are research claims for review. I make no priority claim. Logs are binary. In asymptotic resource bounds, small cases are absorbed into the constants.

## Results and scope

* **Ordinary space, circuit value.** For an XOR, NOT, AND circuit of size $s$ with $A$ binary ANDs and multiplicative depth $D$ (maximum AND count on a path, rounded up to at least one), the bound proved in §4 is
  \[
  O\left(\log^2 s+
  \min\{\sqrt{A\log(A+2)},\ D\log(2+A/D^2)\}\right).                 \tag{1}
  \]
  This allows arbitrary fan-out, unbounded XOR fan-in with explicit wires, arbitrary skips, and no bound on XOR depth. In particular **$D=O(\sqrt s)$ gives $O(\sqrt s)$**, even with $A=\Theta(s)$ and total depth $\Theta(s)$. The square-root bound also applies to a bit machine with $s$ explicitly scheduled binary operations and that AND depth. For each fixed circuit in this regime it gives a deterministic branching program of size $2^{O(\sqrt s)}$. Section 4 also handles a mixture with many growing word lookups by parallel matching-vector evaluation.
* **Ordinary space, adaptive motion.** Section 5 gives $O(\sqrt T)$ for $\sqrt T$ adaptive sweeps of $\sqrt T$ cells. Arbitrary linear-time block tests steer the machine. Chosen updates can depend on the whole active window and must have bounded Boolean degree except in $O(\sqrt T/\log T)$ rounds. A separate diagonal argument gives a linear-space language excluding poly-size logspace-uniform XOR–AND circuits with $A=O(n^2)$ and $D=o(n)$, even with arbitrarily large polynomial affine parts.
* **Catalytic space, unrestricted deterministic multitape time.** For $T\ge n$, the following are simultaneous upper bounds. Both use the rotation in §2. Entries for the last column mean time at most two to the power shown, up to constants in the exponent.

  | Restored bits | Free bits | Log time |
  |---|---|---|
  | $\exp(\exp(O(\sqrt{\log T})))$ | $O(\sqrt T(\log T)^{1/4})$ | $O(\sqrt T(\log T)^{1/4})$ |
  | $2^{O(\log^2 T)}$ | $O(\sqrt{T\log T/\log\log T})$ | $O(\sqrt{T\log T/\log\log T})$ |

  Compared to Henzinger–Pyne–Ragavan (HPR) v3 Corollary 5.3 the first row saves $\sqrt{\log\log T}$ in free space and the log-time guarantee at the same stated tape bound. The second gives a quasipolynomial tape with a strict free-space saving over Williams. HPR Corollary 5.2 still gives smaller free space $O(\sqrt T)$ with its much larger $2^{O(T^\epsilon)}$ tape for any fixed $\epsilon>0$.

**Boundary.** Neither row improves the ordinary simulation for general multitape machines. There is no ordinary logspace algorithm for arbitrary TreeEval claimed here, no general RAM or nondeterministic speedup, and no new unrestricted SAT lower bound. The results answering the structured version of the question are (1) and §5. Section 3 gives a lower bound internal to a decoding method.

### Conventions

A deterministic multitape TM has fixed finite alphabet, finite control, a constant number of linear tapes with one head each moving by at most one per transition, and initially the input and blanks. The simulator has read-only input, ordinary initially blank work tapes and, for function problems, sequential write-only output. Space counts work bits up to constant factors. Input heads have endmarkers. Sequential scans suffice for all addressing below. We include logarithmic counter and index costs. Time counts individual transitions. A catalytic simulator additionally has $C$ arbitrary bits on a read-write tape. For **every** initial string it must halt, give the same correct answer and restore that string bit for bit. Its free space $S$ excludes $C$. Ordinary simulation by initializing that tape costs $O(S+C)$.

For comparison a unit-cost word RAM here has $O(\log T)$-bit words, polynomially many addressable locations, a fixed instruction set of addition, subtraction and multiplication modulo $2^w$ for word width $w$, bitwise Boolean operations, zero-filling shifts, comparisons, branches and indirect loads and stores, and random read access to its input. Its time counts instructions and its bit space includes writable words and address registers. A nonuniform layered bit-probe branching program (BP) has one input-bit query at a node and two outgoing choices. Its time is path length, its state cost is log width with free level, and size counts nodes. An input-independent schedule of named bit operations is a much more restricted machine than a RAM. A nondeterministic time bound clocks all branches and asks for existence of an accepting one.

TreeEval has binary labels of length $\ell$, height $h$ in edges, constant fan-in unless specified, and arbitrary local function tables. A table bit or leaf bit may instead be supplied by a total procedure. Its space $P$ and time $U$ are charged additively in workspace and multiplicatively in time, since it is run afresh without touching borrowed registers. Path and argument indices are included. For an explicit complete binary tree the encoded length $N$ satisfies $\log N=\Theta(h+\ell)$ for $h,\ell\ge1$. Implicit instances can be exponentially larger than their presentations.

## 1. First attack · compress the time tree by merging levels

### What actually enters Williams's bound

[Williams, §3.2 and Corollary 3.6](https://arxiv.org/pdf/2502.17779#page=8) uses movement strings and last visits. The oblivious simulation in §3.1 is a warm-up. The main result avoids its time inflation. Here is a direct version of the reduction that allows crossing ordinary tape-block boundaries inside a time block.

Fix a cap $T$ and $\lceil\log(T+2)\rceil\le b\le T$, padding halted executions by stationary transitions. Use $B=\lceil T/b\rceil$ time intervals, the last truncated, and spatial blocks of $b$ cells with origins at multiples of $b$. On each tape enumerate the sequence of changes of head **starting block** from one interval to the next, each in $\{-1,0,1\}$. The starting block of interval one is known. This takes $O(B)$ bits in total. Two-way tapes may have negative indices. For one-sided tapes use an endmarker.

For each interval use all three blocks centered at its proposed start on each tape. They contain every visited cell even at the last move, since a head moves at most $b$ cells. An interval record contains all these blocks after the interval, the state and final head positions, or failure. It has $O(b)$ bits. Its parents in chronological order are the previous interval for control and, for each required block, the last earlier interval whose triple included it, or its initial contents. Unchanged blocks can be copied out. Repeated parents are harmless. These are constantly many parents, computable by rescanning the movements with counters. Check the starting blocks against the previous positions and simulate locally, propagating any failure. Use a total default such as failure on malformed local arguments. The previous-interval edge propagates every error. Induction proves that a surviving final record is exact, and the true sequence survives. Accept a verdict only for a halted run.

Unfold from the last interval. A path of constant-size child choices identifies a record, and replay of the path against the string gives its local table. Binary conversion groups the constantly many arguments into padded tuples and applies the gate at the top, increasing height and bit length by constants. Early leaves can be padded by projections. Thus
\[
 h=O(B),\qquad \ell=O(b),\qquad P=O(B+b),\quad U=2^{O(B+b)}.       \tag{2}
\]
We can fix padded dimensions $\Theta(B),\Theta(b)$. The $2^{O(B)}$ candidates are tried deterministically. If the clock is unavailable, start at $\max(n,2)$ and double the cap until a halted answer, at most a constant factor beyond the promised time. Every catalytic call is restored before reusing or expanding its tape. There is no branch that guesses an arbitrary computational history for free.

### Packed interpolation and its cost

[Cook and Mertz, STOC 2024](https://doi.org/10.1145/3618260.3649664), [full version, Lemma 5.1, Theorems 5.2 and 1.3, Appendix B](https://iuuk.mff.cuni.cz/~iwmertz/papers/cm25.tree_evaluation_is_in_space_lognloglogn.pdf), give $O(\log N\log\log N)$ and the more useful $O(a\ell+h\log(a\ell+2))$ for fan-in $a$. Here is a proof of the constant-arity case we use, by interpolation.

Split labels into $w=\lceil\ell/\lceil\log(\ell+1)\rceil\rceil$ digits of range $M=2^{\lceil\log(\ell+1)\rceil}$. Extend the table arbitrarily on padding. Over a prime field of order $p>1+aw(M-1)$ of polynomial size in $a\ell+2$, each output digit has a polynomial extension of total degree at most $E=aw(M-1)$. Sum its values on all digit tuples times products of the univariate Lagrange basis polynomials on the $M$ digits. It takes $O(a\ell)$ bits to enumerate these tuples for fixed $a$. Prime selection by enumeration is justified also by the elementary estimate in §3.

The recursive contract is to add the true digit vector into a specified register, preserving every other register from arbitrary contents. Use $a+1$ global registers. At a node, for each of $E+1$ distinct nonzero scalars $z$, multiply the other registers by $z$, add the child values recursively, add the extension evaluated on the resulting $x+z\tau$ times the Lagrange weight at zero into the target, subtract the child values and divide the other registers by $z$. Here $x$ concatenates the child digits and $\tau$ the original masks. Interpolation recovers the constant term at $z=0$. Reversing the target sign gives subtraction. Each child treats the other registers, including the parent's target, as arbitrary and restores them. Local loops finish before a recursive call. The path, phase and field index cost $O(\log(\ell+2))$ per level and the registers and local work cost $O(\ell)$ once for constant arity. Time apart from presentation is $2^{O(\ell+h\log(\ell+2))}$ including rescans. At the root one can use zero registers. In (2) this gives the familiar
\[
                  O(b+(T/b)\log(b+2)).
\]

**Adversarial check.** A black box of degree at most $E$ queried on at most $E$ nonzero points on the zero transcript cannot distinguish zero from the product of the corresponding linear factors. The latter is nonzero at zero. This applies to the interpolation interface, including adaptive queries, and says nothing about other access to a table.

**Repair tested.** The Stoeckl–Goldreich blocking in Cook–Mertz Appendix B and [HPR v3, §4.5](https://arxiv.org/pdf/2602.14320v3#page=29) can save a factor on explicit TreeEval. For grouping $j$ binary levels the ordinary budget here includes
\[
 F=2^j b+\lceil B/j\rceil\log(b+2).
\]
If $b\ge T^{1/4}$ then $F^2\ge4(2^j/j)T\log(b+2)=\Omega(T\log T)$. Otherwise $j\le\log T$ gives $F\ge T^{3/4}/\log T$ and larger $j$ gives $F\ge T$. Thus reoptimizing **this budget** cannot give the desired improvement. The proof does not lower-bound every implementation of blocking.

## 2. Second attack · remove the saved mask, then repair the wrong answer

### The matching-vector interface

I inspected [HPR, February v1, Theorem 3.5 and Remark 3.12](https://arxiv.org/pdf/2602.14320v1#page=9) and [November v3, Definitions 2.4, 2.8 and Theorems 4.1, 4.4](https://arxiv.org/pdf/2602.14320v3#page=22). The latter is the comparison version. Write $R=\mathbb Z/m$. For labels $x,y$ take $u_x,v_y\in R^d$ with $\langle u_x,v_y\rangle=0$ iff $x=y$. All scores are in $S\ni0$, with $S\cap(-S)=\{0\}$. Put $\mathcal A=S+S$. For shifts $b_j$ and functions $\phi_j:R\to R$, $1\le j\le k$, require
\[
 \sum_j\phi_j(z+b_j a)=0\quad(z\in R,\ a\in \mathcal A\setminus\{0\}),
 \qquad \sum_j\phi_j(0)=1.                                      \tag{3}
\]
Let $s_0\ge\log(dm+2)+\log(k+1)$ bound ordinary space for parameter, vector-coordinate and term access, including indices as needed. Assume these take time $2^{O(s_0+\ell)}$.

Equivalently, in $R[X]/(X^m-1)$ take $P(Z)=\sum_j(\sum_z\phi_j(z)X^{-z})Z^{b_j}$, using nonnegative shift representatives. The coefficient of $X^{-z}$ at $Z=X^a$ is the left side of (3). Only the constant coefficient of $P(1)$ is required to be one. A strong normalization $P(1)=1$ can fail even in a larger commutative ring of characteristic exactly $m$. If $a$ has additive order $p^e>1$ and $\gamma^m=1$, then $(m/p)(\gamma^a-1)^{p^e}=0$ by the binomial identity modulo $p$ and $p\mid m$. Divisibility of $P(\gamma^a)-P(1)$ by $\gamma^a-1$ rules out values zero and one respectively. This is the obstruction in HPR Lemma 2.7.

With two masked registers $A_i$ and true labels $x_i$, the necessary correction is
\[
                 g=\sum_{i=0}^1\langle A_i,v_{x_i}\rangle.
\]
At shift $j$, use $A_i+b_j u_{x_i}$. The correction is unchanged by the diagonal zero condition. A candidate $y=(y_0,y_1)$ has shifted dot sum $z_y+b_j a_y$ with $z_y=\sum_i\langle A_i,v_{y_i}\rangle$ and $a_y=\sum_i\langle u_{x_i},v_{y_i}\rangle$. Only the true pair has $a_y=0$, and then $z_y=g$.

**Failure of deletion.** For one odd prime take shifts $0,1,2$ and integer functions
\[
 \phi_0(z)=-[z=-2],\quad \phi_1(z)=[z=0]+[z=-1],\quad
 \phi_2(z)=-[z=1].                                                \tag{4}
\]
These obey (3) for $\mathcal A=\{0,1,2\}$ by pairwise cancellation for $a=1,2$. At $m=5,g=2$ their sum at $g$ is zero. With two one-hot labels, $u_x=e_x$, $v_y=\mathbf1-e_y$, and both true labels zero, a first mask with second entry two and second mask zero realizes this error even for a table supported only on the true pair.

### A rotation instead of a saved scalar

**Lemma 2.1.** For the above interface a binary tree has a catalytic evaluator with
\[
 \begin{split}
 S_{\rm free}&=O(P+\ell+s_0+h\log(k+2)),\\
 C&=O((d+m)\log((d+m)m+2)),\\
 t_{\rm run}&\le (8k+16)^h\,2^{O(h+\ell+s_0)}(U+1).
 \end{split}                                                     \tag{5}
\]
The single new global array has $m$ entries. There is no per-frame $\log m$ term. The analogous ordinary register cost is $O((d+m)\log m)$ additional bits. If necessary pad $d$ to hold the root encoding, which already fits in $\lceil\ell/\log m\rceil$ base-$m$ digits since $x\mapsto u_x$ is injective.

**Proof.** Use four length-$d$ registers consisting, in local roles, of target $Z$, masks $A_0,A_1$, and scratch $V$. Use a further length-$m$ array $Q$ of arbitrary residues. Every call adds $\alpha w_x$ to its designated target and restores everything else. Here $x$ is that node's true label, $w$ is $u,v$ or the root digit encoding, and $\alpha$ is a sign times one or a decoder shift. At a leaf use direct coordinate updates. Other roles are assigned from the remaining physical registers by a fixed rule. The child is allowed to change **all** nontarget registers temporarily, including $Q$.

Write $\rho_c e_i=e_{i+c}$ for cyclic rotation. To implement $\rho_{\sigma g}$ on $Q$ for $\sigma=\pm1$, perform the following for each child $i$ in turn.

1. Rotate $Q$ by $-\sigma\langle A_i,V\rangle$ and discard the scalar.
2. Call the child to add $v_{x_i}$ into $V$.
3. Rotate $Q$ by $\sigma\langle A_i,V\rangle$ and discard the scalar.
4. Call the child to subtract $v_{x_i}$ from $V$.

The inductive contract makes the net rotation exactly the difference of the dot products on the same restored data. No dot product crosses a call. Consequently the sequence $\rho_{-g}$, add $\sigma e_0$, $\rho_g$ implements
\[
                      Q\longleftarrow Q+\sigma e_g .             \tag{6}
\]
It consumes eight child calls, leaves the masks and $V$ unchanged, and works for every original $Q$.

For a fixed $Q$ define a sweep with sign $\eta$. For each $j$ add $b_j u_{x_i}$ to the two masks by child calls. With these shifted masks perform, **without any calls to the children**, the target update
\[
 Z\ \mathrel{+}=\ \eta\alpha
 \sum_{y_0,y_1}\sum_{a\in R} Q[a]\,
 \phi_j\left(\sum_i\langle A_i^{\rm shifted},v_{y_i}\rangle-a\right)
 w_{f(y_0,y_1)}.                                                 \tag{7}
\]
Enumerate the candidates, array indices and coordinates locally. Undo the two shifts by child calls. This sweep is linear in $Q$ and consumes $4k$ calls.

Run the negative sweep, (6) with plus, the positive sweep, then (6) with minus. The two sweeps differ by exactly the contribution of $e_g$. Equation (3) now kills every wrong pair for every mask and leaves the true one with coefficient one. In the last use of (6) the original masks have been restored. This proves the inductive contract and the call count $8k+16$. At the root save the old digit positions, read the difference after the call, and invoke the opposite update to restore the root too.

**Accounting check.** The only frames retained are the node path, physical role and output type from fixed sets, constant control phase, signs, and the active term index when present. A child multiplier $\pm b_j$ is specified by its caller's index, or an index copied to that child's frame. Regenerate it on demand, even after returns. No numerical multiplier, mask, array position, candidate, or local sum survives on the free tape across a call. A rotation can use repeated single steps with local counters. A position in the original tree is regenerated from the path, so neither a table pointer nor an input head position must be saved per frame. The local work per call costs $2^{O(h+\ell+s_0)}(U+1)$ including sequential access. The geometric call count proves (5).

For exact binary tape implementation let $L=4d+m$ and $B_0=\lceil\log(Lm)\rceil+1$. Use $L$ blocks of $B_0$ bits. A shared cyclic shift modulo $2^{B_0}$ makes each block less than $m\lfloor2^{B_0}/m\rfloor$, since each forbids fewer than $m$ shifts. Find one by scanning all choices before modifying the tape. Keep it in $B_0$ free bits. Write a shifted block as $qm+r$, $0\le r<m$. Every operation, including rotation, acts on **residues only**, freezing each physical quotient. After the root inverse, all residues agree with their initial ones, so subtracting the shift restores every bit. The conversion takes polynomial time in $Lm$, as in HPR Remark 3.3. This completes the proof.

HPR Theorem 4.4 uses $4k+4$ calls with $O(\log k+\log m)$ retained bits. The extra calls in (5) buy the removal of the second term. For the prime dense construction with $m$ large, adding $m$ physical slots can be counterproductive. For the composite constructions below the slots fit the claimed asymptotic tape budgets. The same mechanism rotates multiple arrays in parallel when one child call updates all their corresponding vectors. Section 4 makes the resulting parallelism explicit.

## 3. Third attack · optimize the modulus and test ordinary conversion

### Explicit composite families and uniformity

Here is an elementary version of the prime-power weight test in [HPR Appendix B](https://arxiv.org/pdf/2602.14320v3#page=37), sufficient without a dimension estimate from another paper. Take $r$ distinct odd primes $p_i$, $m=\prod p_i$, and powers $q_i=p_i^{e_i}$ with product greater than $\ell$. Put $q=\max q_i$. Index coordinates by nonempty subsets $J\subseteq[\ell]$ of size less than $q$, with a bit pattern $a$ on $J$. Set
\[
 \begin{split}
 d&=\sum_{j=1}^{\min(\ell,q-1)}2^j{\ell\choose j},\\
 v_y[J,a]&=[y|_J=\bar a],\\
 u_x[J,a]\bmod p_i&=[x|_J=a]\,[|J|<q_i]\,(-1)^{|J|+1}.
 \end{split}                                                     \tag{8}
\]
For distance $z$ the score modulo $p_i$ is $\sum_{1\le j<q_i}(-1)^{j+1}{z\choose j}=[q_i\nmid z]$. Indeed modulo $p_i$, $(1+X)^{q_i}=1+X^{q_i}$ by repeated powering. Below degree $q_i$ the coefficients are those of $(1+X)^{z\bmod q_i}$, and substituting $-1$ into the truncation proves the identity. Thus a nonzero distance cannot vanish in every coordinate of the Chinese remainder representation. Scores have residues zero or one, and a pair sums to zero only for two zeros.

Use all $k=3^r$ shifts whose residues are independently $0,1,2$ and take the product of (4) at those local indices and arguments. For any nonzero sum of two scores at least one prime sees one or two. Factoring the decoder sum coordinatewise proves (3). In fact the cancellations are **over the integers**, so the same coefficients can be reduced modulo two for a bit output.

We record elementary prime estimates to make the choices uniform. For integer $x=2n$ the central binomial coefficient is at least $2^x/(x+1)$. In its prime factorization each power $p^j\le x$ contributes at most one copy of $\log p$ to its log, by subtracting the floors in the factorials. Powers with $j\ge2$ contribute at most $\sqrt x\log x$ altogether, by counting at most $\sqrt x$ possible bases. Hence $\sum_{p\le x}\log p=\Omega(x)$, also for general large $x$ by rounding down. It follows that the $r$th odd prime is $O(r\log(r+2))$, and one can find a prime above $E+1$ of size polynomial in $E+2$ since primes through $E+1$ contribute at most $(E+1)\log(E+1)$. Trial division suffices.

All the following choices use $O(\ell)$ local work and $2^{O(\ell)}$ local time. One may enumerate subsets by bit masks and patterns in order, count coordinates, and compute products and Chinese remainders by integer arithmetic. Even enumerating candidate residues below $m$ suffices. There are at most $3^\ell$ coordinates, and also $d\le(2\ell+1)^q$ by encoding a sorted list of positions and pattern bits padded to $q$ entries. All integer widths below, including $\log m$, are $O(\ell)$. For finitely many small cases one prime power greater than $\ell$ suffices.

* For fixed $r$, take the first $r$ odd primes and for each take the smallest power with $q_i^r>\ell$. Then $\log d=O_r(\ell^{1/r}\log(\ell+2))$. This suffices to recover the HPR fixed-$\epsilon$ catalytic bounds by choosing $1/r<\epsilon$.
* Take $r=\lceil\sqrt{\lceil\log(\ell+2)\rceil}\rceil$ and use the same power rule. Here $q_i\le p_i\ell^{1/r}$, so $\log d\le O(q\log(\ell+2))=2^{O(\sqrt{\log(\ell+2)})}$, and $\log m=O(r\log(r+2))$. In (5) the free cost excluding presentation is $O(\ell+h\sqrt{\log(\ell+2)})$. The tape has $\exp(\exp(O(\sqrt{\log(\ell+2)})))$ bits.
* Take the shortest initial list of odd primes whose product exceeds $\ell$ and use $q_i=p_i$. The prime estimate gives $q=O(\log(\ell+2))$. Minimality gives $m\le \ell q$ for $\ell\ge1$. As the product is at least $r!$ and at most $\ell q$, the last half of the factorial gives $r=O(\log(\ell+2)/\log\log(\ell+4))$. In the other direction $q^r>\ell$ gives the matching order. Thus $\log d=O(\log^2(\ell+2))$ and (5) costs
  \[
  O(\ell+h\log(\ell+2)/\log\log(\ell+4))\quad\text{free bits},
  \qquad 2^{O(\log^2(\ell+2))}\quad\text{restored bits}.            \tag{9}
  \]
  With a saved residue at every level the term $h\log m$ alone in that budget would be $\Theta(h\log\ell)$.

In these formulas log time has the same upper bound as free work when presentation uses that much space and singly exponential time in it. For (2) put $L=\lceil\log(T+2)\rceil$. Choose $b$ of order $\sqrt{T\sqrt L}$ and $\sqrt{TL/\log(L+2)}$ respectively in the last two cases. Rounding each log by bit length, using integer roots, and capping at $T$ for small cases suffice. Then $b+B\log(k+2)=O(b)$ in both cases, including the term for the enumerated movements. This proves the two rows in the introduction. In particular (9) does not rely on a time-constructible original bound. Compare [HPR Corollaries 4.7–4.9 and 5.2–5.3](https://arxiv.org/pdf/2602.14320v3#page=31). Its second tradeoff pays for $r\log r$ per level in the case $r\asymp\sqrt{\log\ell}$.

### Two failures of ordinary conversion

**Dimension.** For all three explicit choices with $r\ge2$ the first two degrees in (8) already require $\Omega(\ell^2)$ entries. At $\ell=\Theta(b)$ this prevents an ordinary saving by literal allocation. Even varying $b$, the allocation plus path budget is at least of order $b^2+T/b=\Omega(T^{2/3})$. This is a cost of these arrays. It is no lower bound on compressed representations.

**Prime-modulus barrier.** Suppose instead $m=p$ is prime. Write $s_1=|S\setminus\{0\}|$, with $2^\ell$ labels. Then
\[
              2^\ell\le(d+1)^{s_1},\qquad
              k\ge |\mathcal A\setminus\{0\}|+1\ge s_1+1.               \tag{10}
\]
For the first inequality the matrix with entries $\prod_{a\in S\setminus\{0\}}(1-\langle u_x,v_y\rangle/a)$ is the identity. Expanding each factor as a sum of $d+1$ separated terms bounds rank. For the second, coalesce equal shifts and remove zero functions. Represent the remaining $k'$ functions by polynomials of degree at most $p-1$ using interpolation. Let $e$ be the largest degree and $c_j$ their coefficients at $e$. For $r_0=|\mathcal A\setminus\{0\}|$ we have $e\ge r_0$ because $\sum_j\phi_j(b_j a)$ has these $r_0$ roots and value one at zero.

If $k'\le r_0$, consider the coefficient of $z^{e-l}$ in $\sum_j\phi_j(z+b_j a)$ for $0\le l<k'$. As a polynomial in $a$ of degree at most $l$ it vanishes at all $r_0$ values, since the polynomial in $z$ has degree less than $p$ and vanishes everywhere there. Its top coefficient is $\binom{e}{l}\sum_j c_j b_j^l$. The binomial is nonzero modulo $p$. The resulting Vandermonde equations imply every $c_j=0$ since the shifts are distinct, a contradiction. This proves (10), even for arbitrary decoder functions. For $\mathcal A=\mathbb F_p$ equality $k=p$ is attained by $b_j=j,\ \phi_j(z)=[z\ne0]+[j=0]$ for $j\in\mathbb F_p$, by bijectivity at nonzero slope.

Thus $d\le\ell^{O(1)}$ forces $\log k=\Omega(\log\ell)$ for prime fields. Removing the saved correction cannot remove the term-index cost in the ordinary prime budget. Neither the Vandermonde argument nor the division in the rank proof extends as stated to composite rings. This is an obstruction to a particular scheme, not a general TreeEval lower bound.

## 4. Fourth attack · pay for broad layers once in ordinary space

### Scalar circuits

Size $s\ge2$ includes inputs and gates. Use a standard indexed acyclic representation with polynomially many wires (parallel XOR copies can also be reduced modulo two). Without supplied order one can sort by longest path length with ties by index. Here and below an exact-length path predicate can be computed recursively by trying the middle vertex and checking the two half lengths. Lengths zero and one are direct. Recursion stores $O(\log s)$ bits at each of $O(\log s)$ levels. For AND counts do this on states (vertex, count), incrementing on entry to an AND, using a new source pointing to inputs and constants. Enumerate lengths through $s+1$ and counts to obtain the maximum. These calculations are deterministic $O(\log^2 s)$ space, with access to the description by rescans. One may ignore gates that cannot reach the output.

Cut every AND output, giving a name $Y_i$ to its bit. Each AND is now
\[
                Y_i=L_i(x,Y)\ R_i(x,Y) \quad\text{over }\mathbb F_2,        \tag{11}
\]
with two affine forms using only earlier ranks. Rank is the maximum number of ANDs on a path ending at that AND. The output is another affine form. To regenerate coefficients take parity of the paths in the affine part from the appropriate source to the requested pin. Replace NOT by XOR with a constant one, keep repeated edges with multiplicity, and treat cut outputs as new sources. By induction at each XOR the coefficients are exactly these parities. For length $l\ge2$ sum modulo two over middle vertices the products of the two half-length path parities, then sum over lengths including zero. This uses $O(\log^2 s)$ space by the same halving argument. A product of two subcalls retains just one bit and the counters. If a cut gate reaches an input pin of another gate via this graph, its rank is strictly smaller. Syntactic ranks suffice even if coefficients cancel.

**First repair for arbitrary depth.** Put consecutive ANDs in topological batches of $b$ with $b=\lceil\sqrt{A\log(A+2)}\rceil$ when $A>0$, taking the last batch shorter if needed. For batch $i$ there are at most $2b$ input forms. Build their external contributions as a vector initialized by the constants and raw inputs. For each $j<i$ append a binary node adding the matrix times the $b$-bit value of batch $j$ to the previous partial vector. Finally a local node computes all of batch $i$ from this vector in order, adding within-batch contributions using the already computed bits. The output is a last such sum. Nodes are implicit, so dense matrices cost only the coefficient algorithm plus $O(b)$ local bits. This replaces the wire-carrying cables in [Shalunov, Lemma 3.1 and Theorem 4.1](https://arxiv.org/pdf/2504.20950#page=7) by partial affine sums.

The order of addition matters. In increasing $j$, if batch $j$ has depth at most $2j$, partial sum $j$ has depth at most $2j+1$ by induction, starting with depth zero. Thus batch $i$ has depth at most $2i$. The path indexes are left and right choices, each current node descriptor recoverable by replay in $O(\log s)$ extra bits. Apply §1 to the unfolding with label length $2b$ padded and height $O(1+A/b)$. The cost is $O(\log^2 s+\sqrt{A\log(A+2)})$. When $A=0$ direct affine evaluation suffices. The proof works even if the number of affine coefficients is quadratic in $A$.

**Second repair for limited multiplicative depth.** Evaluating each form recursively one coefficient at a time can cost $\log s$ bits per level. Instead partition each rank $i$ into batches of at most $b$ gates, where now $b$ is freely chosen. Write $M_i$ for the number of batches at that rank. The contract of a batch is to XOR its output vector into a designated arbitrary bank and restore every other bank. All banks in this section are counted in **ordinary** space.

First observe how to translate an arbitrary bank $H$ by a vector of affine forms in the outputs from earlier batches. Add the input and constant parts directly. For each earlier batch $j$ with contribution matrix $F_j$, use a temporary arbitrary bank $V$ distinct from $H$. Perform
\[
 H\gets H-F_jV,\quad V\gets V+Y_j,\quad
 H\gets H+F_jV,\quad V\gets V-Y_j.                                \tag{12}
\]
The two changes to $V$ are recursive calls. The other two operations finish all row and column loops locally. This realizes $H\gets H+F_jY_j$ for that contribution and restores $V$. It is valid for any additive homomorphism $F_j$ on the source bank, with the obvious sign reversal for subtraction. Child calls can temporarily borrow $H$ and the parent's output, restoring both.

For (11) let $L,R$ be the two vectors of forms in a batch. On two arbitrary masks $H,K$, visit
\[
                (H,K),\ (H+L,K),\ (H+L,K+R),\ (H,K+R)
\]
and return to $(H,K)$ using (12). At each visited corner XOR the coordinatewise product of the current pair into the target. Each mask-only and mixed term occurs an even number of times and the target changes by $LR$ alone. There are four banks of $b$ bits, including target and temporary. One final affine readout can use (12) directly. This is the degree-two finite-difference form of masked polynomial evaluation. It needs no field of size growing with $b$.

**Control cost.** Each descent during a fill needs only a constant-size phase (which form, sign, bank and point in (12)), the drop in rank in unary, and the earlier batch number in $\lceil\log M_i\rceil$ bits at the destination rank $i$. Use a dummy output rank $D+1$. Encode an edge by the unary gap ending in a zero followed by the fixed-width number and phase. Reparse from the root when popping if needed. Regenerate $M_i$, the earlier-batch iterator and the two matrix addresses from the ranks and indices. Rank computations and scan pointers are never saved recursively. All gaps on a path sum to at most $D+1$ and each rank is entered at most once. Since $\sum_i M_i\le D+A/b$, concavity of log gives
\[
 O\left(\log^2 s+b+D+\sum_{i=1}^D\log(1+M_i)\right)
 = O\left(\log^2 s+b+D\log(2+A/(bD))\right).                     \tag{13}
\]
Choosing $b=D$ proves the second bound in (1). The choice can equally be capped at $A$ for $A>0$. The minimum can be selected using integer bit lengths and roots within constant factors. The bound $D\log(2+s/D^2)=O(\sqrt s)$ for $D=O(\sqrt s)$ follows since $u\log(2+1/u^2)$ stays bounded as $u\downarrow0$. For $D=o(\sqrt s)$ the expression is $o(\sqrt s)$.

All recursive routines halt by rank descent. A deterministic halting decision computation in $S\ge\log s$ bits with polynomial-size read-only description has at most $2^{O(S)}$ configurations, hence time at most that much. For each fixed circuit retain its description as constants in transitions and query only the variable input bits. Unroll the configuration graph by time, padding early halts and making irrelevant queries when no input bit is read. This gives BP size $2^{O(S)}$ including the time axis. For bounded fan-in the comparison baseline for total gate count is $O(\sqrt{s\log s})$ ordinary space in [Shalunov, Theorem 1.2](https://arxiv.org/abs/2504.20950), which already sharpens Williams's circuit corollary. Bounded maximum fan-in and total depth $O(\sqrt s)$ would also admit ordinary path traversal. Here even binary XOR chains may take linear depth, and after contracting them a form may see the entire earlier computation.

### Parallel word lookups with feedback into the affine forms

A separate extension uses the rotation essentially in the stated implementation. It demonstrates how to fit many HPR registers into a smaller ordinary budget when their alphabet describes a word, instead of a whole time block.

Allow $W$ extra sites of the following form, interleaved with the $A$ products in a ranked acyclic list. Each site reads two named earlier word outputs (or supplied word inputs), and one control bit given by an arbitrary affine form in the input and earlier scalar outputs. An arbitrary site table returns an $\ell$-bit word and one published scalar bit. Later forms in products or controls may use any published bits. Thus word and bit computations may depend on one another. All site dependencies decrease rank when traced backwards, with $D$ ranks. No dense linear map on the **bits of the private words** is assumed. Take the tables explicitly or by a total bit provider. Let $P$ include local presentation and structural indexing space, including $\log^2(s+2)$ for $s$ sites and inputs and $\ell$ bits for argument storage. Use (8) at fixed $r$ so that $m,k$ are constants.

**Batch theorem.** For arbitrary positive integers $b,w$ one has ordinary space
\[
 O_r\left(P+b+w(d+m)+D\log\left(2+\frac{A}{bD}+\frac{W}{wD}\right)\right).   \tag{14}
\]
The scalar part uses batches of $b$, the word part batches of $w$. Constantly many banks suffice. A word batch returns the pair $(u_x,v_x)$ per site over $R$ and the published bits over $\mathbb F_2$, by translation. The return type of a scalar batch is as before. A physical bank can have slots for all these types. Dedicate a constant number of banks for local roles and an extra bank for (12), reassigning the target on recursion. Unused slots, including padding of a short batch, are preserved.

**Proof.** The grouped scalar routine is unchanged. Equation (12) now also loads, by addition to dirty banks, vectors of control bits and arbitrary fixed gathers of $u$ or $v$ of named word predecessors. Each gather is a homomorphism of the appropriate components and handles repeated sources without extra calls. Primary words are handled directly. For word batches use two $w$-lane masks $A_i$ and a $w$-lane temporary $V$ with length-$d$ rows. The dot products of §2 are now taken separately in each lane. Rotate a marker array per lane indexed by $(a,e)\in R\times\mathbb F_2$ with entries in **both** $R$ and $\mathbb F_2$. Rotate the $a$ axis by each lane's own $g$ using the steps of §2, with each update of $V$ implemented by a gather. Rotate the bit axis by the true control $c$ in each lane by first rotating by the negative of a dirty bit bank, translating that bank by the control vector via (12), rotating by the new contents and clearing the translation. These operations do not retain the rotation vectors across calls.

Consequently (6) can mark $(g,c)$ in each lane by adding one in each coefficient group. In the two sweeps use (7) independently in each lane, summing now over $(a,e)$, taking the table at control $e$, and accumulating both output vectors and the published bit with their own marker components. Use the integer coefficients of (4) and their products before reduction in each output group. The unchanged part of every marker cancels, the difference selects $e=c$, and the integer cancellation in §3 selects the true pair in each component. The two shifted masks are filled and cleared by gathers. All large loops over lanes, candidate pairs and coordinates run **between** calls. The number of fills per batch is bounded in terms of $k$ alone. For instance the two sweeps use $8k$ mask fills and the marking and clearing use $16$ vector fills and $8$ control fills. Calls to earlier batches occur only inside (12), twice per contributing batch per fill. This proves the inductive translation contract including restoration. The new $\sum M_i$ is at most $2D+A/b+W/w$, so the path proof of (13) proves (14). A final bit can be read via a zero target or affine readout. With the stated space including log input length, time is at most singly exponential in it by configuration counting.

For example take $\ell\le\log^a(s+2)$ for fixed $a>0$, $r>a$, $A\le s$, $W\le s^{1-\epsilon}$ for fixed $\epsilon>0$, $D=O(\sqrt s)$ and $P=\operatorname{polylog}(s+2)$. Then $d=s^{o(1)}$. Choose $b=\lceil\sqrt s\rceil$, $w=\max(1,\lfloor b/(d+m)\rfloor)$. The sum of batch counts is $O(\sqrt s)$ and (14) gives $O(\sqrt s)$ ordinary bits. One can simply bound each $\log(1+M_i)$ by $O(M_i)$ here. This is a bound in the number of **sites**, with table access charged through $P$. It does not make giant tables constant-size Boolean circuits. For arbitrary implicit tables even the time to supply a bit must be charged. Storing a separate clean $g$ in every lane at every level would give a budget containing $wD$ residues, which can exceed this bound by a polynomial factor.

## 5. Fifth attack · allow adaptive motion and test the limits

### Two structured time models

An obliviously scheduled bit computation with $T$ named bit operations, $n\le T$ inputs and constant fan-in XOR, NOT, copy and binary AND instructions unrolls to $O(T)$ gates. Addresses have $O(\log T)$ bits. A reused bit address refers to its most recent write, found by a counter scan. Require the instruction and addresses at a time index to be generated from length and index in $\operatorname{polylog} T$ space, with the clock similarly supplied or generated. The AND depth is measured on these actual data dependencies. Formula (1) gives $O(\sqrt T)$ ordinary space for AND depth $O(\sqrt T)$, with the polylogarithmic overhead absorbed. This is a restricted case of oblivious access of the kind distinguished in [Williams, Remark 1.6](https://arxiv.org/pdf/2502.17779#page=2).

For an adaptive model take $H=b$ rounds on $b$-cell blocks of constantly many linear tapes, with $T=b^2$ and $n\le T$. A supplied $b$, or a length-dependent $b$ computable in $O(b)$ bits, fixes the layout. Each tape starts at block zero. The initial arrays are input and blanks. Allow a finite set of modes, a finite state and the following deterministic round.

* A fixed $O(b)$-time sequential test reads the currently selected blocks with the round, state and length parameters, returning the mode, next finite state including verdict if halting, and one displacement in $\{-1,0,1\}$ per tape.
* In the chosen mode a fixed $O(b)$-time multitape procedure maps the old blocks to their replacements. This function must be total on **all** binary blocks, with fixed-bit symbol encoding and a specified extension on invalid codes. It may use the public parameters, state and mode. All scratch is discarded. Move to the selected neighboring blocks or stay. Pad after halting by identity updates and take the verdict by the cap.

With $b$ in unary for scheduling and the input length supplied or counted once, this runs on an ordinary fixed multitape TM in $O(T)$ time. Copy active blocks to scratch, run test and update, write back, reset scratch and reposition in $O(b)$ time. Counters can use unary sweeps. Input length can be counted in linear time with a binary counter returning to the low end after increment, by the geometric bound on carries. The simulation proof also works for $O(b)$-space local procedures with an exponential time allowance, without the direct $O(T)$ implementation in that case.

**Adaptive sweep theorem.** Suppose that on each actual transcript all but at most $K$ of the chosen replacement maps have Boolean multilinear degree at most $d_0$ in the bits of the current blocks with the public parameters, state and mode fixed. The degree condition concerns the whole chosen map, including arguments where another mode would be selected. Tests have no degree restriction. For given $1\le d_0\le O(b)$ and $0\le K\le b$ the outcome is computable in
\[
              O(b\log(d_0+2)+K\log(b+2))                           \tag{16}
\]
ordinary bits. In particular fixed degree and $K=O(b/\log(b+2))$ give $O(\sqrt T)$. Even $d_0=\operatorname{polylog} T$ and this $K$ give $O(\sqrt T\log\log(T+4))=o(\sqrt{T\log T})$. For example arbitrary prefix and suffix XOR scans interleaved with a constant number of layers of local Boolean updates have bounded degree, despite dependence on distant positions. Exceptional rounds can run an arbitrary linear-time transducer.

**Proof.** Enumerate transcripts of modes, finite states and moves with $O(H)$ bits. Temporarily ignore whether tests validate them. For each round and tape the incoming block is initial or the result of a previous round found by last visit. This is an implicit constant-arity DAG with labels of $O(b)$ bits and depth at most $H$. A node can output all replacement blocks, with its successors selecting the required subblocks by projection. For every round classify its chosen map by enumerating the multilinear coefficients of every output bit. For a subset $J$ the coefficient is the XOR of the bit on the inputs with supports contained in $J$. Indeed summing the resulting coefficients for subsets of any support $I$ counts each support $J\subseteq I$ exactly $2^{|I|-|J|}$ times. This gives both interpolation and uniqueness. Scanning uses $O(b)$ bits and $2^{O(b)}$ time per map. Store one flag per round and skip transcripts with more than $K$ exceptions. The true one remains.

Here are details needed to combine the two kinds of nodes without a large field index at every level. Use a common contract of XOR into a raw binary target of label length from arbitrary initial contents. Use constantly many global banks. Each child can translate a dirty binary mask by **any required linear embedding** of its label by (12), with a spare raw bank, taking two calls. Only embeddings fixed by the node type and pin are used.

For inexpensive nodes take a binary field of size $2^e>d_0+1$ with $e=O(\log(d_0+2))$. Embed each bit as a separate field coordinate, and use the actual multilinear polynomials just described. For exceptions, pack raw bits into digits of $f$ bits over a binary field $F$ where $f$ is the least power of two at least $\lceil\log(b+2)\rceil$. Use an extension $E$ of degree four over $F$. On $m'=O(1+b/f)$ input digits the table has an extension of degree at most $m'(|F|-1)$ by the Lagrange construction of §1 over $F$. This is less than $|E|-1$ for sufficiently large $b$. Pad the last digit by zeros and extend on unused arguments by fixed defaults. Small sizes can use a larger constant extension.

For clarity these fields can be constructed in towers. In any finite field of characteristic two the additive map $x\mapsto x^2+x$ has kernel $\{0,1\}$, so an element outside its image gives a rootless quadratic $X^2+X+a$ and a degree-two extension by polynomial remainders. Iterate, enumerating candidates when needed. Round $e$ up to a power of two as well. Elements have binary coordinates in the tower basis with subfield elements in the first coordinates. Addition is XOR and inclusion and coordinate projection are binary linear. Field degrees over the binary field are $O(\log b)$, so even storing all defining elements, with recursive arithmetic by schoolbook multiplication and reduction, costs at most $O(\log^2(b+2))$ temporary bits and polynomial time.

Apply masked line interpolation as in §1 at either kind of node. Scale the other masks by the nonzero interpolation point, add embedded child labels by (12), evaluate the extension and multiply by the interpolation weight. **Project each weighted contribution** to the designated raw output bits and XOR it into the target. This works because projection commutes with the sum and recovers the desired digits on the true output. Undo the embedded translations and scalings. A raw target, padded inside a larger physical bank, is preserved outside its target positions. In a child call all banks other than its target are arbitrary scratch restored on return. Thus field formats never have to agree across adjacent nodes. All polynomial evaluation and field conversion occurs between calls.

The global banks and local scratch cost $O(b\log(d_0+2))$ bits, including $O((1+b/f)4f)=O(b)$ at exceptions. Each descent saves phase, pin and an interpolation index, using $O(\log(d_0+2))$ bits normally and $O(\log(b+2))$ at exceptions. Use a type bit and recover node identities from the path. Strictly decreasing round numbers give at most $K$ exceptions per path. These estimates yield (16).

Finally materialize each round's incoming blocks one at a time with this evaluator and rerun the test. Compare every returned choice to the transcript. Reject any mismatch. Induction on the first differing round proves every passing transcript genuine. The true transcript passes. Its tests may move right precisely when **all** current cells are one, for instance. Testing this condition separately avoids embedding its high degree in every recursive update. The computation halts, so the ordinary time bound is singly exponential in (16) by configuration counting. An unverified guess would be unsound even for a test that always returns zero.

**Hostile examples.** Local head motion by itself does not bound the degree of a whole time block. A left-to-right transducer can replace each bit by the AND of the prefix, using one control bit initialized to one. The last output on $b$ fresh bits has multilinear degree $b$ over $\mathbb F_2$ by uniqueness of the Boolean multilinear expansion (successively restrict a variable to zero and one). Even branching on a single guessed bit and choosing between two bounded-degree maps need not suffice. In fact for **any fixed number** $K$ of vector maps of degree at most $d_0$ there is a block computation that cannot choose among them even with arbitrary guards. Compute $K$ ANDs of disjoint groups of $d_0+1$ bits each, writing the results at the respective group ends. This is a fixed linear-time transducer for fixed $d_0,K$. If map $j$ were correct on some piece of a cover, the difference between the true $j$th result and map $j$'s corresponding coordinate would vanish there. The product of these $K$ differences would vanish everywhere. But the product contains the full multilinear monomial of degree $K(d_0+1)$ exactly once. All terms using a map coordinate have lower degree even before reduction by $x_i^2=x_i$. Contradiction. One fixed machine can also accept delimiter-marked groups of arbitrary lengths and reset on every delimiter, then restrict its marker track as above.

This disproves a bounded menu of bounded-degree **block maps** as a universal explanation. It does not disprove a different factorization or simulation. An unbounded sequence of adaptive addresses would also invalidate the constant-size movement alphabet used here. With $B$ arbitrary distinct time slots each choosing independently among $B$ blocks there are $B^B$ schedules. A direct lossless listing requires at least $B\log B$ bits in the worst case, versus $O(B)$ for neighboring motion. This counting statement concerns the family of schedules, not every fixed RAM program.

### A uniform lower-bound consequence

There is a language in deterministic $O(n)$ space outside every polynomial-size, logspace-uniform XOR–NOT–AND family satisfying
\[
             D(n)\log(2+A(n)/D(n)^2)=o(n).                        \tag{15}
\]
Here uniformity means a halting logspace generator on $1^n$ producing the circuit in a standard indexed format. Equivalently for our use it suffices to access gates and wire bits and the size in logarithmic space. In particular (15) holds for $A=O(n^2)$ and $D=o(n)$, by $u\log(2+C/u^2)\to0$ at zero. For an illustrative scale $A=n^2$, $D=\lceil n/\log\log(n+4)\rceil$, both the total-size square-root guarantee and the individual $O(D\log s)$ address stack exceed linear space when $s\ge n^2$. The bound here is sublinear. These are comparisons of upper-bound formulas.

For completeness, fix a standard universal simulation with binary work tapes and a read-only input. On length $n$ strings consisting of a self-delimited decider description followed by zeros, simulate that machine on the same input within an $n$-bit encoding budget for its instantaneous configuration. Flip its answer if it halts in budget within $2^{n+1}$ steps and return zero on malformed descriptions, overflow or timeout. For example delimit the code by a unary length and a zero, and use length-prefixed tape strings with head offsets, state and input position. The description may be rescanned. For each fixed simulated decider using space $s(n)$ the encoding needs $O_M(s(n)+\log(n+2))$ bits. The bounded universal simulation, including a step counter and scratch for updating the representation, uses $O(n)$ bits. There are fewer than $2^{n+1}$ possible configurations in budget. Every $o(n)$-space decider would therefore be contradicted on its own sufficiently long padded descriptions. Regenerate the uniform circuit on demand in (1). Polynomial size makes the indexing overhead $o(n)$, so (15) would give precisely such a decider. This is an unconditional **uniform** restriction. It does not exclude nonuniform circuits, nor arbitrary unrestricted-depth quadratic-size families.

### What this does and does not add to earlier work

* 33C (`378941a`, §§1–4) and 34C (`f4271de`, §§1–5) concern SAT encoded in $T$ bits and adaptive bit-probe BPs. Their deterministic and two-sided-error $\Omega_\delta(T\log T/\log\log T)$ bounds at $s\le T^\delta$, $\delta<1$, are lower bounds on probes. Our BP statement is an upper bound on **size** for restricted circuits. It does not improve either SAT probe bound.
* 36C (`a293ed5`, §§1–4, 7) refutes the positive-space pruning in Buss–Williams Lemma 8.22 and gives improved simultaneous RAM SAT exclusions in all six positive-space rows. Its checkpoint calculation needs an actual clock for a deterministic suffix. Even the ordinary $O(\sqrt T)$ here guarantees only $2^{O(\sqrt T)}$ replay time. A constant number of polynomial-size checkpoint lists splits that guarantee by at most a polynomial factor. Also the RAM suffix need not have shallow AND dependence or locally sweeping addresses. No new row follows.
* 36E (`68b5de3`, §§1–4, 6) requires selector rate $R<K/d$ for a clock $2^{Kn}$ and solver exponent $d$. At $R=K/d$ the strict gap is zero. A logarithmic saving in simulator bits changes no fixed linear exponent and gives no bound on oracle communication or on the selector's arity. In particular the catalytic rows do not provide ordinary short summaries with the required clock.

I checked the source versions above and [Shalunov's CCC version](https://doi.org/10.4230/LIPIcs.CCC.2026.3). The [one-writable-tape result](https://github.com/openai/math/tree/main/preprints/Simulating-One-Tape-Time-in-Two-Fifths-Power-Space-September-25-2026) concerns a different machine restriction. The arXiv records for [2508.14831](https://arxiv.org/abs/2508.14831) and [2604.02606](https://arxiv.org/abs/2604.02606) mark those proposed improvements withdrawn. No conclusion here uses either one.

## Reproduction

From this directory run both commands.

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 3 python3 -W error -B probe_seam42p.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 3 python3 -O -W error -B probe_seam42p.py)
```

Both modes checked 178,280 recursive calls on shared dirty registers, including the root inverses. The probe also checked all 1,849 linear systems at the forbidden support threshold of (10) over primes 3, 5 and 7, every two-bit table under packed interpolation in the 16-element field, and small examples of (12), transcript validation and the menu obstruction. It uses explicit failures active with optimization. The Python harness can retain reference copies and materialize small tables for verification. Its own memory usage is not the space proof.
