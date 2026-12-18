# Seam 43P · Ordinary space for weighted circuits and a limit on matching vectors

Stage 1 research report, based at `ada3e39`. [Exact checks](probe_seam43p.py). The proofs below are for review. I make no priority claim.

## Results

1. **Ordinary space.** Take a Boolean circuit with $s$ gates and polynomially many explicit wires. Allow XOR and NOT at arbitrary depth, binary AND and OR, and wide gates computing arbitrary symmetric functions or polynomial-weight threshold functions. In fact each wide gate may test a polylogarithmic number of polylogarithmic-bit integer linear sums. Write $D$ for maximum nonaffine gate count along a path and $H$ for maximum wide gate count. Put
   \[
       D_0=1+D,\qquad \tau=\left\lceil\log(2+s/D_0^2)\right\rceil.
   \]
   For polylogarithmic local access space, the deterministic **ordinary** bit cost is
   \[
       \operatorname{polylog}(s+2)+O\!\left(D_0\tau+H\log\log(s+4)\right).             \tag{1}
   \]
   In particular $D=O(\sqrt s)$ suffices for $O(\sqrt s\log\log s)$ even with arbitrary fan-in throughout. If also $H=O(\sqrt s/\log\log s)$ the cost is $O(\sqrt s)$. The first regime saves a factor $\sqrt{\log s}/\log\log s$ over the general upper bound of Sibgatullin–Williams on the common basis. Wide gates can occur at **every** nonlinear level in that regime. The proof uses rotations to transfer values between groups of different characteristics, in batches small enough to fit in ordinary memory. It also gives a uniform lower bound and an application to adaptive sweeps.
2. **Catalytic separation.** There is a single language with $O(n)$ free bits, $2^{O(\log^2(n+2))}$ restored bits and $2^{O(n)}$ time against which every fixed deterministic multitape decider needs, on every sufficiently large length, worst-case time
   \[
                   \Omega_M(n^2\log\log n/\log n).                           \tag{2}
   \]
   For any fixed $c\ge1$ chosen in advance the construction allows $cn$ advice bits. At the stated clocks the advantage over random guessing is exponentially small. The same language defeats uniform unrestricted-depth unbounded-fan-in AND/OR/XOR/NOT circuits up to a fixed positive multiple of this gate bound. Section 5 specifies uniformity and gives an additional bounded-guess version. This improves the **tradeoff at this tape budget** obtained from the cited simulations. There is no claim of a separation between ordinary and catalytic space.
3. **Dimension and representation.** For every odd squarefree modulus, even one growing with label length $\ell$, any matching score on the Boolean cube depending only on Hamming distance and taking only $0,1$ modulo each prime requires
   \[
                           d\ \ge\ 2^{\Omega(\log^2\ell)}.                  \tag{3}
   \]
   The bound holds for any factorization of those scores. It also covers the constant-weight construction in HPR with the initial combinatorial indexing specified below. Seam 42P attains this exponent order. With its full registers and explicit path the optimized ordinary budget for Williams blocks is $T/2^{\Theta(\sqrt{\log T})}$, much worse than Williams. Even a representation answering just the scores of a *reachable* mask, without rereading the tree, has a separate information obstruction.

**Boundary.** I do not obtain $o(\sqrt{T\log T})$ for all multitape computations or $o(\sqrt{s\log s})$ for unrestricted-depth general circuits. The ordinary results are parameterized. The separation (2) permits a quasipolynomial catalyst. No new SAT time–space exponent or nonuniform formula lower bound is asserted.

### Comparison and conventions

I used the following versions.

* [Sibgatullin–Williams, FOCS 2026 full version, ECCC TR26-223](https://eccc.weizmann.ac.il/report/2026/223/) ([PDF, Theorems 1.1–1.3](https://eccc.weizmann.ac.il/report/2026/223/download/#page=3)). With $I$ I/O rounds, $P$ processors, external memory $S$, internal size $M\ge\log n$, and good parameters (computable from binary $n$ in the displayed space), their free-input parallel external memory simulation costs $O(M+I\log(PSM))$ space for a requested bit. It allows free input access and noncontiguous reads. This gives Williams's bound using $I=O(T/M)$ and polynomial address range. Their Lex First 2SAT bound is $O(\sqrt{n\log n})$ for $n$ variables and $O(n^2)$ clauses. Their circuit bound is $O(\sqrt{s\log s})$ for $s$ **gates**, unary NOT and unbounded fan-in AND, OR, XOR, including dense wiring. The abstract also gives $O((t\log t)^{1-1/(d+1)})$ for $t$ steps of a $d$-dimensional cellular automaton. None of these statements assumes a depth restriction on the Boolean circuit result. I compare (1) with that theorem's guarantee on the indicated subfamilies.
* [Williams, Theorem 1.1, §§3.2–3.3](https://arxiv.org/pdf/2502.17779) gives $O(\sqrt{T\log T})$ ordinary bits for deterministic multitape time $T\ge n$. [Cook–Mertz, full version, Lemma 5.1 and Theorems 5.2, 1.3](https://iuuk.mff.cuni.cz/~iwmertz/papers/cm25.tree_evaluation_is_in_space_lognloglogn.pdf) give $O(a\ell+h\log(a\ell+2))$ for tree height $h$, fan-in $a$ and $\ell$-bit values. [Shalunov, CCC 2026](https://doi.org/10.4230/LIPIcs.CCC.2026.3) gives the bounded-fan-in circuit comparison.
* [Henzinger–Pyne–Ragavan, v3, November 10, 2026](https://arxiv.org/pdf/2602.14320v3) (HPR) Corollaries 4.7–4.10 and 5.2–5.5 give the catalytic and ordinary comparisons below. Seam 42P (`0073878`, §§2–5) supplies the rotating correction, the quasipolynomial tape row and the binary-product batching argument. Its probe uses a single residue for the root in its tested ranges. Here the test recovers nonzero higher digits of the root, including $15$ in base $3$ and in base $15$. Register additions still act independently on digits.
* The separate antecedent of evaluating threshold circuits with catalytic memory goes back to [Buhrman et al.](https://brunoloff.wordpress.com/wp-content/uploads/2015/02/catalytic-space.pdf). See also [Catalytic Computing and Register Programs Beyond Log-Depth, MFCS 2025](https://doi.org/10.4230/LIPIcs.MFCS.2025.6). Our point in (1) is the simultaneous accounting of all physical bits and the path, including for dense skips.

All logs are binary. Use ceilings or bit lengths, and absorb bounded cases into constants. We count work bits on fixed-alphabet multitape Turing machines with read-only input and sequential write-only output when needed. Space includes indices, counters, conversion and temporary data. Repeated scans suffice. A catalytic tape has arbitrary initial contents. For every initialization the decision must agree and the entire tape must be restored bitwise. Only in a catalytic bound are those bits excluded from free space. All circuit and table providers are total on their indicated domains, use separate work space and have no access to borrowed registers. Path and index space is charged. A fixed family of explicitly generated circuits can be accessed by regenerating its description. There is no random-access time guarantee.

## 1. First attack · put the whole matching-vector tape in ordinary space

### Check the parameter at the source

Use a time cap $T$, time blocks of $b\ge\log(T+2)$ steps, and $B=\lceil T/b\rceil$. For a fixed machine the implicit tree has padded height $\Theta(B)$ and value length $\ell=\Theta(b)$. A block can copy $b$ arbitrary tape symbols. In particular a binary block already has $2^b$ possible values across inputs. The family size for the full label interface is $N=2^\ell$, independent of the number of nodes on a path.

For $N=b^{O(1)}$ the fixed-two-prime estimate $d\le 2^{O(\sqrt{\log N\log\log N})}$ from [HPR Corollary 3.11](https://arxiv.org/pdf/2602.14320v3#page=18) really gives $b^{o(1)}$. With $b\asymp\sqrt T$, a constant number of these registers, even with a logarithmic packing overhead, fit. For $N=2^\ell$ that same upper estimate is $2^{O(\sqrt{b\log b})}$. A large upper estimate alone proves no impossibility. We prove a lower estimate below. At the opposite extreme, using actual $\Theta(\log T)$-bit *time blocks* makes the path budget $\Theta(T/\log T)$. Dividing a value into short words requires a method to combine their contributions to an arbitrary table. Independent per-word evaluation fails, for example, if a result in the first word is the AND of bits from all words. Packing every tuple as a single lookup returns to $2^\ell$ indices.

An $O(\sqrt T)$ total budget can accommodate a constant times $\sqrt T$ restored bits counted as ordinary. No fixed power saving below $\sqrt T$ is required. Even the larger target $\sqrt{T\log T/\log\log T}$ is below the cost of the following full arrays.

### Theorem 1 · symmetric score barrier

Let $m$ be a product of distinct odd primes. For $x,y\in\{0,1\}^\ell$ take vectors $u_x,v_y\in(\mathbb Z/m)^d$. Suppose that the score $\langle u_x,v_y\rangle$ vanishes exactly at $x=y$ and modulo each $p\mid m$ equals a function $f_p(|x\oplus y|)$ in $\{0,1\}$. Then (3) holds with absolute constants. There is no restriction on the decoder, the number of primes, or the entries of either factor.

**Prime estimates used here and below.** Put $\theta(z)=\sum_{p\le z}\log p$. Each prime in $(a,2a]$ divides $\binom{2a}a\le 2^{2a}$. Summing dyadically gives $\theta(z)=O(z)$. In the other direction $\binom{2a}a\ge 2^{2a}/(2a+1)$, and each prime power up through $2a$ contributes at most one $\log p$ by subtracting the floors in factorial valuations. Powers of exponent at least two contribute at most $\sqrt{2a}\log(2a)$ using all possible bases. Thus $\theta(z)=\Theta(z)$ for large $z$, by rounding. Splitting at $\sqrt z$ gives $\pi(z)=O(z/\log z)$.

**Proof.** Work modulo one odd $p$. The matrix $F_{xy}=f_p(|x\oplus y|)$ has rank at most $d$. Its eigenbasis consists of $\chi_J(x)=(-1)^{\sum_{i\in J}x_i}$ for all subsets $J$. Orthogonality follows by pairing inputs that differ in one coordinate, with squared norm $2^\ell$ invertible. Substitution $z=x\oplus y$ gives eigenvalue $\sum_z f_p(|z|)\chi_J(z)$, depending only on $|J|$.

Fix $k=\lfloor c\log\ell\rfloor$ for a small absolute $c>0$, taking $\ell$ sufficiently large. If $d<\binom{\ell}k$, all eigenvalues of weights $k,\ldots,\ell-k$ must vanish, by multiplicity. On **even** inputs, $\chi_J=\chi_{J^c}$, so Fourier inversion expresses $f_p$ there by a permutation-invariant sum of characters of weights below $k$. Expanding the factors $1-2z_i$ yields a symmetric multilinear polynomial of degree $<k$. In particular there are coefficients $a_j$ with
\[
             f_p(z)=\sum_{j<k}a_j\binom zj
              \quad(0\le z\le\ell,\ z\text{ even}).                         \tag{4}
\]
Here $z$ denotes the weight. This reduction handles the possible large Fourier coefficients near weight $\ell$.

If $p>2k$, this is an ordinary polynomial $F$ of degree $<k$ over the field since the factorials are units. At $z=0,2,\ldots,4k-2$ there are $2k$ distinct residues and $F(F-1)$ vanishes. Its degree is at most $2k-2$. Thus $F$ is constant zero or one, and $F(0)=0$ forces zero. For $p\le 2k$, take the least power $q_p$ of $p$ at least $k$. The coefficients below degree $k$ of $(1+X)^z$ modulo $p$ depend only on $z\bmod q_p$, since $(1+X)^{q_p}=1+X^{q_p}$. Hence (4) vanishes on even multiples of $q_p$.

Now $Q=\prod_{p\mid m,\ p\le2k}q_p$ satisfies $\log Q\le\pi(2k)\log(2k^2)=O(k)$ uniformly in $m$. Choose $c$ small enough that $2Q\le\ell$. The positive distance $2Q$ then scores zero at **all** primes, a contradiction. Consequently $d\ge\binom\ell k\ge(\ell/k)^k$, as claimed. The proof also permits a bounded number $L$ of values per prime including zero, by using $\prod_{a}(F-a)$ and threshold $Lk$ instead of $2k$ with constants depending on $L$.

**Constant-weight repair.** The same conclusion holds for canonical scores depending only on intersection size on the first $2^\ell$ distinct $w$-subsets of an $h_0$-set in the combinatorial order of [HPR Claim B.7 and Lemma B.1](https://arxiv.org/pdf/2602.14320v3#page=39). Indeed, that order lists every $w$-set in $[a]$ before any set with larger maximum, by its rank $\sum_{j=1}^w\binom{c_j}j$ for $0\le c_1<\cdots<c_w$. Let $a$ be the largest allowed ground size with $\binom aw\le2^\ell$. If this count is below $2^{\ell/2}$, the next ratio $(a+1)/(a+1-w)\le w+1$ forces $w+1>2^{\ell/2}$. The initial $\min(w+1,2^\ell)$ sets inside a $(w+1)$-set have constant off-diagonal intersection. Some prime gives a nonzero off-diagonal score, so the submatrix has rank at least its size minus one (a scalar times the all-ones matrix minus identity).

Otherwise put $t=\min(w,a-w)$. For $t\ge\sqrt\ell$ take $t$ disjoint pairs, choose one element from each, and include $w-t$ fixed elements. This is a cube of dimension $t$ whose intersection sizes are $w$ minus the distances. Apply the theorem. For $t<\sqrt\ell$, $a^t\ge2^{\ell/2}$, so $a\ge 2^{\sqrt\ell/2}$. Work with $t$-sets, taking complements when needed, fix $t-1$ members and vary one. The constant-intersection argument gives rank at least $a-t$. All cases imply (3). We use the specified order here and make no claim for arbitrary subsets or nonsymmetric scores.

## 2. Second attack · change the factorization, then store only reachable masks

### Matching upper bound and exact register contract

For $\ell$-bit labels use distinct odd primes $p_i$, powers $q_i=p_i^{a_i}$ with $\prod_i q_i>\ell$, $q=\max_i q_i$, $m=\prod_i p_i$ and $r$ primes. Index coordinates by a nonempty $J\subseteq[\ell]$, $|J|<q$, and a bit pattern $a$ there. Over $R_m=\mathbb Z/m$ put
\[
 \begin{split}
 d&=\sum_{j=1}^{\min(q-1,\ell)}2^j\binom\ell j,\\
 u_x[J,a]\bmod p_i&=[x|_J=a]\,[|J|<q_i](-1)^{|J|+1},\\
 v_y[J,a]&=[y|_J=\bar a].
 \end{split}                                                               \tag{5}
\]
At distance $z$ the score modulo $p_i$ equals $\sum_{1\le j<q_i}(-1)^{j+1}\binom zj=[q_i\nmid z]$, using the same truncated binomial identity as in §1 and evaluating the truncation at $-1$. At positive distance some prime sees one. Two scores add to zero only if both were zero.

Take the shortest initial sequence of odd primes with product exceeding $\ell$, and $q_i=p_i$. The prime estimates give $q=O(\log(\ell+2))$, $m\le\ell q$ and $r=\Theta(\log\ell/\log\log\ell)$ for large $\ell$ (use $\pi(q)$ and $q^r>\ell$). Thus $d\le(2\ell+1)^q$ by padded lists. Together with §1 this is $2^{\Theta(\log^2\ell)}$. Generate each coordinate with $O(\ell)$ local bits by enumeration and trial division. For $k=3^r$ shifts use every $b_j$ with residues $j_i\in\{0,1,2\}$, and the integer function
\[
 \phi_j(z)=\prod_i\phi_{j_i,p_i}(z\bmod p_i),\qquad
 (\phi_{0,p},\phi_{1,p},\phi_{2,p})(z)=(-[z=-2],\ [z=0]+[z=-1],\ -[z=1]).
\]
Modulo each prime, the three terms at $z,z+a,z+2a$ cancel in pairs for $a=1,2$. Their sum at $a=z=0$ is one. Factoring the integer sum gives
\[
  \sum_j\phi_j(z+b_j a)=0 \text{ for any nonzero sum of two scores }a
  \text{ and all }z,\qquad \sum_j\phi_j(0)=1.                               \tag{6}
\]
The latter identity need not hold with $0$ replaced by an arbitrary mask, e.g. $p=5,z=2$. This is the weak normalization in [HPR Definitions 2.8, 3.17 and Lemma 3.19](https://arxiv.org/pdf/2602.14320v3).

Here are the details of the Seam 42P rotation used in §5. On any binary tree, a node with true label $x$ adds $\alpha w_x$ into its designated target for $w=u,v$ or the root digits. The multiplier is $\pm1$ or $\pm b_j$ and the other storage is arbitrary and restored. There are four length-$d$ registers over $R_m$ with current roles target $Z$, masks $A_0,A_1$, scratch $V$, and a length-$m$ array $Q$ over $R_m$. Roles other than the target are assigned in increasing physical order. A leaf adds directly. Let $x_0,x_1$ be the true child values and $g=\sum_i\langle A_i,v_{x_i}\rangle$.

For any array write $\rho_t e_j=e_{j+t}$ with cyclic indices. To rotate $Q$ by $\sigma g$, $\sigma=\pm1$, for each $i$ rotate by $-\sigma\langle A_i,V\rangle$, call the child to add $v_{x_i}$ to $V$, rotate by $\sigma\langle A_i,V\rangle$, and call the child to subtract $v_{x_i}$. By induction all other registers are restored at each return, so only the difference survives. No dot product survives a descent. Rotation by $-g$, addition of $\eta e_0$, then rotation by $g$ effects $Q\gets Q+\eta e_g$ in eight calls.

For a sweep of sign $\eta$, loop over $j$. Call both children to add $b_j u_{x_i}$ to the masks. With those shifted masks $A'_i$, add to $Z$ the vector
\[
   \eta\alpha\sum_{y_0,y_1}\sum_{c\in R_m}
   Q[c]\,\phi_j\!\left(\sum_i\langle A'_i,v_{y_i}\rangle-c\right)
   w_{f(y_0,y_1)} .                                                         \tag{7}
\]
Undo the shifts by two calls. There are no descents inside (7). Perform a negative sweep, add $e_g$, perform a positive sweep, and subtract $e_g$. The old $Q$ cancels, and (6) kills every wrong candidate. For the true pair the unshifted score is $g$ and its slope is zero, leaving exactly $\alpha w_x$. This proves the contract and the count $8k+16$ child calls. The correction must be computed with restored masks for the undo.

**Full root.** Set $L$ to the least integer with $m^L\ge 2^\ell$. Because the $u_x$ are distinct, $L\le d$. Encode $x$ by the $L$ digits $\lfloor x/m^i\rfloor\bmod m$ in low positions, padding by zeros. Save the old $L$ digits, run the positive call, subtract the old digits *coordinatewise* modulo $m$, and form the ordinary integer sum with weights $m^i$. Run the negative call to restore even the target. The free buffer costs $O(\ell+\log m)$ bits. Reading only the low residue would confuse $0$ with $m$ when $2^\ell>m$.

**Physical storage.** The ordinary array cost is exactly $(4d+m)\lceil\log m\rceil$ bits with unused codes avoided. For an arbitrary binary catalyst take $J_0=4d+m$, $w_0=1+\lceil\log(J_0m)\rceil$, $C=J_0w_0$ bits. Find one shift $\Delta$ modulo $2^{w_0}$ making all $J_0$ blocks less than $m\lfloor2^{w_0}/m\rfloor$. Each block forbids fewer than $m$ shifts. Scan before changing anything and keep $\Delta$ once. Add the shift, freeze the quotient of each physical word by $m$, and update or rotate **only residues**. Subtract the shift after restoration. Every bit returns, including unused quotient bits. This uses $O(w_0)$ temporary bits and polynomial time in $J_0m$, as in [HPR Remark 3.3](https://arxiv.org/pdf/2602.14320v3#page=15).

A frame saves a constant number of roles, signs, child choices, phases and at most constantly many $O(\log(k+2))$-bit indices. A shift is regenerated from its index. Local loops, scalar rotations, candidates, input positions and table pointers finish or are discarded before descent. Replaying the path identifies the current node. If local presentation takes $P$ bits and $U$ time, this gives
\[
 S_{\rm free}=O(P+\ell+h\log(k+2)),\qquad
 t_{\rm run}\le (8k+16)^h\,2^{O(\ell+h)}(U+1),\qquad C=2^{O(\log^2(\ell+2))}.     \tag{8}
\]
Here (8) uses the initial prime sequence, so $w_0=O(\ell)$, and includes both root signs, sequential accesses and parameter generation. In particular $h$ multiplies the control cost while the number of arrays stays constant. [HPR Theorem 4.4 and Corollary 4.2](https://arxiv.org/pdf/2602.14320v3#page=22) use $4k+4$ calls and retain a $\log m$ term per level. The rotation trades calls and one global array for removing that term.

### Optimizing literal allocation

For the padded block tree and the stated stack, charging all bits incurs a budget at least $\Omega(T/b)+2^{\Omega(\log^2 b)}$ by Theorem 1. For sufficiently large $K$, if $b\ge2^{K\sqrt{\log T}}$ the second term is at least $T$. Otherwise the first is at least of order $T/2^{K\sqrt{\log T}}$. Conversely choose $b$ of order $2^{c\sqrt{\log T}}$ for small constant $c>0$. The array upper bound is then at most $\sqrt T$, and $(T/b)\log(k+2)$ and the presentation cost $O(b+T/b)$ together are $O(T/2^{(c/2)\sqrt{\log T}})$. This proves the claimed exponent-order optimum for this budget. Shrinking the tape to $T^{o(1)}$ by choosing $\log b=o(\sqrt{\log T})$ leaves the stated path of length $T^{1-o(1)}$.

For fixed modulus HPR discuss a separate general $\Omega(\ell\log\ell)$ dimension obstruction after Corollary 4.10. Theorem 1 uses symmetry and the per-prime alphabet instead, and applies even to growing squarefree odd moduli. Ordinary packed interpolation and the prime squared-distance construction in HPR Corollary 4.9 escape its hypotheses. Seam 42P §3's prime sparsity obstruction can be seen in brief as follows. With $s_0$ nonzero scores the polynomial $\prod_{a\ne0}(1-\langle u_x,v_y\rangle/a)$ over those scores gives the identity of rank $2^\ell\le(d+1)^{s_0}$. Coalesce equal shifts of a prime decoder and interpolate each function in degree $<p$. If there are $u$ nonzero required slopes, the largest degree $e$ is at least $u$ by evaluating at offset zero. If the support $k'\le u$, for $0\le l<k'$ the coefficient of $z^{e-l}$ in the decoder sum has degree at most $l$ in the slope and vanishes on all $u$ slopes. Its leading coefficient $\binom el\sum_j c_j b_j^l$ vanishes, with $c_j$ the degree-$e$ coefficients. The binomials are units, so the Vandermonde matrix forces every $c_j=0$, impossible. Hence $k'>u\ge s_0$. Polynomial dimension costs $\Omega(\log\ell)$ index bits in that interface.

### Theorem 2 · even a zero-start mask carries independent payloads

Consider (5) with a component $p=q_i=3$, the role order above and the call order $0,1$ in a sweep. For $t\le\min(h,\ell-2)$ there is a common control point across trees, starting from zero banks, where a self-contained representation answering all queries $y\mapsto\langle A_0,v_y\rangle\bmod 3$ requires at least
\[
                                t(\ell-t-1)                                 \tag{9}
\]
bits in the worst case (fixed-width states). This applies to arbitrary encodings permitting exact answers using the representation and public parameters alone.

**Proof.** Make bank zero the first mask by taking another root target. Follow the call to shift the right mask in the negative sweep at the term with $b_j=1$, repeatedly $t$ times. Each left shift has just added $u_{x_i}$ to bank zero, and the next target is a different bank. Completed terms restore the masks. Thus bank zero at that entry is $\sum_{i=1}^t u_{x_i}$. Left sibling subtrees are disjoint. Projections to chosen leaves realize arbitrary $x_i$. Use $t$ tag bits with tag $e_i$, a dummy bit always zero and $\ell-t-1$ arbitrary payload bits in each $x_i$.

The score oracle returns $G(y)=\sum_i|x_i\oplus y|^2\bmod3$. For distinct positions $a,k$ the mixed difference $G(e_a+e_k)-G(e_a)-G(e_k)+G(0)$ equals $2\sum_i(1-2x_{i,a})(1-2x_{i,k})$. Subtract the dummy-position difference from the tag-$j$ difference for each payload position $k$. The result is $-4(1-2x_{j,k})$, distinguishing both bits modulo three. All payloads are recovered. The number of different answer functions proves (9).

At $b\asymp\sqrt{T\log T/\log\log T}$ one may take $t=\Theta(T/b)$, obtaining $\Omega(T)$ bits for this representation on arbitrary trees. This argument allows no rereading of instance-dependent information by the decoder. It leaves open recomputation from input, changing the traversal, or exploiting the special set of trees generated by a fixed time machine. It does not turn arbitrary projections into a space lower bound for the decision problem.

## 3. Third attack · use the rotation on small residues

The obstacle to directly summing earlier Boolean outputs in a dirty odd-prime bank is characteristic. An additive map from $\mathbb F_2$ to $\mathbb F_3$ sends one to zero. Subtracting a dirty bit from the bit after an XOR gives $1$ or $-1$ for a true bit of one. Either sign can occur, and reducing modulo three does not fix it.

### Lemma 3 · parallel conversion

Suppose we can add and subtract a vector $x=(x_i)$ in a product of cyclic groups $G_i$ into one arbitrary bank $V$, restoring other banks. For each $i$ let $Q_i$ be an arbitrary array indexed by $G_i$, with entries in a coefficient ring $K$. Let $F$ be a fixed additive map from the product of those arrays to another bank. Then we can add
\[
                             F((e_{x_i})_i)
\]
to that bank with **eight** translations of $V$, independently of the number of lanes and alphabet sizes. Here $e_z$ has ring unit at $z$.

To rotate all arrays by $\sigma x_i$, rotate by $-\sigma V_i$, call $V\gets V+x$, rotate by $\sigma V_i$, and call $V\gets V-x$. The rotations are completed lane by lane between calls. Rotate by $-x$, add the units at zero, rotate by $x$. This marks all arrays in four translations. Subtract $F(Q)$ before marking and add $F(Q)$ after marking, then unmark with negative units in four more translations. Reverse the readout signs for a negative answer. A selected subvector of $V$ is enough if only its coordinates control the rotations. The inductive restoration contract permits reuse of every nontarget bank temporarily even inside the translations. This is the mechanism of §2 with independent small permutations and no matching-vector decoder.

### Gate model and arithmetic

Allow external binary inputs, constants, arbitrary XOR, NOT, binary AND/OR and wide gates. A wide gate computes a supplied Boolean function of up to $a$ sums
\[
       c_j+\sum_{v} c_{jv} X_v,\qquad 1\le j\le a.                           \tag{10}
\]
The sources are input bits or predecessor signals. Assume absolute sums $|c_j|+\sum_v|c_{jv}|<2^w$ with $a,w\ge1$ polylogarithmic in $s+2$. Padding uses zero coefficients. Table or algorithm access must be total on the promised ranges, with work space $P$ including structural access and input indices. It can be given defaults off the range. For example one sum with coefficients one supports every symmetric function, including majority, AND and OR. Polynomially bounded integer weights and polynomial fan-in use $w=O(\log(s+2))$. Size counts gates, with at most polynomially many sources, input bits and explicit wires. Use an extra $P$ term in (1) for more expensive providers. No explicit exponential table is required for ordinary threshold gates.

Take the shortest initial list of odd primes whose product $m_*>2^{w+1}$, and put $K=\prod_{p\mid m_*}\mathbb F_p$. By §1 the largest prime is $O(w+1)$, $\log m_*=O(w+1)$, $\sum_p p=O((w+1)^2)$, and $l=a\sum_p\lceil\log p\rceil=O(a(w+1))$. A tuple of residues for each sum determines it uniquely in $(-2^w,2^w)$ by coprimality. Enumerating this interval works for reconstruction. Encode all the residues by $l$ bits in a specified order. Let $f:\{0,1\}^l\to\{0,1\}$ be the gate after this decoding, with default zero on invalid codes. This is a *local* truth function.

We use a binary field $E$ of dimension $e=O(\log(l+2))$ with more than $l+1$ elements. For example start with $\mathbb F_2$ and double the dimension until this holds. In a field of characteristic two $u\mapsto u^2+u$ is additive with kernel $\{0,1\}$, hence misses an element $c$. The rootless quadratic $X^2+X+c$ gives the next field by remainders. Choose $c$ by enumeration. Tower arithmetic, including inversion by exhaustive search, uses polynomial space in $e$. Use a binary basis with first element one. Inclusion of a bit and projection onto that coordinate are additive.

### Theorem 4 · proof of (1)

We first simplify the affine part, then construct two batch routines, then count their stack bits. On paths $D$ counts gates designated binary products or wide, $H$ just wide, so XOR and NOT do not contribute. A binary OR may be implemented by an AND with input and output negations.

**Affine preprocessing.** Cut the outputs of all nonaffine gates, making independent sources. Every remaining affine signal is an explicit linear combination over $\mathbb F_2$ of these sources, primary inputs and a constant. Coefficients are parities of paths through the XOR graph with NOT treated as adding one. This follows by induction in a topological order. Regenerate a path parity of length $j\ge2$ by summing products of the two half-length parities over middle vertices. Lengths zero and one use identity and wire multiplicity. Sum over lengths through the number of vertices. This uses $O(\log^2(s+2))$ bits by halving lengths and holding only indices, a parity and one partial product per level. Reachability uses OR and AND in the same recursion.

For each binary product inline both affine forms. For each affine signal directly feeding a wide gate keep a single cheap copy site evaluating its flattened form. This is needed because an integer sum of parities need not be linear over the integers. A wide gate now reads only inputs, earlier nonaffine outputs and such copies. Add a final cheap affine readout. There are $O(s+1)$ sites. Each site dependency is witnessed by an original path. Every path visits at most $D$ original nonlinear sites and at most $H+1$ new copies/readouts since each intermediate copy is immediately followed by a wide gate. This argument uses the directed dependencies, independent of how many gates reuse the same copy.

**Capacities.** For one wide lane choose a common integer allowance
\[
                   L_0=C_0(2+a+w)^4
\]
for a sufficiently large absolute $C_0$, and set $\gamma=1+\lceil\log L_0\rceil$. Fix $B\ge L_0$. A cheap batch contains at most $B$ sites, a wide batch at most $b=\lfloor B/L_0\rfloor$. Use constantly many global banks of $O(B)$ bits each. Their formats are fixed, with at least two interchangeable raw XOR banks of length $B$ and the auxiliary banks specified below. Every recursive batch call XORs its bit vector into a specified raw bank, preserving padding and all other banks. Each subcall can use the parent's target for scratch when it is not its own target.

**Cheap routine.** To translate a bit bank by a linear function $F(Y)$ of some earlier batch, subtract $F(V)$, call $V\gets V+Y$, add $F(V)$, and call $V\gets V-Y$, with distinct raw temporary $V$ and the destination. Fixed parts from input and constants are local. Loop over contributing batches to fill the two vectors $U,W$ of forms for all lanes. A copy is a product by one. On two dirty bit masks $A,C$ visit the four corners
\[
              (A,C),\ (A+U,C),\ (A+U,C+W),\ (A,C+W)
\]
and return to $(A,C)$ by the indicated fills. XOR the lane products into the designated target at each corner. Expansion leaves only $UW$. These are the affine gathers and finite differences of Seam 42P §4. A mixed batch of products and copies works with the same code.

**Wide routine.** Three operations implement a whole batch.

1. Translate a dirty bank of $a$ entries in $K$ per lane by the true sums (10) reduced in $K$. Handle constants and raw input directly. For each earlier contributing batch split its output positions into chunks of at most $b$. For a chunk use Lemma 3 from a raw temporary of length $B$ with the previous batch's XOR call, selecting just those bit positions. Use arrays of length two with entries in $K$ per selected source. Read the entry at one times the coefficient of that source in each destination sum, adding across the chunk. The difference of the reads gives precisely the weighted sum of true bits in **every** modulus. All matrix loops finish locally. This takes eight previous-batch calls per contributing chunk, even for a dense matrix. The chunk loop avoids $B\log m_*$ simultaneous bits when the source batch is cheap.
2. Translate a dirty bank of $l$ field elements per lane by the embedded binary encoding of the true residues. Apply Lemma 3 to the preceding operation, with a separate length-$p$ binary array for each sum and prime in each lane. Read out each binary digit by XORing entries whose index has that digit one and embedding the resulting bit in $E$. Thus the marker differences give all digits in eight translations of the sum bank. Readout is additive on the arrays even though converting a residue itself to bits is nonlinear.
3. Extend each lane function $f$ by its multilinear polynomial over $E$, explicitly summing over Boolean tuples $v$ the value $f(v)$ times $\prod_{i:v_i=1}X_i\prod_{i:v_i=0}(1-X_i)$. This has degree $\le l$. For $l+1$ distinct nonzero $z\in E$ use weights $\lambda_z=\prod_{y\ne z}(-y)/(z-y)$ over these points. Starting with arbitrary field masks $\eta$, scale them by $z$, add the true bit vector $x$ by step 2, evaluate the extension at $x+z\eta$, and XOR its weighted projection into the raw target. Undo the translation and scale by $z^{-1}$. The value on this line is a polynomial in $z$ of degree at most $l$. Lagrange interpolation recovers its value at zero, since the interpolant agrees at $l+1$ points and a nonzero polynomial of degree $l$ cannot have that many roots. Projection commutes with summation. This is the desired bit on each lane. All tuple loops, field operations and gate tests are local.

There are $128(l+1)$ earlier calls per processed source chunk if no zero contributions are skipped, from two translations and two nested factors of eight. The bank costs beyond the raw $O(B)$ bits are
\[
 O\!\left(b\log m_*+ba\sum_p\lceil\log p\rceil+
            ba\sum_p p+bl e\right)=O(B).
\]
They comprise the length-two arrays, sum bank, binary arrays and field masks. The scalar scratch is $\operatorname{polylog}(s+2)+O(P)$ once. Ordinary bit strings encoding valid residue elements stay valid. Initialize the banks with any valid elements, for example zeros. Rotations, shifts and all target updates are in the indicated groups. A fixed set of bank roles suffices because the only recursive interface is a raw XOR call. No lane temporary is saved across recursion. In particular, when the bit marker invokes a previous batch the parent sum bank, residue markers and field masks may all be used and restored by that batch.

**Path accounting.** Charging $\gamma$ ranks for every wide gate and then paying a batch index at each rank can multiply two logarithmic factors. Instead set $B=\max(L_0,D_0)$ and use weight one for a cheap site and weight $u=\lceil\gamma/\tau\rceil$ for a wide site. Assign rank equal to its weight plus the maximum rank among predecessor sites (zero for none). Thus
\[
      r_{\max}\le D+H+1+Hu\le 3D_0+H\gamma/\tau =: r_* .
\]
Here $H\le D$. Obtain $D,H$ on the original graph by maximizing path counts with a counter increment on each counted gate. Ranks, predecessor predicates and their sorted iterators can be regenerated in polylogarithmic space. For instance test reachability from a dummy source in states (site, accumulated weight) by the halving recursion, incrementing the weight on entry. Try all possible lengths and weights through the explicit polynomial bounds. Adjacency uses the flattened forms above. The arithmetic providers cost $P$ only as local subroutines.

Partition each rank by type and then by increasing site index into its respective batches. **Descend only to batches contributing an actual predecessor** of some lane (a syntactic path suffices if ranks use those paths). Calling every earlier batch regardless of dependencies could lose the weighted-rank saving. Between a batch of rank $i$ and a called batch of rank $j$, $i-j$ is at least the caller's weight even if consecutive edges of the batch path use different lanes. Hence the number of wide batches on any call path times $u$ is at most $r_{\max}$ including the terminal node. In particular, the total of $\gamma$ over those visits is at most $r_{\max}\tau$, even if the batch path combines edges that do not form a path of individual gates.

Encode the decreasing rank by unary gaps, a type bit and a batch number within destination rank and type, with fixed length regenerated from their count. The root is recovered from the designated readout. A cheap caller has only constant extra phase information. A wide caller also stores the interpolation index and source chunk number (at most $\lceil B/b\rceil\le 2L_0+1$), plus a constant number of phases and signs. This costs $O(\gamma)$ bits. Reparse from the root as needed, with no saved gate pointers, matrix indices or numerical field values.

Let $n_i$ count sites at rank $i$. The batch number costs $O(1+\log(1+n_i/B))$ for a cheap batch and at most $O(\gamma+\log(1+n_i/B))$ for a wide batch. The preceding weight calculation pays the $\gamma$ terms, including the phases. Ranks on a path are distinct, $\sum_i n_i=O(s+1)$, and concavity after padding by zero ranks to $\lceil r_*\rceil$ bounds the remaining sum by
\[
 O\!\left(r_*\log(2+(s+1)/(B r_*))\right)
      =O(r_*\tau)=O(D_0\tau+H\gamma).
\]
Together with the banks and $\gamma=O(\log\log(s+4))$ this proves (1). For $H=0$ one can use constant capacities per lane. All parameter choices can be rounded by bit lengths. Determinism, halting and configuration counting imply time at most exponential in the bit bound including the logarithm of the input length.

In particular $v\log(2+1/v^2)$ stays bounded for $0<v\le1$ and tends to zero at zero, applied with $v=D_0/\sqrt s$. This proves the two square-root regimes in the introduction. At $s$ gates and $H=D\asymp\sqrt{s}$, treating a wide gate as a binary tree can add logarithmic depth per layer and quadratically many gates. The CRT operations here address the original wiring. At very large $D$ use the known general bound on the common basis instead. For a fixed circuit on varying inputs, unroll the deterministic configurations into an input-bit branching program of size $2^{O(S)}$ for bit bound $S$, by hardwiring circuit access and eliminating deterministic transitions. This is an upper bound.

## 4. Fourth attack · allow data-dependent motion and amplify the lower bound

### Adaptive sweeps

Use $b$ rounds on $b$-cell blocks of a constant number of tapes, $T=b^2$, with $n\le T$ and $b$ supplied or generated in $O(b)$ bits. Blocks start with the input and blanks, and the active indices start at zero. In a round an arbitrary deterministic $O(b)$-time test of the active blocks, finite state and public parameters chooses a finite mode, next state (including a halt verdict), and one move in $\{-1,0,1\}$ per tape. A chosen replacement acts on the active blocks, then the heads move. Pad halted rounds by identity. Require each mode's map on all arguments to have a uniformly accessible circuit of §3 of $b\log^{O(1)}(b+2)$ gates and constant nonlinear depth. The wiring and tests for (10) may be supplied in polylogarithmic space from the public indices, state and mode. When the maps also have $O(b)$-time sequential implementations and the schedule parameter is supplied or available within the time budget, this is a multitape model of total time $O(T)$ by copying, rewriting and repositioning. Otherwise $T$ measures cell budget only.

**Corollary 5.** The decision uses $O(\sqrt T\log\log(T+4))$ ordinary bits.

Enumerate all transcripts of control, mode and displacement in $O(b)$ bits. For each, wire each round to its previous visits or initial cells by rescans with counters. Blocks at time zero are known. The implicit circuit for all replacements has $s=O(b^2\log^{O(1)}(b+2))$ and $D,H=O(b)$. The transcript is additional read-only data during its evaluation. To check a round, generate its incoming blocks one bit at a time by (1), retain those $O(b)$ bits, and run the actual test. Reject a mismatching transcript. Induction on the earliest mismatch proves soundness, and the true transcript passes. For $D_0\le C b$, putting $v=D_0/b$ bounds $D_0\tau$ by $O(b\log\log b)$ since $v\log(2+v^{-2})$ stays bounded and $s/b^2$ is polylogarithmic. The wide term has the same bound. The test itself need have no small circuit.

**Hostile example.** Allow a marker track defining disjoint segments, and write each prefix AND since the last marker. With a marker starting a new segment at itself, output $j$ equals
\[
            \bigwedge_{i\le j}\left(x_i\ \vee\ \bigvee_{i<k\le j} m_k\right).
\]
This has a linear-time sweep. A direct circuit with a separate OR for every interval could exceed the site budget. Instead, for each aligned dyadic interval $I$ scan all $i\in I$ in parallel, testing $x_i=0$ and absence of later markers in $I$ by one unbounded AND of literals. OR the results to give the bit that a zero survives in $I$. Also compute the presence of any marker in $I$. The sum of lengths of all aligned intervals is $O(b\log b)$. Decompose each prefix into at most $1+\log b$ disjoint such intervals. A surviving zero in any one of them with no marker in the later intervals forces answer zero, and these are all causes of zero. One AND per prefix piece and one final NOR per prefix suffice. All indices are accessible by counters and depth is constant.

With markers fixed, choose $K$ disjoint segments of length $d+1$. No menu of $K$ maps of Boolean degree at most $d$ covers even their end bits, regardless of the guards used. Multiply over $j=1,\ldots,K$ the difference over $\mathbb F_2$ of the true $j$th end bit and the corresponding bit of map $j$. A cover would give zero everywhere. The product contains the full monomial of degree $K(d+1)$ exactly once. All other terms have smaller degree even before reducing by $x_i^2=x_i$. The multilinear representation on the cube is unique by successively restricting each variable to zero and one. This contradiction holds for every fixed $K$ and even $d=\operatorname{polylog} b$ for sufficiently large $b$. The example can occur every round. Thus the block-map condition need not fit the low-degree menu in Seam 42P §5. A different algorithm for this example alone would not affect the simulation theorem.

### A deterministic selection lemma

A single diagonal input per advice string would give little information about average error. The following selection step strengthens both lower bounds. Fix constants $c\ge1$ and $0<\epsilon<1/2$ rational. Suppose on length $n$ we have at most $2^{(c+2)n}$ predictors, indexed and evaluated on any $x$ in $O(n)$ free space, time $2^{O(n)}$, and at most $C(n)$ restored bits, with total behavior even on invalid codes. Take $C=0$ for ordinary space. Then within the same asymptotic budgets there is a Boolean function $F_n$ with, for every such predictor $g$ and all sufficiently large $n$,
\[
    \left|\Pr_{x\text{ uniform}}[F_n(x)=g(x)]-\tfrac12\right|
                   \le 2^{-(1/2-\epsilon)n}.                               \tag{11}
\]
The algorithm is uniform if the list procedure is. The threshold for sufficiently large lengths is uniform across each enumerated list. For a fixed machine, eventual inclusion in the list can depend on its description. Here a predictor is a fixed Boolean function on $n$ bits, independent of the seed being searched.

**Proof.** Let $k$ be a fixed integer with $2k\epsilon>c+2$. Construct a binary extension field of dimension $N$ the next power of two at least $n$, by the tower of §3. This time space linear in $N$ matters. Store one defining element per doubling, totaling $<N$ bits. To construct each level enumerate $c'$ and all $u$ in the preceding field, testing $u^2+u=c'$. Multiplication by schoolbook pairs and quadratic reduction can compute one half-size product at a time, using $O(N)+S(N/2)=O(N)$ scratch. The tower and enumerations cost $2^{O(n)}$ time. Inject $x$ by zero padding its binary coordinates. Enumerate all $2k$ coefficients of a polynomial of degree below $2k$ over the field. Output the first binary coordinate of its value at $x$. Under uniform coefficients these bits are independent unbiased on any $j\le 2k$ distinct inputs by polynomial interpolation (every assignment has the same number of preimages).

For a fixed predictor put $Z=\sum_x(-1)^{F_n(x)+g(x)}$ for a random candidate. In the expansion of $\mathbb E Z^{2k}$ each tuple containing a singleton contributes zero. The remaining tuples have at most $k$ distinct indices, so the moment is at most $(2k)^{2k}2^{kn}$. The fraction violating $|Z|\le 2^{(1/2+\epsilon)n}$ is at most $(2k)^{2k}2^{-2k\epsilon n}$ by summing the nonnegative power. A union bound over the list is less than one for large $n$. Use the first passing polynomial. An integer ceiling on the exponent in the test still implies (11), because the agreement deviation is $|Z|/2^{n+1}$. Use zero if none passes for small $n$. Coefficients, predictor index, $x$, correlation counter and scratch together occupy $O(n)$ free bits. The product of the enumeration lengths and per-call time remains $2^{O(n)}$. Each call restores the same tape, so no new copies are needed. The seed is selected from **all** inputs at that length before evaluating the requested input.

### Ordinary uniform lower bound

For every fixed choice of $c,\epsilon$ and the size exponent $j$ below, there is a language in deterministic $O(n)$ ordinary space satisfying (11) against every fixed uniform circuit family with at most $cn$ advice bits, at most $n^2\log^j(n+2)$ gates and
\[
           D+H\lceil\log\log(n+4)\rceil\le n                              \tag{12}
\]
for all large $n$, where the integer $j\ge0$ is fixed in advance and for $j>0$ we also require $D+H\le n/\lceil\log\log(n+4)\rceil$. In particular this permits nonlinear depth $\lfloor n/(1+\lceil\log\log(n+4)\rceil)\rfloor$ with wide gates throughout. One may allow every fixed constant multiple of the cap by choosing it in advance. This beats the direct $o(n/\log n)$ depth simulation range on near-quadratic dense circuits. The general size-only square-root-log guarantee ceases to imply linear space once $s\log s$ exceeds order $n^2$.

Here and below uniformity permits a fixed deterministic logspace transducer on $1^n$ and a read-only advice string to print an indexed circuit (or answer indexed queries) without access to the data $x$. In this ordinary consequence allow an indexed logspace local test for decoded sums. One may use fixed powers of $\log(n+2)$ for structural access more generally. The advice sequence is arbitrary. For clarity, take $a,w\le 10\lceil\log(n+2)\rceil^{j+2}$ and circuit encoding length $\le 2^{\lceil\log^2(n+2)\rceil}$, ample for any polynomial-size explicit family eventually.

Enumerate binary machine descriptions of length at most $n$, advice of length through $\lfloor cn\rfloor$ and the fixed model tags. This fits the list bound eventually. Cap each universal access computation by $n$ bits of encoded configuration and $2^{n+1}$ steps, defaulting to zero on failure. A fixed logarithmic-space provider with polynomial-size output fits eventually by counting configurations including any output index. Use indexed access to regenerate each requested bit, parsing and validating standard bounds, arities, weights, acyclicity and (12) by counter scans and the path procedure of §3. Local test bits are clocked with defaults on malformed queries. Equivalently impose an overall $O(n)$ work cap and $2^{O(n)}$ clock on the fixed universal **ordinary** evaluator as a final guard. For $j=0$ the first term $D_0\tau$ in (1) is $O(n)$ since $D_0=O(n)$ and $s\le n^2$. For $j>0$ bound $\tau$ by $O_j(\log\log(n+4)+\log(2+n^2/D_0^2))$ and use the additional depth cap. In both cases (12) pays the wide term. Pad the circuit by unused constants to at least $n$ gates if necessary. For the uniform computation the logarithms defining caps may be rounded outward by bit lengths, testing the depth bounds with a fixed constant slack. This leaves the estimates unchanged. Applying (11) completes the ordinary separation. The uniform generation condition is essential.

## 5. Fifth attack · extract a lower bound with the catalyst still present

The dangerous shortcut is to diagonalize by running an arbitrary purported catalytic decider on the actual borrowed tape. A malformed machine can erase a bit, fail to halt, or depend on the initial contents. Instead all predictors here are ordinary descriptions. Their simulation uses just the proved restoration contract, even on a timed-out or malformed predictor.

### Theorem 6 · one language for multitape time and gate count

Fix $c\ge1$ and $0<\epsilon<1/2$ rational. Write
\[
 \lambda(n)=\Theta(\log(n+2)/\log\log(n+4)),\qquad A_n=\lfloor n^2/\lambda(n)\rfloor,
\]
using, for example, the ceiling of the bit length of $n+2$ divided by the bit length of that bit length. There exists a language in
\[
    \mathrm{CatSpaceTime}[\,2^{O(\log^2(n+2))},\,O(n),\,2^{O(n)}\,]            \tag{13}
\]
in the HPR order (restored, free, time) satisfying (11) against the following predictors on every sufficiently large length for each fixed description with at most $\lfloor cn\rfloor$ bits of advice.

* Each fixed deterministic multitape machine $M$ clocked at $\lfloor c_M A_n\rfloor$ for some $c_M>0$ depending only on its description. Timeout returns zero. One may also take the OR over all settings of a further $n$-bit read-only guess tape, with that clock on every branch.
* Each fixed uniform generator of unbounded-fan-in AND/OR/XOR/NOT circuits with at most $A_n$ gates, arbitrary depth and polynomially many explicit wires. Uniformity and advice have the meaning in §4. The list also includes generators using $o(n)$ work space with indexed access in $2^{o(n)}$ time on a fixed machine.

In particular, for **every sufficiently large** $n$ a correct decider with the allowed advice needs more than its clock in the worst case, giving (2). A machine with advantage exceeding (11) on infinitely many lengths must likewise exceed the clock on those large lengths. The gate statement excludes accurate families at the stated cap, including the bounded-fan-in basis. The same proof works for any fixed multiple of the gate cap by enlarging constants.

**Time predictors.** Use a fixed universal coding with one head per tape, moves by one or zero, finite alphabet and control, endmarkers as needed, and fixed conventions for the data, advice and guess tapes. Tape and symbol lists are explicit. For a description of length $d$ let $a=2^{10}(d+2)^4$. Discard codes with $a> n^{1/4}$, which affects no fixed machine eventually. Use $b=\lfloor n/a\rfloor$ steps per block and exact cap
\[
                     t=\lfloor A_n/a^2\rfloor.
\]
This gives $c_M=1/a^2$ and $B=\lceil t/b\rceil=O(1+n/(a\lambda(n)))$. A short final block is allowed. Count invalid codes and zero caps as default zero. This scaling avoids a universal machine's multiplicative time overhead and pays for arbitrarily many **fixed** tapes uniformly.

Partition each tape into blocks of $b$ cells. Starting block indices in consecutive time intervals differ by at most one. On each tape enumerate strings of these differences, with the first start known. Pad halted states by stationary transitions. There are $O((d+1)B)$ bits of choices. Use the three spatial blocks centered at the proposed start per tape, which contain every visited cell. An interval outputs their contents after the interval, the control state and all end positions, or failure. Its inputs are the previous interval for control and, for every block, the last earlier interval whose triple contained that block, or a leaf with initial contents. Repeated parents are allowed. These choices can be recovered by replay of the difference strings. Check the starting positions and blocks against the previous record, propagate failure on any failed input, and simulate the local transitions by rescanning the description. Malformed tuples give a fixed failure. For the final record demand an actual halt by the cap. For a genuine trajectory every block has the correct contents by the last-visit rule. Conversely the control edge ensures that the first inconsistency invalidates the final record. A halted verdict, if present, is unique and correct. If no candidate succeeds return zero.

There are at most $O(d+1)$ parents per interval. A record uses $O((d+1)^2(b+\log(n+2)))$ bits, allowing up to $d+O(1)$ bits per symbol and all positions. Binary conversion by successive tuple concatenations takes $O(d+1)$ height per interval and at most $O((d+1)^3(b+\log(n+2)))$ bits per label. The coefficient $a$ and the cutoff give total height $O(n/\lambda(n))$ and label length $O(n)$ with absolute constants for the fixed encoding. Unfolding uses binary paths, recovering each edge and its table by rescans. The local universal simulator, movement enumeration and presentation together need $O(n)$ free bits and $2^{O(n)}$ time per local operation. This also handles an input tape initially longer than a single interval. No guessing of work contents occurs.

Pad all labels to a common $\ell=\Theta(n)$ and use §2. Since $\log(k+2)=O(\lambda(n))$, the free space in (8) is $O(n)$ and the tape is $2^{O(\log^2(n+2))}$. All tape initialization shifts and every root inverse run to completion. Enumeration of the movements and optionally of the $n$ guess bits costs only another factor $2^{O(n)}$ in time. Thus even for invalid machines the stated caps hold and every initial tape is restored.

**Circuit predictors.** A direct reduction to a tree helps here because the fan-in of the circuit can be unbounded. Validate the format, gate types and graph by scans and the length-halving reachability test. Order gates topologically by longest path length, breaking ties by index. Use the same bounded-access universal interpretation as in §4, with indexed output length cap $2^{\lceil\log^2(n+2)\rceil}$. Fixed logspace generators, and the stated sublinear indexed generators with polynomial encodings, are eventually simulated faithfully. An invalid circuit is assigned zero **before** borrowing storage. Malformed access always has total semantics. No timeout of the outer catalytic routine is needed.

Group consecutive gates in batches of $n$, padding the last. For each batch $i$ and each of its gates form the partial AND, OR or XOR of already supplied pins. For a NOT use its single input as a partial XOR and negate at final evaluation. Neutral elements cover empty sets and repeated pins are scanned with multiplicity. Begin with a leaf giving primary and constant contributions. For $j=1,\ldots,i-1$ append a binary node taking the running $n$ bits and batch $j$'s outputs. By scanning pins sequentially accumulate all contributions from that batch. One final local node resolves the internal pins in topological order, retaining just the partial vector and earlier bits of this batch. This local work uses $O(n)$ bits including indexed access. An arbitrary output can be selected directly from its batch.

By induction the depth through batch $j$ is at most $2j$. The partial vector just after combining batch $j$ has depth at most $2j+1$ by taking the maximum of the two predecessor depths plus one. Hence the final node for $i$ has depth at most $2i$. This argument depends on increasing order of $j$. Binary unfolding with projections for padding has height $O(1+A_n/n)=O(n/\lambda(n))$ and $\ell=\Theta(n)$. Node descriptors can be replayed from the path. This recovers the parameters needed for (8) on dense circuits without charging the wire count as gates. The ordinary Cook–Mertz evaluator on the analogous $b$-gate batches costs $O(b+(s/b)\log(b+2))$ beyond access, giving the comparison $\sqrt{s\log s}$.

**Selection.** The union of these lists, including codes of length at most $n$, the model tag and all advice strings, fits §4. All constants in the simulation budgets are uniform over the retained descriptions. Apply (11) with the restored tape. Every candidate seed, input and predictor starts after the preceding call has restored the original contents. A bit buffer can hold the current decision before changing the simulated input. This proves (13) and the simultaneous lower bounds. For an ordinary time-bounded machine using an additional arbitrary tape and required to work for every initial string, one can also fix that tape to zeros when it is accessed by a sequential head with the usual blank extension. This observation alone supplies no hierarchy theorem against arbitrary catalytic **space** classes.

### Comparisons and failed transfers

* For a fixed multitape machine of time $T$, (8) on Williams's reduction gives free space and log time $O(\sqrt{T\log T/\log\log T})$ by choosing the block length of that order, with $2^{O(\log^2 T)}$ restored bits. If the time is unknown, double the cap from $\max(n,2)$ until a halted verdict, restoring every tape before reuse or expansion. The simulation is the one from 42P. The new conclusion is the uniform, advice-robust, small-correlation lower bound and its simultaneous circuit variant. At $T=A_n$ the ordinary Williams budget grows as $n\sqrt{\log\log n}$, whereas at $n^2/\log n$ it fits $O(n)$. Thus the factor in the **clock** at the indicated free-space budget is $\Theta(\log\log n)$. The same comparison holds for the general SW gate bound. These comparisons give no lower bounds on other simulators.
* [HPR v3, Corollaries 5.2 and 5.5](https://arxiv.org/pdf/2602.14320v3#page=31) reach $O(\sqrt T)$ free bits (respectively $O(\sqrt s)$ for bounded fan-in) with $2^{O(T^\delta)}$ (respectively $2^{O(s^\delta)}$) restored bits for each fixed $\delta>0$. Corollary 5.3 gives $O(\sqrt T(\log T)^{1/4}\sqrt{\log\log T})$ free bits with $\exp(\exp(O(\sqrt{\log T})))$ restored bits. Those guarantees permit larger clocks when the larger tape is allowed. They do not establish the same quasipolynomial budget. Specializing their saved-residue accounting to the minimal-primes choice in §2 includes $h\log m=\Theta(h\log\ell)$, losing the gain. Letting a fixed $\delta$ tend to zero inside a uniform resource bound is unjustified.
* Seam 42P §5 gives an ordinary $O(n)$-space diagonalization for $D\log(2+A/D^2)=o(n)$ with $A$ binary products. Section 4 handles high-degree gates whose direct decomposition can inflate both parameters and adds the agreement and advice guarantees. Section 5 has no depth constraint, at the cost of the catalyst. These statements target uniformity. In fact the selected polynomial itself has a linear-length nonuniform description, with a constant depending on $c,\epsilon$.
* Seam 36C (`a293ed5`, Theorems A and C, §§4–7) concerns simultaneous RAM SAT time and space, and a query lower bound for checking implicit chains. The separation proved here concerns other languages and deterministic sequential clocks. A restored tape does not give a compact ordinary checkpoint. Even if all the simulated space were free to copy, a replay guarantee of $2^{O(n)}$ divided among polynomially many segments does not imply a polynomial suffix clock. Also a bit-addressable RAM need not have a constant displacement alphabet per block. There is no improvement claimed to any of 36C's six SAT rows, and no inference from (11) to unrestricted formula or branching-program size lower bounds.

## Reproduction

Run in the report directory.

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 3 python3 -W error -B probe_seam43p.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 3 python3 -O -W error -B probe_seam43p.py)
```

The probe uses explicit checks active in both modes, integer arithmetic and finite rings. Its snapshots, exhaustive lists and reference tables are verification data outside the algorithms under analysis. The finite cases exercise the identities and resource formulas. Both modes produced identical output, including 148,438 tree calls with inverses, 96 symmetric-rank tests, 512 distinct score signatures, 73,728 weighted-batch source calls, 192 rank budgets, 30,948 segmented prefixes and 256 polynomial seeds. For $T=2^{2048}$ the ceiling binary logarithm of the ordinary full array cost at $\ell=2^{1024}$ is 754,552. For a 1,024-bit word the two-prime example gives a ceiling binary logarithm of only 677 for the full packed catalyst. The latter fits under $\sqrt T$ but encodes far fewer labels. Asymptotic bounds and uniformity come from the proofs.
