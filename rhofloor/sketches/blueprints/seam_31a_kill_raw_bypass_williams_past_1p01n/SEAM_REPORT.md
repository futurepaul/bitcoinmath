# Seam 31A · Raw bypass in paired counting

Stage 1. [Standalone integer and rational probe](probe_seam31a.py). All PDF links use one-based physical pages.

**No unrestricted exponent below $0.99s$ follows here.** The main positive result is a streamed contraction that sums an entire subspace of suffix-private inputs simultaneously for many different prefix pairs. One family of parameters at $s/N=1.01$ costs $0.65N$ even though $0.60N$ raw forms enter the suffix. The complementary result is one explicit family on which the rank schedules, literal state pruning, individual Fourier truncation, and a stronger approximation by characters of earlier products all fail at the requested scale. The family itself admits a short algebraic count. This last fact is useful for specifying the scope of the obstruction.

| Method | Certified exponent or obstruction |
|---|---|
| Pinning plus the Seam 30A sweep | $b+\min(r,45p/13-r)$, where $r$ is the rank left in the prefix after pinning. At $p=s/2$ the rank-independent sufficient threshold for $0.99s$ is $b<81s/650$. |
| Sum private inputs first | $\max(a,q+L+j-e)$ with the ranks of §1.3. Only $2^e$ working entries are needed for the local transforms. |
| Best of the stated rank bills | Exact minimax $\min(N,s)$, including cut selection and arbitrary topological reordering, before importing the existing unrestricted pair algorithm. |
| Certified approximation | Exponent $\max(17s/20+d,p+2d,5d)$ for the projection test in §2. A successful test can give inverse-polynomial error. It can also fail. |
| A unit shift and multiple cuts | An identical raw value is carried only once. The nonnegative forward algorithm still encounters $2^{N-O(1)}$ distinct states on the example, even when allowed affine partitions. |

The benchmark is the unrestricted algorithm of [Seam 26A §3](../seam_26a_wide_bypass_mc_propagation_paired_and_global_signed_pcp/SEAM_REPORT.md), developed in Track 119. None of the lower bounds on specific schedules below applies to its history dispatch. The starting tools here are the causal sweep of Seam 30A §1.3 and the single-output primal and dual calculations of Tracks 105 and 108, also described in [22A §1](../seam_22a_dual_fourier_past_1p185_and_paired_3n/SEAM_REPORT.md).

## 1. Exact counting with private and shared inputs

Write $z_i=U_iV_i$ for the $s$ products. The stacked operand vector is $Rx+Ez+c_\nu$ with two rows per product, $E$ strictly causal, and $\nu=0,1$. Let $F_\nu$ be the sign of the readout and put $S=\mathbb E_x F_0(x)F_1(x)$. The disagreement probability is $(1-S)/2$. Bits and ranks are binary, signs and sums are ordinary, and exponents suppress polynomial factors in the description size. The proofs allow independent changes of constants including those from two offsets of the same homogeneous seed map. The common raw readout cancels up to a constant. Where needed we append the prefix part of the common trace readout to the suffix interface as one more bit.

### 1.1. Which part is actually private?

Cut after $p$ products, leaving $m=s-p$. In the raw dual space let $A,B$ be the spans of the first $2p$ and last $2m$ rows of $R$. Use
\[
 a=\dim A,\quad b=\dim B,\quad h=\dim(A\cap B),\quad
 r=a-h,\quad q=b-h,\quad n=a+q=b+r.
\]
Take a basis of the intersection, extend it separately on both sides and complete the union. Evaluations on these independent forms are independent uniform bits, with multiplicity $2^{N-n}$ for the used coordinates. Thus we have $r$ prefix-only, $h$ shared and $q$ suffix-only coordinates. This works even if no *listed* suffix row is private. The result of a prefix AND does not reveal both its operands.

### 1.2. Optimize the pinning and the cut

Pin all $b$ suffix raw bits. On each branch, tabulate the right suffix sign on the $p$ prefix products. The remaining prefix operand code has length $2p$ and rank $r$. With a parity check $H$, at a gap after $i$ gates the partial syndrome lies in the intersection of the check-column spaces on either side. Its dimension is
\[
 w_i=\operatorname{rank} R'_{\le 2i}+\operatorname{rank} R'_{>2i}-r
 \le 2p-r ,
\]
where primes denote restriction to the unpinned coordinates. To see the equality, a block of check columns has nullity equal to the dimension of codewords supported there, namely $r$ minus the complementary projection rank. Subtract the full check rank from the sum of the two column ranks.

At the gap keep the first $i$ left and last $p-i$ right outputs, the syndrome, and the contribution to future right operands from forgotten right products. The left contribution follows from the explicit prefix. Try four next raw slot pairs, require syndrome completion and match the next right output, then insert the left output and update the right contribution. Start with the right sign and finish by multiplying the left sign. Inductively each value is the sum of initial weights over compatible processed words. Each full codeword has exactly one completing path by triangularity.

The contribution rank $f_i$ is at most $2(p-i)$. Given both pasts the differences of the two new operands are fixed. An unchanged pair gives at most two paired outputs and a changed pair cannot give $(1,1)$, so at most three outputs occur. Consequently the number of indices is at most
\[
 2^{p+w_i}\min(2^{f_i},(3/2)^i).
\]
Reachable states suffice, using deterministic sorting. Since $3^5<2^8$, the last factor is at most $2^{6p/13}$ by intersecting $3i/5$ with $2(p-i)$. Count directly in rank $r$ when cheaper. Including all branches gives
\[
 W_{\rm pin}=b+\min(r,45p/13-r)
       =\min(n,45p/13+2b-n)\le b+45p/26.                    \tag{1}
\]
All these dimensions refer to one actual shared input.

**Pinning versus carrying.** For the explicit state bound, pinning everything weakly dominates every split, even with a different basis and interleaving. Work modulo already pinned rows. At any product gap let $X,Y$ be prefix operand spans before and after the gap, and $U,V$ the still swept bypass basis rows placed before and after it. The old syndrome dimension is
\[
 \dim(X+U)+\dim(Y+V)-\dim(X+Y+U+V).
\]
Pin the rest. The new dimension is obtained by adding $V$ to the first span and $U$ to the second, then subtracting $\dim(U+V)$ from the result. The two increases total at most that subtraction because the bypass rows are independent. The initial table loses exactly the number of newly branched bits. The contribution rank and three-choice bound need no increase. This proves dominance for these upper bills. It does not compare actual running times after cancellations.

For fixed $n$ at or above the target $\tau s$, (1) beats it precisely when $b<(\tau s+n-45p/13)/2$. The rank-independent version for $p=s/2$ has thresholds $81/650$ and $11/130$ for $b/s$ at $\tau=99/100,19/20$. For general $p$ minimize $45p/13+2b(p)$ over the order. Moving one gate right helps this expression exactly when the suffix rank drops by two. Trying every gap of one order costs only a polynomial factor. An exponentially large search for an order would have to be charged separately.

### 1.3. A streamed correlation over the private inputs

Let $W$ be the vector space of suffix operand offsets, including the optional readout coordinate. The two suffix signs $f_0,f_1$ can be evaluated in polynomial time on arbitrary elements of $W$ by running the suffix with its own constants. Inside $W$ let

* $V$ be the image of the $q$ private coordinates, and $U$ the image of the $h$ shared coordinates, with $\dim(U+V)=h+q$.
* $D$ be the image of the $p$ formal prefix outputs through their coefficients in those slots. Put $j=\dim D$, $J=D\cap V$, $e=\dim J$.
* $L=\dim(U+D+V)-q$. Choose complements $Y,T,Z$ for $V$ in $U+D+V$, for $J$ in $D$, and for $J$ in $V$, respectively.

Run the prefix on its $2^a$ raw words. For each, form the left slot vector $w$ ignoring the still free private inputs and the difference $d'\in D$ from the two traces. Constants have already been incorporated in the two functions. Reduce $w$ modulo $V$ to $y\in Y$, and split $d'=t+v$ in $T+J$. Increment a histogram indexed by $(y,t,v)$. The change of private origin is legal since it shifts both evaluations equally.

For each $y,t$, compute all entries in $v$ of
\[
 K(y,t,v)=\sum_{z\in Z}\sum_{u\in J}
           f_0(y+z+u) f_1(y+z+t+u+v).                              \tag{2}
\]
At fixed $z$ take unnormalized Walsh transforms on $J$ of the two arrays indexed by $u$, multiply pointwise, transform again and divide by $2^e$. Orthogonality enforces exactly the difference $v$. Dot with the corresponding histogram and release the arrays before advancing $z$. Summing the products and dividing by $2^{a+q}$ gives $S$. The exponents are
\[
 \boxed{\ W_{\rm join}=\max(a,q+L+j-e),\qquad
          \text{space}\ \le\max(a,e)\ } .                          \tag{3}
\]
The histogram can be sparse. A dense histogram would have $2^{L+j}$ entries. The scan uses $2^e$ additional working entries, independent of $q-e$. For random-access lookup use a sorted histogram. One can instead accumulate a length-$2^e$ vector for each $y,t$ across the $z$ loop and merge once in sorted order. Values have polynomial bit length. This also covers $e=0$ and $q=0$.

Leaving all private inputs in (2) is optimal for its dense bill. Restricting $V$ to a subspace of codimension $l$ while enumerating $l$ pins restores the $q$ charge, can only increase $L$, and can only decrease $e$. The prefix enumeration can be shared between the branches. Pinning $l$ shared coordinates reduces $L$ by at most $l$ and leaves $e$ unchanged, with the $l$ bits repaid in the outer loop.

**Large bypass example.** In units of an integer $k$, take $N=100k$, $s=101k$, $p=50k$, $a=60k$, $h=20k$, $q=40k$, $j=40k$, $e=35k$, $L=20k$. Realize the two raw matrices by listing bases with these overlaps in the available slots and filling unused rows by combinations. Map $40k$ prefix directions to $35k$ independent private and $5k$ shared slot directions. Use a suffix-only readout. Earlier gates inside each bank may feed later ones arbitrarily. Equation (3) costs $65k$, whereas $p+b=110k$. All $2^{60k}$ histogram keys can actually occur on this profile. Write the prefix-only coordinates as $v$ of width $40k$ and the shared ones as $u$ of width $20k$. Use $10k$ preliminary products on $v$ alone, then $40k$ products $z_i=(u_{i\bmod 20k}+a_i)v_i$ with zero-based indices. Here $a_i=0$ for $i<5k$ and the other $a_i$ can use all the preliminary products affinely. Flip every $u$ bit. Then $z+z'=v$. Map the first $5k$ of these $z$ products to shared axes numbered $5k$ through $10k-1$ and the rest to the $35k$ private axes. The difference gives $v$ and the left coset gives $u$ with only a correction determined by $v$ and the first $5k$ unchanged entries of that coset. Thus all keys occur, and summing each key separately over the private words costs exponent $100k$. The gain in (3) comes from all $35k$ simultaneous shift axes.

### 1.4. Dualizing private or shared raw coordinates

In a single sign, expand an active product by
\[
 (-1)^{UV}=\tfrac12\sum_{a',b'}(-1)^{a'b'+a'U+b'V}.
\]
An inactive product has only zero operand frequency. Thus for a slot frequency $v\in\mathbb F_2^{2m}$ the reverse activity is $l=o+E^Tv$ for trace readout $o$ and the suffix internal matrix $E$. A nonzero pair at $l_i=0$ kills the term. Otherwise the multiplier is $2^{-|l|}(-1)^{v\cdot c+\sum_i v_{2i}v_{2i+1}}$ in zero-based indexing. This follows by substituting gates from last to first. Summing an independent raw vector of matrix $R'$ requires $R'^Tv$ to match its raw readout character. The surviving affine dimension before local tests is $2m-\operatorname{rank}R'$.

For two copies at fixed prefix, summing the private variables first imposes **one** equation $R'^T(v_0+v_1)=0$. It leaves dimension $4m-q$. Summing the shared variables too before fixing any prefix gives $4s-n$ on the entire circuit. A single-copy equation on each side would incorrectly square a mean. For example two identical balanced linear signs have product one. The dense private bill $a+4m-q$ is at least $n$ since $q\le2m$. The full bill is at least $n$ since $n\le2s$. Local support tests and cancellations can improve actual work. The private Walsh method above contracts equal-frequency pairs together, without charging each pair of slot frequencies.

### 1.5. Exact minimax for the specified rank information

For $0\le p\le s$ the feasible data obey
\[
 0\le h\le a\le2p,\quad q\ge0,\quad q+h\le2(s-p),\quad a+q\le N.
\]
All are attainable at a single cut by basis rows. Include raw evaluation, (1), both dense dual bills, (3), and the elementary $s$-bit affine branching method of §2. In particular (3) is at least $\max(a,b)$ because $L\ge h$ and $j\ge e$. Even giving the join this optimistic price, the rank-only minimax is exactly $\min(N,s)$.

Indeed let $n_0=\min(N,s)>0$ and cycle the $2s$ slots through a basis of size $n_0$, adding a predecessor edge to force the order. At **every** cut $a=\min(n_0,2p)$, $b=\min(n_0,2(s-p))$, $n=n_0$ and $h=a+b-n_0$. One of $a,b$ is $n_0$. When $b=n_0$, (1) is $n_0$. Otherwise $45p/13+2b=4s-7p/13\ge45s/13\ge2n_0$. Thus every bill is at least $n_0$ on this same profile. Raw evaluation or affine branching gives the reverse bound on all programs. Zero width is immediate. This proves both orders of minimax for the rank bills, even granting a free best legal ordering. Section 3 gives a single less degenerate test with actual mass bounds.


## 2. Additive algorithms and their error accounts

### 2.1. Truncate on the actual distribution

A uniform approximation to a continuation on an abstract interface may put all its error on the valid inputs. Instead, for each side give a dictionary of at most $2^d$ signs
\[
 \phi_{\nu,i}(x)=(-1)^{a_i\cdot x+b_i\cdot z^\nu_{\le p}(x)} .
\]
The two lists can differ. This allows arbitrary raw characters, bypass characters, and characters mixing raw bits with earlier products. A real polynomial in interface bits can also be expanded in this basis, charging its resulting support. No independence assumption on the products is necessary.

Form $G_{ij}=\mathbb E\phi_i\phi_j$ and $y_i=\mathbb E F_\nu\phi_i$ separately on each side. Solve $Gc=y$ over the rationals, with free coordinates zero. Every kernel vector of $G$ represents the zero function and annihilates $y$, so the equations are consistent. The orthogonal projection $P_\nu=\sum c_i\phi_{\nu,i}$ has squared error $e_\nu=1-c^Ty$ and norm at most one. Compute $\widetilde S=\mathbb E P_0P_1$ by pairwise prefix counts. Cauchy–Schwarz gives
\[
 |S-\widetilde S|\le\sqrt{e_0}+\sqrt{e_1}\le\sqrt{2(e_0+e_1)}.          \tag{4}
\]
Use the rational test $2(e_0+e_1)\le\epsilon^2$ for sign error $\epsilon$. The disagreement error is half as large. Unsuccessful tests confer no guarantee beyond (4).

Here is a self-contained implementation bound, using a simplified Track 105 single-sign recurrence. For $g$ products expand as in §1.4, solving the raw equation first. On the remaining affine space of dimension $k$ sum a quadratic sign times one factor per triple $(l,a',b')$, equal to $2[\,a'=b'=0\,]$ at $l=0$ and one at $l=1$. Divide the sum by $2^g$. The phase keeps every $a'b'$ and the constant offsets. With no remaining factors, summing a variable $x$ in $xL+Q$ contributes twice the affine test $L=0$. Substitute and repeat.

For $M$ factors including unaries use budget $3k/5+4M/25$. A constant $l$ simplifies by tests. If the zero triple is impossible force $l=1$. At rank at least two with both branches possible, take the zero triple or $l=1$. Dimension falls by at least two or one. The child fractions sum to at most one since $2^{-3/5}<66/100$ and $(.66+.66^2)^{25}<2^4$. Rank one with variable $l$ and zero possible gives a unary $w(l)$ with $w(0)=2,w(1)=1$.

For five unaries put $y_6=\sum_{i=1}^5 y_i$ and $Q=\sum_{i<j\le6}y_i y_j$. Then
\[
 \prod_{i=1}^5 w(y_i)
 = w(1+y_6)(5-3(-1)^Q)
   +15[y_1=\cdots=y_5](-1)^{y_1}w(y_1).
\]
This is checked at total weights zero through five on the first five arguments. Three calls remove four factors net. Enumerating the last four costs a constant. For the all-unary endgame the cheaper of enumeration and this recurrence costs at most $\min(k,M\log_2(3)/4)$, within budget by taking weights $3/5,2/5$ and using $3^5<2^8$. Switch to enumeration when $k\le2M/5$ and use the recurrence otherwise. At the root, raw rank $r'$ gives $\min(r',3(2g-r')/5+4g/25)\le17g/20$, returning zero if the raw character lies outside the span. The finite probe also forces the dual on some small cases to check it independently.

For the paired prefix, once past wires are affine with constant differences, let the left operands be $U,V$ and changes $\alpha,\beta$. For a nonzero change branch on
\[
 d_i=\beta U+\alpha V+\alpha\beta.
\]
Then $z_i^0=d_i U$ if $\alpha=1$, otherwise $z_i^0=d_i V$. This follows by idempotence, and $z_i^1=z_i^0+d_i$. With no change branch on $U$ instead. The two children partition the current affine space, allowing empty and forced branches. At the end sum the remaining affine sign exactly. This costs at most $2^p$ up to polynomial factors.

Thus a specified pair of lists, including verification and evaluation, has exponent
\[
                \max(17s/20+d,\ p+2d,\ 5d).                         \tag{5}
\]
The Gram entries use only the prefix. To justify bit costs, clear the common input denominator first. For $K=2^d$ entries along one axis, minors have $O(K(N+\log K))$ bits by determinant expansion. Pivoted rational elimination with reduction uses ratios of minors, or fraction-free elimination with exact divisions. The $O(K^3)$ operations cost at most $O^*(K^5)$ with quadratic integer arithmetic. The final sum can use a common denominator from one independent minor per side and the input denominator. A polynomial list of candidate dictionaries is affordable. With $p\le3s/4$ and $d\le9s/100$ the bill is at most $.94s$ for arbitrary bypass, **conditional on passing**. The script tests a nonexact instance where projecting the sign of $x_1x_2+\prod_{i=3}^{12}x_i$ onto the sign of its first product on each side, flipping $x_3$, gives squared errors $1023/262144$ and actual sign error $1/262144$.

### 2.2. Nonnegative masses versus signed pruning

For another algorithm keep the raw code of *all* slots and sweep forward with no suffix table. Store the partial syndrome, each side's contribution to future slots, and the accumulated readout parity. At the next gate try all four raw pairs admitting a completion and update these indices. Merge by adding nonnegative counts. At a gap after $i$ gates, with $w_i$ defined using the whole code and $f_i$ the past-to-future product coefficient rank, the number of indices is at most
\[
             2^{1+w_i}\min(2^{2f_i},3^i).
\]
The same update works at every gap, so one can cross any number of consecutive blocks. Internal transitions are charged. Each unit of count has exactly $2^{N-\operatorname{rank} R_{\le 2i}}$ input completions. Consequently dropping a state incurs at most its count times this number divided by $2^N$ in sign error if replaced by zero. Losses on successive layers are disjoint along paths retained up to their deletion. This is a valid adaptive approximation test with an exact remaining mass. A large peak before pruning must still be paid.

For signed expansions a different account is necessary. For example, with $m$ equal factors $(-1)^{xy}$, even $m\ge2$, the sum is one in normalized units. In the termwise expansion of §1.4 the two raw parity tests leave $4^{m-1}$ terms of magnitude $2^{-m}$, total absolute weight $2^{m-2}$. A uniform per-entry error cannot be passed through that expansion at unit cost. Conversely for $F=(-1)^{x\cdot y}$ on $2m$ independent bits, summing on $x$ gives $\widehat F(a,b)=2^{-m}(-1)^{a\cdot b}$. Matching the two identical signs gives $2^{2m}$ equal positive terms. An independent shift bit can leave the sign unchanged. The retained mass of $K$ entries is exactly $K/2^{2m}$. These are the cancellation and positive-mass checks behind the cautions in Track 108 and [25A §4](../seam_25a_general_fanout_mc_paired_capp_and_aggregate_pcp/SEAM_REPORT.md). Section 3 combines state and spectral obstructions on one description with a varying derivative.

## 3. A unit shift, multiple cuts, and a single adversarial family

### 3.1. What the basis change saves

Extend a nonzero shift to a basis with this vector first. In those coordinates the two inputs have the form $(t,u),(t+1,u)$. The product of the two signs is invariant under the swap, so it suffices to take $t=0$. This saves one enumeration bit. The zero shift gives agreement directly. Under a basis change the raw row ranks and intersections are invariant, and restricting to the section loses at most one rank in each row space. An old row $v$ has new first coefficient $v\cdot\delta$. All $2s$ rows can therefore change value at once. The other $N-1$ input coordinates are shared. Equations (1)–(3) and both syndrome algorithms already charge each shared coordinate only once.

### 3.2. The construction

Use even $m\ge4$ and $4\le l\le m$. Inputs are $x,y$ of width $m$ and three bits $t,b,k$. Only $t$ flips. Indices are zero-based in this section. Let $M$ rotate so $(My)_i=y_{i-1\bmod m}$. Put $P_0=0$ and for $0\le j<m-1$ let row $P_{j+1}$ have ones at $i=j$ and at $i<j$ of opposite parity to $j$. Thus $P$ is strictly lower triangular of rank $m-1$. Put
\[
 H=\sum_i x_i,\quad Y=\sum_i y_i,\quad c=P^T{\bf1},\quad
 h(y)=(Py)\cdot My=U+V+UV ,
\]
where $U,V$ sum the even and odd coordinates respectively among the first $m-1$ bits of $y$. The equality follows because every opposite-parity pair occurs once and the diagonal gives the two linear sums.

Choose a surjection $T:\mathbb F_2^m\to\mathbb F_2^l$ and let $B(y)=[|Ty|\equiv0\bmod 3]$. Projection onto the first $l$ bits suffices except for the real-degree strengthening in §3.6. Compute
\[
 \begin{aligned}
 z_i&=(x_i+t)y_i, & A&=bk, & G&=A\sum_i z_i,\\
 w_i&=(x_i+(Pz)_i+G)((My)_i+t),\\
 C&=\sum_i w_i+t\big(H+c\cdot z+h(y)+(1+b)B(y)\big).
 \end{aligned}                                                       \tag{6}
\]
Use one product for $UV$, one for $(1+b)B$ and one for the final correction. For the modular test compress three bits $a,b',c'$ to their parity and the complement of $c'+(a+c')(b'+c')$. The latter expression before complementation is the carry. The new integer sum equals the old sum plus one modulo three. Adjust the target and repeat. The last two bits require one product for residues zero or two and only XOR for residue one. Thus
\[
 N=2m+3,\qquad s=2m+l+4-[l\equiv0\bmod3].
\]
These are description costs. Taking $l/(2m)\to\eta$ realizes any limiting ratio $1+\eta$ in the requested interval. For exact $1.01$ take $m=50j-2$, $l=j\ge4$ not divisible by three, and add one input as a linear readout bit. Then $N=100j$, $s=101j$ and the extra bit cancels. Its inclusion changes ranks by at most a constant.

**Exact derivative.** In the section $t=0$ write $z=x\land y$, so $z'=z+y$ and $G'=G+bkY$. The difference of the sums of $w_i$ is
\[
 H+c\cdot z+(Py+bkY{\bf1})\cdot(My+{\bf1})
 = H+c\cdot z+c\cdot y+h(y)+bkY .
\]
Here $m$ is even. The correction contributes $H+c\cdot(z+y)+h(y)+(1+b)B(y)$. Hence the disagreement bit and sign mean are exactly
\[
        D_C=bkY+(1+b)B(y),\qquad S=3/4-p_l,\qquad
        p_l=2^{-l}\sum_{j\equiv0\bmod3}\binom lj .                    \tag{7}
\]
Indeed the disagreement probability is $1/8+p_l/2$. With a complex primitive cube root $\omega$, $3p_l=1+2\operatorname{Re}\left(((1+\omega)/2)^l\right)$. Since $|1+\omega|=1$, $1/4\le p_l<5/12$ for $l\ge4$. In particular $S>1/3$ and disagreement exceeds $1/6$. Formula (7) gives a polynomial-time count on this family.


### 3.3. Every order and every affine partition at the barrier

Every $w$ gate uses $G$ and $G$ uses every $z$. At the gap just before $G$, all $z$ slots have occurred and all $w$ slots are ahead. This survives every topological ordering, even with unrelated gates interleaved. Both banks have raw rank $2m$. On the section with $t,b,k$ fixed each raw bank separately recovers the entire $2m$-bit input by a linear permutation. Before the gap the suffix still has the second bank, after it the prefix has the first bank.

Thus the join in (3) is charged at least $2m$ at every cut, by either $b$ or $a$ in the notation of §1. At cuts before $G$, even the initial raw part of the explicit right table costs $2m$ in the exponent, including any pins. At or after $G$, having processed $j$ of the $w$ gates means $p\ge m+j$ and $b\ge2(m-j)$. In particular $45p/13+2b\ge90m/13$ by minimizing over $0\le j\le m$. This is more than $2n$ for large $m$. Equation (1) stays at the raw bound. The dense dual prices also fail. This accounts for all $(p,q,h)$ of this family without treating their optima as independent choices.

There is an actual state obstruction at the mandatory gap. On the fixed section, in **any** affine cell of dimension $v$, both banks still project injectively. The syndrome has width $v+v-v=v$ and distinguishes every input. Indeed equality of syndromes would let one splice the left raw slots of one word with the right raw slots of the other, impossible by the two injections. For the forward algorithm each nonempty state there has mass exactly one input. For the pinned right-to-left table application of §1.2 at a cut after the barrier, include pinned rows when testing injectivity on the cell. At the gap only one processed raw word can correspond to each syndrome. It has at least the legal right continuation, with nonzero initial sign. There is no cancellation between different pasts at that syndrome. At an earlier cut the unprocessed raw bank itself is injective. Thus splitting into disjoint affine cells, even adaptively and with different orders per cell, still pays at least $\sum 2^v=2^{2m}$ in these explicit representations. Additional intermediate gaps do not remove this gap for a gate-by-gate stream.

On a general section or with flags still free the two raw kernels have dimension at most three in the original domain. The intersection-width identity gives at least $v-6$ bits in any $v$-cell, so one syndrome accounts for at most $2^6$ inputs. This gives the same leading barrier for forward nonnegative states. It also permits an adaptive choice of affine transversal. Specifying affine cells by their raw restrictions suffices for this argument. Replacing gates using new algebraic identities after restriction, skipping intermediate layers by an implicit contraction, and combining opposite signs symbolically are outside the lower bound.

### 3.4. Activity, individual spectra and literal deletion

Both banks are always active. The first has a changing first operand and the second a changing second operand. The vector of first differences is $y$. Conditional on $y,b,k$, the second differences are affine in $x$ with linear part
\[
          I+P\operatorname{diag}(y)+bk\,{\bf1}y^T .
\]
The first two terms form a unit triangular matrix. The last term loses at most one rank. Every pair of bank-difference words has probability at most $2^{1-2m}$. This remains true for the full difference trace and for a different choice of representative of each shift orbit. Deleting all but $K$ of these words, regardless of ordering by weight or activity, retains at most $K2^{1-2m}$ mass. In particular a literal sum of $2^{(1-\epsilon)2m}$ retained contributions tends to zero for every fixed $\epsilon>0$. By (7) this fails even for disagreement tolerance $1/6$ whether one sums disagreement indicators or converts a truncated sign mean. A rule that keeps all high-probability activity patterns still has to contract their contents. The statement charges individual difference words, not one unit per whole pattern.

For normalized Walsh coefficients on the full input, orthogonality gives
\[
 S=\sum_\xi (-1)^{\xi\cdot\delta}\widehat F(\xi)^2,\qquad F=(-1)^C.
\]
Fix $t,b,k$. The bit in (6) is affine in $x$ for each $y$. For $i\ge1$ its slope in $x_i$ is
\[
 (My)_i+y_i\big((P^TMy)_i+bkY\big).                          \tag{8}
\]
Indeed (7) is independent of $x$, so evaluate the slope at $t=0$ directly in (6). Row $i$ of $P^TM$ involves only $y_i,\ldots,y_{m-1}$. Given the slope vector, guess $y_{m-1}$ and $Y$, and recover $y_{i-1}$ from the equation at $i$ for $i=m-1,\ldots,1$. There are at most four preimages. Summing a Fourier coefficient over $x$ imposes the slope vector, so each coefficient has magnitude at most $4\cdot2^{-m}$, also after averaging the flags against any character. Any $K$ individual squares retain at most $16K2^{-2m}$ absolute mass. Equations (7) and (8) rule out literal truncation at exponent $2m-\Omega(m)$ even for constant error. Invertible changes of raw basis permute the coefficients. The coefficient bound also applies to the two offset signs separately. Choosing a transversal $t$ affine in the other bits costs at most a further factor two by expanding its two affine indicators.

### 3.5. Allow characters of the computed prefix and arbitrary coefficients

One might change the Walsh dictionary to use all earlier products, making the small-coefficient test inapplicable. There is a separate obstruction to (5) that needs no bound on coefficient sizes or on the conditioning of the Gram matrix.

Fix $t,b,k$. At a legal cut with $j$ of the $w$ products available, any sign in the dictionary is a character in $x$ for fixed $y$, up to a sign depending on $y$. This includes the correction and the modular subcircuit whenever present. Compare the character to $F$. Subtraction of the chosen $w$ terms leaves a subset $W$ of the final bank, with at most $j$ omissions. Let $v_i=[i\in W]((My)_i+t)$. The difference slope is of the form
\[
             a+v+\operatorname{diag}(y)
                     \big(d+P^Tv+\lambda{\bf1}\big),                 \tag{9}
\]
where $a,d$ are constant vectors and the common scalar $\lambda$ may depend on $y$. In fact every $z$ contributes a diagonal term, $G$ a common multiple of the diagonal, and $t$ times the correction supplies only a constant vector and diagonal terms. This proves (9) for arbitrary affine combinations.

Guess $\lambda$ and $y_{m-1}$. At index $i$ descending from $m-1$ to 1, $(P^Tv)_i$ uses only $v_r$ with $r>i$, already determined. If $i\in W$ the zero slope equation determines $y_{i-1}$. Otherwise allow one free choice. There are at most $2^{j+2}$ matching $y$'s per term. Off their union the target character is orthogonal in $x$ to the entire proposed approximation for that $y$. Squared error there is at least one even with arbitrary real coefficients. Therefore each side with $K_\nu$ terms has
\[
                     e_\nu\ge1-K_\nu 2^{j+2-m}.                    \tag{10}
\]
Averaging the flags preserves the bound. On an affine transversal one can restrict to either of the two affine hyperplanes in $x$ selected by $t$ for each $y$. Orthogonality on a hyperplane allows also a slope differing by its normal. Union over two choices of slope offset and two $t$ values costs a factor at most four in (10).

For a successful constant-error certificate both $K_\nu$ must be $\Omega(2^{m-j})$. For $j>0$, $p\ge m+j$ by the mandatory gate. The charged pair expansion $2^p K_0K_1$ in (5) is at least $2^{3m-j-O(1)}\ge2^{2m-O(1)}$. For $j=0$ the product $K_0K_1$ alone suffices. This is an all-cut obstruction to **that bill**, even granting free list design. Fast summation of a structured Gram matrix, an improved cost for the paired prefix, or a nonlinear predictor might avoid it.

### 3.6. Two degree tests on the same construction

**Real polynomials in the displayed bits.** For $3l\le m$ choose $T$ with row-space minimum weight greater than $m/8$. Construct rows successively. Given a span of dimension $i<l$, a random new row gives expected number of translates within radius $\lfloor m/8\rfloor$ of zero at most
\[
       2^{i-m}\sum_{j\le m/8}\binom mj<1 .
\]
Weighting by the binomial law at $1/8$ bounds the sum by $2^{mH_2(1/8)}$, and $H_2(1/8)<2/3$ by $8^{24}<2^{16}7^{21}$. Choose each bit zero if the conditional expectation remains below one, otherwise one. The remaining balls can be counted by binomial sums over all old span words, so this is an explicit deterministic prescription. The prescription need only generate the adversarial example.

The sign of $B$ factors through $T$ and hence its spectrum is supported in the row space by translation on the kernel. On $b=0$ the derivative bit is $B$. A real polynomial of total degree at most $m/8$ in the original raw bits has Walsh support of weight at most $m/8$ after fixing $b$, since each bit is an affine combination of a character and one. Its mean squared error for the **bit** is at least $p_l(1-p_l)/2$ after averaging the two values of $b$. This precludes a pointwise real approximation to $1/6$ at that degree, including one obtained by Chebyshev composition within the cap. A change exposing the rows of $T$ as new coordinates can defeat this specific weight argument.

**Pointwise probabilistic binary polynomials.** The following argument is invariant under invertible affine changes. Restrict to $b=0$ and use a linear right inverse of $T$. The target becomes the zero residue of $l$ independent bits. Fix one marker bit successively to zero and one, and if necessary one extra bit to zero, leaving odd width $a=l-O(1)$. These two calls recover two distinct residues. Over $\mathbb F_4$ a linear combination with one gives $g(x)=\omega^{|x|}$ for a primitive cube root $\omega$. A pointwise randomized polynomial with error $1/6$ would by the union bound and fixing coins give a polynomial of the same degree $D$ agreeing with $g$ on at least $2/3$ of that cube.

Write $V_i$ for the degree-$i$ or lower space and $h=(a-1)/2$. The products of $\omega^{x_j}$ on arbitrary subsets form a basis by the two independent one-bit functions. Small subsets belong to $V_h$, large ones to $gV_h$ using inverse factors on the complement. Thus $V_h+gV_h$ spans all functions. On the agreement set replace $g$ by the proposed polynomial. Restriction there gives
\[
                 (2/3)2^a\le\sum_{i\le h+D}\binom ai .
\]
The central binomial mass is $O(1/\sqrt a)$, so $D=\Omega(\sqrt l)$. This proof follows the elementary spanning test of [21A §3.1](../seam_21a_highdeg_3n_influence_and_pcp_door/SEAM_REPORT.md). It concerns pointwise predictions, not direct computation of a mean. In particular the simple mean in (7) is consistent with both degree lower bounds.


## 4. What transfers, and what does not

For clarity about the target, the external ingredients in the existing routed proof are the unary hierarchy and machine simulation in [Williams, Theorems 2.1–2.2, PDF p. 8](https://people.csail.mit.edu/rrw/improved-algs-lbs2.pdf#page=8) and the projected verifier in [Ben-Sasson and Viola, Theorem 1.1, PDF p. 3](https://eccc.weizmann.ac.il/report/2014/017/download/#page=3). The latter gives polynomially many projected queries, perfect completeness, small soundness and a 3-CNF decoder. The directly stated derandomization theorem [there, Theorem 1.4, PDF p. 4](https://eccc.weizmann.ac.il/report/2014/017/download/#page=4) tests the whole decoder. It does not state a constant-error guarantee for each individual pair in an expanded score.

In the [26A §3.3 routing reduction](../seam_26a_wide_bypass_mc_propagation_paired_and_global_signed_pcp/SEAM_REPORT.md) one guesses one tagged word. Each consistency edge after pinning uses two offsets of the same seed map. A clause on falsities $u,v,w$ with auxiliary $z$ costs $uv-2uz-2vz+3z+zw$, at least $uvw$ and equal for $z=uv$. Each product of bits in the ordinary sum can be expressed by $2uv=u+v-(u\oplus v)$. The resulting polynomial sum of probabilities has expected score zero on honest YES and at least $1/2$ on every NO guess at large widths. If the absolute coefficient sum is $B$, per-term error at most $1/(8\max(1,B))$ suffices at threshold $1/4$. A blanket $1/6$ per pair does not follow by that argument. An error of $1/6$ for the **whole score** would suffice.

A uniform pair solver for all such affine offsets at exponent $\gamma s$ with inverse-polynomial accuracy as above, together with the single counter, would give the hierarchy contradiction when $\gamma c<1$ and $(17/20)c<1$. Indeed the word width is the unary length plus logarithmic overhead, polynomially many calls preserve fixed exponential slack, and the canonical word is obtained by exponential expansion and NP prefix searches. Full-cube shifts can simulate the two-offset query by adding one toggle entering affinely and averaging the two orientations. Equation (4) would meet the numerical precision on successful instances. None of these algorithms guarantees the required running time and accuracy on every guess.

At $s/N=101/100$, the barrier $N-O(1)$ is $(100/101)s-O(1)$, strictly above $.99s$ asymptotically. For $s/N>100/99$ plain input enumeration already fits $.99s$ but has no saving against $N$ at full rank. The relevant clock must save against the seed length as well. For a bound measured solely against $s$, taking $l$ fixed and $m$ growing yields the same obstructions at $s-O(1)$. These bills give no unrestricted improvement to the existing hierarchy coefficient.

## 5. Reproduction and limitations

Run from the worktree root.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B rhofloor/sketches/blueprints/seam_31a_kill_raw_bypass_williams_past_1p01n/probe_seam31a.py)
~~~

The deterministic standard-library probe checks assertions, warnings, bytecode, affinity, niceness and the address-space limit. It uses integers and exact fractions. The final run exited zero with empty standard error.

* **Rank and exact paths.** The rank game examines 125,891 feasible tuples for sizes 2 through 11, including the optimistic price in §1.5. There are 150,696 gap comparisons for partial pinning. On 144 circuits, 130 have varying disagreement and 71 deficient raw rank. There are 56 witnesses with simultaneous positive syndrome and propagation widths. Private inputs occur in 81 tests and positive exchange dimension $e$ in 13. The paired dual is separately compared in 68 small cases and the private dual in 112. The $100$-input positive profile is checked by rank and 512 forward and inverse key tests. A ten-gate example with $(a,h,q,j,e,L)=(6,2,4,4,3,2)$ gives unnormalized sign sum 132 by direct counting, the pinned sweep and the streamed join.
* **Additive paths.** There are 54 projection fits, six passing the displayed sign tolerance $1/6$, and 25 with actual error above that tolerance. Separate checks cover dependent columns, Gaussian and unary evaluation, paired affine branching, and the nonexact projection of §2.1. Forward pruning loses positive mass on 84 circuits and always respects its computed bound. Bent spectra, matched positive groups and repeated quadratic cancellation are tested through width six.
* **Unit shift and hard circuit.** The script compares 165 nonzero shifts to their unit forms and checks the rank loss at all gaps. It enumerates all 512 down-sets of the 16-gate example, 1,024 residual slope tables and 1,024 choices of flag values and linear sections there. In each fixed-flag canonical section all 256 forward syndromes at the end of the first bank occur. For $(N,s)=(11,16),(15,21)$ the means are $7/16,13/32$. The bank-difference support sizes at the four flag settings are respectively $(256,256,256,168)$ and $(4096,4096,4096,2976)$. The maximum fixed-section absolute Fourier coefficients are $1/8$ and $1/32$. These small cases use coordinate projection for $T$.
* **Degree and density.** The spanning test over $\mathbb F_4$ runs on widths three, five and seven. Encoded tests use $(m,l)=(16,5),(24,8)$, including a full real Walsh support check at width 16 and direct evaluations at both widths. A wiring check at $(N,s)=(400,404)$ has two raw bank ranks 396, matrix rank 197 and minimum nonzero encoding weight 25. No truth table of that size is built.

The probe checks finite identities and falsification cases. The asymptotic bounds rely on the arguments above. In particular this example cannot establish hardness for arbitrary algebraic manipulation, low-degree prediction in every surrogate model, or all deterministic approximations. Its derivative already exhibits a way to bypass the expensive intermediate representations. Finding such a simplification uniformly or contracting the shared contribution without listing it remains open here.
