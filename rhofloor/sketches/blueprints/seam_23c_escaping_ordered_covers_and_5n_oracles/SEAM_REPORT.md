# Seam 23C · Adaptive orders, affine reuse and the constant in an oracle bound

This is a paper investigation with a [finite probe](probe_seam23c.py), based at 01a19ffc4044864f3a1c5c2473fc8a3f3ce1e76f. The starting points are [22B](../seam_22b_explicit_short_list_enp_charged_screening/SEAM_REPORT.md) and [22A](../seam_22a_dual_fourier_past_1p185_and_paired_3n/SEAM_REPORT.md). No priority claim.

## Findings

* **KILL** adaptive read-once order as a way around the saving bound. The stronger obstruction is a single linear space of low-cost words uniform on every projection of a fixed positive fraction of the positions. The saving is at most $O(W+\log H_0+1)$.
* **ESCALATE** a singleton for a strict extension of the limited-reuse class at both budgets. Linear algebra handles globally shared affine combinations and products on indexed features. Strictness holds for the set of functions even against larger fixed constants in the old width bound. The unrestricted nonlinear-only cut condition remains open.
* **KILL** the inference from cheap address counting to a short list. Description counting, with quantified tolerances below, would suffice. In reverse a list supplies simultaneous remote points at reduced charge and a subexponential-time NP-oracle algorithm for doubling at the power scale on the stated lengths.
* **ESCALATE** the exact fixed-clock transition for literal-prefix storage, the full-clock transition for any one projection gate, an unconditional mixed lower bound $(5n-5)/3$, and a recursive consequence of a universal mixed collapse. **MUTATE** full mixed $5n$. The universal-constant question in that model is **unresolved here**. Forcing and diagonalization meet for literal prefixes. They do not meet for unrestricted internal wiring.

## 1. Scale and conventions

All logs are binary except $\ln$. For positive integer $N$, take $s=5N$ or $s=\lceil N^{11/10}\rceil$ and
\[
 a=\lceil\log(s+N+2)\rceil,\quad b=(2s+1)a+4s,\quad
 d=\lceil\log(2b)\rceil,\quad M=2^d.
\]
Only sufficiently large $N$ matter. We have $4as<M<4b$, $M\le 16sd$ eventually, $a=\Theta(d)=\Theta(\log N)$ and $N=o(M)$. A charged gate is any binary Boolean function, at cost one. Constants, direct wires, repetitions and fan-out are free. A gate is nonlinear if its two-bit ANF has a product term. $B_N$ is the set of $M$-bit truth tables on $d$ bits computable for cost $\le s$. It is the image of $U_N$ on $b$ bits, using two $a$-bit incoming pointers and four truth bits per topological slot, padding, an output pointer and zero for invalid codes. Number zero, one and the $d$ inputs consecutively from ID zero, then the gates. Reject unused IDs and forward references in every record even if disconnected. The $N$ in the pointer bound allows room for the original inputs before restrictions. Evaluation and validity take polynomial time in $N$. Membership of a given word is in NP.

L asks for one uniform deterministic $2^{O(N)}$-time printer containing a word outside $B_N$ infinitely often. The budget includes writing the list. The singleton variant prints one word. As in 22B, one can select the first miss by NP screening and publish its bit at the first $d$ input bits on length $N$. Pinning the unused bits shows that successful lengths give a lower bound at the original charge. The same transfer for a restricted class needs the corresponding promise after pinning. Our positive restricted constructions succeed eventually.

## 2. A linear space of easy tables with uniform small projections

**Lemma.** There is an absolute $\theta>0$ and, for each sufficiently large $N$, a binary linear subspace $V\subseteq B_N$ of dimension at most $M/2048$ whose uniform law is uniform on **every** set of at most $\theta M$ positions. All its words admit implementations of depth $O(d)$ with $o(N/a)$ nonlinear gates in total. A basis can be constructed within $2^{O(N)}$ time. All orders and all state sets can be chosen after inspecting the space.

Here are details of a parity-check construction. Set
\[
 \gamma=2^{-12},\quad \delta=2^{-20},\quad
 h=2^{48+\lceil\log d^2\rceil},\quad v=d-\log h,\quad
 R=2^v=M/h,\quad k=\lfloor\gamma h\rfloor .
\]
Use $R$ vertices on each side of a bipartite graph and one edge $(u,i)$ for every $u\in\mathbb F_2^v$, $0\le i<h$. Its other endpoint is $u+t_i$ with the same local index $i$. Allow parallel edges. Choose the shifts so every nontrivial character has
\[
 \left|h^{-1}\sum_i(-1)^{\alpha\cdot t_i}\right|\le\delta/2 .
\]
For independent uniform shifts, a fixed bad event has probability at most $2\exp(-h\delta^2/8)$ by the exponential moment bound for fair signs ($\cosh t\le e^{t^2/2}$, then minimize in $t$). Multiply by $R-1$. This tends to zero. The normalized adjacency operator is diagonal on the orthonormal character basis with these averages as eigenvalues. Thus for sets of vertices of relative sizes $p,q$ the fraction of all edges joining them is at most
\[
                         pq+(\delta/2)\sqrt{pq}.                 \tag{1}
\]
Subtract the means of their indicators and use Cauchy–Schwarz on the remaining vectors in uniform measure.

Choose a binary $k\times h$ matrix $H$ whose kernel has no nonzero vector of weight $\le\delta h$. The expected number of such vectors for fair independent entries is at most $2^{-k}(e/\delta)^{\delta h}$, tending to zero since $\delta\log(e/\delta)<\gamma$. The binomial bound follows by weighting each term of weight $j\le\delta h$ by $\delta^{j-\delta h}\ge1$. Exhaustive search for both objects, including all the tests, costs $2^{\mathrm{poly}(d)}$.

Put independent $k$-bit labels $z_u,z'_u$ on the vertices and emit
\[
              Y(u,i)=H_i^T(z_u+z'_{u+t_i})                      \tag{2}
\]
where $H_i$ is column $i$. Take $V$ to be the image. A nonempty dependency of rows of this linear map is an edge set whose incidence vector at each vertex lies in the local kernel. Each touched vertex has degree $>\delta h$ within it. If its density is $e_0$, the touched densities satisfy $p,q\le e_0/\delta$. By (1),
\[
                 e_0\le (e_0/\delta)^2+e_0/2 .
\]
Hence $e_0\ge\delta^2/2$. Take $\theta=\delta^2/4$. Full row rank on each such projection proves exact uniformity by equal fiber sizes. There are $2kR\le M/2048$ label bits. Gaussian elimination gives a basis.

**Gate ledger.** For clarity, a vector lookup $u\mapsto z_u$ with $v\ge4$ uses $A=2^{\lceil v/2\rceil}$ high and $B=2^{\lfloor v/2\rfloor}$ low minterms. Put $L=\lfloor v/4\rfloor$ and $J=\lceil B/L\rceil$. Compute all minterms by prefix trees. In each packet of $\le L$ low minterms make every subset XOR by separate balanced trees. For each bit and high minterm, XOR one chosen value from each packet, AND with the high minterm and XOR over high minterms. One sufficient total and one sufficient nonlinear bill are
\[
 G=2(A+B)+v+JL2^L+kA(J+1),\qquad G_\times=2(A+B)+kA.            \tag{3}
\]
Indeed the last operations per bit cost at most $A(J-1)+A+(A-1)$. This avoids a nonlinear gate per low packet. Depth is $O(v)$ including the prefix trees.

The two lookups cost $2G$ and $2G_\times$. For (2), also make all $h$ index minterms, select the $v$ shift bits and $k$ column bits by XORs of minterms, XOR the shift into $u$, combine both labels, take the inner product. A common upper bound for the extra total and nonlinear costs is
\[
                 E=2h+d+(v+k)h+v+3k+1 .
\]
Use balanced XORs. Since $v/d\to1$, $2G+E\le (8\gamma+o(1))M/d<s$ and $2G_\times+E=O(\mathrm{poly}(d)\sqrt M)=o(N/a)$ at both budgets. The nonlinear estimate here uses $s=N^{2-\Omega(1)}$. This proves the lemma with all XORs charged.

## 3. Adaptive output orders

**Model.** Use $H_0$ directed acyclic graphs. Each accepting path assigns all $M$ positions exactly once. It may assign the next position, or the next block of positions, as a function of the current state and nondeterministic choices. Labels include the assigned positions. A complete bit-query branching program is covered by labeling its arcs with the coordinate and the answer. Every concatenation through a common state must be a legal path. The graph cannot call on a free external record of past positions to reject illegal splices. Width is at most $2^W$ per graph at the boundaries used below, including starts and finishes. Allow $Q$-bit boundaries for any power of two $Q$ dividing $M$, including one. Discard vertices off accepting paths.

**Splicing fact.** At a vertex the set of assigned coordinates is fixed. Append one accepting suffix to any two prefixes. Both coordinate sets must be exactly the complement of the suffix set. Thus each pair of reachable boundary vertices determines a fixed set of intervening coordinates. Internal orders may still vary. For an accepting sequence of boundary vertices the sets of assignments realizable between adjacent vertices have their full Cartesian product inside the graph language, with no multiplicities needed. This uses the set difference and arbitrary path concatenation.

**Theorem.** Suppose the union covers $B_N$ and every graph has at most $2^{M-\Delta}$ distinct complete words. For any multiple $q$ of $Q$ dividing $M$, put $T=M/q$. If the lemma's price and distance tests hold and $q\le\theta M$, then
\[
                \boxed{\Delta\le T(2W+\log(H_0T)).}              \tag{4}
\]
In particular for $Q=O(N)$ take $q=\theta M$ eventually ($\theta=2^{-42}$). This gives $\Delta=O(W+\log H_0+1)$. A fixed fractional saving forces $\Omega(M)$ state bits for $\log H_0=o(M)$. Storing an entire description matches this order for saving $M-b$. Even an $\omega(N)$ saving is impossible at $W+\log H_0=O(N)$.

Indeed on any accepting boundary sequence at least one pair permits at most $2^{q-\Delta/T}$ assignments. Otherwise the product is too large. For a random word of (2) that pair's event has probability at most $2^{-\Delta/T}$ by uniform projection, even when the graph arranged to visit it only on special prefixes. Union over at most $H_0T2^{2W}$ pairs. Coverage requires probability one. This proves (4). It also works with arbitrary boundaries giving $T$ pieces of predetermined lengths at most $\theta M$, by comparing each count to $2^{\text{piece length}-\Delta/T}$. For variable block sizes $\le Q=o(M)$ one can instead cut at the first vertex at or beyond each multiple of $\theta M/2$, except for the final endpoint. The visited size is fixed at a vertex. Charge an extra $\log(Q+1)$ state bits for the possible overshoots if width was per exact size. Pieces have size $\le\theta M$ and the same product argument applies.

The fixed-order hashes of 22B §5 need not retain their original good event for exponentially many sets. For example for any one map into $K\le M/2$ buckets there are at least $(M-K)/2$ disjoint pairs inside fibers. A prelisted family containing the resulting $q/2$ pairs for each possible map in a small hash family defeats simultaneous deficit $<q/2$ for even $q\le M-K$. For the two-hash test take $K$ divisible by 16, $M\ge64K$, $q=K/4$. For **any** pair of hashes there are $K/16$ vertices on each side inducing at least $M/256\ge q$ edges, by taking uniform subsets independently. Choose $q$ of those positions. Their endpoint-XOR labels have rank at most $K/8=q/2$. For a family indexed by $O(N)$ bits, one can prelist one bad order per index, or branch initially on the index with $O(N)$ state bits. For polynomial-time hashes choose the subsets by conditional expectation of the edge count, fixing membership one vertex at a time under the remaining size constraints. This observation identifies a limitation of those simultaneous hash tests. Equation (2) handles even all possible sets. It does not assert an $O(N)$-seed perfectly uniform law at strength $\theta M$, which would require at least $\theta M$ seed bits. **KILL** adaptive ordering as an escape from the saving bound in this model. The proof as stated uses complete read-once paths, including for nondeterministic generators. A semantic consistency filter on repeated tests is a different model.

**Early acceptance.** The usual syntactic read-once branching programs can omit positions. Trim the graph, add common endpoints, and associate to a vertex $v$ the union $S_v$ of positions queried on paths to it. No accepting suffix from $v$ can query any member of $S_v$, by splicing. For an edge $u\to v$ querying $J$, one has $S_u\cap J=\varnothing$ and $S_u\cup J\subseteq S_v$. Append dummy choices for $S_v\setminus(S_u\cup J)$, in sorted order. At the sink append all positions outside its union. Then exactly $S_v$ has been assigned on arrival, and the completed paths give exactly the old accepted tables. For $E_0$ explicitly listed edges this adds at most $O(M(E_0+1))$ vertices, also if original block labels are serialized with single permitted values. Thus $2^{O(N)}$-size explicit adaptive programs remain subject to the obstruction. For bit programs with $2^W$ vertices, duplicate edges removed, $E_0\le(2M+1)2^{2W}$. The completion argument charges its expansion when a succinct edge can specify many different position sets.

### 3.1 An efficient short-list version at constant fractional saving

For every fixed constant bound on $(W+\log H_0)/N$ and every fixed $\eta>0$, there is one uniform $2^{O(N)}$-time list of **$o(s)$-cost** words which, for each such graph family with saving $\eta M$, contains a word missed by that family. Here use bit boundaries or power-of-two block sizes $Q$ with a fixed upper bound on $Q/N$. The word may depend on the family. This extends the short-seed aspect of 22B (4). The use of $\Theta(M)$ label bits in (2) is avoidable for this purpose.

Use the same construction with $\delta=2^{-\lceil(\log d)/4\rceil}$ and $\gamma=2^{-\lceil(\log d)/8\rceil}$. Now $h\delta^2/d\to\infty$, $\delta\log(e/\delta)=o(\gamma)$ and $\delta^2 M/N\to\infty$ at both budgets. Thus the two existence tests still hold eventually, (3) has cost $o(s)$, and exact projection rank holds through $\delta^2 M/4$. Take $q$ a power of two between $c_0 N$ and $2c_0 N$ for a sufficiently large fixed integer $c_0$, so $Q\mid q\mid M$ and $\eta q\ge 2W+\log(H_0M)+3$. For a uniform printer one can round the constants conservatively to rationals.

Let $D=2kR$ be the length of the vertex label string. Replace it by the bits
\[
             Z_i=\langle a', (b')^i\rangle,\quad 0\le i<D ,
\]
where $a',b'$ are independent uniform elements of $\mathbb F_{2^m}$, the brackets are binary coordinate dot products and $m=2q+\lceil\log(D+1)\rceil$. Use $x^0=1$. A nonzero parity mask gives a nonzero polynomial in $b'$ of degree $<D$. Averaging the sign over $a'$ gives zero unless the polynomial vanishes. Hence the bias is at most $D/2^m<2^{-2q}$. Every nonempty parity in a piece of $q$ positions is such a mask by the projection rank. Expand a particular label indicator as the product of the $q$ factors $(1\pm(-1)^{Y_j})/2$. Its probability is at most $2^{-q}+2^{-2q}$. The small-pair union bound is therefore at most
\[
               H_0T2^{2W-\eta q}(1+2^{-q})<1.
\]
Enumerate all $2m=O(N)$ seed bits. To implement the field one can enumerate degree-$m$ monic binary polynomials and test for factors through degree $\lfloor m/2\rfloor$ by trial division in $2^{O(m)}$ time. Existence of an irreducible of degree $m$ follows, for example, from the roots of $X^{2^m}-X$ in its splitting field. They form a field of size $2^m$ by Frobenius and separability, and elements of degree properly dividing $m$ are covered by at most $\sum_{j\le m/2}2^j<2^m$ roots for $m\ge3$. Field generation belongs to the printer. Each fixed seed just hardwires the labels in (3). For graphs explicitly enumerable within the clock, test a printed word by deleting incompatible edges and checking reachability. This selects a missed singleton. In particular the old reuse class has such a constructive separating word.

## 4. A singleton beyond the old class

### 4.1 The two types of certificates

Fix constants $C>0$ and an integer $B_0\ge1$, let $w=\lfloor CN/a\rfloor$, $Q=2^{\lfloor\log N\rfloor}$, $P=M/Q$. The same results hold with $Q$ divided by any fixed power of two, including the finite check in §7. Use lexicographic blocks, optionally allowing all affine changes of address coordinates, or $H_0$ uniformly enumerable block orders including lexicographic with $\log H_0=O(N)$. Assume computable parameters within the clock. A cone on a block can stop at any original wire constant on that whole block and substitute its value. Else retain the original gate and recurse to its sources. A used gate is live from its first to last retained block, including intervening gaps. In 22B §4 at most $w$ gates may cross any cut in a qualifying order. Call that class $\mathcal C$.

Here is a larger, still restricted, class $\mathcal D$ at the **same** charge and cut parameter. Require only $\le w$ crossing **nonlinear** gates in some such cones and order. Also require one of the following certificates. All gates in the actual circuit count toward $s$ even when certificate calculations ignore their cost.

* **Local descriptions.** A public library of block values is available from a single $\le B_0 N$-bit index. Cones can additionally stop at matching library wires. At most $w$ remaining gates of either kind cross each cut. Use the same order, allowing new stops to shorten lifetimes. The empty library includes the old rule. To keep pointers at $a$ bits, use original gate IDs as names at extra stops, with a public dictionary from those IDs to library functions. A referenced library ID need never be used as an internal gate in the residual simulation. Require this global disjointness. The values need only match where actually used.
* **Affine combinations and products.** A $\le B_0 N$-bit index gives a list of pairs of dictionaries of $M$-bit feature columns $(F_j,G_j)$, and optional extra columns $D$. On all except at most $\lfloor P/4\rfloor$ exceptional blocks, the output is a sum over $\mathbb F_2$ of a linear combination of $D$ and products of arbitrary affine combinations from the respective two sides of a pair. Include ones on both sides. Require
\[
 \dim\operatorname{span}\big(D,\ (f g)_{j,\ f\in F_j,\ g\in G_j}\big)\le M/2,     \tag{5}
\]
where multiplication is pointwise. Products and affine combinations may be arbitrarily numerous subject to actual gate charge. The coefficients are completely unrestricted and **do not occur in the index**. One can require this representation as a circuit architecture, or merely require the identity on the indicated rows. Even the latter version is covered.

Fix the library and dictionary algorithms in advance. For a concrete choice include these formats, using an initial tag and self-delimiting fields within the index budget. Include an empty library, explicit lists of ordinary netlists with output IDs, and dense affine-product descriptions with designated affine output masks. For the latter, $t$ products on $d$ bits and $m$ outputs need at most $(2t+m)(d+t+1)$ coefficient bits plus ID and header fields. Include also the two dictionary pairs specified in §4.3. These decode in polynomial time, with polynomially many columns. The theorem works for any fixed additional such formats. An algorithm depending nonuniformly on a prospective target word is not an admissible format. In particular these certificates impose additional structure beyond the nonlinear cut count.

This has two uses for large affine layers. An XOR cone on raw bits, however large, is a single $(d+1)$-bit affine mask at its output. Many such cones with $O(N/d)$ named exits can be used anywhere in local descriptions. They may survive intact across **every** block, as in the parity example of 22B §4.2. The second certificate allows unrecorded dense coefficients even on nonlinear features. For example it covers arbitrary XOR networks between two banks of public features and any number of pairwise products between their spans, with an arbitrary XOR readout, provided (5) and the nonlinear cut condition hold. It allows private circuits of unrestricted shape on the exceptional blocks. One can use a single pair with both dictionaries identical of length $\le\sqrt{M/2}$, or the much less symmetric examples below. The index bound constrains the features, leaving the actual affine mixing free of that bound.

### 4.2 Counting with both certificates

**Theorem.** A deterministic $2^{O(N)}$-time singleton avoids $\mathcal D$. A sufficient finite inequality, in addition to the pointer, index and width bounds, is
\[
 2^{B_0N+1+\lceil\log H_0\rceil}
 \left(2^{D_0}+2^{P+\lfloor M/2\rfloor+Q\lfloor P/4\rfloor}\right)<2^M,
 \quad D_0=(3a+10)s+6w(P-1)+(2a+1)P .                            \tag{6}
\]
The factor counts all indices of length at most $B_0N$ for either mode. Since $D_0/M\le3/4+o(1)$, $N+P=o(M)$, (6) holds eventually.

For a local index use the following explicit form of 22B (2). Across the cut store sorted live records of original ID, two source IDs and truth code ($3a+4$ bits), and the cumulative number of births $\le s$. A block header gives the mode, $a$-bit birth count $g$ and $a$-bit output ID. With $v_0$ incoming records allow $(3a+10)g+6v_0$ payload bits.

* In ordinary mode give the $g$ new records and for each old or new record use six bits for activity, retention and two operand controls (original, zero, one or invalid). Check topological active references, treating library IDs as public sources, and evaluate the output. Require retention $\le w$, zero at the end. Permit guesses of constants even without justification. Births exclude library IDs.
* Restrict ordinary mode to $g\le w+\lceil Q/(3a+10)\rceil$. Above this threshold send the $\le w$ new records retained, their number $r$ in the output field, the $v_0$ old retention flags and the raw $Q$-bit block. This fits since $(3a+10)(g-r)\ge Q$. Forget the private records. Use canonical zero padding without enumerating it. Reject malformed fields, charge all births in both modes and allow forgetting dead IDs. There is no charge or state for the internal realization of a library function.

Honest residual cones give paths by birthing on first use and retaining to last. A pointer to a dropped parent can be overridden later when that wire is constant. The total payload and headers are bounded by $D_0$ since $\sum v_0\le w(P-1)$. Sorted records and canonical padding make the path description injective after final padding. States and actual transition choices take $O(wa+Q+a)$ bits each. Thus the explicit graph and all prefix-restricted path counts fit the clock. For any prefix in the **original** order, delete inconsistent labels and count paths by addition layer by layer.

For a second index enumerate the exception set ($\le 2^P$ choices). Add the corresponding coordinate unit vectors to (5), giving dimension $\le\lfloor M/2\rfloor+Q\lfloor P/4\rfloor$. Bilinearity puts every certified table in that span. Use a basis. For any prefix solve the linear equations on basis coefficients. Count zero for inconsistency and two to the nullity otherwise. All rank calculations are polynomial. One may skip unqualified indices. Sum both types of prefix counts, keeping multiplicities. This gives a mass below $2^M$ initially, exactly additive over children. Choose a smaller child at each bit. At length $M$ the mass is an integer below one. This proves the theorem. For polynomial-time indexable orders with short witnesses the actual class also admits NP screening, by guessing a circuit, the cones and certificate and checking the identities by enumeration and elimination.

### 4.3 Strictness for words and all three tests

For each side of (2) compute its vertex address, either $u$ or $u+t_i$. Use as $F$ the high-half minterms of that address and as $G$ the low-half minterms times each column-bit function $i\mapsto H_{\ell i}$, $1\le\ell\le k$. Include one on both sides. The index stores just $H$ and the shifts (allow the two choices of parameters from §§2–3.1), costing $kh+vh+\mathrm{poly}(d)=o(N)$ bits. The product span on a side has dimension at most $(A+1)(Bk+1)$. Hence (5) holds for both sides together eventually. Expansion of the vector lookups shows (2) lies in the sum. In the actual implementation (3) the low combinations can precede the multiplication by column bits. This uses the identity version of the certificate. Equivalently one can multiply each of the $k$ selected low combinations for each high minterm by the corresponding column bit before high selection. This computes the required linear combination of $G$ in factored form. It adds at most $2kA$ gates to the bill and retains $o(N/a)$ nonlinear gates. Consequently all these circuits meet the nonlinear cut bound even if every nonlinear gate crosses.

The old class is covered by the first mode with empty library, log width $O(wa+a)=O(N)$ and at most $2^{D_0}$ words per graph. By (4) that union cannot contain $V$, since $M-D_0=\Omega(M)$. Thus some word of $\mathcal D$ has **no** implementation in $\mathcal C$, even when the old implementation may spend the full $s$ and change order. This holds against any larger fixed constant in the old $w=O(N/a)$ too. Moreover the same obstruction holds for any adaptive cover of $\mathcal D$. The algebraic counting step escapes the representation bound. Section 3.1 even selects such a separating word in $2^{O(N)}$ time by using the shrinking parameters there against the empty-library graphs. A high reuse count in one redundant parity tree would by itself prove only a syntactic difference.

The structured class remains large and locally unconstrained. Here is a direct check of the tests of 22B §§3–4. On each of $P$ blocks use an independent private circuit. A balanced selector costs $3(P-1)$ since a negated control in an AND is free in the binary basis. Stop at constant unselected ANDs. At most $3\log P$ selector gates cross a cut because each subtree is a consecutive interval and at most one node per level straddles the cut. This fits $w$ eventually.

In one block of size $Q=2^r$ and weight $t$, use a low minterm library of power-of-two size $L\mid Q$ and all its OR masks through weight $j\le L$. Each high row can split its support into groups of at most $j$. At most $Q/L+\lfloor t/j\rfloor$ groups are needed overall. Gate each mask by its high minterm and OR the results. For total weight $t_*$ over all blocks the full bill is at most
\[
 P\left[2(Q/L+L)+r+\sum_{i=1}^j(i-1)\binom Li+2Q/L\right]
   +2\lfloor t_*/j\rfloor+3(P-1).                               \tag{7}
\]
Take $C_0r\le L<2C_0r$ with $C_0$ sufficiently large, then $j=\lfloor\beta r\rfloor$ with $\beta>0$ small enough that $\beta\log(2eC_0/\beta)<1/2$. The sum is at most $j(eL/j)^j=o(Q/r)$ by the same binomial estimate as before. Since $M/(sr)$ is bounded, first the $4M/L$ term, then the $2t_*/j$ term can each be kept below $s/3$ by choosing $C_0$ large and finally $t_*\le\rho M$ for sufficiently small fixed $\rho>0$. The remaining terms are $o(s)$.

Thus every pattern on a fixed $\lfloor\rho M\rfloor$ positions with zeros elsewhere is realizable, giving $2^{\Omega(M)}$ words (Test 1). Pivot columns realize every consistent linear prescription of rank $\le\rho M$, including the final equations of any consistent adaptive transcript (Test 2). The singleton avoids the entire structured image (Test 3 relative to that image). **ESCALATE** this strict enlargement. **MUTATE** the bare nonlinear cut hypothesis. Even the smaller subclass (2) kills the ordered-cover proof for it. Neither the singleton nor (4) proves hardness against unrestricted $B_N$.

### 4.4 Depth check

An additional union with *every* binary circuit of depth $\le D$ is harmless when $2^D\log(d+2)=O(N)$. Unroll one output to a complete binary tree, filling shallower leaves by projections. There are at most $16^{2^D-1}(d+2)^{2^D}$ labeled trees. Add their prefix counts to (6). This works up to $\log N-\log\log(d+2)+O(1)$. This is a sufficient unrolling threshold. Even depth $O(d)$ already allows (2), so the adaptive-cover obstruction persists at that depth and at larger bounds such as $o(N/\log N)$ containing all $O(d)$ depths. In the latter statement quantification is over depth functions eventually dominating the particular constant times $d$ in (3). No general depth reduction from sublinear depth to the index or cut bounds is assumed.

## 5. Which counting problem would give a list?

### 5.1 Two clocks inside the Williams argument

Use the transfer in [22A §5.3](../seam_22a_dual_fourier_past_1p185_and_paired_3n/SEAM_REPORT.md) as an input here, with its cited unary hierarchy and projected PCP hypotheses. Its single counter has exponent at most $2287t/2766$ for $t$ products over $\mathbb F_2$ with affine operations free. Its translated-pair counter has exponent $\lambda t$ with $\lambda=524287/524288$. A charged gate with truth polynomial $a+bx+cy+exy$ needs at most one product. The reverse cost comparison fails because the affine masks in the counting model are free.

In that proof a unary nondeterministic computation of scale $2^m$ gives one jointly tagged proof on $n=m+O(\log m)$ bits. The canonical filling is computed by an exponential-time machine with NP queries (expand the constraints and find a satisfying proof by prefix search). Under a small-circuit assumption one guesses **one** description for the whole word. A polynomial number of single and paired charge evaluations after affine substitutions suffices to check it. Honest charges sum to zero and on NO the sum is at least $1/2$, so additive errors whose coefficient-weighted sum is below $1/4$ suffice. The NP queries used to **define** the word are unavailable to this faster nondeterministic checker.

More explicitly, if $G(m)$ is the guess and preparation cost and the $J(m)$ calls including processing cost $T_i(m)$ each, the sufficient hierarchy test for the cited gap is
\[
             G(m)+\sum_{i\le J(m)}T_i(m)=O(2^{m-\lceil\log m\rceil}).   \tag{8}
\]
For an upper envelope $G+J\max T_i\le 2^{e(m)+p(m)}$ the time bound suffices if $e+p\le m-\lceil\log m\rceil+O(1)$. With polynomial overhead a robust sufficient condition is $e\le n-\omega(\log n)$. Inserting the pair exponent gives every fixed ratio $t/n<524288/524287$ bounded away from the endpoint, including $1.0000019$. This is a statement about the quoted time bound. There is no lower bound on all possible verification times. In particular a hypothesis of relativized containment does not allow these counters to process an arbitrary large-arity oracle gate.

Now insist on the **same** proof width $n=d_N$. Then $2^m=2^{d-O(\log d)}$ up to the sign of padding, and in the increasing padded construction $m\le d$. Even writing the usual padded size-$s$ description of $b\ge M/4$ bits exceeds (8) since $2^m/m\le M/m$. A dense product description can be still longer. For the counter alone one needs a saving from the $m$-bit seed enumeration, including all overhead, for the actual verifier calls. Enumeration of one circuit on $d$ bits costs $M\,\mathrm{poly}(s,d)$, entirely affordable to the list printer. It gives no such saving to the hierarchy machine. Conversely take $n=\Theta(N)$ to apply (8) to linear-size guesses within the quoted ratio. The resulting witness has exponentially many positions in $N$ and need not retain hardness on the first $d$.

There is a further issue even if (8) is met. The transfer proves hardness of a canonical **oracle** word. Its construction by one bit per prefix can use a number of answers comparable to the proof length. It must be brought down to $O(N)$ **across the whole table**, or replaced by another list construction. A conditional direct version is worth spelling out. Suppose a hierarchy family has an injective, efficiently invertible schedule $m\mapsto N$, a proof fitting $M_N$ entries, an honest filling on YES contained in a uniform $2^{O(N)}$ list, and a sound checker of guessed size-$s(N)$ descriptions satisfying (8). Then that list hits on infinitely many YES lengths. Otherwise one honest description exists eventually on YES, and the guess-and-check machine contradicts the hierarchy after hardwiring finite exceptions. Neither the schedule nor the list of honest fillings can be discarded in using this statement. We do not infer a formal logical nonimplication from the failure of one cost calculation.

### 5.2 Counting descriptions instead of addresses

For a prefix $p$ set
\[
 C(p)=\#\{u\in\{0,1\}^b:U_N(u)_{[|p|]}=p\}.
\]
These are counts over **$b$ variables**. At $p$ the two successor masses add to $C(p)$. Descriptions of the same function must all count. The initial mass is $2^b$ and $C(y)=0$ is exactly the desired endpoint. Testing $C(p)>0$ by NP is much weaker information in a single call. Both children may be occupied.

Here are sufficient primitives with their exact scalar thresholds.

1. Partition the $M$ bits into chunks $q_i\ge1$ with $\sum q_i=M$. Suppose a uniform procedure chooses one child per chunk so that whenever the mass is positive its chosen count is at most $2^{-q_i+\ell_i}$ times the current count. If $\sum\ell_i<M-b$, the final integer count is zero. This costs the sum of the selection times. A deterministic $2^{O(N)}$ total gives a singleton. With $O(N)$ binary NP answers in aggregate it gives L. One can spend $2^{O(N)}$ per chunk and so enumerate even $q_i=O(N)$-bit labels. For example if each estimate is between the true count and $F_i$ times it, take a minimum and pay $\ell_i=\log F_i$. Thus at $M\ge2b$ even $F_i=2^{.49 q_i}$ suffices. Equality of the scalar threshold permits final mass one. For $b$ exact halving steps and $M-b$ steps of no progress, the identity on the first $b$ positions with a zero suffix realizes equality along the all-zero path with those step guarantees.
2. For binary choices, estimate both child counts within $\epsilon C(p)+\tau$ of truth. A chosen minimum has true count at most $(1/2+\epsilon)C(p)+\tau$ by subtracting the two estimates and using additivity. With $r=1/2+\epsilon<1$ the sufficient finite condition is
\[
                   2^b r^M+\tau(1-r^M)/(1-r)<1.                 \tag{9}
\]
For $\tau=0$ this asks for $r<2^{-b/M}$, uniformly satisfied by $\epsilon=1/5$. A relative error $\xi<1$ on each child instead gives $r=(1+\xi)/2$ since $(1-\xi)C_{\rm chosen}\le(1+\xi)C_{\rm other}$. These are thresholds for these recurrences.
3. More flexibly stop with residual count $\le 2^h$ and more than $h$ positions left, for $h=O(N)$. Listing **all** continuations is allowed when their number of bits is also $O(N)$. For longer tails enumerate all assignments to $h+1$ of them and fill the rest with zeros. At least one resulting word misses. Thus one only needs $\sum(q_i-\ell_i)\ge b-h$ up to that stop. This is useful for approximate counting at small absolute densities. With additive error $\eta$ in the *unconditional* acceptance probability of the prefix comparator, the count error is $\eta 2^b$. After $b-h+1$ binary steps the bound is $\le 2^{h-1}+2\eta 2^b$ when $\epsilon=0$. Hence $\eta\le 2^{h-b-2}$ suffices. Inverse-polynomial absolute accuracy fails this sufficient condition. Indeed if a prefix fiber has density $\le\eta$, returning zero on **every** further child is legal regardless of their split. This illustrates the information loss, without a lower bound on other uses of CAPP.

A concrete 22A bridge is a $2^{O(N)}$-time uniform mass-preserving compilation of the needed comparators on description bits to polynomial-length affine-product systems with only $O(N)$ products, or to $2^{O(N)}$ weighted such instances with polynomial-bit rational weights and common denominator of at most exponential bit length. The cyclic exponent $23/24$ or either circuit bound above then fits, with polynomial overhead per instance and at most exponential total arithmetic cost. For a triangular single comparator with $t$ products and raw rank $u$, the more precise test from 22A (3) is
\[
              \min\{u,(2287t-766u)/2000\}=O(N).
\]
Since $u\le2t$ the second expression is at least $755t/2000$. Any fixed positive exponent times $b$ misses the target. In $b$-parameters the allowed exponent is $O(b/\log b)$ at linear charge and $O((b/\log b)^{10/11})$ at the power charge. This is an inversion of a sufficient running-time guarantee, with no claim of a matching computational lower bound.

**A simple obstruction to literal compilation.** Take the all-zero *input address* and the test that the corresponding output is one. For the exact padded $U_N$ of §1 with invalid gate records rejected, reserve a valid constant-one output and vary the first operand pointers of the remaining unused gates. (Use a constant output pointer directly.) On this restriction the predicate is the product over gates of $[u_i<m_i]$ for consecutive legal source counts $m_i=d+2+i$ at zero-based gate $i$, with consecutive IDs starting at zero. Every odd $m_i$ gives degree $a$ because the top ANF coefficient is the parity of the truth table weight. Fix the other pointers to legal constants. The disjoint product has degree at least $a\lfloor s/2\rfloor$. A circuit with $t$ products and free affine operations has degree at most $t+1$. Expand a monomial backwards, reducing squares at each step. Eliminating a product variable raises the maximum length by at most one. Thus even one such exact comparator needs $\Omega(b)$ products. The raw operand rank also has order $\Omega(b)$, since a final affine output plus a function of $u$ independent raw forms has degree at most $\max(1,u)$. This kills direct use of this running-time guarantee on that predicate. It is encoding-sensitive. One can aggregate invalid codes separately or exploit factoring, change the map or ask for weaker estimates. The witness itself factors trivially.

### 5.3 Reverse implications and their costs

Here is the precise equivalence used from 22B §2.1. A list of length $D$ can be screened with $\lceil\log(D+1)\rceil$ binary NP questions, each asking whether **all** of the first $i$ printed words have preimages, with the actual words supplied. Witness lengths $ib$ and polynomial verification in the expanded input fit. Binary search between sentinel indices $0$ and $D+1$ finds the first miss or reports none. Conversely run a clocked oracle printer on every answer tape with $O(N)$ bits. Both conversions cost $2^{O(N)}$ and preserve the successful lengths. Indexing list entries, or enumerating all short clocked programs conditional on $1^N$, gives equivalently a time-$2^{O(N)}$ program of length $O(N)$ for some hard table, or a generator with that many seed bits hitting the **one** coNP property $y\notin B_N$. This specifies an extra uniformity requirement beyond just stating a full-width circuit lower bound. Strictness for this unrelativized $U_N$ is not proved by the equivalence.

**Remote points simultaneously.** At any successful length the same good entry is a constant relative Hamming distance from **every** table of size $\le\lfloor s/2\rfloor$. Indeed (7), even with selector cost, gives cost $\le s/2-1$ for all errors of weight $\le\rho' M$ by choosing the constants smaller as necessary (increase $C_0$ first). XOR correction would contradict hardness. Thus after one screening the word is a remote point for every generator whose fixed seeds give such row circuits. Before screening the original deterministic list works simultaneously. At full charge $s$ one still has avoidance. This gives explicit negative MCSP instances, with a promise gap at the half budget in distance. It does not decide MCSP on arbitrary inputs.

**Arbitrary generator, with NP.** For a supplied $u$-input, $2u$-output circuit of $g$ gates, require $d(g+3u)\le s$. Form $M$ leaves of $u$ bits with the hard bits first, remaining bits zero. Invert sibling pairs bottom up by NP existence and prefix queries. Failure gives a missing output. Full success would yield a root from which $d$ copies of the circuit and $ud$ three-gate multiplexers compute the hard bit at each address. There are at most $(M-1)(u+1)$ additional calls. A stretch-one circuit gives a doubling circuit by iterating the first $u$ wires $u$ times, saving the extra bits. The sufficient bill is $du(g+3)\le s$. Invert the missed doubling output backwards one step at a time, giving at most $u(u+1)$ extra calls before a mandatory failure. These are the reductions of 22B §2.2 with their original costs.

For doubling at the power target, $u,g$ can be of order $s/d$, so the exponential term $2^{O(N)}$ is **subexponential in $u$** on that scale, with NP. For stretch one at comparable $g,u$ the sufficient scale is only $\Theta(\sqrt{s/d})$, below $N$. Screening and inversion are separate costs. A list alone supplies no deterministic inversion. Success is on the indicated $N$ and may have unbounded gaps. For clarity, if an efficient deterministic inverse were available which correctly reports failure off the image, one could invert directly. No such inverse is supplied here.

**Limits of the bare generator interpretation.** A generator hitting the coNP property can have its output distribution changed to place all but $2^{-N}$ of its mass on zero, by prepending $N$ seed bits requiring all zeros to use the old generator. Even one output bit now witnesses large CAPP error. Any list of $D\le2^{O(N)}$ words misses the dense complement of its own range, recognizable with $O(M(D+1))$ gates by comparisons. These facts concern the given generator and indicated test sizes. They do not exclude transformations to other generators. No uniform general CAPP speedup, AM or BPP derandomization, or converse from arbitrary full-width hardness is justified here. **KILL** the direct address-count inference. **ESCALATE** the prefix mass and remote-point implications. **MUTATE** general derandomization.

## 6. Oracle constants

### 6.1 Conventions and an endpoint of the forcing argument

Write $n$ for full input length. $W^A(s,f)$ has binary gates at cost one and one-bit $A_j$ gates at cost $j$, $1\le j\le f$. Constants and repeated wires are permitted. Write $W^A(s)$ when $f=s$. Exact eventual containment means that **each** language has a circuit at every sufficiently large length within this very budget, without a language-dependent multiplier. All lower bounds below allow the circuit to depend on the entire oracle. Fixing a machine tag does not solve the consistency problem. A tag of length $O_e(1)$ certainly fits beside $x$ for any fixed coefficient larger than one. But for a designated slot one can assign the task that queries precisely that slot and negates, imposing $a=1-a$. The positive proof below allocates unknown prefixes only after forcing the computations.

For the fixed clock use deterministic time $O(2^{cn})$, $c>0$, with erased explicit query tapes to one fixed complete satisfiability problem for Boolean circuits with $A$ gates. Include direct Boolean queries at their writing cost. Every oracle gate of arity $j$ requires at least $j$ written symbols in the instance, even for repeated arguments. A direct query of that length costs at least $j$ too. Malformed questions can be rejected syntactically. This normalization matters at exact exponents. In particular the union over **different** NP oracle languages with arbitrary polynomial verification times need not have this bill. The union over exponential clocks allows ordinary polynomial reductions.

**Endpoint theorem.** For this normalized clock, if an integer storage length $r(n)$ is strictly increasing and
\[
             r(n)\ge (2+c)n-O(1),\qquad r(n)\le\min(s(n),f(n)),       \tag{10}
\]
eventually, there is a single $A$ collapsing every such fixed-clock language eventually by one gate $A_{r(n)}(p,x)$, with $p$ hardwired separately per machine and length. In particular at $5n$ this includes $c=3$. For the full union of clocks the construction works whenever $\min(s,f)/n\to\infty$.

Here is the proof, refining the explicit-query accounting in [22B §6](../seam_22b_explicit_short_list_enp_charged_screening/SEAM_REPORT.md). Maintain finitely fixed cells and a nonempty set of all completions respecting them. For each query, if some completion permits a yes witness, choose that completion and witness and freeze the Boolean cells evaluated on the witness path. Then yes persists for every remaining completion. Otherwise no already persists. Direct queries freeze one cell. This preserves the outer computation inductively, even for adaptive questions. No efficiency of the oracle construction is required.

List machines with explicit time cutoffs $K_i2^{cn}$, rounding harmless, and at stage $n$ force every input for a first segment of $J_n$ machines with $\sum_{i\le J_n}K_i\le\sqrt n$, where $K_i\ge1$ includes writing constants. The segment grows to infinity. Prior sealed lengths are shorter than $r(n)$. Each individually frozen cell of length at least $r(n)$ required at least $r(n)$ symbols **at the stage at which it was constrained**. Thus the number of such cells from all forcing through stage $n$ is at most
\[
      R_n\le \frac{\sqrt n}{r(n)}\sum_{i\le n}2^{(1+c)i}
           =O(2^{(1+c)n}/\sqrt n).
\]
There are $2^{r(n)-n}>R_n+J_n$ prefixes eventually, including at equality of the leading exponents. Pick distinct untouched prefixes, store the forced answer tables and seal all lengths through $r(n)$ with consistent values. Start late enough. Every length is eventually sealed and every fixed machine eventually included. This proves (10). It also works for normalized machines specified by truncated computations even if the clock bound is only stipulated relative to the final oracle. For a reusable non-erased question tape one can bound total written instance lengths with multiplicity by $O(2^{2cn})$ per input and use $2+2c$ in (10), scheduling the squared constants.

For the full union choose an increasing $r(n)$ with $r(n)/n\to\infty$ below the effective cap. If needed take $r(n)=n\lfloor\inf_{m\ge n}\min(s(m),f(m))/m\rfloor$ eventually. Schedule the first $\min(n,\lfloor\sqrt{r(n)/n}\rfloor)$ machines at stage $n$ with exponent at most their index, including time constants by padding the exponent. Even without dividing by $r(n)$ the cumulative bill is at most $n^2 2^{n+\sqrt{nr(n)}}=2^{o(r(n))}$. Thus the same argument works. For a fixed complete exponential computation (10) followed by padding the machine index and unary simulation allowance to $O_L(n)$ gives **one oracle with language-dependent linear prices**. That last step changes the coefficient.

**If the complete oracle can vary with the language.** For every $c>0$, the union of $\mathrm{TIME}^{B}(O(2^{cn}))$ over arbitrary $B\in\mathrm{NP}^A$ contains **all** of $\mathrm E^A$. For a deterministic $2^{jn}$-time $A$ computation take $B$ to evaluate it given the input and a unary pad of length $2^{\lfloor c'n\rfloor}$ for a rational $0<c'<c$. Check the pad and run the computation in polynomial time in the padded length, with a polynomial exponent depending on $j,c'$. The outer machine writes one padded question. Thus the $\mathrm E^A$ diagonalizations below apply even to arbitrarily small positive exponents in this alternative convention. One can join $B$ to the fixed complete oracle if completeness is required. The normalized fixed-clock upper bound cannot simply be transferred. This distinction disappears on taking the union over clocks.

### 6.2 Exact boundary in the literal prefix model

Restrict the circuit to $A_j(p,x)$ with a literal prefix and the unpermuted input as suffix. For a budget $\lfloor Cn\rfloor$ with cap at least that large, **the fixed-clock collapse exists iff $C\ge2+c$** under the above normalization. Sufficiency follows from (10). For necessity the case $C<1$ is empty. For $1\le C<2+c$ choose a rational $C'$ strictly between $C$ and $2+c$. There are fewer than $2^{\lfloor C'n\rfloor-n+1}$ prefix candidates over all arities through that budget. Index them in order of length then lexicographically. Split the $2^n$ inputs into $2^{n-k}$ blocks of $2^k$ rows with $k=\lceil\log((C'+2)n)\rceil$. Distribute candidates by index modulo the number of blocks. Each block gets at most
\[
                      1+2^{(C'-2)n+k+1}
\]
candidates, known from its high address without computing any other block. Read their restrictions on that block and output the addressed bit of the first missing restriction. One exists since $2^{2^k}$ exceeds the candidate count. Sort the words by bitwise radix passes and scan for a gap. This takes polynomial in $n$ times the number of candidates plus one, also on multitape machines by stable partition on each pass. Hence the algorithm belongs to the fixed clock even allowing direct-query writing time and its conversion to explicitly written satisfiability queries. Every candidate loses on its assigned block. This proves necessity for **every** $A$. The construction also handles a free final complement by doubling the candidates. In particular, this settles full-clock collapse negatively at any fixed linear price for the exact storage layout used by (10). At $5n$ the transition is at exponent three for literal prefixes. The argument uses exponentially many blocks in the full $n$-bit input space. It would be incorrect to give a unary short-table constructor those independent clock allowances.

### 6.3 Arbitrarily wired projections and sparse internal communication

**Restriction menu lemma.** Fix constants $C,B,D_1>0$ (one may round up to integers). For every $A$ there is a language in $\mathrm E^A$ missing, at all sufficiently large lengths, all mixed cost $\le Cn$ circuits with the following property. For *some* set $S$ of $k=\lceil\log(Kn)\rceil$ raw variables, there is a set of $\le B$ designated internal gates such that at most $D_1 n/\log n$ wires have a tail that is reachable from $S$ (including raw tails in $S$) and is outside the designated set. Here $K$ is a sufficiently large constant depending only on the displayed constants. Reachability is in the original graph. It is enough to have this property after pinning outside $S$ on the specific test subcube, if nonvarying tails are replaced by their true constants.

In fact all possible restricted circuits then have descriptions of at most $L n$ bits for a fixed $L$ independent of $K$, for large $n$. Use topological order, at most $Cn$ gates, at most $2Cn$ wires, unary arities, four truth bits or an oracle flag, and output and designated IDs. A wire carries a constant, a designated value by ordinal, or an explicit pointer into $\le Cn+k+2$ nodes. Only the last type needs logarithmically many bits and only the stated number occurs. A raw output can use a separate pointer. Check references are earlier and use the actual $A$ gates. Take $K>L+2$. For each $S$ choose a disjoint axis subcube with free variables $S$. Greedily choose its outside setting, since $\binom nk2^k=2^{O(\log^2 n)}<2^{n-k}$ and each prior point forbids only one setting. Give this subcube a table absent from the menu by explicit enumeration and sorting. Elsewhere use zero. The entire operation takes $2^{O(n)}$ time with direct queries. Any qualifying circuit fails on the subcube for its $S$.

In particular this kills **one arbitrary projection gate**, even with permutations, repeats, constants and signed literals. Take the least frequent $k$ input variables, with at most $Ck$ occurrences. Signs can be included in the wire alphabet. It also kills every fixed number of oracle gates with arbitrary wiring among them and the sources by designating them all. Thus for the projection-only model the exact all-clocks existence criterion is
\[
                       \min(s(n),f(n))/n\longrightarrow\infty .
\]
If the ratio is bounded on an infinite subsequence, use the diagonalizer for that bound on every length. Conversely (10)'s all-clocks construction suffices. For mixed circuits the lemma also handles depth $D$ and internal fan-out $\le F$, $F\ge2$, when $F^D=O(n/\log^2 n)$. The $k$ least frequent sources have at most $2Ck$ outgoing wires, and their descendant edge count is at most $2Ck(1+F+\cdots+F^D)$. The lemma alone does not control unrestricted internal wiring after restriction.

### 6.4 An unconditional lower bound for the genuinely mixed model

**Theorem.** For every Boolean oracle $A$ there is a language in $\mathrm E^A$ requiring mixed cost at least $5n/3-O(1)$ at **every** sufficiently large length, with no separate arity cap. Consequently exact collapse is impossible for $1+\epsilon<5/3$ even with all arities allowed by the price.

Construct the following table with two types of tests. Set $h=\lfloor\log(n/8)\rfloor$ and $k=\lceil\log(4n)\rceil$.

* For every set of $1\le j\le h$ variables require all $2^{2^j}$ Boolean functions on them as restrictions. This uses at most $2^{n/8+O(\log^2 n)}$ allocated points.
* For every set of $k$ variables require one restriction outside all unary postprocessings of any $A_m$, $m\le 2n$, fed by constants except for at most $k$ pins, each a signed variable (allow repetitions). The menu has size at most $4(2n+1)2^{2n}(1+4nk)^{k+1}=2^{2n+o(n)}<2^{2^k}$. This counts the constant patterns, locations, signed names, arities and output map. The number of allocated points for these tests is $2^{O(\log^2 n)}$.

Disjoint subcubes exist by the greedy proof above, now since the total point count is $<2^{n-k}$. Use sorting and scanning for holes. Greedy assignment can be implemented by enumerating bad outside settings from earlier points, sorting and taking a gap. Even repeated scans over all tests times their total size cost $2^{n/4+o(n)}$ for the first type. Thus the construction fits $2^{2n+o(n)}$ deterministic oracle time, including menu generation and direct evaluation. In particular it fits any fixed normalized clock $c>2$. All variables are essential by the first test.

Consider a circuit for this word of cost $s_0\le2n$ with all gates reaching the output. Let $g$ count oracle gates. Let $r$ be the sum of fan-out minus one over the $n$ input sources and nonoutput internal gates, plus the number of constant-source pins. Count wire occurrences with repetition. Subtracting $n+\#\mathrm{gates}-1$ from the sum of gate arities gives
\[
                         r=s_0-g-n+1.                            \tag{11}
\]
There are at most $r$ vertices of fan-out at least two.

Send a distinct mark from each input of fan-out one on its unique wire. At a gate receiving exactly one mark, continue it if the gate has fan-out one. Otherwise end it there. At a gate receiving $j\ge2$ marks end all $j$, even if the gate has a single outgoing wire. Call this a merger. All other wires are unmarked. An input of fan-out at least two counts as one lost mark. Together with the single marks stopped at branching gates or the output, there are at most $r+1$ losses. Thus $n\le r+1+\sum j$, summing over mergers.

The $j$ marked paths into a merger are disjoint until it, with no other outgoing wires anywhere along them. On pinning every other input, each supplies a unary function of its own variable. Every unmarked side wire entering these paths or the merger is independent of the $j$ variables, and the entire circuit above it can only postprocess the merger output by a unary function on that restriction. This holds even if that output branches and reconverges. It has three consequences.

1. No merger is binary. Composing one fixed two-input truth function with unary inputs and a unary output cannot realize both XOR and AND. If both inputs matter, the three unary maps must be permutations, which preserve the distinction between balanced and unbalanced. The first test demands both.
2. No merger has $j\ge k$. Keep a chosen $k$ marks free and pin all other inputs. This contradicts the second test on those $k$ variables.
3. Write $b_i$ for the number of unmarked side wires just described at merger $i$, including along its incoming marked paths. For $j_i\le h$ the first test requires
\[
                      2^{2^{j_i}}\le 2^{b_i+1}+2 .
\]
Indeed fixing the side bits determines the entire local computation, with only two nonconstant unary output choices and the two constants. Hence $b_i\ge 2^{j_i}-1$. For $h<j_i<k$, keep just $h$ marks and fix the other $j_i-h$ as extra bits in the same count. Hence $b_i\ge 2^h-1-(j_i-h)$. In both cases for large $n$ one has $j_i\le 3/2+(b_i-1)/4$. For $j_i=2,3$ equality is allowed, and for $j_i\ge4$ in the first range use $2^{j_i}-2\ge4j_i-6$.

If there are $m$ mergers, then $\sum b_i\le 2r+m$. To see this, count available unmarked wires in topological order. Constant pins and all wires out of branching vertices supply at most $2r$ units altogether since $f\le2(f-1)$ for $f\ge2$. Count them as prepaid, even if their producer is a merger. A nonbranching merger can supply one more. A nonbranching gate receiving no mark consumes at least one unmarked wire for each one it supplies. Unmarked side wires into marked paths and mergers are consumed, each at most once. Equivalently omit all outgoing wires of branching vertices from the production ledger and start with their total as credit. This proves the inequality, including unary gates.

By 1, $m\le g$. Consequently
\[
 n\le r+1+\tfrac32 m+\tfrac14\big(\textstyle\sum b_i-m\big)
   \le 1+\tfrac32(r+g)=1+\tfrac32(s_0-n+1).
\]
This gives $s_0\ge(5n-5)/3$. Costs above $2n$ need no analysis. This is a mixed-model bound, independent of the external counting hypotheses. The lost marks at repeated sources explain why it gives no contradiction at $5n$.

### 6.5 What a universal mixed collapse would imply

There is a further consequence specific to the order of the clock and size quantifiers. Write $\mathcal E_A=\mathrm E^{\mathrm{NP}^A}$. Assume, for one fixed $A$ and one fixed $C$, that
\[
                        \mathcal E_A\subseteq W^A(Cn).           \tag{12}
\]
We may increase $C$ to a positive integer in this subsection.

**First failure.** For every fixed positive integer $D$ and every uniform $\mathcal E_A$-time algorithm computing $T(n,z,x)$ at $|x|=n$, $|z|\le Dn$ (time $2^{O(n)}$), all the $x$-tables have cost $\le Cn$ simultaneously for all large $n$. Enumerate the advice strings and form each table. A single $\mathrm{NP}^A$ question on the expanded input tests existence of such a circuit by guessing and evaluating on all addresses. Return the addressed bit of the first table that fails, or zero if none. This is one language in $\mathcal E_A$. Infinitely many failures contradict (12). The same search with prefix questions recovers the lexicographically first circuit on every success. This argument applies also to all suffix slices of any $\mathcal E_A$ word of length at most a constant times $n$, supplying the original length as part of the advice. In particular every unary $\mathcal E_A$-clock construction of a polynomial-length table at parameter $N$ would have mixed complexity $o(N)$ on its actual address bits. Apply the assertion at $n=\lfloor N/D\rfloor$ for each fixed positive integer $D$, using the bounded remainder as advice and padding the address by ignored inputs. The threshold of eventual success can depend on $D$.

**Recursive consequence.** Under (12), every language of $\mathcal E_A$ has *ordinary* charged circuits of size $2^{o(n)}$. This is a simultaneous statement about ordinary circuit complexity, including that of $A$ itself. Here is a proof keeping the iteration depth fixed until taking a limit.

Let $m=\lfloor n/(2C)\rfloor$. For $T\in\mathcal E_A$, apply first failure to the last $m$ bits with the first $n-m$ as advice. A bit of the canonical mixed circuit for that slice is itself in $\mathcal E_A$ at width
\[
                        u=n-m+O(\log n).
\]
For a precise common-width convention put $n=2Cm+r$, $0\le r<2C$, take $u=(2C-1)m+2C+\lceil\log(2C)\rceil+\lceil 4\log(m+2)\rceil+O_C(1)$, encode $r$, the prefix and a bit index, and give zero for unused encodings. This width increases strictly with $m$. The search above fits $2^{O(u)}$ including table verification. Another single language in $\mathcal E_A$ at width $Cm+1$ supplies the values of every oracle slice of arity $\le Cm$ by using the address $0^{Cm-j}1x$ for $|x|=j$ (use width to recover $Cm$). This includes empty addresses if needed.

Given ordinary circuits for these two languages, a polynomial-size ordinary interpreter evaluates the mixed description with polynomially many copies of those circuits. Parallel copies first supply every description bit as a function of the prefix. Multiplex earlier wires using the pointers and feed a suitably padded address to the second circuit at each oracle call. Use polynomial overhead also for the variable arity and flags. If $S_T(n)$ denotes minimum ordinary size, this gives
\[
             S_T(n)\le \mathrm{poly}_T(n)
                    (1+S_{T_1}(u)+S_{T_2}(Cm+1)).
\]
Both widths are eventually at most $\alpha n$ for $\alpha=1-1/(4C)<1$ and tend to infinity. Iterate a **fixed** $j$ times. Only finitely many auxiliary languages occur, so their eventual bounds all apply. Use ordinary truth table circuits at the leaves to obtain $\mathrm{poly}_{T,j}(n)2^{\alpha^j n}$. Letting $j$ be arbitrarily large proves the assertion. No uniform rate of convergence of the individual collapse thresholds was assumed. This proof would fail for coefficients depending on the machine, since the advice search can itself change that coefficient.

Another necessary condition, directly from 22B §6.3, is that general stretch-one AVOID be outside $\mathrm{FP}^{\mathrm{NP}}$. For completeness, compile every circuit-accessible oracle table by reading at most $2^{Cn+1}$ cells, implementing lookups and a mixed circuit interpreter of size $2^{O(n)}$. Use $O(n\log n)$ description bits and one output for each of $2^n$ addresses. Even a polynomial blowup in the product fits the clock. Truncate to one more output than description bits. A hole extended arbitrarily gives an $\mathcal E_A$ language contradicting (12). This conditional test does not require a deterministic list. Reading every accessible cell is legal at this clock. It does not by itself enumerate the $2^{\Theta(n\log n)}$ syntactic wirings.

### 6.6 Cap ledger and unresolved case

* **Small caps, external conditional input.** [Tomar, Theorem 8.1(b)](https://arxiv.org/pdf/2612.00720#page=127), assuming the network results specified there, gives for every constant $C\ge1$ a constant $\epsilon_{2C}>0$ and an ordinary $\mathrm E^{\mathrm{NP}}$ language requiring more than $2Cn$ wires infinitely often against arbitrary gates of arity at most $\epsilon_{2C} n$. Replace each oracle gate by its actual function, folding constants and repetitions into it. Remove constant functions by propagation. Total wires are at most $2Cn$ in the mixed budget. Hence under those hypotheses no $A$ gives (12) with $f(n)\le\epsilon_{2C}n$ eventually, covering fixed arity and $o(n)$. The same statement for a sufficiently large fixed clock follows by taking a clock containing that particular language. This is a full-input result. The conditional statement has no effect on the unconditional proofs above.
* **Superlinear effective arity and price.** The forcing theorem gives one oracle for every clock at once. At effective price $5n$ this regime cannot occur. With arity bounded by a linear function on a subsequence, projections alone cannot give full-clock collapse, even at much larger price.
* **Remaining gap.** For mixed circuits with arbitrary internal wiring I have neither a forcing oracle for (12) at $C=5$ or any fixed $C$, nor a diagonalization excluding all such constants. The result at $5n$ for $c\le3$ is sufficiency in the mixed model, with necessity above three proved only for the literal prefix model. At $C<5/3$ the mixed negative result holds for the union and for $c>2$. For general mixed $C$ the exact cap transition and the remaining fixed-clock window are unresolved here. In particular the first-failure argument does not make $m=n/\log n$ available when the outside prefix has length nearly $n$. That search would cost $2^{\Omega(m\log m)}$ just to visit all advice strings. Nor does the $2^{o(n)}$ ordinary conclusion contradict a superlinear lower bound.

**ESCALATE** the normalized endpoint, the sharp prefix theorem, the full-clock projection threshold, the mixed lower bound and the recursive implication. **KILL** the proposed one-gate solution to the unrestricted-clock problem at $5n$. **MUTATE** the mixed problem. Surviving a restriction on a small set of variables with many internally routed signals is a real additional capability. The exact prefix threshold does not prove an exact mixed threshold.

## 7. Reproduction and falsification checks

From the worktree root, with assertions enabled, run

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B rhofloor/sketches/blueprints/seam_23c_escaping_ordered_covers_and_5n_oracles/probe_seam23c.py)
~~~

The [probe](probe_seam23c.py) checks a single pinned CPU, the 1 GiB address-space cap, niceness, warnings and bytecode settings. It uses only the standard library, seed 2303, integers and rational comparisons. The following checks passed. Small enumerations test identities and implementations. They cannot certify the asymptotic oracle claims.

| Check | Result |
|---|---|
| Sparse parity checks | For the four-by-four complete bipartite graph with one parity check per vertex, 128 distinct words with equal fibers. All 696 projections of orders one through three are uniform. Exactly 36 four-sets are dependent. |
| Small bias | All 65,536 seeds over the eight-bit field. Largest absolute nonempty label parity bias $7/256$. Largest probability of a prescribed two-position output $137/512$. |
| Adaptive orders | Twenty graphs with label-dependent locations and nondeterministic choices. The ten two-bit-piece trials accepted 79 through 118 of the 128 codewords. In every trial the accepted source words lie in the union of the small-pair events and every event has the predicted mass. The other ten use the even-weight source and six-bit pieces. A separate skipped-query example preserves all 42 words under completion. One hundred two-hash tests find a bad four-edge piece. |
| Affine extension | 84 packet lookups checked against direct evaluation and column expansion. Four XOR chains through length 512 remain nonconstant on every block. 16,384 three-block library replays with binary gates and constant overrides. 576 child counts for sums of span counts with exceptions and explicit local path multiplicities agree with enumeration, including all final misses. |
| Finite inequalities | Both budgets at $N=2^{1020},2^{1280},2^{2040}$, respectively $d=(1035,1135),(1295,1421),(2056,2258)$. The values of $\lfloor 10^4(2G+E)/s\rfloor$ are $(132,150),(104,118),(129,146)$. The checks include both random existence bounds, the extra factored cost, (5), (6) for $B_0=1$ and affine orders, and (7) with $C_0=256,\ \beta=1/64,\ \rho'=2^{-18}$. They use both $Q=N,w=\lfloor N/a\rfloor$ and $Q=N/2^{48},w=\lfloor N/(2^{64}a)\rfloor$. The latter makes $q=M/2^{42}$ a legal boundary and verifies $T(2W+\log(H_0T))<M-D_0$ already at these finite sizes. The width allowance is $(3a+4)w+\lceil\log(w+1)\rceil+\lceil\log(s+1)\rceil+2$ from sorted records and the birth counter. No graphs of those sizes were materialized. |
| Counting | At $N=6,s=1$ all 65,536 descriptions give 112 words and 60,200 preimages of zero. The prefix walk finds the word with just its first bit set. The pointer ANF has the top coefficient one. The probe checks 45,298 adverse-error splits, (9), tail truncation, the pair-ratio crossing, degree and rank costs, and both tree path budgets. |
| Oracle layouts | 133,320 signed projection programs across six sampled oracles. Literal-prefix diagonalization on every one of 4,096 pairs of arity-two and arity-three oracle tables. Twelve endpoint calculations. One hundred sixty small existential questions, with the forced answers checked on 3,104 completions after storage. The public complement equation has no solution. |
| Mixed model | 3,900 sampled mixed DAGs, 2,518 mergers, side-wire accounting including dead-vertex removal and repeated inputs. All sixteen binary operations tested under unary pre- and postcomposition. The allocation and menu inequalities of §6.4 were tested at $n=1024,4096,16384,65536$. Five hundred tables were reconstructed from suffix descriptions and a padded oracle lookup. Ten finite width contraction checks. |

The main distinction in the oracle results is between the storage layout and the whole circuit model. At $5n$ the literal-prefix scheme is optimal for its normalized clock threshold. Any full-clock mixed collapse would have to evade the restriction menus and satisfy the recursive ordinary upper bound. I do not know if such a collapse exists. On the short-table side, the unresolved step is to exploit the structure of the evaluator or its description counts beyond the indexed affine and local certificates. The adaptive negative result concerns coverage with a quantitative saving. It leaves even a one-bit saving open.
