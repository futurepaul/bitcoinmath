# Track 59 · Area, proof sharing and restricted circuit complexity

## Abstract

We exhibit a family of loops in the direct product of two free groups whose van Kampen area and integral filling area are both \(n\), yet even a proof DAG with arbitrary free conjugators needs at least \(n+1\) nodes. The proof detects individual cells by integrating an edge cochain, converts the support to ordered products and bounds their complexity using counting functions of defect one. A second result combines the polynomial-rank rigidity theorem of Track 57 with dyadic rescaling to lower-bound wires in arbitrary-width depth-two linear networks. We also establish the exact scope of two simpler methods, weighted cut rank for topology-constrained CNOTs and algebraic degree for circuits with Toffoli gates.

The formal statements are the conjuncts of [track59_master_capstone](../../../RhoFloor/Frontier/Track59.lean#L11). Finite examples and the counterexamples in Section 8 are independent computational checks. Asymptotic interpretations below follow from the displayed finite inequalities. No historical priority claim is needed.

## 1. Models and counting conventions

An element of a free group is represented by its freely reduced signed word. A presentation relator can be used in either orientation. The ordinary area of a null word is the least number of conjugated, oriented relators in a product equal to that word in the free group. For the square presentation we use [Cell](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L639), [fill](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L648) and [vanKampenArea](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L653). Homological area uses signed lists of translated squares whose boundary agrees with the path of the word, tested against every integer edge function from every starting vertex. This is [HomFills](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L650) and [homArea](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L654). Testing at the identity already detects every edge by its delta function. Tests at another vertex simply translate the edge function. A signed list has length at least the sum of the absolute coefficients, with equality obtained by writing each coefficient in one orientation. We use the minima only for words with explicit fillings.

The constructors of [Steps](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L261) retain the whole pool of earlier values. They allow unrestricted fan-out and do not charge again for an operand. [Dag](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L273) designates an available output. The proof model uses a relator, inverse, product or conjugation by an arbitrary free-group element. The cost is the number of nodes. In [ChainSlp](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L346) we project to a single cell label and record the integer coefficient at each translate. A seed can have any integer coefficient at the identity and is zero elsewhere. This includes zeros for other cell types and enlarges the usual unit-cell model. The operations are negation, addition and left translation. Every ordinary chain program projects node for node. A program with an output uses at least one non-shift node by [Dag.shift_lt](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L283).

For a finite ordered list of extensions let the \(i\)-th new generator equal a word DAG over old generators and the earlier new ones. [expand](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L604) substitutes by well-founded recursion on \(i\). The induced homomorphism [retract](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L608) fixes the original free group and sends every defining relator to the identity by [retract_map](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L616) and [retract_defRel](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L623). This remains true with sharing and unbounded definition depth. Proof conjugators project by the same homomorphism. There is no charge for their sizes in the proof-only result.

For a chain over an extended presentation, substitute the defining paths for the new edges. The boundary of a defining cell maps to a path followed by its inverse, so its projected cell value is zero. Original cells keep their label and their translate in the presented group. This commutes with negation, addition and translation. Thus an extended chain program gives a program of the same length in the projected model, with the new cell types represented by zero seeds. The Lean chain bound is stated on this projected output. The proof DAG theorem performs the free-group retraction explicitly.

## 2. The explicit direct-product family

Use the relators \([a,c],[a,d],[b,c],[b,d]\) with \([x,y]=xyx^{-1}y^{-1}\). Projecting to the two free factors identifies the presented group with \(F_2\times F_2\). Indeed, commuting letters of different factors groups the word into two blocks, and a trivial projection freely cancels each block. At most one swap is needed per inverted cross-factor pair, and each signed swap costs one square. This gives the quadratic upper bound. The rectangles \([a^k,c^k]\) give the reverse order of growth by signed projected area in the \(a,c\) plane. These presentation facts explain the setting of the finite bounds.

Let \(L=\lceil\log_2 n\rceil\). Reading the low \(L\) bits of \(j\) from least significant first, put
\[
 z_j=bb\prod_{r=0}^{L-1}(a^{1+\mathrm{bit}_r(j)}b)\,aaa,\qquad
 w_j=z_j^M,\qquad W_{n,M}=\prod_{j=0}^{n-1}w_j[a,c]w_j^{-1}.
\]
Here the first factor is embedded into the four-generator free group. See [bifixWord](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L152), [spike](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L226) and [f2xF2TargetWord](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L661). Each code block has length at most three. Consequently [target_length](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L715) bounds the reduced length by \(n(2M(3L+5)+4)\). The same expression bounds the written product before cancellation.

### 2.1. Two edge tests

For a group \(G\), [Travel](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L516) records displacement \(u\) and an integral \(f\) as a function of starting vertex. Its multiplication is
\[
 (u,f)(v,g)=(uv,\ x\mapsto f(x)+g(xu)).
\]
An inverse integrates the reverse edge with the negative sign. The free-group universal property therefore defines integration on reduced words, including cancellation. Conjugating a loop by a path replaces its starting vertex by the endpoint of that path. This is [Travel.conj_fee](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L542).

In the second tree take the integral \(T_{h_0}(h)\) along the path from the identity to \(h\) of the directed \(c\)-edge based at \(h_0\). Its increment from \(h\) to \(hj\) is \([h=h_0][j=c]\) by [treeCut_step](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L577). This differs from the indicator of the component beyond that edge by a constant, which cancels around each square. Give only the \(a\)-edge at \((g,h)\) the value \([g=g_0]T_{h_0}(h)\). The oriented square integral is
\[
 -[g=g_0][h=h_0][i=a][j=c]
\]
by [f2xF2_treeCutDeltaCochain](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L591). Equivalently use the identity-based test starting at the inverse of the desired translate and negate its value. This is [coefficient](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L757). Thus for every homological filling the projected support contains all \(w_j\) by [signedSupport_forced](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L862). The coefficient is exactly one for \(M>0\) by [target_coefficient](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L849), using distinctness proved below.

For a second test give every positive first-factor edge the negative exponent sum of both second-factor letters at its starting vertex. Every square then contributes \(+1\) or \(-1\) according to orientation, independently of position. The target contributes \(n\). Any filling needs at least \(n\) cells. The written product provides \(n\), proving [f2xF2TargetWord_area_eq](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L697) for all natural \(n,M\), including \(M=0\) when positions coincide.

### 2.2. Support and defect

List the \(s\) shifts in reverse chronological order as \(u_1,\ldots,u_s\), projecting to the first factor. Each support element has the form \(u_1^{v_1}\cdots u_s^{v_s}\) with \(v_i\in\{0,1\}\). A seed uses no factors, inversion or negation preserves the support of an integral on loops, and addition can only lose terms from the union. A new shift prepends its factor for the new value and prepends a zero choice for all old values. This proves [supportProduct](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L304). Applying it to projected coefficients gives [chain_places](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L759). Applying it to the retracted path integral gives [proof_places](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L778). In the latter induction every available projected path is a loop and a hit means a nonzero integral for some second starting coordinate. The translation rule is precisely the conjugation rule above.

For a positive word \(z\) write \(C_z(g)\) for the number of its occurrences in the reduced word of \(g\), minus the number in the inverse word. The code starts with \(bb\) and has no other \(bb\), including one straddling its end. Every nonempty proper suffix either starts with \(a\) or starts with \(ba\). Hence no suffix begins an occurrence even if an arbitrary continuation is appended. More precisely, after removing the initial letter, prefix counting on the remaining suffix followed by any continuation equals counting on the continuation alone. This is the operational border condition [BifixFree](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L62) and [bifixWord_no_self_overlap](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L185). The \(L\) bit blocks are uniquely parsed. At the first unequal bit one code has \(b\) where the other has \(a\). Thus in a positive power all hits start at copy boundaries and agree in all bits. For \(i,j<2^L\), [brooksCount_orthogonal](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L228) gives
\[
 C_{z_i}(z_j^M)=M[i=j].
\]

For reduced \(x,y\), [red_split](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L16) gives words \(u,t,v\) with \(x=ut,\ y=t^{-1}v,\ \mathrm{red}(xy)=uv\) as literal decompositions. Its induction peels the first letter from the left factor. If any left letter survives the recursive product, reducedness prevents a new cancellation there. Otherwise the peeled letter cancels at most the next right letter. This is the maximal-cancellation decomposition for the free reduction relation.

An occurrence newly crossing a join leaves no second start before the end of that copy, by the border condition. A positive crossing requires two positive adjacent letters, a negative crossing requires two negative letters. Internal contributions in \(t\) and \(t^{-1}\) cancel. If the signs at the end of \(u\), start of \(t\) and start of \(v\) are \(i,j,k\), the defect is
\(D(i,k)-D(i,j)-D(-j,k)\), where \(D(q,r)\) is zero for unequal signs and belongs to \(\{0,q\}\) otherwise. The following entries give the possible nonzero signs of the three terms *before* subtraction. A dash means the corresponding term must vanish.

| \(ijk\) | \(u\mid v\) | \(u\mid t\) | \(t^{-1}\mid v\) |
| --- | --- | --- | --- |
| +++ | + | + | – |
| ++− | – | + | − |
| +−+ | + | – | + |
| +−− | – | – | – |
| −++ | – | – | – |
| −+− | − | – | − |
| −−+ | – | − | + |
| −−− | − | − | – |

Each row has absolute defect at most one. An empty piece suppresses its incident crossings. The sign constraints in [brooksCount_defect_le_one](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L125) include all these cases. Splitting an individual code into two nonempty pieces attains defect one.

### 2.3. Rank inequalities

Write \(U_{ir}=C_{z_i}(u_r)\) and let \(V_{rj}\) be the bits selecting the factors of \(w_j\). Set \(A=UV\), of rank at most \(s\). Iterating the defect inequality gives
\[
 |A_{ij}-M[i=j]|\le \max(s-1,0).
\]
For a rational matrix within entry error \(e\) of \(MI\), any nonzero kernel vector of maximum coordinate magnitude \(D\) gives \(MD\le neD\). Hence \(ne<M\) implies full rank by [gershgorin_rowDiagDom_rank_full_rat](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L361). For \(n\ge2\), \(s<n\) and \(M=(n-1)^2\), the error satisfies \(ne\le n(n-2)<M\). This forces \(s\ge n\). Adding the compulsory non-shift node gives [f2xF2_proofDag_exp_sep_from_logArea](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L827) and [f2xF2_homSlp_exp_sep_from_logArea](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L821).

For the sharpening work over the reals and put \(B=A+A^{\mathsf T}\), \(t=2M\). The inequality \(2t\lambda-\lambda^2\le t^2\) on the nonzero eigenvalues gives
\[
 2t\,\mathrm{tr}(B)-\mathrm{tr}(B^2)\le t^2\,\mathrm{rank}(B).
\]
This completed-square form of the trace estimate is [trace_rank_bound](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L432). Each entry of \(B-tI\) has magnitude at most \(2s\), so summing squares and using symmetry yields
\(nM^2-n^2s^2\le 2sM^2\).
For \(n\ge4,\ M^2\ge16n^3,\ s\le2n/5\), the right side is at most \(4nM^2/5\) whereas the left side is at least \(15nM^2/16\). This contradicts [trace_sharpening](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L447)'s intermediate bound. Thus both sizes are at least \(\lfloor2n/5\rfloor+2\) by [f2xF2_proofDag_trace](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L841) and [f2xF2_homSlp_trace](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L834). Taking \(M=\lceil4n^{3/2}\rceil\) gives written length \(O(n^{5/2}\log n)\). The gain over logarithmic area leaves the general polynomial-Dehn ceiling intact. Writing any positive-area filling as a product gives a proof with only a constant number of nodes per cell.


## 3. An explicit torus family

For a reduced free-group word \(x\), let \(\mathcal S_k(x)\) be the union of its distinct length-\(k\) subwords with those of \(x^{-1}\). If \(U\) contains both operands' symmetric subwords, the literal decomposition of Section 2.2 leaves at most \(k-1\) new starts at the surviving join in each orientation. In particular [freeRed_subword_card_mul_le](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L917) proves
\[
 |U\cup\mathcal S_k(xy)|\le |U|+2(k-1).
\]
The list implementation uses the half-open interval from \(\max(0,|u|+1-k)\) to \(|u|\) at the join \(u\mid v\). Internal windows survive in their original operand. The bound also covers full cancellation.

[SlpDehn](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L933) permits an interleaved pool of both word and proof values. It allows generators of either sign, the empty word and the given relators, plus inversion, multiplication and conjugation by a previously available operand. Allowing these operations across both kinds of nodes includes the usual two-pool derivations. For \(k\ge2\) longer than every reduced relator, leaves add nothing and inversion preserves the symmetric set. Conjugation needs two joins. The resulting [slpDehn_subword_complexity_lb](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L940) is
\[
 D_k(w)\le 4(k-1)S .
\]
When definition computations are charged, [slpDehn_extended_lb](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L983) starts with a pool \(U\) containing the symmetric windows of every expanded leaf and costing \(|U|\le4(k-1)d\). The same induction adds at most \(4(k-1)n\) for \(n\) further steps. The initial-pool hypothesis is explicit. In a topological computation of the definitions it follows by counting the windows of all intermediate expanded words. Old generators have no such windows, a new symbol copies the earlier definition, and its defining relator retracts to the empty word. This argument does not give a word-size lower bound with uncharged arbitrary conjugators.

For order \(m\ge5\), start with \(m-1\) letters \(b\). Prepend \(a\) to the current prefix of length \(m-1\) when the resulting block is unused, otherwise try \(b\), stopping when both choices are used. Record each new block exactly once. In [TrailState](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1057) a vertex \(v\) has outgoing blocks \(av,bv\) and incoming blocks \(va,vb\). The walk starts at the all-\(b\) vertex. At every vertex the outgoing count plus the indicator of the current vertex equals the incoming count plus the indicator of the initial vertex. One step preserves this identity because removing the last letter of the new block gives the new current vertex.

The formal existence argument maximizes the number of recorded blocks over states satisfying these invariants. Each permitted step would enlarge the recorded set, so a maximum has no available step. The current vertex must then be the initial one, since otherwise it would have at least three incoming edges. Flow now balances at every vertex. Whenever the outgoing \(b\)-edge has been used, the \(a\)-edge has also been used, so both incoming edges are present. Starting at the root and replacing its initial \(b\)'s by an arbitrary final string, one letter at a time, propagates this fact to every vertex. The result [preferA_deBruijn](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1169) is a positive word \(u\) containing all \(2^m\) blocks, ending in \(b\), containing \(a\), and of length \(2^m+m-1\). This greedy construction gives a different valid linearization from the Lyndon generator in Stage 1.

With counts \(p=|u|_a,\ q=|u|_b\), close by \((b^q a^p)^{-1}\). The join is \(b\,a^{-1}\), so the loop is reduced. Moving a leading \(a\) past \(q\) letters \(b\) costs \(q\) conjugates of \([a,b]\), by induction on \(q\). Sorting the whole word therefore costs at most \(pq\). [Tiles](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1211) gives this upper certificate using only multiplication and conjugation of positive cells. Since \(p+q\le 2^{m+1}\), \(pq\le 2^{2m}\). Finally [deBruijn_separation](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1266) yields
\[
 \ell=2(2^m+m-1),\quad \mathrm{Area}\le 2^{2m},\quad
 S\ge \frac{2^m}{4(m-1)}=\Omega(\ell/\log\ell).
\]
Thus log area is \(O(\log\ell)\) while the combined program cost grows almost linearly.

## 4. Integer support and a determinant gap

For a torus chain with \(s\) shifts, let \(d_r\) be their integer first coordinates. Applying the first projection to the ordered product gives [supportCube](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1327). Every live first coordinate is \(\sum_r v_r d_r\) for some bits \(v_r\). Negative translations and cancellation are allowed.

Write \(H(k)\) for the maximum absolute determinant of a binary \(k\times k\) matrix, including \(H(0)=1\). Suppose \(n\) positive live coordinates \(e_i\) satisfy
\[
 e_i>H(n-1)\sum_{j<i}e_j.
\]
If \(s<n\), place the selecting bits in an \(n\times s\) matrix \(V\), so \(e=Vd\). Among nonsingular binary \(n\times n\) matrices choose \(A\) maximizing the number of columns drawn from \(V\). The identity is admissible. Some column \(j\) lies outside that collection, since a nonsingular matrix cannot have repeated columns. Replacing it by any column of \(V\) makes the determinant zero. Its cofactor vector \(c\) is nonzero by expansion of \(\det A\), is orthogonal to every column of \(V\), and has \(|c_i|\le H(n-1)\). At the largest \(k\) with \(c_k\ne0\), integrality gives
\[
 e_k\le |c_k|e_k\le H(n-1)\sum_{j<k}e_j,
\]
a contradiction. This maximal-completion proof of [hadamard_cramer_gap](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1385) handles deficient rank without selecting an independent row subset. [supportCube_gap](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1443) adds the compulsory first seed. The theorem uses the exact finite maximum. The elementary permutation expansion gives \(H(k)\le k!\), already sufficient for examples with ratio \(2^{n\lceil\log_2 n\rceil}\) for \(n\ge2\).

For the torus product of the \(n\) translated commutators at those abscissas the unit-square boundary determines the filling. Indeed a finite 2-chain of zero boundary has equal coefficients on vertically adjacent squares by comparing horizontal edges. Finite support forces each coefficient to vanish. Hence the stated coordinates really are live, and the ordinary and integral areas are \(n\) by the displayed product and uniqueness. The Lean gap theorem takes the live-coordinate condition as an input, so it also applies to other chains. The large coordinates here can require long uncompressed input.

## 5. Depth-two linear networks

### 5.1. Invertibility on the Paley progression

Write \(f(u)=[\chi(u)=-1]\) over \(\mathbb F_2\), where \(\chi\) is the quadratic character of \(\mathbb F_p\) extended by zero. Let \(L_{xy}=f(x+y)\) and \(T_{xy}=f(x-y)\). Assume \(p\) prime with \(p\bmod8=3\). Quadratic reciprocity gives \(\chi(-1)=\chi(2)=-1\), hence \(\chi(-2)=1\). The integer row weight is \((p-1)/2\) by summing \(2[f(u)=1]+\chi(u)=1-[u=0]\). It is odd. In the field,
\[
 f(u)+f(-u)=1-[u=0],\qquad
 \sum_u f(u)f(d-u)=f(d/2)=f(-d).
\]
The second equality pairs \(u\) with \(d-u\). Only \(d/2\) survives. Multiplying the first identity at \(u-d\) by \(f(u)\) and summing gives
\(\sum_u f(u)f(u-d)=1-f(d)-f(-d)=[d=0]\).
Putting \(d=x-y\) proves [legendreHankelF2_sq_eq_one_of_mod_eight_eq_three](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L61). Negation permutes the columns to give \(T\), proving [paley_determinants](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L94). The only nonzero scalar of the binary field is one, so both determinants are one. Gaussian elimination uses row additions and swaps, and three additions implement a swap. This explains CNOT realizability. A column permutation need not preserve the involution identity, as \(p=3\) shows for \(T\).

### 5.2. Splitting and telescoping

[Depth2LinearCircuit](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L106) represents \(M=AB+D\) over the binary field, with middle width arbitrary, including zero. The outer index is \(\mathbb Z/p\mathbb Z\), as in Track 57. Let \(a_v,b_v\) be column and row support sizes at node \(v\), \(d_v=a_v+b_v\), and \(S=\mathrm{nnz}(D)+\sum_vd_v\). For \(t=2^j\) retain nodes with \(d_v\ge t\). The retained product factors through the \(r_j\) retained nodes. Every other outer product has at most \(a_vb_v\) nonzero entries. Hence [Depth2LinearCircuit.split_rigidity](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L157) gives
\[
 \mathcal R_M(r_j)\le s_j=\mathrm{nnz}(D)+\sum_{d_v<t}a_vb_v.
\]
For any finite scale window beginning at \(j\ge1\), a node's retained charges sum to at most \(2d_v\) by the geometric series through its last retained scale. Its other charges sum to at most \(2a_vb_v/t_0\le d_v/2\), where \(t_0>d_v\) is its first omitted scale and \(4a_vb_v\le d_v^2\). Empty ranges cost zero. Direct wires contribute at most their number. Thus [depth2_dyadic_bucketing_telescoping](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L223) proves
\[
 \sum_j (2^j r_j+s_j/2^j)\le (5/2)S .
\]

### 5.3. Integer interpolation at the threshold

Suppose \(B\ge128,\ 2^B\le p<2^{B+1}\), with \(p\) prime. Set \(w=\lfloor B/3\rfloor-3\). For even \(k\), \(B\le32k,\ k\le2^w,\ r\le\lfloor kB/16\rfloor\), the imported Track 57 theorem with parameter two gives
\[
 \mathcal R_{L}(r)>\frac{B p^2}{256k}.
\]
The Toeplitz rigidity is identical by column permutation. No congruence restriction is needed in this part.

The direct choice below avoids rounding a sequence of rank floors. In particular the difference of two floors need not be bounded by the unrounded increment in the Stage 1 interpolation. Use
\[
 B-w\le j\le B-\lfloor B/16\rfloor,\qquad
 t=2^j,\qquad k=2(\lfloor p/(8t)\rfloor+1).
\]
The window starts at a positive index and its cardinal \(K\) satisfies \(25K>6B\) by integer division. For \(q\ge8\), \(16(q+1)\le2^q\) by induction. Hence \(Bt\le p\) at all scales, and \(p<2\cdot2^w t\) by the other endpoint. For clarity, the earlier floor-increment issue already occurs at \(B=129\) when \(k\) increases from 14 to 16. The rank floors increase from 112 to 129, a difference of 17 exceeding \(129/8\). The direct probe uses neither of these consecutive rank floors. Its floor inequalities give \(p<4kt\) and \(kt\le p/4+2t\le p/3\). It follows that \(B\le32k\) and \(k\le2^w\). This is [dyadic_probe](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L263).

If \(r_j>\lfloor kB/16\rfloor\), then \(tr_j>Bp/64\). Otherwise \(s_j/t>Bp^2/(256kt)\ge3Bp/256>Bp/90\). In either case the scale costs more than \(Bp/90\). Therefore
\[
 (5/2)S\ge K Bp/90 > (6/25)B^2p/90,
 \qquad S>pB^2/1000.
\]
See [depth2_wireSize_gt_logSq](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L309), [legendreHankelF2_depth2_wireSize_gt_logSq](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L337) and [circulantLegendreToeplitzF2_depth2_wireSize_gt_logSq](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L342). The proof uses integer powers and exact ordered-field algebra. The result concerns the wire count of a depth-two factorization. It gives no unrestricted gate-count lower bound for these matrices.

## 6. Topology-constrained CNOTs

A graph is a finite set of pairs. Store each undirected edge once and allow gates in either orientation. The circuit acts by adding the control row into the target row. For a cut \(S\) put \(q_S(M)=\mathrm{rk}(M_{S,S^c})+\mathrm{rk}(M_{S^c,S})\). A [WeightedCutFamily](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L65) has finitely many cuts and nonnegative real weights. Write \(\Psi=\sum_i w_i q_{S_i}\) and \(\lambda(x,y)\) for the total weight separating \(x,y\). Define \(c\) as the maximum edge load, zero on an edgeless graph.

At the identity both blocks vanish. An internal row addition in a block is left multiplication by an elementary matrix. A crossing addition changes just one off-diagonal block by an outer product. The rank increase is at most one because the image of a sum lies in the sum of the images. Thus [cutRank_step](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L96) bounds the potential increment by \(\lambda(x,y)\), and [cnotGraph_dualCutRank_lb](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L113) gives \(\Psi\le c\,|C|\). This inequality needs neither connectivity nor positive congestion.

For an involution moving all of one side outside itself, the corresponding rows and their image columns give an identity submatrix after reindexing. Applying this in both directions gives twice that side's cardinality by [permutation_block_lb](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L264). A tree edge determines a cut crossed only by that edge. With unit weights, [tree_cnot_lb](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L276) applies whenever the selected components go outside themselves, including the two-sided mirror of a complete binary tree. [tree_full_block_lb](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L255) also allows any target saturating both ranks. A specified arbitrary permutation need not saturate those cuts.

For the grid \(\{0,\ldots,L-1\}^d\) use the coordinate hyperplanes \(x_i<k\) for \(0\le k\le L\), including the harmless empty and full cuts. Each edge crosses exactly one. For \(d>0\) reversal sends the slab \(x_i<\min(k,L-k)\) to the other side, with \(\min(k,L-k)L^{d-1}\) distinct row and column indices in each direction. This proves [grid_pairRank](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L308). Summing the triangle \(\sum_{k=0}^L\min(k,L-k)=\lfloor L^2/4\rfloor\) yields [dGrid_rev_cnot_lb](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L348),
\[
 |C|\ge 2dL^{d-1}\lfloor L^2/4\rfloor.
\]
The zero-dimensional case has zero right-hand cost. For fixed \(d\ge1\), the bound has order \(dN^{1+1/d}\) at \(N=L^d\).

For the first ceiling suppose \(\phi\ge0\) and \(\phi\min(|S|,|S^c|)\le|\partial S|\) for every cut. It suffices to test nonempty smaller sides by symmetry. Each block rank is at most the smaller cardinality. Interchanging finite sums gives [cutRankPotential_le_edgeExpansion_ceiling](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L143),
\[
 \phi\Psi\le2\sum_{e\in E}\lambda(e)\le2|E|c .
\]
On a bounded-degree family with expansion bounded below by a positive constant this caps the method at linear order. On the complete graph the expansion is \(\lceil N/2\rceil\) for \(N\ge2\), so the cap is at most \(2N\).

For \(N>0\) take routes of lengths \(d(x,y)\) between all ordered pairs. A separating cut meets every such route, giving \(\lambda(x,y)\le d(x,y)c\) by [route_load](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L169). Now \(Nq_S\le4|S||S^c|\). Bounding this product by the number of separated ordered pairs and summing yields [cutRankPotential_le_averageDistance_ceiling](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L210),
\[
 \Psi\le4N\bar d\,c,\qquad \bar d=N^{-2}\sum_{x,y}d(x,y).
\]
Shortest paths are a special case. On grids the diameter is at most \(d(L-1)\), matching the scale of the reversal bound for the cut method.

## 7. Boolean degree

For \(S\subseteq[N]\), the ANF coefficient of a binary function \(f\) is \(\sum_{T\subseteq S} f(1_T)\) in characteristic two. Its degree is the largest size of a nonzero coefficient, with zero assigned degree zero. For a monomial indexed by \(A\), evaluation at \(1_T\) is \([A\subseteq T]\). If \(S\) contains a variable missing from \(A\), toggling that variable pairs the contributions. Otherwise a contribution requires \(A=S=T\). This proves [anfCoeff_monomial](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L398) and identifies the usual squarefree coordinates. [Poly](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L432) represents sums of monomials of bounded size. Products union their supports because binary inputs are idempotent, giving [Poly.times](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L445) and [Poly.bound](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L466).

Start with any affine input wires, allowing constants and zero ancillas. A flip or XOR preserves affine inputs. At the first Toffoli let \(a\) denote its first control and let \(f_0,f_1\) be the eventual output with the gate respectively skipped or replaced by XOR from the second control. Both modified inputs to the suffix are affine. Pointwise,
\[
 f=f_0+(f_0+f_1)a .
\]
This identity includes constant controls. By induction the two suffix outputs have degree at most \(t\) when the original circuit has \(t>0\) Toffolis. The identity gives the bound \(t+1\) by [logic_poly](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L509) and [toffoli_anf_degree_le_succ](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L546). The explicit initialization condition is a [Poly](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L432) certificate of degree at most one for each wire.

For target \(j\notin S\) the controlled output \(x_j+\prod_{i\in S}x_i\) has coefficient one on \(S\), forcing at least \(|S|-1\) Toffolis by [controlledX_toffoli_lb](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L550). The commutator in [cascade_step](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L571) replaces control \(a\) by fresh controls \(b,c\). The old and updated control values differ by \(x_bx_c\), the other controls stay fixed, and the temporary wire is restored. Starting with controls \(1,2\) and successively replacing \(r-1\) by \(2r-1,2r\) gives controls \(r,\ldots,2r\) on \(N\ge2r+1\) wires. The lower bound is \(r\). This concerns the implemented function, independent of the number of gates used by the commutator expression.

Finally the full-set coefficient is the parity of the truth table. A bijection permutes the inputs and each coordinate therefore has the same sum as a projection. For \(N\ge2\) the latter is zero, since the weight is \(2^{N-1}\). Hence [bijection_anf_degree_lt_N](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L615) gives degree at most \(N-1\), capping this lower-bound argument at \(N-2\) without ancillas. At \(N=1\) the identity has degree one. A restriction to a zero-ancilla slice need not preserve balancedness.

## 8. Counterexamples and remaining questions

The following checks concern candidate invariants, independently of the kernel theorems.

* Multiplying a polynomial by \(1+x^{2^j}y^{2^j}\) costs one translation and one addition. Starting from a unit cell gives a full-rank diagonal of size \(2^m\) in \(2m+1\) nodes.
* The factors \(1+x^{2^j}+y^{2^j}-x^{2^j}y^{2^j}\) give the Sylvester sign matrix by signed translations in seven operations per factor. Distinct rows are orthogonal by pairing columns differing in a distinguishing bit.
* To double a coefficient ramp of width \(D\), retain the old half and append the old ramp plus \(D\) times the unit strip. The scaled strip itself doubles by translation, addition and coefficient doubling. Thus exponentially many distinct coefficients cost linearly many stages.
* In a read-once decision diagram reading every bit on every path, compile bottom up by adding the zero branch to the one branch translated by \(2^j\) at bit \(j\). This works in any order. A path skipping a bit must first account for both values of that bit. The test uses a full-depth permuted parity diagram.
* Starting with the interval \([1,2)\), at stage \(k\) add the copy dilated by \(4^{2^k}\). After \(r\) stages the starts are \(4^j\) for \(0\le j<2^r\). Subtracting a unit translate creates positive and negative unit spikes at \(4^j\) and \(2\cdot4^j\). This defeats a direct lacunarity argument in the affine step-function projection of the Baumslag–Solitar product. It does not build a small filling for every lift.

**WL59-B1 is open.** The goal is a fixed presentation with at most exponential Dehn function and explicit length-\(m\) null words requiring superpolynomial proof DAG size even after definitional extensions.

**WL59-B2 is open.** The goal is an explicit super-\(N\log N\) lower bound for depth-three or unrestricted all-to-all circuits. The restricted factorization proof and the ceilings for cut rank and degree do not imply this.

The [audit](TRACK59_LEAN_STATUS.md) records the full machine checks. The [verifier](verify_track59.py) independently tests finite instances and failure cases. The [original sketch](SKETCH.md), [derivations](WISH_PROOFS.md) and [probe](probe_track59.py) remain at the Stage 1 revision.
