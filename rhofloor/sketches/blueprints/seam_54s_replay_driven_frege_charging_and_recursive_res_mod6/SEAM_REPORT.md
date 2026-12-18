# Seam 54S · Charging modular tests together during replay and revisiting narrow affine outputs

Stage 1 manuscript for audit, base `927fa83`. [Standalone checks](probe_seam54s.py).

## Results

Use the width-five flow contradiction of [47S](../seam_47s_unstructured_dense_parity_res_mod6_ac0_6_frege/SEAM_REPORT.md) and exactly its proof systems. Write \(L=\lceil\ln(2n)\rceil\), \(B=\lfloor c n/L\rfloor\) with a small enough constant, \(h\ge3\) fixed and \(m=h-2\). My Frege claims are

| Resource | Lower bound | Power at depth 3 | Power at depth 4 |
|---|---|---|---|
| Written trees \(S\) | \(\Omega_h(B^{1+23/(23m+11)})\) | \(57/34\) | \(80/57\) |
| Shared gates and distinct wires \(W\) | \(\Omega_h(B^{1+23/(34\cdot2^m-23)})\) | \(68/45\) | \(136/113\) |
| Lines plus edited incidences \(P+E\) | \(\Omega_h((B/L^3)^{1+9/(35\cdot2^{m-1}-9)})\) | \(35/26\) | \(70/61\) |

All three improve the respective powers of [52S](../seam_52s_unrestricted_depth3_ac0_6_frege_and_super_b2logb_res_mod6/SEAM_REPORT.md) and [53S](../seam_53s_superquadratic_fixed_depth_ac0_6_frege_and_closed_res_mod6/SEAM_REPORT.md) for every fixed \(h\). Sharing, fan-in, fan-out, multiplicities, use of both primes and their product, and proof DAG reuse are unrestricted. \(W\) charges each syntactic gate and each distinct incoming child relation once throughout the proof, even if the multiplicity is free. \(P\) includes axioms. For \(E\) count once at each distinct multiset endpoint of a used append, keyed by modulus and multiset, each distinct nonliteral child there that is ever appended at that modulus. No OR or literal wires enter \(E\).

The key is to charge a **set of actual lines** to a *single* expensive reading. When that fails, repeated uses can reveal the value of a modular subtotal without reading it. A failed attempt to obtain enough different residue predictions instead bounds the number of lines where a live expensive name can keep recurring. The largest permitted fixed list has **increased**, just as the Davenport obstruction requires. The power gain is in replay. These claims do not give a superlinear bound for lines or gates alone.

For closed affine DAGs I get the following local condition with **no assumption on key dependencies**. In the available ancestry of any target blocked by at most \(B/64\) answers, induce the graph on lines of live width \(>\lfloor B/32\rfloor/4\). If the ancestry has \(N\) vertices, this induced graph has
\[
             \Omega(B^4/\log(2N))                                      \tag{1}
\]
ordered reachable pairs, including self pairs. In particular a closed DAG with average inclusive forward set in this wide graph at false at most \(O(B^{2-\eta})\), fixed \(0<\eta\le1\), needs \(\Omega(B^{2+\eta}/\log B)=\omega(n^2)\) lines. This permits arbitrary narrow joins and repeated sharing through them. It rules out the separate wide components of the 53S design even with different, dependent labels whenever the component bound holds at the indicated threshold. It leaves open the unrestricted number of distinct lines. No refinement of a logarithmic loss on that problem is claimed.

There is also a dependent-key counterexample to the **distinct-key width** count in 53S, and an impossibility theorem for extending such a repair to long **blockers** even with arbitrary linear dependencies on the formal score space, subject to a local transfer condition. I do not construct an all-target packing with actual inconsistent input dependencies or prove a complexity class separation.

## Conventions and imported results

In 47S §§2–3, \(G=H\square K_3\) for the explicit cubic expander \(H\), \(n=5|E(G)|\). Five Boolean indicators per oriented edge specify one label in \(\mathbb F_5\), with the positive and pairwise exclusion clauses. Forbid each incident tuple violating out-minus-in boundary \(\beta\), a unit at one site. The boundary sums to zero. Near-solutions have boundary \(\beta-1_v\) at defect \(v\). A query reads an entire shifted affine score over six. One-prime scores use a zero other projection. Admissible lists up to \(B\) answers restrict and extend to requested lists within budget, have actual realizations, and satisfy read inputs. For Frege use the 47S version with initial prism deletion and a common fixing at a near-solution. For affine proofs use the robust version of [48S](../seam_48s_superquadratic_res_mod6_and_joint_dense_ac0_6_frege/SEAM_REPORT.md) §2. The free giant allows moving the defect away from any specified input site. We never assume that two admissible extensions agree with each other.

Frege has NOT, set OR, multiset sum tests at \(2,3,6\), with AND by De Morgan. Count OR and modular depth after expansion. Use input, excluded middle, weakening, cut, both whole-line OR merges, signed empty tests and the expanded equivalence or four signed axioms for
\[
 [U+D=j]\ \leftrightarrow\ (([U=j]\land\neg D)\lor([U=j-1]\land D)).
\]
No internal reassociation. Set fresh variables to zero, retaining syntactic keys. Use the singleton and double-negative conventions of 52S §1 and stop at first false. Flatten positive ORs at the line root through positive ORs only. The remaining names are literals, signed tests and negative ORs. They have depth at most \(h-1\) except for a possible whole expanded equivalence of depth \(h\), handled by its two children as in 53S §1. Indeed a deeper name cannot be introduced inside a nonsingleton OR, structural steps would already need it, and the signed clauses have distinct disjuncts. The exception and its opposite each cost \(O_h(K)\) below and never supply a large flat expansion. An OR cut can lose its entire positive expansion. Merges preserve the flat union, including overlaps.

I used `gauge hunt` on `frege`, `frege_dag`, `davenport`, `lines`, `keys` and `window`. In particular one cannot ask for smaller fixed lists uniformly on the axiom systems of 53S §3. The graph count here uses closure at intermediate targets, beyond the two trees of [50S](../seam_50s_all_blocked_targets_unrestricted_res_mod6_and_frege/SEAM_REPORT.md) §§4–5.

## 1. First loop · A weighted walk through the last append forest

Let \(D_*\) denote \(S,W\) or \(P+E+n\), respectively. Take \(X=B,B,B/L^3\) in those three cases and assume \(D_*<\epsilon X^s\) for the claimed exponent \(s\). Implicit constants can depend on \(h\), independently of \(\epsilon\le1\). The extra \(n\) will be negligible. Set

| Account | \(c_0\) | \(u\) | \(\gamma\) |
|---|---|---|---|
| written | 1 | 0 | 1 |
| shared | 2 | 1 | 1 |
| lines and edits | 2 | 0 | 0 |

Let \(g_j=\sum_{i=0}^{j-1}c_0^i\), \(G=g_m,\ Z=g_{m-1}\). Use the old thresholds \(\lceil X^{g_j(s-1)}\rceil\) at stages \(1\le j\le m\). Put
\[
 k=G(s-1),\quad z=Z(s-1),\quad K=X^k,\quad M=C_h(X^z+L).
\]
Thus \(M\) bounds the lower costs through depth \(h-2\), including surviving positive expansions and the aggregate of the earlier subtotals and the literal query. \(K\) bounds final individual costs up to a fixed factor. All scales hereafter can be rounded up, except lengths of segments which are rounded down.

### The fixed-list input to the new argument

Here are the preprocessing facts used from 52S §§1–3 and 53S §§1–2, including the additional estimate we need. At each stage summarize ORs of depth \(j+1\) and the projections of modular multisets onto children of **exact depth** \(j\). Literal contributions use one affine query. Each summary is a function on the whole answer cube of its list. Omitted dead disjuncts stay omitted even in later snapshots. A forced positive OR has a permanently read true flat witness. Otherwise the remaining live expansion fits the stage bound. An omitted term could not be made true by any subsequent admissible extension, by restriction. Thus a stored OR agrees with its expansion whenever compared on joint readings.

For the third account use the 53S passive pruning throughout. Activate both signs of pivots, excluded-middle arguments, and the bounded logical templates with endpoints and edits, including intermediate connectives. Positive ORs always flatten. Inactive flat nonliteral names can be set false, and unedited nonliteral coordinates of modular sums can be dropped at their modulus. Nonendpoint tests without a constraint may use the zero sum. Contexts only require the same flat interpretation, complements are inspected on active keys, and every inspected increment uses the active edit. This leaves \(O(P+n)\) relevant names including literals. It does not require a bound on sizes of passive formulas.

For a projected vertex \(U\) let \(w(U)=\sum_{D\in\mathrm{supp}(U)}a_D\) with \(a_D\) the stored child list cost. Use multiplicities in evaluating, not in \(w\). Fix a spanning forest in each projected append graph before restrictions, with isolated projections allowed. A forest edge \(U\to V=U+D\) has length \(a_D\), and \(|w(V)-w(U)|\le a_D\). For a threshold uniform from one to two times the stage scale (upper end excluded), use direct evaluation on the light side and a common snapshot for all heavy subtotals. Pay permanently for the edit on each forest edge ending heavy and for the old support on a crossing from light. At scale \(J\) the expected bill per edge is at most \(3a_D{\mathbf{1}}_{w(V)>J}\), since a crossing has probability at most \(a_D/J\). On any full assignment extending the payments each forest difference is the stored edit. Subtract the formal sum of the stored children on that assignment. The discrepancy is constant on the component, proving the omitted edge identities even with nonzero discrepancy. No telescoping over incompatible admissible answers is needed.

For the parameter \(T\) of §2 the same estimates give a **length** bound at the last stage.
\[
 \sum_{e=(U,V):\,w(V)>T} a_{D(e)}
        \ \le\ O_h(D_* X^{c_0 z}/T).                                  \tag{2}
\]
In the third account allow an extra \(L^2\) here. For written size choose a distinct append axiom for each eligible edge. Its new test has size at least \(T\) since each child cost here is bounded by its written size, and the edit cost is \(O_h(X^z)\) after the first stage. At stage one use the **deterministic** written-size filter first and take expectation of each edit cost. For shared wires charge \(a_D w(V)/T\), assigning a forest edge to its endpoint farther from an arbitrary root. The support at \(V\) exceeds that at the assigned endpoint by at most one. One gate representative per projection bounds this support sum by \(O(W)\). In the third account use only incident endpoints and \(O(P+E)\). For \(j>1\) the two cost factors are \(O_h(X^{2z})\) in product. At stage one the literal-OR restriction of 47S §4 gives bounded second moment per child, hence the product estimate by Cauchy–Schwarz. Indeed the no-hit probability on \(r\) distinct original bits is at most \(\exp(-\Omega(r))\) using disjoint covering neighborhoods and cycles. The simultaneous first-layer maximum needed for \(M\) is \(O(L)\) with high probability.

As in 53S one can choose this outcome together with the preprocessing bounds. Use Markov on the sum of normalized first-stage upper bills including (2) when \(m=1\), intersect with the good deletion and maximum events, and use conditional averaging later. For ORs force a cheapest live witness above threshold, charging squared costs divided by the threshold, grouped by immediate wires for sharing or bounded by maximum cost times written mass. In the third account use the most frequent witness among large expansions, which hits at least a fraction \(J/O((P+n)M_{\rm prev})\) of them at previous maximum \(M_{\rm prev}\), as in 53S §2. This gives the extra \(L^3\) including the first-stage maximum. The total payment is \(O_h(D_*\sum_j X^{(c_0g_{j-1}-g_j)(s-1)})\), times \(L^3\) in the third account, hence \(O_h(\epsilon B)\).

### Small disconnected pieces

Only at the last projection, on a tree of total length \(<T\) **not containing empty**, we can instead give its root value zero and use signed path differences everywhere. This costs at most \(T\) per vertex. Its discrepancy is again constant on every assignment, and no empty value changed. If it contains empty then all weights are at most \(T\) already. Make this choice before replay. These last subtotals feed no higher inspected sum or OR summary, by the depth convention above. Direct lower components are unchanged. Without handling isolated or short components, (2) would give no bound on how many unrelated large roots need centers.

## 2. Second loop · False certificates and the actual lines that can pay

Use parameters \(p=\lceil X^a\rceil,\ T=X^{k-\delta}\), with \(a=\delta>0\) specified in §4. Write \(R_i=X^{r_i}\), \(r_i=k-\delta-(4-i)(a+\delta)\), \(0\le i\le4\). Thus \(R_4=T\), \(pM=O_h(T)\), \(M=O_h(R_0)\) except in the third account at \(m=1\), where \(R_0=1,\ M=O(L)\). In that exception only the first promotion below can cost an extra \(O(L)\).

Here top means depth \(h-1\). A top modular name with last weight \(\le 4T\), on a short tree, or using a heavy constant snapshot has a direct list costing \(O_h(T)\). Classify the rest as expensive. Use the following nested partitions of their projected vertices, separately at each modulus.

* Walk the forest tree by depth-first traversal, traversing edges twice. Split the length interval into bins of lengths between \(T\) and \(2T\), and recursively split down to bins of lengths between \(R_i\) and \(2R_i\) (use the floor of length divided by the desired scale and equal pieces). Assign each expensive vertex by the position of its first visit, breaking boundary ties consistently. Zero lengths are harmless. Retain nonempty bins. A top bin will be called a cluster.
* Every top bin retained lies on edges of larger-endpoint weight \(>T\) up to length-zero boundaries, by the Lipschitz bound and the \(4T\) cutoff. Each edge is traversed twice. Thus the number \(C_i\) of bins at scale \(i\) satisfies
\[
                C_i=O_h(D_* X^{c_0z}/(T R_i)) .                         \tag{3}
\]
Allow the same extra \(L^2\) in the third account. In a bin the differences of **all** its last subtotals are available from \(O_h(R_i+M)\) readings by the walk, including the two possible partial edges. Lower contributions cost \(O_h(M)\) per requested name, even for different literal parts.
* In each cluster take a minimum-weight expensive representative and let \(C\) be its interpreted last subtotal. Its weight \(w_C\) is between \(4T\) and \(O_h(K)\). One list of cost \(O_h(w_C)\) reads \(C\) and the walk differences throughout this cluster. Each member's full sum is \(C+d_i\) with the corrections jointly readable for any \(j\) members in \(O_h(T+jM)\), **without** reading \(C\). Within a smaller bin relative differences cost \(O_h(R_i+(j+1)M)\). This includes the signs of reversed edges. These representations equal the original interpretations on every full assignment consistent with the preprocessing. In particular using them to read a name does not require paying for its original list too.

Here and below a permanent list \(F\) includes preprocessing. A live name is true on some admissible reading of its representation over \(F\). Declare a line hit as soon as one name is **forced true**, meaning no such reading gives false. A true certificate can therefore be shorter than the representation. For a negative OR we still use its full stored list in this definition. An OR forced by the preprocessing algorithm has a permanent flat witness, whereas an OR semantically forced under later answers need not have such a witness until its list is read. Both hits and deaths persist by restriction. Keep only unhit ancestry of false. We work with \(|F|\le B/2\) and reserve \(o(B)\) scratch for each bounded number of individual representations. Never require all names of a wide line on one list.

### The width test used in this replay

For a subset of live flat names define its mass by the following charges, always with fixed sufficiently large cost constants.

1. Lower names of depth at most \(h-2\) pay their usual list costs. Top modular names outside the expensive clusters pay their direct costs.
2. For a top negative OR charge only the largest cost of a single lower flat witness in its stored expansion, zero if none. A **false** certificate needs just one true lower witness. A true reading may still cost \(O_h(K)\).
3. Expensive modular names pay \(O_h(M)\) apiece plus \(O_h(w_C)\) **once per represented cluster**, covering the common list. The exceptional whole equivalence may be charged \(O_h(K)\) separately.

In the written account cap individual bounds by a suitable constant times written subtree size. For the direct costs one can use the original shorter list when necessary (on a short disconnected tree with small weight, keep direct evaluation on the **whole tree** if its minimum is \(\le4T\), so all weights are \(\le5T\) and light). For the negative OR the witness occurs inside it. Cluster members each have written size at least \(w_C>4T\gg M\), so even the common charge can be assigned to any one of them. On a large flat line the exceptional case is absent. Use these upper charges fixed once, even when fewer readings suffice later. The mass is monotone on sets, with loss at most the mass removed. In particular a zero-cost false certificate need not yield a zero-cost true reading.

**Width lemma.** At every such \(F\) some retained line has mass \(>\lambda B\) for a sufficiently small constant \(\lambda>0\). Otherwise walk backwards from false with certificates falsifying all live names of the current line. Given a cut, read the pivot and choose the premise with false pivot. A carried false certificate stays valid. A new false negative OR supplies a true lower witness by evaluating its stored OR. A false positive OR excludes every compatible true flat witness, and all of its live expansion can be retained. For the chosen parent rebuild the cluster lists and other direct lists as needed before forgetting. On overlapping names the old certificates exclude a conflicting answer by joint realization and restriction. For a carried negative OR retain its existing witness. A hit parent cannot be selected since the true name would contradict one of these false certificates, testing that single name if needed. Merges have the same flat union and weakening only adds names in inference direction. A live name on a carried context was live in the child. A permanently dead name needs no list.

At a source, read the input, the opposite signs of an excluded middle, or the bounded logical template and its edits and endpoint representations as appropriate. The stored OR witness property and the assignment-wise differences of §1 give the signed clauses and expanded equivalence. The input defect can avoid the checked vertex. This contradicts falsity. The space needed is at most \(B/2+O(\lambda B)+O_h(K)<B\). In particular it is unnecessary, and could be too expensive, to evaluate every negative OR of both parents.

### Counting lines

One edge toward false loses mass \(O_h(K)\). Only a positive OR pivot can lose many names. Its surviving flat mass on an unhit parent is \(O_h(K)\) by preprocessing, and consists of lower names except for the bounded exception. Top modular and top negative OR names can each be lost only a bounded number at a time. A positive OR containing such a name would be too deep to have its negative supplied, apart from the two-child exception.

Let \(\mathcal H\) contain all initially unhit lines with mass at least \(\lambda B/10\), using the initial permanent list. It suffices to use distinct flat sets for counting. On a retained path skip repeated sets by going from a set to the successor of its last occurrence on the path. The same loss bounds hold, and a hit removes that set everywhere. Then
\[
                 H=|\mathcal H|=O_h(D_* K^u/B^\gamma).                 \tag{4}
\]
For written trees, disjoint flat subtrees pay the mass. For \(W\), each large set needs an actual positive OR root with \(\Omega_h(B/K)\) distinct children. Each child contributes at most \(O_h(K)\), including a positive OR child via its surviving expansion on an unhit line. One can strip singleton wrappers and pairs of negations first. Different flat sets require different roots. The third account simply uses \(P\). Membership in \(\mathcal H\) is fixed now, before any further choices. The line count can be much smaller than the number of projected endpoints in §1.

## 3. Third loop · Recovering residues from repeated uses

Put \(d=\lfloor c_h B/K\rfloor\) for a sufficiently small constant and \(g=\lfloor d/4\rfloor\). A record for a particular signed name consists of \(g\) distinct lines in \(\mathcal H\) containing it, and one residue of its full sum making that sign true. In a cluster the record predicts that \(C=j-d_i\), with \(j\) its chosen residue. Repetitions of a name are allowed on disjoint sets of lines. No simultaneous falsification of the lines is assumed. A record is true when its sum takes the chosen residue. For a negative sign this is sufficient for truth of the name and can be stronger. In particular a false record need only exclude that one residue.

**First pay for successes.** While in one cluster \(p\) records on disjoint, still unhit lines can be made true together on an admissible extension, keep that extension restricted to the center, walk differences and those \(p\) lower contributions. This costs \(O_h(K+pM)=O_h(K)\), permanently hits at least \(pg\) lines and pays at most
\[
                            O_h(HK/(pd))                               \tag{5}
\]
in total. Call the stopping list \(F_0\) and use only the lines left unhit then for records hereafter. Thus no admissible extension of \(F_0\) jointly reading such records can make \(p\) disjoint records of a cluster true. This follows by restriction to their representation. It continues to hold even for lines subsequently hit. The next work is done over the growing permanent list.

**Why a direct majority can fail.** At modulus two, among \(3p\) disjoint records, all but fewer than \(p\) must predict the wrong value, which reveals the right value on reading just their differences. At modulus three all predictions could be zero while either 1 or 2 is correct. Choosing more records with that same prediction does not resolve this ambiguity. We will instead build groups whose predictions are pairwise distinct on every extension of the retained readings.

### Construction at modulus \(q=2,3,6\)

Within a top cluster keep a common set of reserved lines, initially empty. Distinct records newly taken in this cluster always use **unreserved** lines, which are then reserved. Reservations in different top clusters are separate. In a successful level \(i\) bin we will have \(b_i=(8-i)p\) groups of \(i+1\) records, with pairwise distinct predictions within each group. Stop at level \(q-2\). Process children before parents. A group transferred to a parent is consumed in its old bin. No final bin transfers groups further. All groups currently held in the cluster are line-disjoint.

* In a level-zero bin repeatedly take a live signed member with \(g\) unreserved occurrences, and choose a residue witnessed by its liveness. Form a singleton group. If the quota cannot be reached, mark the bin failed. No permanent readings are needed. At any failure, every live member of the bin has fewer than \(g\) occurrences outside the cluster's reservations. This persists under further readings and reservations.
* At level \(i\ge1\), take any live member of this bin with \(g\) unreserved lines. Its level \(i-1\) child bin succeeded, by the failure property. Extend temporarily to make the new record true, choosing the residue accordingly. Also read the remaining groups of that child on this extension. All this fits in \(O_h(K+pM)\) extra queries by the common representation. At least \(b_{i-1}-(b_i-1)>p\) groups remain because only this parent has been consuming them. Fewer than \(p\) can contain a true record, by the stopping rule at \(F_0\). Take a group with every record false. The new prediction differs from **each** prediction of that group on these readings.
* Retain only enough extra readings to evaluate the differences between the new sum and the chosen group's sums. These are within the child bin, at cost \(O_h(R_{i-1}+M)\). Forget the center and other scratch unless already permanent. The distinctness comparisons depend only on these differences and the target residues, so the enlarged group has the required property even when the new record ceases to be true. Consume the old group, reserve the new lines, and repeat until the quota is reached or the bin fails as above. When testing a live member one may extend its realizing list to all the needed difference queries before restricting.

There are \(O_h(p\sum_i C_i)\) new records. Thus for the set \(\mathcal D\) of reserved (top cluster, line) pairs and the permanent promotion bill \(J_*\),
\[
 |\mathcal D|\le O_h(C_0 p d),\qquad
 J_*\le O_h\left(\sum_{i=1}^4 C_i p (R_{i-1}+M)\right).                \tag{6}
\]
Here \(C_0\) counts finest bins, and the orders are zero through four. Each nonempty coarser bin has a finest descendant. Unused levels for smaller moduli can be omitted. The temporary center is **not** a permanent bill per promotion.

**Reading a successful final bin.** Read differences relative to the top representative for all its final groups and one requested member, costing \(O_h(T+pM)=O_h(T)\). Each group excludes \(q-1\) different predictions if all its records are false, leaving a single missing residue. Extend temporarily to the center. Fewer than \(p\) of the at least \(4p\) groups have any true record. The strict majority of missing residues must equal the center. This holds on every admissible extension of the difference readings, by the same extension and restriction argument. Hence a live requested name can be forced true for \(O_h(T)\), retaining only these readings from a witness. In a failed final bin any live name occurring on at least \(2g\) still unhit lines must have at least \(g\) of those lines reserved in its top cluster. This alternative, unlike a fixed-list improvement, mentions the actual lines of the proof.

For example, consider expensive names with just one occurrence each. No first group can be formed for \(g>1\), even when a Davenport inner product requires its full large list. Neither (5) nor (6) charges many lines to such a test.

## 4. Fourth loop · Segment charges and exact powers

At any stage choose a line of the width lemma and a retained path to false. Divide its mass into three parts. The exceptional singleton cannot itself have mass \(>\lambda B\) for large \(n\). Thus at least one part contributes \(>\lambda B/3\). Count only the original members still in common along a segment. Deletions are cumulative even if a name is later reintroduced.

* Lower names and directly cheap modular names give a segment of \(d\) lines with at least half that mass common, by the \(O_h(K)\) loss. Read one common live name true for \(O_h(T)\).
* The single-witness charges on top negative ORs and the **per-name** charges on expensive modular tests lose only \(O_h(M)\) per step. They give \(\Omega_h(B/M)\) lines in common-mass range. Read one common name true for \(O_h(K)\). This is where charging a full list for each false negative OR would spoil the gain.
* The common cluster charges give \(d\) lines with \(\Omega_h(B/K)\) distinct clusters still represented by **common** original names. Indeed a lost name can eliminate at most one cluster and each lost cluster costs \(O_h(K)\). If any of these names is in a successful final bin, hit the segment at cost \(O_h(T)\). Otherwise each such cluster has at least \(g\) reserved lines **on this segment**, by §3. Hit it for \(O_h(K)\) and charge \(\Omega_h(d^2)\) distinct pairs of \(\mathcal D\).

The path cannot end before the indicated length because false has no mass. All the counted lines lie in \(\mathcal H\) and the hit permanently removes them. Certificates of cost zero or with no new reading that force truth would already have removed the line. Hence in addition to (5) and (6) the total bill is at most
\[
 O_h\left(\frac{HT}{d}+\frac{HKM}{B}+\frac{K C_0 p}{d}\right).         \tag{7}
\]
The middle term is dominated by the first. This argument counts sets of lines and pairs on disjoint segments. Merely finding the same large set of possible answers at many tree leaves would not justify (7).

### Optimization

For the power calculation put \(k=G(s-1),\ z=Z(s-1)\) as above, so \(s+c_0z=1+k\). In (3) the exponent is \(1+\delta-r_i\), ignoring the stated logarithmic factors. Equation (5) and the first term of (7) require
\[
 s+(2+u)k-a\le 2+\gamma,\qquad s+(2+u)k-\delta\le2+\gamma .
\]
We impose \(\delta\ge a\), a sufficient choice. The promotions require \(r_i-r_{i-1}\ge a+\delta\), taken at equality. The last term of (7) requires \(C_0p=O((B/K)^2)\) at the level of powers, or \(k+5a+6\delta\le1\). The finest and final scales give \(z+4a+5\delta\le k,\ z+a+\delta\le k\). So the actual LP in \((s,a,\delta)\) maximizes \(s\) under
\[
 \begin{split}
 s+(2+u)k-a&\le2+\gamma,\quad a-\delta\le0,\\
 k+5a+6\delta&\le1,\quad z-k+4a+5\delta\le0,\\
 z-k+a+\delta&\le0,\quad -a\le0 .
 \end{split}                                                          \tag{8}
\]
For written and shared, set \(D=11+(23+11u)G\). Then \(s=1+23/D,\ a=\delta=(1+uG)/D\). The nonzero dual multipliers in row order are \(11/D,6/D,1/D\) on rows 1–3. For lines and edits set \(D=9+17G+Z\), \(s=1+9/D\), \(a=\delta=(G-Z)/D\). Rows 1, 2 and 4 have multipliers \(9/D,5/D,1/D\). The remaining inequalities follow by substitution using \(Z=G-1\) for written and \(2Z=G-1\) otherwise. In particular \(k<1\), \(pM=O_h(T)\), and the first two accounts have \(r_0>z\). All three improve the old powers since \(a>0\) and row 1 binds. These certificates optimize the displayed accounting choices only.

For actual constants, in the first two accounts all bills are \(O_h(\epsilon B)\) by (2)–(8). In the third account compute at base \(X=B/L^3\), replacing denominators \(B\) by \(X\) only to increase the upper estimates after simplifying \(d\asymp_h B/K\). The factors \(L^2\) in (3) and at most one extra \(L\) for \(M\) at the first promotion fit \(L^3\). The per-name term of (7) uses \(M\le O_h(T)\). Thus all bills again fit \(O_h(\epsilon B)\). Choose \(\epsilon\) sufficiently small. Formally stop attempts at the first crossing of \(B/3\) permanent answers. Each action has \(O_h(K+pM)=o(B)\) scratch beyond the permanent list except the width-lemma walk with its separate margin. The same upper bounds hold on partial payments, so the crossing is impossible. Every segment removes at least one line and the width lemma still applies, contradicting finiteness. This proves the table.

**Check against the hierarchy and pebbling.** With the old replay row \(s+(2+u)k\le2+\gamma\) the powers return to \(1+(1+\gamma)/(1+(2+u)G)\). A black pebble storing one \(K\)-cost answer still only gives the old scale \(B/K\). Even very different simultaneous inner products on disjoint groups do not contradict §3. The proof pays for many actual lines with a common *projection neighborhood*, or gains a cheaper reading, or charges their repeated appearances against (6). On the hierarchy alone the closed walk providing those appearances is missing. Nothing here needs a claimed impossibility of other replay strategies.

## 5. Fifth loop · A recursive affine demand and a count of reachable pairs

Use the robust game and the 47S marked affine system. An atom is membership of a full affine score modulo six in an arbitrary table. At a step with at most two premises and at most 256 marked occurrences, the conjunction of the premise marked disjunctions implies the output marked disjunction on the Boolean cube. Unmarked contexts survive in union up to weakening and contraction. Inputs are separate. A hit here is a **read** true name, and blocked means no live name. A name is live at \(F\) if its score can be read true on some admissible extension. Keep syntactic names.

As in 52S §4 let \(A(F,u)\) for a blocked target be the ancestry traversed through vertices separately blockable on extensions of \(F\) by the absolute deadline \(R=\lfloor3B/4\rfloor\). Use inference direction from premises to conclusions for reachability. Availability only shrinks as \(F\) grows. We use the coarse 52S consequence that when \(|F|\le B/8\), \(A(F,u)\) contains \(\Omega(B^2)\) vertices of live width \(>\lfloor B/8\rfloor\). To recall why, an available line with few live names can be falsified by extending its blocker to read those names and then restricting. At the earliest such narrow line, under a small-price assumption simulate its wide parents storing one true witness per pebble. An unavailable parent must still have a live name on the current shorter list. Earlier narrow parents give witnesses by minimality. The marked implication or input check contradicts the frozen falsification. Using cutoff \(2\lfloor B/8\rfloor\) and contrary price \(B/8\) leaves room below the deadline for those requests. Starting above this doubled width, follow a short linear-length path toward the blocked target and hit one common name. Repeating for a small linear number of rounds gives the stated coarse volume on disjoint segments. We need no logarithmic refinement.

### Producing many separate demands

Fix **any** \(F_*,u\) as in (1), \(b=\lfloor B/32\rfloor,\ N=|A(F_*,u)|\). Start \(F_1=F_*\). For \(\lfloor B/64\rfloor\) rounds choose the earliest vertex \(t_i\) in inference order in \(A(F_i,u)\) with at most \(b\) live names. This includes \(u\) among the candidates. Write \(T_i\) for its live set. Freeze a **temporary** blocker \(G_i\supseteq F_i\) by retaining just the answers for \(T_i\) from an extended deadline blocker, as above. This uses at most \(b\) more readings.

Then
\[
                    b-256<|T_i|\le b.                                  \tag{9}
\]
Indeed on the short blocker read the step's marks. A context carried to \(t_i\) is dead, and all output marks are false. Some premise must be blocked by these readings. A source is impossible by the same check, including reading the input if needed. This premise is available at \(F_i\), hence has more than \(b\) live names there by earliest choice. At most 256 can be lost. This also rules out a stall at the blocked target.

Apply the **whole** volume consequence again at \((G_i,t_i)\). Since \(|G_i|\le B/8\), take a set \(V_i\) of at least \(c'B^2\) wide vertices there. Every \(v\in V_i\) has a path to \(t_i\) whose strict upstream part lies in \(A(F_i,u)\) and is entirely of width \(>b\) at \(F_i\), by earliest choice. This is stronger than knowing a hard graph somewhere upstream via arbitrarily narrow joins. It is legitimate to apply this demand recursively at any short blocked output while the initial budget permits. In particular the single-copy outputs at \(k'+3\), \(k'=\lfloor\log_2 B\rfloor\), in 53S have only the one \(O(B\log B)\) copy plus strips and sides in their upstream cone when taken before the word join. They already fail the coarse demand.

Forget \(G_i\setminus F_i\). Instead choose one uniformly random name in \(T_i\), read it true over \(F_i\), and keep that one score in \(F_{i+1}\). Fix tie choices deterministically before each random draw. The name requires a new reading because the line was available. All later chosen targets and paths avoid every such hit. In particular the \(t_i\) are distinct. Freezing the \(G_i\)'s together would be unjustified.

### Overlap and actual dropped marks

For each fixed original line \(y\) of the ancestry let \(D_y\) be its name set and let \(p_i(y)=|T_i\cap D_y|/|T_i|\). Conditional on the past, the chance to avoid drawing a name of \(y\) in round \(i\) is \(1-p_i(y)\). Therefore the indicator of avoidance through round \(j-1\) times \(\exp(\sum_{i<j}p_i(y))\) has expectation at most one, by \((1-x)e^x\le1\). A union bound over \(N\) lines and at most \(N\) rounds gives an outcome with
\[
              \sum_{i<j}|T_i\cap T_j|\le 4 b\ln(2N)
                       \quad\text{for each fixed }j .                    \tag{10}
\]
Indeed apply the bound to the full set of \(t_j\), which has been avoided. This handles adaptive choices of later lines and allows arbitrary dependencies among scores.

Let \(D(v)\) be the inclusive forward set size from \(v\) in the graph of (1), zero outside. For a fixed \(v\) let \(I=\{i:v\in V_i\}\). For each \(i\in I\) continue the path \(v\to t_i\) by a visited path to \(u\) at \(F_i\). Up to the first line of width \(\le b/4\) at **\(F_*\)** all vertices are in the graph of (1), by (9) and monotonicity. Such a first line exists since \(u\) was originally blocked. At least \(b/2\) names of \(T_i\) must disappear by this first small line, for large \(B\). Here all of \(T_i\) are live relative to \(F_*\), by restriction. Each first disappearance after \(t_i\) charges a marked premise occurrence on an edge whose **tail** is reachable from \(v\) in that graph.

For unbounded fan-out the very same tail could drop different marks along different edges. To make the count independent of fan-out, count also the **heads** of all outgoing edges of the reachable set, including the first small heads. Write \(D^+(v)\) for the size of this enlarged set including the original one. There are at most \(2D^+(v)\) such edges by indegree. Thus if \(r=|I|>0\), Cauchy–Schwarz on multiplicities of the disappearing names and (10) give
\[
  512 D^+(v)\ \ge\
   \frac{(rb/2)^2}{rb+8rb\ln(2N)}
          =\Omega\big(rB/\log(2N)\big).                                \tag{11}
\]
In fact the small heads are unnecessary. Stop instead just **before** the first small head. The preceding line has width at most \(b/4+256\) at \(F_*\), since a step loses at most 256. At least \(b/2\) original names still have to disappear by that predecessor. Now all charged edges have both endpoints inside the induced reachable set and (11) holds with \(D(v)\). This last buffer is needed when a single vertex is used in very many different steps.

Summing, \(\sum_v r=\sum_i |V_i|=\Omega(B^3)\), proving (1). More precisely one can replace \(D(v)\) in (11) by the number of **distinct dropped names** on those internal reachable edges, adjusting the constant. Thus small downstream alphabets also suffice. A purely syntactic sufficient condition is the same average forward bound in the entire proof after deleting lines with at most \(b/4\) distinct atoms, averaging over the original vertices with zero outside. Indeed this graph contains the induced graph used at false, and one can sum the upper bound over the full order. If average reach is \(O(B^{2-\eta})\), (1) gives the claimed power for polynomial \(N\), and larger \(N>B^4\) is immediate. For instance even average reach \(O(B^{3/2})\) permits arbitrary joins after narrow clauses, and forces \(\Omega(B^{5/2}/\log B)\). The power LP with reach exponent \(1+e\), \(0\le e\le1\), is \(s'+t'\ge4,\ t'\le1+e,\ 2s'\ge4\), minimizing \(s'\). The first two rows give \(3-e\) with equality feasible. This calculation explains the remaining gap when nearly all of a large wide component is reachable. It does not exclude that case.

### Check on the 53S graph

At empty list and the smaller threshold here, its guards, routing prefixes, strips, joins and upper sides are still narrow for large \(B\). Within the wide part a copy has order \(O(B\log B)\) and no wide-only route into another copy. Thus even with all the old synchronized trees and arbitrary reuse through those joins the graph fails (1). The same diagnosis holds for an open replacement with dependent labels preserving that geometry, if it purports to pass the entire recursive selection above. The proof really needs the local blocked-step check as well as volume. A blocked open assumption may have no blocked premise.

## 6. Sixth loop · Dependent formal keys, and why a rank repair still stops early

Here is a genuine failure of the numerical distinct-key inequality. Let \(r=\lfloor\log_2 B\rfloor\). Use \(r\) binary scores \(z_i\) as in 53S §4, with every nonempty sum of weight at least one quarter of the edge count. Take **all** their nonempty parities \(z_A\) as keys. These are actual affine scores lifted by CRT. For each word \(w\) take an open source
\[
             \bigvee_{\varnothing\ne A\subseteq[r]}
                  [z_A\ne\textstyle\bigoplus_{i\in A}w_i].
\]
There are \(2^r\) sources with \(2^r-1\) distinct keys each. Their false sets partition the formal cube on the base scores. Thus \(N_0 2^{-r_0}=2^{r-(2^r-1)}\) tends to zero using distinct-key width.

For completeness these can feed false by legal internal steps in \(O(4^r)\) order. Write \(J_w\) for the singleton part. Derive \(J_w\lor[z_A=\bigoplus_{i\in A}w_i]\) for increasing set size. For singletons this is a weakened Boolean alternative. For larger \(A\) combine the already derived equations for one singleton and its remaining set by the marked XOR implication, retaining \(J_w\). Cut off each nonsingleton inequality of the open source with its equation, retaining \(J_w\), and resolve the full word tree. The XOR identities hold on the entire Boolean cube by construction of the scores. The word derivations and the final tree cost \(O(2^r)\) per word and \(O(2^r)\) overall, respectively. Every source can be blocked by \(r\) actual answers and needs at least \(r\) by the forced-base-key lemma of 53S §4. This example defeats the width calculation only. As a packing of recursive volume it fails already at its sources.

### A general obstruction for dependent scores

Take a DAG ending at false. Suppose its scores, after an optional fixed admissible list of length at most \(B/8-l-3\), have a formal joint law uniform on any translate of a subgroup of \((\mathbb Z/6)^J\). Allow any dependency, any shifts, constant scores and arbitrary acceptance tables. Assume agreement of **possible** prescriptions on lists of at most \(l+3\) proof scores with admissible extensions of the fixed list. It suffices to impose this agreement along the tests below, including every one-score continuation needed to check blockage. The formal law need not be a distribution on actual simultaneous flow solutions.

Scan a line starting with no new readings. If an atom can still be true on the current formal fiber, query its score. A hit stops the scan. Otherwise keep its answer and continue, stopping at \(l\) or when no atom can be true. Conditional on each positive-probability history, the new score is uniform on a coset of a subgroup of six, by equal fiber cardinalities. Hence the probability of still being false after \(l\) such live requests is at most \((5/6)^l\). This works even when many distinct scores are determined by a few answers, and even when the line uses mixed tables that can be falsified without determining its scores.

If \(N(5/6)^l<1\) for the order \(N\), choose a formal word on which every false line stops with a short blocker. At the first false line in proof order keep that transcript and one true score per premise on this same word. Transfer gives an admissible blocker hitting every premise. A possible live atom there would transfer back by one more reading, impossible. Thus even the nonempty-wide-ancestry test fails at a list with at most \(l+2\) extra readings. If all internal steps are formally sound the first false line is a source, and a source-only union bound suffices. On binary affine spaces replace \(5/6\) by \(1/2\). More generally only a uniform lower bound on the conditional probability of each chosen live event is needed.

The parity example has the local transfer property for short lists within budget, since the base scores admit every prescription and all dependent identities hold on the cube. The obstruction excludes an entire class of dependent formal repairs at logarithmic cost. Actual inputs include one-hot and vertex constraints. No local affine-coset law matching them is being assumed. For a near-quadratic all-target model one must escape **both** this conditional law argument and the small forward sets of §5. Whether genuinely nonlinear local constraints permit such a packing remains open.

## Finite verification

The [probe](probe_seam54s.py) uses only Python standard-library exact arithmetic and explicit runtime checks. Discovery used `peak.py` with independent certificate verification on all 65 reported LPs. The standalone replay checks 30 new and 30 old optima at ten depths and five reach tradeoffs, including feasibility of the actual bill exponents, the dual identities and strict power gains.

* The two-square forest includes a repeated edit and a disconnected component. On all 737 nonempty payment fibers (counting threshold choices), it checks both representations, the complete signed-clause truth table, every target cell at 2, 3 and 6 and all edge identities. The six offset counts are on the **omitted square edge itself**, both endpoints with the same nonzero discrepancy, for freezing and then relative evaluation. The connected square supplies the zero-offset control. Another test covers all \(3^6\) partial bit assignments and every extension for the OR certificates, plus a separate off-domain omission.
* The walk test includes zero lengths, signed reversals and all four subdivisions. The eight-name segment test includes shared charges and a positive expansion. Record tests use \(p=2,g=3\) and the displayed quotas. In the finite model a word specifies a center and at most one nonzero shift among sixteen sums. Different records on a sum predict its different residues. The correction is the shift minus the center. This checks the local implications on the entire model, including both signs, all successful promotions, scratch release, strict voting and every nonempty correction fiber. The tests also enumerate a separate simultaneous success, all maximal failed reservations for two nonempty occurrence sets on six lines with \(g=2\), and a ternary ambiguity. An independent check uses every possible translated old prediction set of the eligible sizes and all center, translation and new difference triples. It tests preservation of the comparisons even when the new truth value changes.
* The affine charging test uses a toy **open** graph with a common six-name entry, all four-element exit sets on eight further bits, strips and a join. It checks individual path blockers, internal losses before the first small head, and all 256 four-draw histories. The exact potential uses \(1+p_i\) instead of \(e^{p_i}\), with \((1-p_i)(1+p_i)\le1\). It tests the charging step on prescribed exits, without claiming earliest selection, closed price, or the asymptotic volume premise for this graph.
* For \(r=4\) the dependent construction checks all words, all guarded equations and cuts, the prefix tree and every fiber through four distinct parity requests. The mixed test uses 36 formal words, six coupled CRT scores including a constant, all partial score cells and every acceptance table at each next request. It also checks the adaptive tail and false transcripts for all \(7^4\) selections of four tables from a specified menu. These finite models do not establish the expansion or admissibility inputs or replace the asymptotic proofs.
* The 29 named mutations have distinct expected rejection messages. They cover the dual and the cost of retaining a center, forest structure and charges, omitted discrepancies, signed cells, OR cleanup, walk orientation, overlapping reservations, duplicate predictions, simultaneous truth, forgotten differences, incorrect decoding, excess losses, truncated reach, the adaptive potential, parity derivations and the conditional transfer test.

Both commands exited zero with empty standard error. Standard output was identical, 217 bytes, SHA-256 `692e9f79098b2ad69b0eb2ab47e605e7f32b102c7b4f226d1607ab637441860f`.

~~~sh
taskset -c 5 python3 probe_seam54s.py
taskset -c 5 python3 -O probe_seam54s.py
~~~

~~~text
LP 65 forest 278784 737 192 192 192 576 864 1008
OR 4096 walk 7872 segments 26244
tickets 52496 58 367 251 100086 comparisons 6534
volume 1540 631 256 dependent 2816 21591 cosets 629760 18945
PASS seam 54S mutants 29
~~~

## Round 55 target

For Frege, remove the need to afford a whole center even temporarily. The precise uses are the falsification walk, the simultaneous success test and the temporary comparison to a true record. A line-only argument must handle a connected append chain longer than the entire query budget. For affine DAGs, attack reuse **inside one large wide component**. In a near-quadratic candidate many upstream vertices must reach almost quadratically many different dropped names before their first narrow exit. The outstanding question is how much of that volume can be common to different upstream demands while still supporting the blocked steps and genuine input constraints.
