# The Echo Atlas · Leap 16C

## Compatibility ledger at entry

| Item | Commitment |
|---|---|
| 1. Upstream | Independent messages, exact decoding, a single causal execution on a DAG or time-expanded undirected network. Allow nonlinear deterministic gates, or linear blocks over any **one** field. Keep Track 76/85 linear nondeterministic matching states (LinearND) as a separate, larger model. |
| 2. Downstream | Retain named decodings, shared physical slots, possible simultaneous perturbations and event order. Require a joint lift. Test both the local relations and their projection to scalar ranks. |
| 3. Budget | Each demand has size B. Both directions together have budget M per undirected edge over the entire run. Use B/M and charge all slots. A rate improvement has to exclude **every** lift above the new ceiling. Check against the precise old relaxation and against full joint Shannon/rank information. |
| 4. Adversaries | Accept the butterfly, the 157-session causal field-9 gap, Petersen routing, the shared parity key and repeated shell decoders. Reject incompatible patch choices. Never infer an achieved rate from a dual certificate. |

**Verdict — MUTATE.** A missing consistency condition really does lower two corpus ceilings. Both improvements use ordinary Shannon inequalities once the relevant common decoders and the consequences of a single history are kept. Bare loop gain distinguishes specified charts but cannot reduce a rate at a scalar point with another honest lift. The obstruction that survives *all field-independent homogeneous linear rank inequalities* here is a common-field requirement on a separate acyclic demand network.

| Instance | Old comparison | Result here | Scope |
|---|---:|---:|---|
| Heawood, all 28 nonflags | 9/32 | **9942840/36900499 ≈ 0.269450015** | Upper bound for causal zero-error codes and LinearND. Flow 1/4. |
| Tutte–Coxeter, all 120 opposite pairs | 11/89 | **108/883 ≈ 0.122310306** | Same models. Flow 3/32. |
| Petersen, Track 85 matching | 13/8 | 13/8 attainable | No stricter valid ceiling. |
| Undirected K₂,₃, four intra-part pairs | 3/4 | 3/4 attainable | The Track 76 11/13 relaxed witness already loses to vertex gluing. |
| Two acyclic characteristic tests, with repeated requests | 1 in the scalar relaxation | **5/6 exact vector-linear capacity** | Any one field allowed for the whole code. Nonlinear supremum 1. |

There is no claim of optimality for either improved cage bound. Neither cage certificate assumes a latency cutoff, orientation preference, specific alphabet characteristic or unique decoder. Their arithmetic is exact. The ten tight cuts are on **Tutte–Coxeter**. The 14B Heawood number is an LP optimum. The 12B number 81/652 and Track 85 number 11/89 are upper certificates. I have no matching primal for either Tutte relaxation.

## 1. The cheapest attack on the distinction

Fix the sources, encoder functions, coins and event order of a deterministic acyclic code. Write its global transcript as F(x). For a perturbation take two complete input tuples x,x' and record both executions. In a linear code use d = x' − x and the difference of the transcripts. In a nonlinear code keep the base point and both words. A loop that uses the restrictions of these very executions closes by definition.

There is a stronger failure mode for the proposed test. Give **every** chart the full input label, and suppose the chart value is a function of that label. If the functions agree on every shared slot, their union is a function on all covered slots. There is no further value monodromy. For a covering of all events one must still check local computability and the schedule. On a fixed DAG with a full joint representable rank function on sources and events, the required functional dependences are already sufficient. Independence gives the full input space. A zero conditional rank at a transmitting event puts its rows in the span of the allowed earlier inputs. Choose coefficients there, proceed in topological order and do the same for the sinks. The finite entropic version needs actual independent full-support inputs, allowed alphabet sizes and the same functional dependences. Entropy alone need not bound support size.

Thus two specified atlases can have identical scalar data while only one glues. They can never give opposite answers to *existence of some realization of that same scalar vector* on the same unrestricted board. This quantifier is decisive below.

### Exact object

A chart i has a list of physical events Cᵢ (edge, direction, time and slot), available side information Sᵢ and named decoded coordinates Dᵢ. Its relation Rᵢ consists of allowed triples (boundary, side information, demanded values) plus the local precedence constraints. On its support the demands must be functions of the first two entries. No decoder is prescribed off support. A patch can have many allowed histories for a prescribed input change. Attach probability laws if checking entropy, and take uniform subspaces when checking ranks.

For each tested pair retain a correspondence Pᵢⱼ of two chart records in each of two executions, together with the **same** input pair and compatible local order. In the linear case its coordinates can be written (d,tᵢ,tⱼ) with the induced side and demand changes. Require the same physical values on the overlap, the same named inputs wherever recorded, and the stated local realizations. For an honest code take precisely the projected two-execution support. In a relaxation specify which labels are projected away, and whether different pairs can choose different realizers. The examples do this explicitly. An event can be expressed in different bases in different charts provided the overlap identification is transformed too. Named sources are fixed. Basis changes must respect time and the visible slot blocks.

For fixed labels take the fiber product of the successive Pᵢⱼ, identify the last record with the first, and require one common value for **all** repeated events, including chords. Test existence for every input and extension of each claimed starting state for an exact support lift. Exact laws additionally require compatible joint weights and the stated projections. Test the union of mandatory precedences for acyclicity, extending to a legal physical order with the allowed time budget. A full lift must use a single local rule at every event on every input. Equal parent histories must give equal outputs. Equivalently search for one global encoder table and schedule inducing the specified projections. Pairwise satisfiability and separate loop checks are only necessary in general.

For invertible transport the loop product is defined up to conjugacy. In the scalar case gains are edge labels modulo vertex rescaling, the usual first-cohomology test on the overlap graph. With translations use the affine product. With multivalued relations the diagonal must contain the required returns, with one consistent witness. Requiring every possible return to equal the starting value would reject valid codes.

## 2. Two actual failures of gluing

### A. A sign on the ten-cut board

Use the exact labeling of §4. On demand 17, from 2 to 6, send a ternary symbol z successively along

    2 21 14 15 9 26 8 20 12 17 11 25 6

The other demands can follow any fixed simple paths in distinct slots. For example B = 1, M = 120 suffices by serialization. This detour tests the cover geometry, with no claim of saturation. Only charts 0,1,2,3 omit z from their separated demands. On the route their successive common slots around 0–1–2–3–0 are edges 1,8,2,7. Neither diagonal shares a route slot.

In the honest chart all visible copies are equal. In the twisted chart 0 negate the coefficient on slot 1 alone. Each chart sees a one-dimensional line on its z slots. Write the local values as gᵢₑ pᵢ. On charts naming z require pᵢ = z. On the other four pᵢ is a latent parameter. A local implementation can multiply z by any nonzero phase there. All other source coordinates are untouched.

For perturbation Δz = 1 each pair can choose phases pᵢ,pⱼ satisfying gᵢₑ pᵢ = gⱼₑ pⱼ on their shared route slot, if any. Each such choice is implemented by actual per-hop rescaling along the path, undoing the last scale at the destination. The order is fixed. All 45 pairs pass. Even every three of the four unanchored charts pass together. The four equations around the square force p₀ = −p₀. Only zero returns, so the claimed nonzero change has no lift. Rescaling the four local parameters cannot change the product −1. Agreement on the one-slot overlap distributions also survives the sign.

The local witness convention matters. A pair can choose a linear realization, each of which has a linear transition graph. The set of allowed choices of realizers need not itself be a linear subspace. On the unanchored square one can instead work purely with the projected linear relations between the two latent parameters and test return of p₀ = 1. If one demands fixed full-source maps on every incidence in advance, conflicting choices are locally detectable as in §1. This is precisely the distinction between a collection of witnesses and one witness.

Every pair implementation has rank one on every nonempty subset of z and its twelve copies. The probe compares all 8,192 rank bytes. Adding the rest of the independently routed messages extends this to the full scalar table by counting distinct source labels in any selection of slots. Thus all scalar Shannon, Ingleton, Kinser and other rank expressions agree, including those using grouped variables. This is a common scalar **extension** of the local tables. The inconsistent atlas has no global probability law of its own. The honest realization at the same rate kills the proposed rate inference.

### B. A pad with no return at all

Here even the actual distributions on intersecting three-chart windows agree within the bad system. A source knows x in F₁₁ and uses a private uniform pad y₀. Eight bottleneck arcs carry yᵢ to splitters. Receiver i gets yᵢ,yᵢ₊₁ modulo eight and requests x. Its directed incoming cut can be taken just before the two splitters. Specify

    yᵢ₊₁ = yᵢ + bᵢ x.

Use seven coefficients 1 and last coefficient 4 for the honest code. Use eight ones for the fake. Every receiver inverts the indicated nonzero coefficient. Every window of three consecutive charts has a causal realization by taking a free uniform initial pad and evaluating the three equations at the source. Pair transitions are the adjacent restrictions with the same x change. Each such window has rank min(2,|S|) on every subset of x and its four slots. All partial sums on these short arcs are nonzero. The probe checks all shared window marginals and equality of the two 256-byte local tables. The honest scalar extension has distinct slopes 0 through 7 and the x coordinate.

The loop displacement at Δx = 1 is 0 versus 8. In the bad atlas **no** starting pad works. The pad is free local data. Only x is pinned as the source input. This is a stochastic local-support test. The honest encoder can use a random pad for the specified law, or fix the pad for ordinary zero-error service. To make these cuts arbitrarily close to tight, send an additional independent L-symbol block on even arcs and another on odd arcs, requesting both at each receiver. Each pair now delivers 2L+1 symbols in 2L+2 slots. The obstruction and its harmless scalar projection both persist.

Order is independent of this issue. Three available copies scheduled at a hub admit each proper subset of the claims a before b, b before c, c before a. The three compulsory claims have no common schedule even though all values agree. Dropping those artificial order claims restores the code. This is a negative control for the order check, with no rate consequence.

## 3. What a real undirected history supplies

The rest of the cage argument uses the following operational facts. All entropies are in one common symbol unit. For LinearND read them as ranks, including over infinite fields. Assume each separated pair has independent B-symbol data, with either orientation or a split into two independent directions. For causal randomized zero-error protocols with fixed slot budgets, fix a correct tape. With entropy budgets one can instead average the inequalities conditioned on independent tapes.

**Remove trace ambiguity for the linear upper bound.** Work with the full matching-state trace projected to edge slots and messages. Take the subspace of edge traces at message zero. Choose scalar edge positions forming an information set of this subspace, by pivoting on a basis. Impose value zero there at both endpoints as additional local linear constraints. Each original lifted message has a corrected lift, obtained by subtracting the unique zero-message edge trace matching these positions, using a linear section into matching states. Soundness is inherited. Two corrected edge traces with the same messages now agree everywhere. Local states may still be nonunique. This is an existence-preserving reduction for an upper bound. It can change the ranks of the given code. Merely choosing a section without imposing local constraints could lose splicing.

**Separation and replay.** Removing an edge set and fixing its transcripts separates components. In the causal model, test the prescribed transcripts at each component by simulating with its own originating inputs. The compatible inputs form a Cartesian product, hence are conditionally independent between components. A message decoded across two components must be fixed, since one side supplies it and the other recovers it. In the linear matching model splice states agreeing at the boundary. In particular a vector vanishing there can be split into separate matching vectors supported on each component, using the zero state elsewhere. Every separated message vanishes on that kernel. This proves the same rank consequences. In either model a component with all its internal demands fixed can replay its internal edges given the boundary. For the linear case this last assertion uses the trace reduction, applied to a difference supported in the component.

Write Tᵥ for all incident transcripts and T_S for their union. Let H = H(T_V) = kB and

    x(S) = H(T_V | T_S) = H(X | T_S).

Every message is determined by either endpoint view. The equality follows because the full edge trace and the inputs determine one another. Delete all edges touching S. If the remaining components are C, then

    x(S) = Σ_C x(V \ C).

Indeed the conditional variations on distinct components are independent, or are a direct sum of kernels. Conditioning on the other components' internal edges leaves exactly the same variation in C. A component with no internal demand contributes zero. This explains the component replacement in the certificate, including the singleton components at deleted vertices.

**One partition price.** For a vertex partition with blocks P and crossing transcript Z,

    Σ_P H(T_P) ≤ H + Σ_{e crossing} H(T_e).

For causal codes write Z_P for the crossing slots at P. The conditional distribution of a block's internal history given Z depends only on Z_P, by the product argument. Internal histories are independent given Z. Thus the excess on the left over H is Σ H(Z_P) − H(Z). Expand the crossing transmissions in time order. Given the previous crossing history, the uncertainty of the next symbol at its sender's block depends only on that block's incident past, again by the product argument. This term cancels against the joint chain rule, leaving the receiver's term at most its own marginal cost. Grouping by edge still works, since the receiver's past includes the entire earlier history on that edge. For LinearND, use Track 85's partition splice on the reduced code. The kernel of the difference map on the product of local views is the joint image. The difference map's image in each crossing edge lies in that edge's range, so the rank cost is at most the sum of crossing ranks.

### Heawood · the failed optimum and a certificate against every replacement

Label the two shores by the nonzero binary triples in increasing order, offsetting the second shore by seven, with vertex IDs starting at zero. Orthogonal pairs are edges. The other 28 pairs are demands in lexicographic order. Masks below use bit v for vertex v. The probe reconstructs the 336 automorphisms from change of basis and duality, and 146 orbits by first mask. We can average every valid inequality over these automorphisms. This averaging of inequalities never requires one symmetric code.

The `POINT` array is the rational reconstruction of the 14B program's optimum, in units 1/256 with entry zero reserved for B. The probe checks the original 6,074 distinct rows exactly, including the additional disjoint pair 903,7224, and checks all disjoint common-demand rows. The probe also checks the matching 14-row upper certificate from 14B §1C against that same pool. Three independent failures are visible.

* For masks 455 and 9091 the two views share 26 forced demands. Their mutual information is 1842/256, short of 1872/256. The sets overlap. The old disjoint pool missed this.
* For A,B',C,D = 1,14,1792,2048, the Ingleton left term I(A,B') is 260/256. The sum of the two conditional terms and I(C,D) is (10+129+112)/256. The violation is **9/256**. Random sampling in 14B does not certify the inequality. This refutes that point, leaving other optima to check.
* Condition on vertex 0, mask 1. The residual x is 1488/256. Each of the 24 remaining demand endpoint pairs has conditional mutual information only 44/256. The sum falls short by **432/256**.

Here is the last test in its useful form. For each demand d = uv with both endpoints outside S choose its **own** subset R_d of S. Put

    J(R,u,v) = x(R) − x(R∪u) − x(R∪v) + x(R∪{u,v})
             = I(Tᵤ ; Tᵥ | T_R).
    x(S) ≤ Σ_{d=uv outside S} J(R_d,u,v).                         (D)

Indeed use conditional subadditivity of the remaining messages. Each H(X_d | T_S) is at most H(X_d | T_Rd), which is at most J because both views recover exactly this same coordinate. The rank proof uses intersections in the quotient by the conditioning span. This remains valid when one key opens many locks. It upper-bounds **joint residual** by a sum, never a sum of individual gains by the last packet size. Using different R_d exploits the fact that conditional mutual information itself need not be monotone.

**Exact replay of the strengthened bound.** The 47 rows in `DUAL` describe inequalities with left side at most zero. In every case the first integer is a positive multiplier.

| Recipe | Left side |
|---|---|
| 25 rows `s,R,u,v` | −J(R,u,v) |
| 18 rows `d,S,R₁,…` | x(S) minus the right side of (D), in the demand order above skipping endpoints in S |
| 3 rows `c,A,C` | x(A)+x(C)−x(A∪C)+(h−28)B, where h counts demands separated by both touched edge sets |
| 1 row `partition` | 112B − Σ x(P) − 12M for masks 138,273,1540,6208,8224 |

For the third recipe, each common demand is a function of each view. For the fourth, four three-vertex stars and one edge partition V with 12 crossing edges. Replace x by its component sum, identify orbit variables, and substitute x(∅)=28B. Integer addition leaves exactly

    168 (36900499 B − 9942840 M) ≤ 0.

This excludes **all** 9/32 lifts and a positive interval below them. The search used the component variables, conditional mutual information and successive choices of small J for each remaining pair. The replay requires only the listed integer rows. It certifies an upper bound without asserting an optimizer for the full strengthened cone. The result is a consequence of joint Shannon information with endpoint recovery, component replay and the partition price. No independent cohomological inequality entered.

## 4. Tutte–Coxeter · using the overlaps twice

Use the fifteen duads of six symbols in lexicographic order and the fifteen perfect matchings in lexicographic order of duad indices. Incidence gives 45 edges, ordered first by matching then by duad. Demands are intersecting duad pairs and disjoint matching pairs. The probe generates the ten cuts by choosing six duads and taking the majority side on matchings, keeping 9-edge, 72-demand cuts. Each physical edge belongs to exactly two cuts. Any two cuts meet in exactly one edge eᵢⱼ.

Let Yᵢ be a cut transcript and Fᵢ its 72 separated messages. Among the 210 four-subsets Q of cuts there are 30 for which the union of the Fᵢ misses four messages. Those missing sets partition the 120 demands. Fix such a Q. Let Z consist of the other 116 messages and let K consist of the six pair-intersection transcripts of Q. Write Aᵢ = K ∩ Yᵢ for the corresponding triple of slots. Intersections here are by physical identity.

Three finite facts, all checked from the board in `tutte()`, supply the proof.

1. From each of the four missing pairs choose one endpoint. Its three incident edges together with the other three stars give twelve distinct edges in the four Yᵢ outside K. Thus the four charts recover all four missing messages too. Already 4B ≤ 4(9M−72B) yields **9/73**.
2. Among the sixteen endpoint choices, exactly two have the following property. Each chart gets three of the twelve edges, forming the internal triple of this chart for some special four-subset. Over all 60 choices the resulting chart/triple multiset is exactly twice the 120 internal chart/triple incidences.
3. Given Z, **any two** Yᵢ,Yⱼ of Q recover all of K. Only one edge of K is missing. Delete the two cuts. The component containing that edge contains no endpoint of the four free demands. Replay it by §3. This is checked for all 180 pairs with their respective conditioning sets.

For instance Q = {0,1,2,3} misses (1,5),(2,6),(3,7),(4,8). The two choices are the first endpoints and the second endpoints. Define uniform averages over the 30 Q and their four members,

    r = mean H(Yᵢ | Fᵢ) ≤ 9M − 72B,
    L = mean H(Aᵢ | Fᵢ),       κ = mean_Q H(K | Z).

Endpoint choices in fact 2 recover 4B given Z. Conditional subadditivity and weakening Z to Fᵢ on each triple give **L ≥ B**. Likewise w, the average H(eᵢⱼ | Fᵢ) over ordered pairs inside Q, satisfies 3w ≥ L.

Reveal the internal edges first. Each chart already knows its own Aᵢ, so

    4B − κ = mean H((Yᵢ)_{i∈Q} | Z,K) ≤ 4(r − L).

Next reveal an ordered pair, j before i. The second chart already shares eᵢⱼ. Its conditional cost given Z,Yⱼ is at most H(Yᵢ | Fᵢ) − H(eᵢⱼ | Fᵢ). By fact 3 and conditional subadditivity on each pair and its complementary pair,

    2r − w ≥ mean H(Yᵢ,Yⱼ | Z) ≥ κ + (4B − κ)/2.

Adding r ≥ B + L − κ/4 and r ≥ B + L/6 + κ/4 gives r ≥ B + 7L/12 ≥ 19B/12. Therefore **883B ≤ 108M**. This strictly improves the 11/89 comparison. It rules out a lift *at* that number irrespective of primal feasibility in a smaller LP. Here the improvement comes from identifying an actual common transcript and replaying a component. The price after that step is Shannon.

## 5. A rate loss invisible to field-independent linear rank inequalities

This is a separate acyclic test of the single-realization requirement. It uses the Fano/non-Fano characteristic mechanism. I make no novelty claim for that mechanism. Its point here is to distinguish an actual rate obstruction from a gauge decoration. These are **repeated-demand DAGs**. No conversion to undirected multiple unicast is implicit.

### Physical network and cut relations

Make two independent copies F and N of a three-source network. Each source a,b,c has its own M-slot gateway to a splitter. Each intermediate U,V,W,S has a computation node with the specified parents, one M-slot bottleneck to a splitter, then separate M-slot arcs to each consumer. Every stated receiver has exactly the indicated observations. Side information also travels on splitter arcs. There are no other links. We can give consumers the full parent bottlenecks for the converse, and copy them on all requested arcs for the construction. Incoming cuts taken just before the splitters share the actual bottlenecks. The source gateway gives rate at most one.

| Rule | Common to F and N | F only | N only |
|---|---|---|---|
| Parents | U(a,b), V(a,c), S(a,b,c) | W(U,V) | W(b,c) |
| Receiver observations → demand | (S,W) → a, (S,V) → b, (S,U) → c | (W,c) → b, (U,a) → b, (V,a) → c | (U,V,W) → (a,b,c) |

The last triple request may be three receivers with the same observations. The two boards can share a terminal that consumes both corresponding observations and demands both outputs. There is no feedback or cross-encoding. Conditioning on the independent other inputs removes any help from that terminal sharing. The mathematical coupling here is precisely the requirement to use a common linear field.

At unit rate set U=a+b, V=a+c, W=b+c, S=a+b+c. In F the W encoder adds U and V in characteristic two. In N the final receiver uses U+V−W=2a and then recovers b,c in odd characteristic. The common decoders subtract a pair from S.

### Robust loop calculation

Use row spaces of linear forms on the independent source blocks A,B₀,C of dimension B each. An expression such as U+V denotes sum of their row spaces. Let t = M−B ≥ 0. A decoding D ⊆ S+P gives a linear lift d ↦ s(d) ∈ S with s(d)−d ∈ P by choosing decompositions on a basis. This need not be a unique decoder.

**N over characteristic two.** Each of the three common decodings gives a B-dimensional subspace of S projecting isomorphically to its own source, since the other input has no such coordinate. Their intersection L has dimension at least B−2t by codimension in S. For every (a,b,c) ∈ L, the three restrictions

    (a,b,0) ∈ U,       (a,0,c) ∈ V,       (0,b,c) ∈ W

must coexist. They sum to zero in characteristic two. The induced map from L into the kernel of addition on the external direct sum U ⊕ V ⊕ W is injective. Therefore

    3B ≤ dim(U+V+W) ≤ 3M − dim L,       B ≤ 5t.

At M = B all three projections of L are isomorphisms and their pair restrictions span U,V,W. The homogeneous changes leaving those pair sums unchanged obey Δb=−Δa, Δc=−Δb, Δa=−Δc in the bases induced by L. The product around the triangle is −I. In characteristic two every change returns and these changes are invisible to the final receiver at full rate. The row-space calculation quantifies the deficit when the three lifted spaces need only overlap partially.

**F in any other characteristic.** The receiver (W,c) → b yields a B-space W₀ ⊆ W ∩ (B₀+C) projecting isomorphically to B₀. Lift a from S,W. Restrict the a-domain to the kernel of the W correction modulo W₀, losing at most t dimensions. Its image in S still projects injectively onto that restricted a-domain. Intersect with the B-dimensional lifts in S for b and c from the common decoders. Each costs at most t further dimensions. Thus dim L ≥ B−3t, and the three restrictions above hold with the last one in W₀. Since W ⊆ U+V, adding the first two and subtracting the last gives (2a,0,0) ∈ U+V. But

    (U+V) ∩ A = (U ∩ A) + (V ∩ A).

Indeed only U has a b coordinate and only V a c coordinate. The last two side receivers in F force U to project onto B₀ and V onto C. Hence both intersections on the right have dimension at most t. Invertibility of 2 and injectivity of the a-projection now give B−3t ≤ 2t.

Either characteristic forces **6B ≤ 5M** on the two boards together. This discrepancy is invariant under every invertible local basis change. It is the sign accumulated in reconciling the three pair restrictions of one S vector. All gates already have a topological order. No argument about late or early arrival is needed.

### Matching construction and scalar optimum

Take characteristic two, B=5, M=6. Run five ordinary copies on F. For N use the ordinary sums on coordinates 1,2,3. Append three entries to each bottleneck as follows.

| Bottleneck | Entries 4,5,6 |
|---|---|
| S | a₄+b₄, a₅+c₄, b₅+c₅ |
| U | a₅, b₅, a₁ |
| V | a₄, c₅, a₂ |
| W | b₄, c₄, b₃ |

Each common receiver uses the side entries to subtract the unwanted terms in its two sums. The triple receiver gets all six special coordinates and one individual anchor for each ordinary triangle. The probe checks every local span and decoding. This proves **5/6**, including arbitrary vector block lengths in the converse.

Now take the scalar rank table of F over the binary field and the scalar rank table of N over the ternary field. Extend both by loops (zero columns) on the other component and add them. This gives a single rate-one polymatroid satisfying all the network independences, functional dependencies, capacity and decoder constraints. Each homogeneous linear inequality valid for linear ranks over **every** field holds separately on the two summands, hence on their sum. This covers Ingleton, Kinser and the universal linear rank inequalities of Dougherty–Freiling–Zeger, including substitutions by spans of groups. Shannon and the usual homogeneous entropic inequalities pass too. The sum is in the closed entropic cone by independent block repetition with matched logarithmic normalizations. One-source gateway cuts cap the relaxation at one. The example defeats even adding all those universal rows. It does not defeat characteristic-specific tests or a requirement of actual representability.

For unrestricted nonlinear block coding, use binary words directly on F and inject B-bit words into ternary strings of length ceil(B/log₂3) on N. Each link on N can pack that many trits in B+2 bits, so the joint supremum is one. This shows exactly what the common-field obstruction buys. Time-order and nonlinear separations remain open here.

## 6. Adversarial audit and disposition

* **Real coding gain.** The self-contained probe regenerates the causal order-9 projective plane instance used in 10C §1A. The deleted indices and order are embedded. Arithmetic uses F₃[θ]/(θ²+1), normalized triples and homogeneous quartics with cubed parameters on the line shore. At each vertex it derives the interpolation matrix from the five available inputs and applies it to all 157 basis columns. All demanded rows are the correct unit vectors. All 735 physical arcs are evaluated exactly once in a common order. Every demand has undirected distance five by BFS. Unit throughput versus flow at most 735/(5·157)=147/157 is a genuine gap. Restricting this matrix and order gives a simultaneous lift for every perturbation on every chart. This is different from 12B's 166-demand, 744-edge nondeterministic calibration. The restriction argument accepts any genuine linear execution, including the corpus's other gaps.
* **Butterfly and pads.** The two side arcs deliver opposite inputs to the two sinks. The shared neck sends a single XOR and both inversions succeed. For eight independent bits, the seven relative parities leave 128 antipodal two-point fibers. The remaining bit resolves all eight coordinates. Formula (D) uses a sum as an upper bound on the joint uncertainty. Charging the last bit eight times in a capacity lower bound would reverse the useful direction.
* **Track 85 five-cycle.** The probe takes the six-bit broadcast matrix and searches every binary mask for each of the fifteen targets after removing the two known rows. All decoders exist on the same columns. Requiring a seven-bit broadcast or a private decoder coordinate would fail this control.
* **Concentric shells.** Take a length-four path with one source at the center end and a destination beyond all three nested separators. The edge boundaries of the first three prefixes have disjoint slot sets, each carrying the same bit. The physical overlap graph has no loop. Adding the common named coordinate gives identity transitions and joint entropy one. More generally, two shells decoding the same set have mutual information at least its joint entropy even when disjoint. Common-demand accounting already handles this case. The 14B cographic shortcut of reconnecting a cut with demand edges would break the physical separation test used here.
* **Petersen and K₂,₃.** The probe groups Track 85's 78 Petersen paths by vertex sequence and recomputes all loads at (26,16). Serialize the paths to get a causal lift. For the four intra-part demands on K₂,₃, split the center pair evenly over leaves and the three leaf pairs evenly over centers at (6,8). All six loads are eight. The two-shore argument below gives 2·4B ≤ 6M. The 11/13 Track 76 relaxed example therefore has no lift and needs no new obstruction.

For clarity on the last calculation, within one shore merge the singleton views one by one. Each merge earns B for every demand from the newly added vertex to an earlier vertex on that shore. These independent demands are common functions of the two views. Each shore covers all edges, so the notation of §3 specializes here to a total singleton lower bound 2H+4B. The partition upper bound is H+6M and H=4B. The same accounting **does not** charge two independent copies of a decoded message.

### Ledger at exit

| Item | Movement |
|---|---|
| 1. Upstream | Unchanged on both named cages. The trace reduction preserves LinearND feasibility. The characteristic experiment is explicitly additional, with repeated requests and one field. |
| 2. Contract | Strengthened. Require actual common named perturbations and joint order. For prices, project through component replay and conditional recovery of each named coordinate. Distinguish exact pair data from permission to reselect a realizer per pair. |
| 3. Composed budget | Improved on Heawood and Tutte with the same shared slot costs. Both improvements reduce to Shannon plus network structure. A genuine 1 to 5/6 separation from field-independent scalar tests survives only for the stated linear DAG contract here. No new unrestricted Li–Li, ProductLiLi, expander scaling or circuit-size implication. |
| 4. Adversaries | Unchanged. Genuine runs and repeated keys pass. Twisted and order-inconsistent patches fail. An explicit old optimum is counterfeit on Heawood, and the certificate excludes the entire old rate. Tutte's old certificate value is excluded without promoting it to a proven LP optimum. |

**Kill** a rate claim based solely on decorating one optimal scalar point with bad gains. **Escalate** the two exact cage certificates for independent review. **Mutate** the relational bet into the search for restrictions that *every* realization of the optimal face must obey. The outstanding stronger question is a same-board undirected advantage over the full joint Shannon model, or an irreducible time-order obstruction after projection. None of these computations establishes either.

### Reproduction and sources

Run from this directory with a standard Python 3.10+ interpreter.

```sh
nice -n 10 taskset -c 6 python3 -W error -B probe_leap16c.py
```

The [probe](probe_leap16c.py) uses only the standard library. It checks finite geometry, exact arithmetic, paths and encoder spans. The general arguments and model reductions above are mathematical arguments, without machine formalization. Inputs and comparisons come from the mission's archaeology note §§1–3,5, 12B §2 and step 111, 14B §1C and its probe, 9C step 7, [10C §1A](../alien_hunter_10c/OCT2026_FORENSICS_10C.md), [Track 76](../../frontier_tracks/track76_alien9b9a10a_highgirth_subwraparound_matus_vgrn/BRIEF.md), [Track 77](../../frontier_tracks/track77_alien10c10b_oct2026_ceilings_and_productlili/BRIEF.md) and [Track 85 §§1–3](../../frontier_tracks/track85_alien11a12b_cluster_vgrn_crofton_matus_kinser/PROOF_DRAFT.md). Numerical comparisons refer to those specific models.
