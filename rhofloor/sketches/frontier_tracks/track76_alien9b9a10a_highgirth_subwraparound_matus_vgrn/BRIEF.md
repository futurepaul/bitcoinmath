# Track 76 · Linear network coding and information inequalities

The umbrella theorem is `RhoFloor.Track76.track76_master_capstone`. It collects 157 results without dropping their hypotheses. [Proof map](PROOF_DRAFT.md) · [Reproduction and audit](TRACK76_LEAN_STATUS.md)

## Latency and shared capacity

Let `G : Geometry V I g`, `C : Code G P F B T` and `H : C.Budget c M`. The vertex, demand, scalar transmission and undirected edge types are finite. The field is arbitrary. The distance labels start at zero exactly at their source, change by one across edges and have descending predecessors. Punctured labels start at zero away from the deleted vertex and increase by at most one on each surviving step. The girth certificate lower-bounds the length of two approaches through distinct last neighbors, one shortest and one avoiding the destination until its last step. This is a local distance-based presentation of the graph hypotheses. The proof uses those certificates directly.

Each of the k demands carries B coordinates. Both directions over the **entire** execution share M c(e) scalar slots on edge e. The integer inequalities allow zero budgets. Rate statements below use B, M, k ≥ 1 and R = B/M. In particular, at M = 1 the first bound is B d k ≤ ∑ c(e).

All three latency theorems take `(_hd : 2 ≤ d)` and `(len : ∀ i, G.dist i (G.dst i) = d)`.

| Lean theorem | Remaining hypotheses | Upper bound for R d k |
|---|---|---|
| `Code.shortest_path` | `(hg : 2*d ≤ g)` and `(stop : T ≤ d)` | ∑ c(e) |
| `Code.parity_protected` | `(hg : 2*d ≤ g)`, `(stop : T ≤ d+1)`, `(side : OneSide G)` | ∑ c(e) |
| `Code.sub_wraparound` | `(ht : d ≤ T)`, `(hg : 2*d + 2*((T-d)/2) + 2 ≤ g)`, `(side : OneSide G)` | (⌊(T−d)/2⌋+1) ∑ c(e) |

`OneSide G` means `∀ i i' v, G.dist i v % 2 = G.dist i' v % 2`. For mixed traffic a transmission may carry two successive projected hops. The six-vertex butterfly demonstrates this collision. It does not violate the numerical rate bound. The selector example distinguishes zero of sixteen one-bit summaries from eight of eight linear functions.

| Unit graph | Certified application | Flow and cut |
|---|---|---|
| Heawood | g = 6, d = 3, 28 nonflags, 21 edges, one side, T ≤ 4 | R ≤ 1/4 = flow < 1/3 = cut |
| Tutte–Coxeter | g = 8, d = 4, 120 opposite pairs, 45 edges, `(time : T ≤ 4 ∨ T ≤ 5 ∧ C.Separate 1)` | R ≤ 3/32 = flow < 1/10 ≤ cut |
| Tutte–Coxeter, one side | Same distances and budget, 60 opposite pairs, `OneSide G`, T ≤ 5 | R ≤ 3/16 |

**Five-round qualification.** The full Tutte–Coxeter instance has 60 pairs in each part. Its fifth-round conclusion requires `C.Separate 1`, meaning nonzero projected uses of the same scalar in the one-round windows have the same hop parity. Unrestricted mixed T = 5 remains open here. The finite incidence, geodesic and spectral certificates are separate from the abstract coding theorems. The spectral proof uses self-adjoint centered incidence, A³ = 4A, and a unit +2 eigenvector for equality. For real q ≥ 2, the projective-plane comparison is (q+1)/(3q²) < 1/(q+√q), with 2·10/243 < 1/12 at q = 9. Existence of a plane for arbitrary q is not claimed.

## Linear maps, cuts and reversal

* A symmetric, separating bicharacter on a finite abelian group gives all translations using two copies of a scalar linear circuit for its transform. Inversion requires `(hn : (card I : F) ≠ 0)`. Walsh uses `(h : (2:F) ≠ 0)`. The cyclic specialization uses positive n and a primitive nth root. The reduction ends at a common acyclic topology.
* Strictly lower triangular internal transfer, identity terminal transfer and edge-local coefficients imply every directed cut by principal minors. The explicit acyclic K₂,₃ passes every cut and has a twisted determinant −1. No choice of its linear gate coefficients gives identity.
* **Mixer correction.** For k ≥ 2 the specified symmetric reversal routes exactly one unit with bridge, bypass and mixer loads 1, 1/k and (k−1)/k. The unrestricted optimum is 1 for k = 2 and **1+1/k for k ≥ 3**. Three distinct indices provide an extra path through unused bypass capacity. The matching cut separates all sources, a and all mixers from b and all sinks.
* In the cascade, the local mass recurrence gives 2(1−(3/4)ᴸ), above 1 for L ≥ 3 and tending to 2. Square-by-square global routing achieves one with zero shared mixer load. Lean checks the recurrence, stage identities, segment counts and implication from the cut budget. Python constructs the full paths and cuts for L = 1…32.
* Petersen with demands (2,5), (1,3), (7,8) has flow 13/8 and cut 5/3. The primal, edge prices, three potentials and cut enumeration are exact.

## Nondeterministic acceptance and entropy

The universal splice works for local accepting states over any alphabet. The counting inequality uses finite alphabets with `(hq : 1 < card Q)`. Linear codes over any field use a linear section of the source projection. With finite vertices, edge slots and finite-dimensional local state spaces, ∑ dim Uᵥ ≤ dim W + |E| where E counts scalar slots. For finite demand and edge slots the doubled bound requires `(supply : ∀ e, side (G.l e) ≠ side (G.r e))`, `(intra : ∀ i, side (G.s i) = side (G.t i))` and `(sep : ∀ i, G.s i ≠ G.t i)`. It gives 2Bk ≤ M ∑ c(e). The all-intra-part rates on K₂,₃, K₃,₃ minus one edge and K₃,₃ are 3/4, 2/3 and 3/4. The explicit K₂,₃ Shannon and cut-Markov vector has rate 11/13 and vertex excess 92/13 > 6.

For nonnegative real capacities and rate-scaled demands, bidirectional cut splitting is equivalent to every undirected cut inequality. The cone minimum requires an attaining generator with positive demand. Leaf padding leaves a closed cycle's length unchanged. Uniform positive private subdivision preserves g/b for b > 0.

The Matúš theorem assumes `C : Matus.Copies h`, including a normalized monotone submodular class of five-variable extensions, the common four-variable marginal, initialization Z = C and the two copy operations. It proves the entire family, including s = 0. For each integer s ≥ 1 separately, the Vamós upper bounds use `Vamos h R 3` or `Vamos h R (6*R-3)` and `0 ≤ value h s`. Matching polymatroids obey all singleton orders at that s. The symmetric optimum (6s²+21s+6)/(6s²+22s+6) is smallest at 33/34 and tends to 1. The asymmetric optimum (9s+6)/(10s+6) decreases to 9/10. These are individual inequality optima, distinct from optimization with every earlier inequality imposed too.

For the three matching demands on K₃,₃ minus one edge, the nine-term directional dual assumes `Poly h`, the entropy closure `∀ m, h m = h (close m)`, the two source equalities `h 4 = R` and `h 7 = 3 * R`, and the three capacity budgets. It gives 8/7 = flow < 6/5 = progressive separation < 4/3 = cut. For the specified balanced Fano orientation, the fourteen progressive inequalities and 21 shared edge budgets give 9/28 < 1/3. These are certificate results. The copy lemma and operational validity of the entropy and progressive-separation rules are hypotheses.
