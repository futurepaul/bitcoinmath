module

public import B2FourNFloor.Defs
public import B2FourNFloor.CircuitCore
public import B2FourNFloor.FairState
public import B2FourNFloor.FairPrimitives
public import B2FourNFloor.Normalization
public import B2FourNFloor.DemenkovKulikov
public import B2FourNFloor.FourNMinus8d
public import B2FourNFloor.ExistenceAndWalsh
public import B2FourNFloor.FiniteFieldAlgebra
public import B2FourNFloor.ExplicitBSK
public import B2FourNFloor.FarkasBarrier

/-!
# `B2FourNFloor` — Root Library Module

Re-exports the complete standalone Lean 4 formalization of:
* `B2FourNFloor.Defs`: Core public definitions shared verbatim with `Challenge.lean`.
* `B2FourNFloor.CircuitCore`: 16-gate `B_2` classification, acyclic suffixes, and the
  Constant-Wire Collision Lemma (`simplifyAcyc_collision`).
* `B2FourNFloor.FairState`: Undirected fair semi-circuits, weight-`≤ 3` invertible affine
  systems, exact subspace extraction, and faithful `B2Circuit` embedding.
* `B2FourNFloor.FairPrimitives`: Core simplification, affine exchange (`AR`), and disjoint
  pairing (`PC`/`PF`) transformations.
* `B2FourNFloor.Normalization`: Multi-constant substitution, collision wrapper, well-founded
  normalization, and head-AR promotion.
* `B2FourNFloor.DemenkovKulikov`: Demenkov–Kulikov `3n - 4d` full-`B_2` lower bound.
* `B2FourNFloor.FourNMinus8d`: Tightened LP-optimal `4n - 8d` and Mishra–Santhanam `4n - 10d`
  full-`B_2` lower bounds.
* `B2FourNFloor.ExistenceAndWalsh`: Probabilistic `4n - O(log n)` existence, Walsh–Hadamard
  Parseval barrier, and explicit Inner Product `IP_k` bound.
* `B2FourNFloor.FiniteFieldAlgebra`: Linear Cauchy–Davenport over prime-degree extensions of
  `𝔽_2`, characteristic-2 Moore determinant kernel, monotone tail-dominance, and `W`-fold
  discrete derivative.
* `B2FourNFloor.ExplicitBSK`: Computable bit-vector Ben-Sasson–Kopparty `4N - O(N^{4/5})`
  affine disperser variant (`bskFnBits`), concrete milestones (`> 2N`, `> 3N`, `> 3.125N`, `> 3.5N`),
  prime-degree Rabin irreducibility criterion, explicit `4N - 2^{15} N^{4/5}` deficit, and asymptotic `(4 - 1/K)N` theorem.
* `B2FourNFloor.FarkasBarrier`: Exact universal `c`-invariant Beyond-`4n` Farkas barrier,
  pure-`AND`-chain triplet `5n`/`6n` vs. full-`B_2` `4n` dichotomy, and extended local potential
  double-lock.
-/
