module

public import RhoFloor.RankEmbeddingLinearCapacity
public import Mathlib.Combinatorics.Configuration
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Rank-metric duality and the projective planes of every order

The exact linear network-coding capacity of the point-line incidence
graph of the Desarguesian projective plane of every prime-power order,
extending the three fixed cages of `RankEmbeddingLinearCapacity` to
an infinite family.

## What is proved

* `rank_duality`: for every linear code and every labelling of the
  vertices by endomorphisms of a finite-dimensional space, the ranks of
  the label differences over the demands sum to at most the ranks of the
  label differences over the supply slots. Taking injective differences
  on demands recovers the embedding bound of the earlier file
  (`rank_embedding_lin`).
* `projCert`, `cubicCert`, `pgCert`: an explicit certificate for the plane
  over every finite field `F`. A point is labelled by a rank-one
  projector and a line by a rank-two projector of a free module of rank
  three over `K ⊗ E`, with `E` the cubic extension of `F`. The labels
  differ by rank `3` on flags and are `9`-dimensional and injective on
  antiflags.
* `plane_routing`: geodesic routing in every finite projective plane of
  order `q`, Desarguesian or not, sends `q + 1` symbols per antiflag
  through `3 q²` slots per flag.
* `pg_capacity_char`, `pg_capacity`: for every finite field `F` of order
  `q` and every field `K` of the characteristic of `F`, containing `F` or
  not, the capacity of the antiflag demand pattern is exactly
  `(q + 1) / (3 q²)`: the bound `3 q² B ≤ (q + 1) M` holds for every
  linear code over `K`, and `(B, M) = (q + 1, 3 q²)` is attained.
* `tableCert`, `pg4_capacity`: the plane of order four, in its cyclic
  presentation on the residues modulo `21`, has capacity exactly `5 / 48`
  over every field of characteristic seven. The labels are `3 × 3`
  matrices modulo `7` obtained from a realisation of the plane by points
  and planes of a projective three-space, checked by the kernel.
* `PlaneCert.dist_le`, `pg_distance_bound`: the labels dominate the graph
  metric, so every demand pattern on the plane obeys the distance bound:
  the distances of the demands sum to at most the number of slots.
* `rank_duality_box`, `rank_embedding_box`, `pg_box_capacity`: the bound
  composes over Cartesian products of networks, and the capacity
  `(q + 1) / (3 q²)` is unchanged when copies of the plane are joined by
  arbitrary extra links.

## Scope

* Codes are linear in the sense of `Track76.Ports.LinearND`. Nothing here
  bounds a nonlinear code.
* In the infinite family the coefficient field `K` must have the
  characteristic of the plane. Across characteristics, the earlier file
  settles orders two and three for every field, and this file settles
  order four in characteristic seven only. Order four in every other
  characteristic except two, and all larger orders in every
  characteristic but their own, remain open.
* The cyclic plane on the residues modulo `21` is the plane over the
  field with four elements, by the classical uniqueness of the plane of
  order four. That identification is not proved here: the theorems for
  order four in characteristic seven are stated for the cyclic plane, and
  those of the infinite family for the plane over a field.
* The upper bounds need the plane to be Desarguesian. Only the routing
  half is proved for arbitrary finite projective planes.
* Generalized quadrangles and other families are not treated.
* No statement about `ProductLiLi`, causal nonlinear protocols or circuit
  size is proved or implied.
-/

@[expose] public section
noncomputable section
namespace RhoFloor.LinearNetworkCapacity
open Track76 Fintype Module LinearMap

section Duality
variable {V I E K : Type} {G : Ports V I E} {A : V → Type}
  [Field K] [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]

/-- **Rank-metric weak duality.** Label every vertex by an endomorphism of
a finite-dimensional space. For every linear code, the ranks of the label
differences across the demands sum to at most the ranks of the label
differences across the supply slots. -/
theorem rank_duality [Fintype I] [Fintype E] (C : G.LinearND A K) {T : Type}
    [AddCommGroup T] [Module K T] [Module.Finite K T] (Θ : V → T →ₗ[K] T) :
    ∑ d, finrank K (range (Θ (G.s d) - Θ (G.t d))) ≤
      ∑ e, finrank K (range (Θ (G.l e) - Θ (G.r e))) := by
  classical
  let c : E → I → K := fun e d => wire C e fun j => if d = j then 1 else 0
  let ω : E → (I → T) →ₗ[K] T := fun e => ∑ d, c e d • proj d
  let Ψ : (I → T) →ₗ[K] (∀ e, range (Θ (G.l e) - Θ (G.r e))) :=
    LinearMap.pi fun e => (Θ (G.l e) - Θ (G.r e)).rangeRestrict ∘ₗ ω e
  let D : (I → T) →ₗ[K] (∀ d, range (Θ (G.s d) - Θ (G.t d))) :=
    LinearMap.pi fun d => (Θ (G.s d) - Θ (G.t d)).rangeRestrict ∘ₗ proj d
  have hD : range D = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    choose z hz using fun d => LinearMap.mem_range.mp (y d).2
    exact ⟨z, funext fun d => Subtype.ext (hz d)⟩
  have hk : ker Ψ ≤ ker D := by
    intro Z hZ
    have hz (e : E) : (Θ (G.l e) - Θ (G.r e)) (ω e Z) = 0 :=
      congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hZ) e)
    have rd (x : I → K) (d : I) : C.dst d (C.lift x (G.t d)) = x d :=
      (C.sound _ (C.matchEdge x) d).symm.trans (C.read x d)
    rw [LinearMap.mem_ker]
    funext d
    refine Subtype.ext ((Module.forall_dual_apply_eq_zero_iff K _).mp fun φ => ?_)
    have m (e : E) : C.lval e (C.lift (fun i => φ (Θ (G.l e) (Z i))) (G.l e)) =
        C.rval e (C.lift (fun i => φ (Θ (G.r e) (Z i))) (G.r e)) := by
      rw [← C.matchEdge]
      have h1 := pi_apply_eq_sum_univ (wire C e) fun i => φ (Θ (G.l e) (Z i))
      have h2 := pi_apply_eq_sum_univ (wire C e) fun i => φ (Θ (G.r e) (Z i))
      have hω : ω e Z = ∑ i, c e i • Z i := by simp [ω]
      have h3 : ∑ i, c e i * (φ (Θ (G.l e) (Z i)) - φ (Θ (G.r e) (Z i))) = 0 := by
        have h := congrArg φ (hz e)
        rw [hω] at h
        simpa [map_sum, map_smul, map_sub, LinearMap.sub_apply, smul_eq_mul] using h
      change wire C e _ = wire C e _
      rw [h1, h2, ← sub_eq_zero, ← Finset.sum_sub_distrib]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h3
      simp only [smul_eq_mul, c]
      ring
    have h := C.sound (fun v => C.lift (fun i => φ (Θ v (Z i))) v) m d
    rw [C.read, rd, ← sub_eq_zero, ← map_sub, ← LinearMap.sub_apply] at h
    exact h
  have e1 := Ψ.finrank_range_add_finrank_ker
  have e2 := D.finrank_range_add_finrank_ker
  have e3 : finrank K (ker Ψ) ≤ finrank K (ker D) := Submodule.finrank_mono hk
  have e4 : finrank K (range Ψ) ≤ finrank K (∀ e, range (Θ (G.l e) - Θ (G.r e))) :=
    (range Ψ).finrank_le
  rw [hD, finrank_top, finrank_pi_fintype] at e2
  rw [finrank_pi_fintype] at e4
  omega

/-- The form used for exact capacities: every demand difference injective
and every supply difference of rank at most `r`. -/
theorem rank_embedding_lin [Fintype I] [Fintype E] (C : G.LinearND A K) {T : Type}
    [AddCommGroup T] [Module K T] [Module.Finite K T] (Θ : V → T →ₗ[K] T) (r : ℕ)
    (edge : ∀ e, finrank K (range (Θ (G.l e) - Θ (G.r e))) ≤ r)
    (dem : ∀ d, Function.Injective (Θ (G.s d) - Θ (G.t d))) :
    finrank K T * card I ≤ r * card E :=
  calc finrank K T * card I
      = ∑ d, finrank K (range (Θ (G.s d) - Θ (G.t d))) := by
        rw [Finset.sum_congr rfl fun d _ => LinearMap.finrank_range_of_inj (dem d)]
        simp [mul_comm]
    _ ≤ ∑ e, finrank K (range (Θ (G.l e) - Θ (G.r e))) := rank_duality C Θ
    _ ≤ ∑ _e : E, r := Finset.sum_le_sum fun e _ => edge e
    _ = r * card E := by simp [mul_comm]

end Duality

section Projectors
open Matrix
variable {R : Type} [CommRing R]

/-- Cramer's rule in dimension three, in dot and cross products. -/
theorem cramer_three (u a x y v : Fin 3 → R) (i : Fin 3) :
    (u ⬝ᵥ x * a ⬝ᵥ y - a ⬝ᵥ x * u ⬝ᵥ y) * v i =
      (u ⬝ᵥ v * a ⬝ᵥ y - a ⬝ᵥ v * u ⬝ᵥ y) * x i +
      (a ⬝ᵥ v * u ⬝ᵥ x - u ⬝ᵥ v * a ⬝ᵥ x) * y i +
      (x ⨯₃ y) ⬝ᵥ v * (u ⨯₃ a) i := by
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

/-- The rank-one map `v ↦ (u · v) x`. -/
def outer (x u : Fin 3 → R) : (Fin 3 → R) →ₗ[R] (Fin 3 → R) where
  toFun v := (u ⬝ᵥ v) • x
  map_add' v w := by rw [dotProduct_add, add_smul]
  map_smul' c v := by rw [dotProduct_smul, smul_assoc, RingHom.id_apply]

/-- The projector onto the line of `x` along the plane of `u`. -/
def pointMap (x u : Fin 3 → R) : (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  Ring.inverse (u ⬝ᵥ x) • outer x u

/-- The projector onto the plane of `a` along the line of `y`. -/
def lineMap (a y : Fin 3 → R) : (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  LinearMap.id - Ring.inverse (a ⬝ᵥ y) • outer y a

/-- On a flag the two projectors differ by a map into one line. -/
theorem flag_line {x u a y : Fin 3 → R} (hx : IsUnit (u ⬝ᵥ x)) (hy : IsUnit (a ⬝ᵥ y))
    (hax : a ⬝ᵥ x = 0) (huy : u ⬝ᵥ y = 0) (v : Fin 3 → R) :
    (pointMap x u - lineMap a y) v =
      (-(Ring.inverse (u ⬝ᵥ x) * Ring.inverse (a ⬝ᵥ y) * (x ⨯₃ y) ⬝ᵥ v)) • (u ⨯₃ a) := by
  have ix := Ring.inverse_mul_cancel _ hx
  have iy := Ring.inverse_mul_cancel _ hy
  funext i
  have h := cramer_three u a x y v i
  rw [hax, huy] at h
  simp only [pointMap, lineMap, outer, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  linear_combination (-(Ring.inverse (u ⬝ᵥ x) * Ring.inverse (a ⬝ᵥ y))) * h +
    (v i * Ring.inverse (a ⬝ᵥ y) * a ⬝ᵥ y - Ring.inverse (a ⬝ᵥ y) * a ⬝ᵥ v * y i) * ix +
    (v i - Ring.inverse (u ⬝ᵥ x) * u ⬝ᵥ v * x i) * iy

/-- On an antiflag the two projectors differ by an injective map. -/
theorem antiflag_injective {x u a y : Fin 3 → R} (hx : IsUnit (u ⬝ᵥ x))
    (hy : IsUnit (a ⬝ᵥ y)) (hax : IsUnit (a ⬝ᵥ x)) (huy : IsUnit (u ⬝ᵥ y))
    (v : Fin 3 → R) (hv : (pointMap x u - lineMap a y) v = 0) : v = 0 := by
  have ix := Ring.inverse_mul_cancel _ hx
  have iy := Ring.inverse_mul_cancel _ hy
  have jx := Ring.inverse_mul_cancel _ hax
  have jy := Ring.inverse_mul_cancel _ huy
  have e : v = (Ring.inverse (u ⬝ᵥ x) * u ⬝ᵥ v) • x + (Ring.inverse (a ⬝ᵥ y) * a ⬝ᵥ v) • y := by
    funext i
    have h := congrFun hv i
    simp only [pointMap, lineMap, outer, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -h
  have e1 := congrArg (u ⬝ᵥ ·) e
  have e2 := congrArg (a ⬝ᵥ ·) e
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at e1 e2
  have hav : a ⬝ᵥ v = 0 := by
    linear_combination (-(a ⬝ᵥ y * Ring.inverse (u ⬝ᵥ y))) * e1 -
      (a ⬝ᵥ y * Ring.inverse (u ⬝ᵥ y) * u ⬝ᵥ v) * ix -
      (a ⬝ᵥ v * Ring.inverse (u ⬝ᵥ y) * u ⬝ᵥ y) * iy - a ⬝ᵥ v * jy
  have huv : u ⬝ᵥ v = 0 := by
    linear_combination (-(u ⬝ᵥ x * Ring.inverse (a ⬝ᵥ x))) * e2 -
      (u ⬝ᵥ x * Ring.inverse (a ⬝ᵥ x) * a ⬝ᵥ v) * iy -
      (u ⬝ᵥ v * Ring.inverse (a ⬝ᵥ x) * a ⬝ᵥ x) * ix - u ⬝ᵥ v * jx
  rw [e, hav, huv]
  simp

/-- The plane attached to a point by a line `w` and a point `σ` of the
ambient plane. -/
def polar (w σ x : Fin 3 → R) : Fin 3 → R := (w ⬝ᵥ x) • w + σ ⨯₃ x

/-- The point attached to a line by the same pair. -/
def pole (w σ a : Fin 3 → R) : Fin 3 → R := (σ ⬝ᵥ a) • σ + (w ⬝ᵥ σ) • (w ⨯₃ a)

theorem polar_dot (w σ x : Fin 3 → R) : polar w σ x ⬝ᵥ x = (w ⬝ᵥ x) ^ 2 := by
  simp [polar, dotProduct, Fin.sum_univ_three, cross_apply]
  ring

theorem dot_pole (w σ a : Fin 3 → R) : a ⬝ᵥ pole w σ a = (σ ⬝ᵥ a) ^ 2 := by
  simp [pole, dotProduct, Fin.sum_univ_three, cross_apply]
  ring

theorem polar_pole (w σ x a : Fin 3 → R) :
    polar w σ x ⬝ᵥ pole w σ a = (w ⬝ᵥ σ) ^ 2 * a ⬝ᵥ x := by
  simp [polar, pole, dotProduct, Fin.sum_univ_three, cross_apply]
  ring

end Projectors

section Incidence
open Matrix
variable (P L : Type) [Membership P L]

/-- Incident point-line pairs. -/
abbrev Flag := {f : P × L // f.1 ∈ f.2}

/-- Non-incident point-line pairs. -/
abbrev Anti := {f : P × L // f.1 ∉ f.2}

/-- The incidence graph of a point-line geometry. Every flag is a bundle
of supply slots indexed by `S`; every antiflag carries messages indexed
by `T` from its point to its line. -/
def incPorts (T S : Type) : Ports (P ⊕ L) (Anti P L × T) (Flag P L × S) where
  s i := .inl i.1.1.1
  t i := .inr i.1.1.2
  l e := .inl e.1.1.1
  r e := .inr e.1.1.2

/-- A rank-metric certificate of ratio one third: labels on points and
lines whose difference has rank at most `r` on flags and full rank `3 r`
on antiflags. -/
structure PlaneCert (K P L T : Type) [Field K] [Membership P L] [AddCommGroup T]
    [Module K T] where
  Θ : P ⊕ L → T →ₗ[K] T
  r : ℕ
  pos : 0 < r
  dim : finrank K T = 3 * r
  flag : ∀ p l, p ∈ l → finrank K (range (Θ (.inl p) - Θ (.inr l))) ≤ r
  anti : ∀ p l, p ∉ l → Function.Injective (Θ (.inl p) - Θ (.inr l))

variable {P L} {K R T S U : Type} [Field K] [CommRing R] [Algebra K R] [Module.Finite K R]
  [Nontrivial R] [AddCommGroup U] [Module K U] [Module.Finite K U]
  {A : P ⊕ L → Type} [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]

/-- A certificate bounds every linear code on the incidence graph:
`3 |antiflags| |T| ≤ |flags| |S|`. -/
theorem PlaneCert.bound [Finite P] [Finite L] [Finite T] [Finite S] (c : PlaneCert K P L U)
    (C : (incPorts P L T S).LinearND A K) :
    3 * (Nat.card (Anti P L) * Nat.card T) ≤ Nat.card (Flag P L) * Nat.card S := by
  have := Fintype.ofFinite (Anti P L × T)
  have := Fintype.ofFinite (Flag P L × S)
  have h := rank_embedding_lin C c.Θ c.r (fun e => c.flag _ _ e.1.2) (fun d => c.anti _ _ d.1.2)
  rw [c.dim, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod,
    Nat.card_prod, Nat.mul_comm 3, Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h c.pos

/-- **Projector labels.** Represent points by vectors `x` with planes `u`
off them, and lines by planes `a` with points `y` off them, over a finite
commutative `K`-algebra `R`. If both pairings vanish on flags and are
units on antiflags, the projectors form a certificate with `r = dim R`. -/
def projCert (x u : P → Fin 3 → R) (a y : L → Fin 3 → R)
    (hx : ∀ p, IsUnit (u p ⬝ᵥ x p)) (hy : ∀ l, IsUnit (a l ⬝ᵥ y l))
    (flag : ∀ p l, p ∈ l → a l ⬝ᵥ x p = 0 ∧ u p ⬝ᵥ y l = 0)
    (anti : ∀ p l, p ∉ l → IsUnit (a l ⬝ᵥ x p) ∧ IsUnit (u p ⬝ᵥ y l)) :
    PlaneCert K P L (Fin 3 → R) where
  Θ := Sum.elim (fun p => (pointMap (x p) (u p)).restrictScalars K)
    (fun l => (lineMap (a l) (y l)).restrictScalars K)
  r := finrank K R
  pos := (finrank_pos_iff_of_free (R := K) (M := R)).mpr inferInstance
  dim := by
    rw [finrank_pi_fintype]
    simp
  flag p l hpl := by
    let g : R →ₗ[K] (Fin 3 → R) :=
      (LinearMap.toSpanSingleton R (Fin 3 → R) (u p ⨯₃ a l)).restrictScalars K
    refine (Submodule.finrank_mono ?_).trans g.finrank_range_le
    rintro _ ⟨v, rfl⟩
    exact ⟨_, (flag_line (hx p) (hy l) (flag p l hpl).1 (flag p l hpl).2 v).symm⟩
  anti p l hpl := (injective_iff_map_eq_zero _).mpr fun v hv =>
    antiflag_injective (hx p) (hy l) (anti p l hpl).1 (anti p l hpl).2 v hv

end Incidence

section Desargues
open Matrix Projectivization Polynomial
open scoped LinearAlgebra.Projectivization TensorProduct

/-- The points, and equally the lines, of the plane over `F`. -/
abbrev PG (F : Type) [Field F] := ℙ F (Fin 3 → F)

variable {F K R : Type} [Field F] [Finite F] [Field K] [CommRing R] [Algebra K R]
  [Module.Finite K R] [Nontrivial R]

omit [Finite F] in
theorem mem_iff_rep (p l : PG F) : p ∈ l ↔ p.rep ⬝ᵥ l.rep = 0 := by
  conv_lhs => rw [← mk_rep p, ← mk_rep l]
  exact orthogonal_mk _ _

/-- A ring that receives `F` together with an element `ω` whose
`F`-combinations `c₀ + c₁ ω + c₂ ω²` are units supplies projector labels
for the plane over `F`: take the line `w = (1, ω, ω²)` and the point
`σ = (ω, ω², 1)`, neither of which meets the plane over `F`. -/
def cubicCert (ι : F →+* R) (ω : R)
    (hω : ∀ c : Fin 3 → F, c ≠ 0 → IsUnit (ι (c 0) + ι (c 1) * ω + ι (c 2) * ω ^ 2)) :
    PlaneCert K (PG F) (PG F) (Fin 3 → R) :=
  have hw (p : PG F) : IsUnit (![1, ω, ω ^ 2] ⬝ᵥ fun i => ι (p.rep i)) := by
    have e : (![1, ω, ω ^ 2] ⬝ᵥ fun i => ι (p.rep i)) =
        ι (p.rep 0) + ι (p.rep 1) * ω + ι (p.rep 2) * ω ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three]
      ring
    rw [e]
    exact hω _ p.rep_ne_zero
  have hσ (l : PG F) : IsUnit (![ω, ω ^ 2, 1] ⬝ᵥ fun i => ι (l.rep i)) := by
    have e : (![ω, ω ^ 2, 1] ⬝ᵥ fun i => ι (l.rep i)) = ι (![l.rep 2, l.rep 0, l.rep 1] 0) +
        ι (![l.rep 2, l.rep 0, l.rep 1] 1) * ω + ι (![l.rep 2, l.rep 0, l.rep 1] 2) * ω ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three]
      ring
    rw [e]
    refine hω _ fun h => l.rep_ne_zero ?_
    funext i
    fin_cases i
    · exact congrFun h 1
    · exact congrFun h 2
    · exact congrFun h 0
  have hws : IsUnit (![1, ω, ω ^ 2] ⬝ᵥ ![ω, ω ^ 2, 1]) := by
    have e : ![1, ω, ω ^ 2] ⬝ᵥ ![ω, ω ^ 2, 1] =
        (ι ((![0, 1, 0] : Fin 3 → F) 0) + ι ((![0, 1, 0] : Fin 3 → F) 1) * ω +
          ι ((![0, 1, 0] : Fin 3 → F) 2) * ω ^ 2) *
        (ι ((![1, 1, 1] : Fin 3 → F) 0) + ι ((![1, 1, 1] : Fin 3 → F) 1) * ω +
          ι ((![1, 1, 1] : Fin 3 → F) 2) * ω ^ 2) := by
      simp [dotProduct, Fin.sum_univ_three]
      ring
    rw [e]
    exact (hω _ fun h => one_ne_zero (congrFun h 1)).mul
      (hω _ fun h => one_ne_zero (congrFun h 0))
  have dot (p l : PG F) : ((fun i => ι (l.rep i)) ⬝ᵥ fun i => ι (p.rep i)) =
      ι (p.rep ⬝ᵥ l.rep) := by
    simp [dotProduct, mul_comm]
  projCert (fun p i => ι (p.rep i))
    (fun p => polar ![1, ω, ω ^ 2] ![ω, ω ^ 2, 1] fun i => ι (p.rep i))
    (fun l i => ι (l.rep i))
    (fun l => pole ![1, ω, ω ^ 2] ![ω, ω ^ 2, 1] fun i => ι (l.rep i))
    (fun p => by
      rw [polar_dot]
      exact (hw p).pow 2)
    (fun l => by
      rw [dot_pole]
      exact (hσ l).pow 2)
    (fun p l hpl => by
      have h := (mem_iff_rep p l).mp hpl
      rw [polar_pole, dot, h, map_zero, mul_zero]
      exact ⟨rfl, rfl⟩)
    (fun p l hpl => by
      have h : IsUnit (ι (p.rep ⬝ᵥ l.rep)) :=
        (isUnit_iff_ne_zero.mpr fun h => hpl ((mem_iff_rep p l).mpr h)).map ι
      rw [polar_pole, dot]
      exact ⟨h, (hws.pow 2).mul h⟩)

omit [Finite F] in
/-- If the minimal polynomial of `ω` has degree three, no nonzero
combination `c₀ + c₁ ω + c₂ ω²` vanishes. -/
theorem cubic_independent {E : Type} [Field E] [Algebra F E] (ω : E)
    (hd : (minpoly F ω).natDegree = 3) (c : Fin 3 → F) (hc : c ≠ 0) :
    algebraMap F E (c 0) + algebraMap F E (c 1) * ω + algebraMap F E (c 2) * ω ^ 2 ≠ 0 := by
  intro h0
  let q : F[X] := C (c 2) * X ^ 2 + C (c 1) * X + C (c 0)
  have hq : aeval ω q = 0 := by
    simp only [q, map_add, map_mul, map_pow, aeval_C, aeval_X]
    linear_combination h0
  have hne : q ≠ 0 := by
    intro hz
    apply hc
    have h0' : q.coeff 0 = c 0 := by simp [q]
    have h1' : q.coeff 1 = c 1 := by simp [q]
    have h2' : q.coeff 2 = c 2 := by simp [q]
    rw [hz] at h0' h1' h2'
    funext i
    fin_cases i
    · exact h0'.symm
    · exact h1'.symm
    · exact h2'.symm
  have h1 := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F ω hne hq)
  have h2 : q.natDegree ≤ 2 := natDegree_quadratic_le
  omega

local instance primeChar (F : Type) [Field F] [Finite F] : Fact (ringChar F).Prime :=
  ⟨CharP.char_is_prime F _⟩

/-- A cubic extension of the finite field `F`. -/
abbrev Cubic (F : Type) [Field F] [Finite F] : Type := FiniteField.Extension F (ringChar F) 3

/-- **Every Desarguesian plane, every coefficient field over it.** For a
finite field `F` and any field `K` containing it, nine-dimensional labels
over `K ⊗ F'`, with `F'` cubic over `F`, have rank three on flags and
rank nine on antiflags. -/
def pgCert (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K] :
    PlaneCert K (PG F) (PG F) (Fin 3 → K ⊗[F] Cubic F) :=
  have hd : (minpoly F (Field.exists_primitive_element F (Cubic F)).choose).natDegree = 3 := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite F _),
      (Field.exists_primitive_element F (Cubic F)).choose_spec,
      IntermediateField.finrank_top', FiniteField.finrank_extension]
  have : Nontrivial (K ⊗[F] Cubic F) := by
    apply Module.nontrivial_of_finrank_pos (R := K)
    rw [Module.finrank_baseChange, FiniteField.finrank_extension]
    norm_num
  cubicCert
    ((Algebra.TensorProduct.includeRight : Cubic F →ₐ[F] K ⊗[F] Cubic F).toRingHom.comp
      (algebraMap F (Cubic F)))
    ((Algebra.TensorProduct.includeRight : Cubic F →ₐ[F] K ⊗[F] Cubic F)
      (Field.exists_primitive_element F (Cubic F)).choose)
    (fun c hc => by
      have h := (isUnit_iff_ne_zero.mpr (cubic_independent _ hd c hc)).map
        (Algebra.TensorProduct.includeRight : Cubic F →ₐ[F] K ⊗[F] Cubic F)
      rw [map_add, map_add, map_mul, map_mul, map_pow] at h
      exact h)

theorem pgCert_r (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K] :
    (pgCert F K).r = 3 := by
  change finrank K (K ⊗[F] Cubic F) = 3
  rw [Module.finrank_baseChange, FiniteField.finrank_extension]

end Desargues

section Counting
open Configuration

theorem card_split {α : Type} [Finite α] (p : α → Prop) :
    Nat.card {x // p x} + Nat.card {x // ¬p x} = Nat.card α := by
  classical
  rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl p)]

theorem card_punctured {α : Type} [Finite α] (p : α → Prop) (x₀ : α) (h : p x₀) :
    Nat.card {x // p x ∧ x ≠ x₀} + 1 = Nat.card {x // p x} := by
  have e := card_split (α := {x // p x}) fun y => y ≠ ⟨x₀, h⟩
  have e1 : Nat.card {y : {x // p x} // ¬y ≠ ⟨x₀, h⟩} = 1 :=
    Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun a b => Subtype.ext ((not_not.mp a.2).trans (not_not.mp b.2).symm)⟩,
        ⟨⟨⟨x₀, h⟩, not_not.mpr rfl⟩⟩⟩
  have e2 : Nat.card {y : {x // p x} // y ≠ ⟨x₀, h⟩} = Nat.card {x // p x ∧ x ≠ x₀} :=
    Nat.card_congr ((Equiv.subtypeEquivRight fun y => by rw [Ne, Ne, Subtype.ext_iff]).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter p (· ≠ x₀)))
  omega

variable {P L : Type} [Membership P L] [ProjectivePlane P L] [Finite P] [Finite L]

theorem card_through (p : P) : Nat.card {l : L // p ∈ l} = ProjectivePlane.order P L + 1 :=
  ProjectivePlane.lineCount_eq L p

theorem card_on (l : L) : Nat.card {p : P // p ∈ l} = ProjectivePlane.order P L + 1 :=
  ProjectivePlane.pointCount_eq P l

theorem card_points_nat :
    Nat.card P = ProjectivePlane.order P L ^ 2 + ProjectivePlane.order P L + 1 := by
  have := Fintype.ofFinite P
  rw [Nat.card_eq_fintype_card]
  exact ProjectivePlane.card_points P L

theorem card_lines_nat :
    Nat.card L = ProjectivePlane.order P L ^ 2 + ProjectivePlane.order P L + 1 := by
  have := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card]
  exact ProjectivePlane.card_lines P L

theorem card_missing (p : P) : Nat.card {l : L // p ∉ l} = ProjectivePlane.order P L ^ 2 := by
  have h := card_split fun l : L => p ∈ l
  rw [card_through, card_lines_nat (P := P) (L := L)] at h
  omega

theorem card_off (l : L) : Nat.card {p : P // p ∉ l} = ProjectivePlane.order P L ^ 2 := by
  have h := card_split fun p : P => p ∈ l
  rw [card_on, card_points_nat (P := P) (L := L)] at h
  omega

theorem card_others_on (l : L) (p₀ : P) (h : p₀ ∈ l) :
    Nat.card {p : P // p ∈ l ∧ p ≠ p₀} = ProjectivePlane.order P L := by
  have e := card_punctured (fun p : P => p ∈ l) p₀ h
  rw [card_on] at e
  omega

theorem card_others_through (p : P) (l₀ : L) (h : p ∈ l₀) :
    Nat.card {l : L // p ∈ l ∧ l ≠ l₀} = ProjectivePlane.order P L := by
  have e := card_punctured (fun l : L => p ∈ l) l₀ h
  rw [card_through] at e
  omega

theorem card_flag : Nat.card (Flag P L) =
    (ProjectivePlane.order P L ^ 2 + ProjectivePlane.order P L + 1) *
      (ProjectivePlane.order P L + 1) := by
  have := Fintype.ofFinite P
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun (p : P) (l : L) => p ∈ l),
    Nat.card_sigma]
  simp only [card_through, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, card_points_nat (P := P) (L := L)]

theorem card_anti : Nat.card (Anti P L) =
    (ProjectivePlane.order P L ^ 2 + ProjectivePlane.order P L + 1) *
      ProjectivePlane.order P L ^ 2 := by
  have := Fintype.ofFinite P
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun (p : P) (l : L) => p ∉ l),
    Nat.card_sigma]
  simp only [card_missing, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, card_points_nat (P := P) (L := L)]

end Counting

section Routing
open Configuration
variable {P L : Type} [Membership P L] [ProjectivePlane P L]

/-- The traffic through a flag `(p', m')`: messages leaving `p'` along
`m'`, messages crossing from another point of `m'` to another line through
`p'`, and messages arriving on `m'` through `p'`. -/
abbrev Slot (f : Flag P L) : Type :=
  {l : L // f.1.1 ∉ l} ⊕
    ({p : P // p ∈ f.1.2 ∧ p ≠ f.1.1} × {l : L // f.1.1 ∈ l ∧ l ≠ f.1.2}) ⊕
    {p : P // p ∉ f.1.2}

/-- An antiflag together with the first line of one of its geodesics. -/
abbrev Route (P L : Type) [Membership P L] := Σ d : Anti P L, {m : L // d.1.1 ∈ m}

/-- The geodesic that uses a given slot of a flag. -/
def carry (f : Flag P L) : Slot f → Route P L
  | .inl l => ⟨⟨(f.1.1, l.1), l.2⟩, ⟨f.1.2, f.2⟩⟩
  | .inr (.inl (p, l)) =>
    ⟨⟨(p.1, l.1), fun h =>
        l.2.2 ((Nondegenerate.eq_or_eq p.2.1 f.2 h l.2.1).resolve_left p.2.2).symm⟩,
      ⟨f.1.2, p.2.1⟩⟩
  | .inr (.inr p) =>
    ⟨⟨(p.1, f.1.2), p.2⟩,
      ⟨HasLines.mkLine (fun h : p.1 = f.1.1 => p.2 (h ▸ f.2)), (HasLines.mkLine_ax _).1⟩⟩

variable {T S : Type} (τ : ∀ d : Anti P L, {m : L // d.1.1 ∈ m} ≃ T)
  (φ : ∀ f : Flag P L, Slot f ≃ S)

/-- The message carried by a slot once geodesics and slots are numbered. -/
def slotName (e : Flag P L × S) : Anti P L × T :=
  ((carry e.1 ((φ e.1).symm e.2)).1, τ _ (carry e.1 ((φ e.1).symm e.2)).2)

theorem slotName_eq (f : Flag P L) (z : Slot f) (d : Anti P L) (m : {m : L // d.1.1 ∈ m})
    (h : carry f z = ⟨d, m⟩) : slotName τ φ (f, φ f z) = (d, τ d m) := by
  unfold slotName
  rw [Equiv.symm_apply_apply, h]

/-- **Geodesic routing in a projective plane.** Every antiflag sends one
symbol along each of its geodesics, and every slot of every flag carries
exactly one of them. -/
def planeRouting (K : Type) [Field K] :
    (incPorts P L T S).LinearND (fun _ => Anti P L × T → K) K where
  src i := proj i
  dst i := proj i
  lval e := proj (slotName τ φ e)
  rval e := proj (slotName τ φ e)
  sound a ha := by
    rintro ⟨⟨⟨p, l⟩, hpl⟩, t⟩
    obtain ⟨⟨m, hm⟩, rfl⟩ := (τ ⟨(p, l), hpl⟩).surjective t
    have hne : m ≠ l := fun h => hpl (h ▸ hm)
    obtain ⟨hp₁, hp₂⟩ := HasPoints.mkPoint_ax (P := P) hne
    have hpp : p ≠ HasPoints.mkPoint hne := fun h => hpl (h ▸ hp₂)
    let f₁ : Flag P L := ⟨(p, m), hm⟩
    let f₂ : Flag P L := ⟨(HasPoints.mkPoint hne, m), hp₁⟩
    let f₃ : Flag P L := ⟨(HasPoints.mkPoint hne, l), hp₂⟩
    have h1 := ha (f₁, φ f₁ (.inl ⟨l, hpl⟩))
    have h2 := ha (f₂, φ f₂ (.inr (.inl (⟨p, hm, hpp⟩, ⟨l, hp₂, hne.symm⟩))))
    have h3 := ha (f₃, φ f₃ (.inr (.inr ⟨p, hpl⟩)))
    have c3 : carry f₃ (.inr (.inr ⟨p, hpl⟩)) = (⟨⟨(p, l), hpl⟩, ⟨m, hm⟩⟩ : Route P L) :=
      congrArg (Sigma.mk (β := fun d : Anti P L => {m : L // d.1.1 ∈ m}) ⟨(p, l), hpl⟩)
        (Subtype.ext ((Nondegenerate.eq_or_eq (HasLines.mkLine_ax hpp).1
          (HasLines.mkLine_ax hpp).2 hm hp₁).resolve_left hpp))
    rw [slotName_eq τ φ _ _ ⟨(p, l), hpl⟩ ⟨m, hm⟩ rfl] at h1 h2
    rw [slotName_eq τ φ _ _ ⟨(p, l), hpl⟩ ⟨m, hm⟩ c3] at h3
    exact h1.trans (h2.symm.trans h3)
  lift := LinearMap.pi fun _ => LinearMap.id
  matchEdge _ _ := rfl
  read _ _ := rfl

/-- Routing attains `(q + 1) / (3 q²)` in every finite projective plane
of order `q`, Desarguesian or not, over every field. -/
theorem plane_routing [Finite P] [Finite L] [Finite T] [Finite S] (K : Type) [Field K]
    (hT : Nat.card T = ProjectivePlane.order P L + 1)
    (hS : Nat.card S = 3 * ProjectivePlane.order P L ^ 2) :
    Nonempty ((incPorts P L T S).LinearND (fun _ => Anti P L × T → K) K) := by
  have τ (d : Anti P L) : Nonempty ({m : L // d.1.1 ∈ m} ≃ T) :=
    Finite.card_eq.mp ((card_through d.1.1).trans hT.symm)
  have φ (f : Flag P L) : Nonempty (Slot f ≃ S) := by
    refine Finite.card_eq.mp ?_
    rw [Nat.card_sum, Nat.card_sum, Nat.card_prod, card_missing, card_off,
      card_others_on _ _ f.2, card_others_through _ _ f.2, hS]
    ring
  exact ⟨planeRouting (fun d => (τ d).some) (fun f => (φ f).some) K⟩

end Routing

section Capacity
open Configuration
variable {P L : Type} [Membership P L] [ProjectivePlane P L] [Finite P] [Finite L]
  {K U : Type} [Field K] [AddCommGroup U] [Module K U] [Module.Finite K U]
  {A : P ⊕ L → Type} [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)] {B M : ℕ}

/-- In a plane of order `q` the flag and antiflag counts reduce a traffic
bound to `3 q² B ≤ (q + 1) M`. -/
theorem plane_ratio (h : 3 * (Nat.card (Anti P L) * B) ≤ Nat.card (Flag P L) * M) :
    3 * ProjectivePlane.order P L ^ 2 * B ≤ (ProjectivePlane.order P L + 1) * M := by
  rw [card_anti, card_flag] at h
  refine Nat.le_of_mul_le_mul_left (le_of_eq_of_le ?_ (h.trans (le_of_eq ?_)))
    (show 0 < ProjectivePlane.order P L ^ 2 + ProjectivePlane.order P L + 1 by omega)
  · ring
  · ring

/-- In a projective plane of order `q`, a certificate gives
`3 q² B ≤ (q + 1) M` for `B` symbols per antiflag and `M` slots per flag. -/
theorem PlaneCert.rate (c : PlaneCert K P L U)
    (C : (incPorts P L (Fin B) (Fin M)).LinearND A K) :
    3 * ProjectivePlane.order P L ^ 2 * B ≤ (ProjectivePlane.order P L + 1) * M := by
  have h := c.bound C
  rw [Nat.card_fin, Nat.card_fin] at h
  exact plane_ratio h

end Capacity

section PlaneOverField
open Configuration
variable {F K : Type} [Field F] [Finite F] [Field K]

/-- The plane over `F` has order `|F|`. -/
theorem pg_order [DecidableEq F] : ProjectivePlane.order (PG F) (PG F) = Nat.card F := by
  have h1 := card_points_nat (P := PG F) (L := PG F)
  have h2 : Nat.card (PG F) = Nat.card F ^ 2 + Nat.card F + 1 := by
    rw [Projectivization.card_of_finrank F (Fin 3 → F) (n := 3) (by simp)]
    simp [Finset.sum_range_succ]
    ring
  rw [h2] at h1
  rcases lt_trichotomy (ProjectivePlane.order (PG F) (PG F)) (Nat.card F) with h | h | h
  · nlinarith
  · exact h
  · nlinarith

/-- **Upper bound, every order.** In the plane over a finite field `F` of
order `q`, no linear code over a field containing `F` sends more than
`(q + 1) / (3 q²)` symbols per antiflag per slot. -/
theorem pg_exact [Algebra F K] {B M : ℕ} {A : PG F ⊕ PG F → Type}
    [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]
    (C : (incPorts (PG F) (PG F) (Fin B) (Fin M)).LinearND A K) :
    3 * Nat.card F ^ 2 * B ≤ (Nat.card F + 1) * M := by
  classical
  have h := (pgCert F K).rate C
  rwa [pg_order] at h

/-- **Attainment, every order.** Geodesic routing sends `q + 1` symbols
per antiflag through `3 q²` slots per flag, over every field. -/
theorem pg_attains (F K : Type) [Field F] [Finite F] [Field K] :
    Nonempty ((incPorts (PG F) (PG F) (Fin (Nat.card F + 1)) (Fin (3 * Nat.card F ^ 2))).LinearND
      (fun _ => Anti (PG F) (PG F) × Fin (Nat.card F + 1) → K) K) := by
  classical
  exact plane_routing K (by rw [Nat.card_fin, pg_order]) (by rw [Nat.card_fin, pg_order])

/-- **Exact linear capacity of every Desarguesian plane: `(q + 1) / (3 q²)`.**
The coefficient field is any field containing the field of the plane. -/
theorem pg_capacity (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K] :
    (∀ (B M : ℕ) (A : PG F ⊕ PG F → Type) [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)],
      (incPorts (PG F) (PG F) (Fin B) (Fin M)).LinearND A K →
        3 * Nat.card F ^ 2 * B ≤ (Nat.card F + 1) * M) ∧
    Nonempty ((incPorts (PG F) (PG F) (Fin (Nat.card F + 1)) (Fin (3 * Nat.card F ^ 2))).LinearND
      (fun _ => Anti (PG F) (PG F) × Fin (Nat.card F + 1) → K) K) :=
  ⟨fun _ _ _ _ _ C => pg_exact C, pg_attains F K⟩

/-- The rate form: `B / M ≤ (q + 1) / (3 q²)`. -/
theorem pg_rate [Algebra F K] {B M : ℕ} {A : PG F ⊕ PG F → Type}
    [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]
    (C : (incPorts (PG F) (PG F) (Fin B) (Fin M)).LinearND A K) (hp : 0 < M) :
    (B : ℚ) / M ≤ (Nat.card F + 1) / (3 * (Nat.card F : ℚ) ^ 2) := by
  have h : (3 : ℚ) * (Nat.card F : ℚ) ^ 2 * B ≤ (Nat.card F + 1) * M := by
    exact_mod_cast pg_exact C
  have hM : (0 : ℚ) < M := by exact_mod_cast hp
  have hq : (0 : ℚ) < 3 * (Nat.card F : ℚ) ^ 2 := by
    have : (0 : ℚ) < Nat.card F := by exact_mod_cast Nat.card_pos
    positivity
  rw [div_le_div_iff₀ hM hq]
  linarith

attribute [local instance] primeChar in
open scoped TensorProduct in
/-- **Upper bound over every field of the plane's characteristic.** The
coefficient field `K` need not contain `F`: the labels live over
`K ⊗ F'` with `F'` cubic over `F`, tensored over the prime field. -/
theorem pg_exact_char [CharP K (ringChar F)] {B M : ℕ} {A : PG F ⊕ PG F → Type}
    [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]
    (C : (incPorts (PG F) (PG F) (Fin B) (Fin M)).LinearND A K) :
    3 * Nat.card F ^ 2 * B ≤ (Nat.card F + 1) * M := by
  classical
  let : Algebra (ZMod (ringChar F)) K := ZMod.algebra K (ringChar F)
  have hd : (minpoly F (Field.exists_primitive_element F (Cubic F)).choose).natDegree = 3 := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite F _),
      (Field.exists_primitive_element F (Cubic F)).choose_spec,
      IntermediateField.finrank_top', FiniteField.finrank_extension]
  have : Nontrivial (K ⊗[ZMod (ringChar F)] Cubic F) := by
    apply Module.nontrivial_of_finrank_pos (R := K)
    rw [Module.finrank_baseChange]
    exact Module.finrank_pos
  let inc : Cubic F →ₐ[ZMod (ringChar F)] K ⊗[ZMod (ringChar F)] Cubic F :=
    Algebra.TensorProduct.includeRight
  have h := (cubicCert (K := K) (inc.toRingHom.comp (algebraMap F (Cubic F)))
    (inc (Field.exists_primitive_element F (Cubic F)).choose) (fun c hc => by
      have h := (isUnit_iff_ne_zero.mpr (cubic_independent _ hd c hc)).map inc
      rw [map_add, map_add, map_mul, map_mul, map_pow] at h
      exact h)).rate C
  rwa [pg_order] at h

/-- **Exact linear capacity `(q + 1) / (3 q²)` over every field of the
characteristic of the plane.** -/
theorem pg_capacity_char (F K : Type) [Field F] [Finite F] [Field K] [CharP K (ringChar F)] :
    (∀ (B M : ℕ) (A : PG F ⊕ PG F → Type) [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)],
      (incPorts (PG F) (PG F) (Fin B) (Fin M)).LinearND A K →
        3 * Nat.card F ^ 2 * B ≤ (Nat.card F + 1) * M) ∧
    Nonempty ((incPorts (PG F) (PG F) (Fin (Nat.card F + 1)) (Fin (3 * Nat.card F ^ 2))).LinearND
      (fun _ => Anti (PG F) (PG F) × Fin (Nat.card F + 1) → K) K) :=
  ⟨fun _ _ _ _ _ C => pg_exact_char C, pg_attains F K⟩

end PlaneOverField

section Product
variable {V₁ V₂ I₁ I₂ E₁ E₂ K : Type} [Field K]

/-- The Cartesian product of two networks. A demand is a pair of demands,
to be met in both coordinates at once; a supply slot moves one coordinate
along a slot of its factor while the other coordinate rests at a vertex. -/
def boxPorts (G₁ : Ports V₁ I₁ E₁) (G₂ : Ports V₂ I₂ E₂) :
    Ports (V₁ × V₂) (I₁ × I₂) (E₁ × V₂ ⊕ V₁ × E₂) where
  s d := (G₁.s d.1, G₂.s d.2)
  t d := (G₁.t d.1, G₂.t d.2)
  l := Sum.elim (fun e => (G₁.l e.1, e.2)) (fun e => (e.1, G₂.l e.2))
  r := Sum.elim (fun e => (G₁.r e.1, e.2)) (fun e => (e.1, G₂.r e.2))

variable {G₁ : Ports V₁ I₁ E₁} {G₂ : Ports V₂ I₂ E₂}

/-- **Product composition.** Labels on the first factor bound every linear
code on the product: the slots of the second factor contribute nothing,
so the product can only use `|V₂|` copies of the first factor's budget. -/
theorem rank_duality_box [Fintype V₁] [Fintype V₂] [Fintype I₁] [Fintype I₂] [Fintype E₁]
    [Fintype E₂] {A : V₁ × V₂ → Type} [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]
    (C : (boxPorts G₁ G₂).LinearND A K) {T : Type} [AddCommGroup T] [Module K T]
    [Module.Finite K T] (Θ : V₁ → T →ₗ[K] T) :
    card I₂ * ∑ d, finrank K (range (Θ (G₁.s d) - Θ (G₁.t d))) ≤
      card V₂ * ∑ e, finrank K (range (Θ (G₁.l e) - Θ (G₁.r e))) := by
  have h := rank_duality C fun v => Θ v.1
  have hl : ∑ d : I₁ × I₂, finrank K (range (Θ (G₁.s d.1) - Θ (G₁.t d.1))) =
      card I₂ * ∑ d, finrank K (range (Θ (G₁.s d) - Θ (G₁.t d))) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by
      change ∑ _y : I₂, finrank K (range (Θ (G₁.s d) - Θ (G₁.t d))) = _
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hr : ∑ e : E₁ × V₂ ⊕ V₁ × E₂, finrank K
        (range (Θ ((boxPorts G₁ G₂).l e).1 - Θ ((boxPorts G₁ G₂).r e).1)) =
      card V₂ * ∑ e, finrank K (range (Θ (G₁.l e) - Θ (G₁.r e))) := by
    have z : ∑ e : V₁ × E₂, finrank K (range (Θ ((boxPorts G₁ G₂).l (.inr e)).1 -
        Θ ((boxPorts G₁ G₂).r (.inr e)).1)) = 0 :=
      Finset.sum_eq_zero fun e _ => by
        change finrank K (range (Θ e.1 - Θ e.1)) = 0
        rw [sub_self, LinearMap.range_zero, finrank_bot]
    rw [Fintype.sum_sum_type, z, add_zero, Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by
      change ∑ _v : V₂, finrank K (range (Θ (G₁.l e) - Θ (G₁.r e))) = _
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact hl ▸ hr ▸ h

/-- The exact-capacity form of the product bound. -/
theorem rank_embedding_box [Fintype V₁] [Fintype V₂] [Fintype I₁] [Fintype I₂] [Fintype E₁]
    [Fintype E₂] {A : V₁ × V₂ → Type} [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]
    (C : (boxPorts G₁ G₂).LinearND A K) {T : Type} [AddCommGroup T] [Module K T]
    [Module.Finite K T] (Θ : V₁ → T →ₗ[K] T) (r : ℕ)
    (edge : ∀ e, finrank K (range (Θ (G₁.l e) - Θ (G₁.r e))) ≤ r)
    (dem : ∀ d, Function.Injective (Θ (G₁.s d) - Θ (G₁.t d))) :
    finrank K T * (card I₁ * card I₂) ≤ r * (card E₁ * card V₂) :=
  calc finrank K T * (card I₁ * card I₂)
      = card I₂ * ∑ d, finrank K (range (Θ (G₁.s d) - Θ (G₁.t d))) := by
        rw [Finset.sum_congr rfl fun d _ => LinearMap.finrank_range_of_inj (dem d)]
        simp
        ring
    _ ≤ card V₂ * ∑ e, finrank K (range (Θ (G₁.l e) - Θ (G₁.r e))) := rank_duality_box C Θ
    _ ≤ card V₂ * ∑ _e : E₁, r :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum fun e _ => edge e)
    _ = r * (card E₁ * card V₂) := by
        simp
        ring

/-- A network in which every vertex asks only to keep its own message. -/
def loopPorts (l r : E₂ → V₂) : Ports V₂ V₂ E₂ where
  s v := v
  t v := v
  l := l
  r := r

/-- Run a code independently in every copy of the first factor and leave
the links between copies idle. -/
def copies {A₁ : V₁ → Type} [∀ v, AddCommGroup (A₁ v)] [∀ v, Module K (A₁ v)]
    (C : G₁.LinearND A₁ K) (l r : E₂ → V₂) :
    (boxPorts G₁ (loopPorts l r)).LinearND (fun v => A₁ v.1) K where
  src d := C.src d.1
  dst d := C.dst d.1
  lval
    | .inl e => C.lval e.1
    | .inr _ => 0
  rval
    | .inl e => C.rval e.1
    | .inr _ => 0
  sound a ha d := C.sound (fun v => a (v, d.2)) (fun e => ha (.inl (e, d.2))) d.1
  lift := LinearMap.pi fun v =>
    (proj v.1).comp (C.lift.comp (LinearMap.pi fun d => proj (d, v.2)))
  matchEdge x := by
    rintro (e | e)
    · exact C.matchEdge _ e.1
    · rfl
  read x d := C.read _ d.1

end Product

section ProductPlane
open Configuration
variable {P L : Type} [Membership P L] [ProjectivePlane P L] [Finite P] [Finite L]
  {K U V₂ E₂ : Type} [Field K] [AddCommGroup U] [Module K U] [Module.Finite K U]
  [Finite V₂] [Finite E₂] [Nonempty V₂] {B M : ℕ}

/-- Joining copies of a plane by arbitrary extra links does not raise the
bound: a certificate still gives `3 q² B ≤ (q + 1) M`. -/
theorem PlaneCert.box_rate (c : PlaneCert K P L U) (l r : E₂ → V₂)
    {A : (P ⊕ L) × V₂ → Type} [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]
    (C : (boxPorts (incPorts P L (Fin B) (Fin M)) (loopPorts l r)).LinearND A K) :
    3 * ProjectivePlane.order P L ^ 2 * B ≤ (ProjectivePlane.order P L + 1) * M := by
  have := Fintype.ofFinite (P ⊕ L)
  have := Fintype.ofFinite V₂
  have := Fintype.ofFinite E₂
  have := Fintype.ofFinite (Anti P L × Fin B)
  have := Fintype.ofFinite (Flag P L × Fin M)
  have h := rank_embedding_box C c.Θ c.r (fun e => c.flag _ _ e.1.2) (fun d => c.anti _ _ d.1.2)
  rw [c.dim, ← Nat.card_eq_fintype_card (α := Anti P L × Fin B),
    ← Nat.card_eq_fintype_card (α := Flag P L × Fin M), Nat.card_prod, Nat.card_prod,
    Nat.card_fin, Nat.card_fin] at h
  refine plane_ratio (Nat.le_of_mul_le_mul_left (le_of_eq_of_le ?_ (h.trans (le_of_eq ?_)))
    (Nat.mul_pos c.pos (Fintype.card_pos (α := V₂))))
  · ring
  · ring

/-- **Product stability.** Take any number of copies of the plane over
`F`, joined by any extra links between corresponding vertices. The exact
linear capacity for the antiflag demands of every copy is still
`(q + 1) / (3 q²)`: the extra links are useless to linear codes. -/
theorem pg_box_capacity (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (l r : E₂ → V₂) :
    (∀ (B M : ℕ) (A : (PG F ⊕ PG F) × V₂ → Type) [∀ v, AddCommGroup (A v)]
      [∀ v, Module K (A v)],
      (boxPorts (incPorts (PG F) (PG F) (Fin B) (Fin M)) (loopPorts l r)).LinearND A K →
        3 * Nat.card F ^ 2 * B ≤ (Nat.card F + 1) * M) ∧
    Nonempty ((boxPorts (incPorts (PG F) (PG F) (Fin (Nat.card F + 1))
        (Fin (3 * Nat.card F ^ 2))) (loopPorts l r)).LinearND
      (fun _ => Anti (PG F) (PG F) × Fin (Nat.card F + 1) → K) K) := by
  classical
  refine ⟨fun B M A _ _ C => ?_, (pg_attains F K).map fun C => copies C l r⟩
  have h := (pgCert F K).box_rate l r C
  rwa [pg_order] at h

end ProductPlane

section AnyDemand
open Configuration
variable {P L : Type} [Membership P L] [ProjectivePlane P L]
  {K U : Type} [Field K] [AddCommGroup U] [Module K U] [Module.Finite K U]

/-- The rank of a difference obeys the triangle inequality. -/
theorem rank_triangle (f g h : U →ₗ[K] U) :
    finrank K (range (f - h)) ≤ finrank K (range (f - g)) + finrank K (range (g - h)) := by
  have e : f - h = (f - g) + (g - h) := by abel
  rw [e]
  exact (Submodule.finrank_mono (range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [Module.Finite K U] in
/-- The rank of a difference is symmetric. -/
theorem rank_symm (f g : U →ₗ[K] U) :
    finrank K (range (f - g)) = finrank K (range (g - f)) := by
  rw [← neg_sub g f, range_neg]

/-- Two points have a line through the second that misses the first. -/
theorem exists_line_apart {p p' : P} (h : p ≠ p') : ∃ l : L, p' ∈ l ∧ p ∉ l := by
  have h1 := HasLines.mkLine_ax (L := L) h
  obtain ⟨q, hq⟩ := Nondegenerate.exists_point (P := P) (HasLines.mkLine (L := L) h)
  have hne : p' ≠ q := fun e => hq (e ▸ h1.2)
  have h2 := HasLines.mkLine_ax (L := L) hne
  refine ⟨HasLines.mkLine hne, h2.1, fun hp => hq ?_⟩
  rw [(Nondegenerate.eq_or_eq h1.1 h1.2 hp h2.1).resolve_left h]
  exact h2.2

/-- Two lines have a point on the second that is off the first. -/
theorem exists_point_apart {l l' : L} (h : l ≠ l') : ∃ p : P, p ∈ l' ∧ p ∉ l := by
  have h1 := HasPoints.mkPoint_ax (P := P) h
  obtain ⟨m, hm⟩ := Nondegenerate.exists_line (L := L) (HasPoints.mkPoint (P := P) h)
  have hne : l' ≠ m := fun e => hm (e ▸ h1.2)
  have h2 := HasPoints.mkPoint_ax (P := P) hne
  refine ⟨HasPoints.mkPoint hne, h2.1, fun hp => hm ?_⟩
  rw [(Nondegenerate.eq_or_eq h1.1 hp h1.2 h2.1).resolve_right h]
  exact h2.2

open Classical in
/-- Distance in the incidence graph of a projective plane: distinct points,
and distinct lines, are two apart; a point and a line are one apart when
incident and three apart otherwise. -/
def planeDist : P ⊕ L → P ⊕ L → ℕ
  | .inl p, .inl p' => if p = p' then 0 else 2
  | .inr l, .inr l' => if l = l' then 0 else 2
  | .inl p, .inr l => if p ∈ l then 1 else 3
  | .inr l, .inl p => if p ∈ l then 1 else 3

omit [ProjectivePlane P L] [Module.Finite K U] in
/-- On an antiflag the label difference has rank exactly `3 r`. -/
theorem PlaneCert.rank_anti (c : PlaneCert K P L U) {p : P} {l : L} (h : p ∉ l) :
    finrank K (range (c.Θ (.inl p) - c.Θ (.inr l))) = 3 * c.r := by
  rw [LinearMap.finrank_range_of_inj (c.anti p l h), c.dim]

/-- Two points have label difference of rank at most `2 r`. -/
theorem PlaneCert.rank_points (c : PlaneCert K P L U) (p p' : P) :
    finrank K (range (c.Θ (.inl p) - c.Θ (.inl p'))) ≤ 2 * c.r := by
  by_cases h : p = p'
  · subst h
    rw [sub_self, range_zero, finrank_bot]
    exact Nat.zero_le _
  · have h1 := HasLines.mkLine_ax (L := L) h
    have t := rank_triangle (c.Θ (.inl p)) (c.Θ (.inr (HasLines.mkLine h))) (c.Θ (.inl p'))
    have a := c.flag p _ h1.1
    have b := c.flag p' _ h1.2
    rw [rank_symm] at b
    omega

/-- **The labels are a scaled isometry.** Any certificate of ratio one
third dominates the graph metric: the rank of the label difference of two
vertices is at least `r` times their distance. -/
theorem PlaneCert.dist_le (c : PlaneCert K P L U) (a b : P ⊕ L) :
    c.r * planeDist a b ≤ finrank K (range (c.Θ a - c.Θ b)) := by
  classical
  have flagLow (p : P) (l : L) (hpl : p ∈ l) :
      c.r ≤ finrank K (range (c.Θ (.inl p) - c.Θ (.inr l))) := by
    obtain ⟨q, hq⟩ := Nondegenerate.exists_point (P := P) l
    have t := rank_triangle (c.Θ (.inl q)) (c.Θ (.inl p)) (c.Θ (.inr l))
    have u := c.rank_points q p
    have v := c.rank_anti hq
    omega
  have ptLow (p p' : P) (h : p ≠ p') :
      2 * c.r ≤ finrank K (range (c.Θ (.inl p) - c.Θ (.inl p'))) := by
    obtain ⟨l, h1, h2⟩ := exists_line_apart (L := L) h
    have t := rank_triangle (c.Θ (.inl p)) (c.Θ (.inl p')) (c.Θ (.inr l))
    have u := c.flag p' l h1
    have v := c.rank_anti h2
    omega
  have lnLow (l l' : L) (h : l ≠ l') :
      2 * c.r ≤ finrank K (range (c.Θ (.inr l) - c.Θ (.inr l'))) := by
    obtain ⟨p, h1, h2⟩ := exists_point_apart (P := P) h
    have t := rank_triangle (c.Θ (.inl p)) (c.Θ (.inr l')) (c.Θ (.inr l))
    have u := c.flag p l' h1
    have v := c.rank_anti h2
    rw [rank_symm (c.Θ (.inr l'))] at t
    omega
  rcases a with p | l <;> rcases b with p' | l'
  · by_cases h : p = p'
    · simp [planeDist, h]
    · simpa [planeDist, h, mul_comm] using ptLow p p' h
  · by_cases h : p ∈ l'
    · simpa [planeDist, h] using flagLow p l' h
    · simpa [planeDist, h, mul_comm] using (c.rank_anti h).ge
  · rw [rank_symm]
    by_cases h : p' ∈ l
    · simpa [planeDist, h] using flagLow p' l h
    · simpa [planeDist, h, mul_comm] using (c.rank_anti h).ge
  · by_cases h : l = l'
    · simp [planeDist, h]
    · simpa [planeDist, h, mul_comm] using lnLow l l' h

/-- An arbitrary demand pattern on the incidence graph: demand `i` sends
one symbol from `s i` to `t i`, and every flag is a bundle of slots
indexed by `S`. -/
def demandPorts {I : Type} (s t : I → P ⊕ L) (S : Type) :
    Ports (P ⊕ L) I (Flag P L × S) where
  s := s
  t := t
  l e := .inl e.1.1.1
  r e := .inr e.1.1.2

/-- **Distance bound for every demand pattern.** Under a certificate, the
distances of the demands of any linear code sum to at most the number of
slots, whatever the sources and sinks are. -/
theorem PlaneCert.distance_bound {I S : Type} [Fintype I] [Finite P] [Finite L] [Finite S]
    {A : P ⊕ L → Type} [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)]
    (c : PlaneCert K P L U) (s t : I → P ⊕ L) (C : (demandPorts s t S).LinearND A K) :
    ∑ i, planeDist (s i) (t i) ≤ Nat.card (Flag P L) * Nat.card S := by
  have := Fintype.ofFinite (Flag P L × S)
  have h := rank_duality C c.Θ
  have lo : c.r * ∑ i, planeDist (s i) (t i) ≤
      ∑ i, finrank K (range (c.Θ (s i) - c.Θ (t i))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => c.dist_le _ _
  have hi : ∑ e : Flag P L × S, finrank K (range (c.Θ (.inl e.1.1.1) - c.Θ (.inr e.1.1.2))) ≤
      c.r * (Nat.card (Flag P L) * Nat.card S) := by
    refine (Finset.sum_le_sum fun e _ => c.flag _ _ e.1.2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      Nat.card_prod, Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_left (lo.trans (h.trans hi)) c.pos

/-- **No linear coding gain on a Desarguesian plane, for any demands.** In
the plane over a finite field `F` of order `q`, with `M` slots on each of
the `(q² + q + 1)(q + 1)` flags, every linear code over a field containing
`F` serves demands of total distance at most the total number of slots. -/
theorem pg_distance_bound {F K I : Type} [Field F] [Finite F] [Field K] [Algebra F K]
    [Fintype I] {M : ℕ} {A : PG F ⊕ PG F → Type} [∀ v, AddCommGroup (A v)]
    [∀ v, Module K (A v)] (s t : I → PG F ⊕ PG F)
    (C : (demandPorts s t (Fin M)).LinearND A K) :
    ∑ i, planeDist (s i) (t i) ≤ (Nat.card F ^ 2 + Nat.card F + 1) * (Nat.card F + 1) * M := by
  classical
  have h := (pgCert F K).distance_bound s t C
  rwa [card_flag, pg_order, Nat.card_fin] at h

end AnyDemand

section OrderFour
open Configuration

/-- Residues modulo `21`: both the points and the lines of the cyclic
plane of order four. -/
def C21 : Type := ZMod 21

instance : CommRing C21 := inferInstanceAs (CommRing (ZMod 21))
instance : Fintype C21 := inferInstanceAs (Fintype (ZMod 21))
instance : DecidableEq C21 := inferInstanceAs (DecidableEq (ZMod 21))

/-- The perfect difference set `{0, 1, 4, 14, 16}` modulo `21`. -/
def inD (d : C21) : Bool :=
  decide (d = 0) || decide (d = 1) || decide (d = 4) || decide (d = 14) || decide (d = 16)

/-- A point lies on a line when their difference is in the difference set. -/
instance : Membership C21 C21 where
  mem l p := inD (p - l) = true

instance (p l : C21) : Decidable (p ∈ l) :=
  inferInstanceAs (Decidable (inD (p - l) = true))

/-- Every nonzero residue is a difference of two members in at most one way. -/
theorem diff_unique : ∀ δ a c : C21, inD a = true → inD (a - δ) = true → inD c = true →
    inD (c - δ) = true → δ = 0 ∨ a = c := by
  decide +kernel

/-- Every nonzero residue is a difference of two members. -/
theorem diff_exists : ∀ δ : C21, δ ≠ 0 → ∃ a, inD a = true ∧ inD (a - δ) = true := by
  decide +kernel

instance : ProjectivePlane C21 C21 where
  exists_point l := ⟨l + 2, by
    change ¬ inD (l + 2 - l) = true
    rw [add_sub_cancel_left]
    decide⟩
  exists_line p := ⟨p - 2, by
    change ¬ inD (p - (p - 2)) = true
    rw [sub_sub_cancel]
    decide⟩
  eq_or_eq := by
    intro p₁ p₂ l₁ l₂ h₁ h₂ h₃ h₄
    change inD (p₁ - l₁) = true at h₁
    change inD (p₂ - l₁) = true at h₂
    change inD (p₁ - l₂) = true at h₃
    change inD (p₂ - l₂) = true at h₄
    have e₂ : p₁ - l₁ - (p₁ - p₂) = p₂ - l₁ := by ring
    have e₄ : p₁ - l₂ - (p₁ - p₂) = p₂ - l₂ := by ring
    rcases diff_unique (p₁ - p₂) (p₁ - l₁) (p₁ - l₂) h₁ (e₂ ▸ h₂) h₃ (e₄ ▸ h₄) with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_right_injective h)
  mkPoint {l₁ l₂} h :=
    l₁ + Classical.choose (diff_exists (l₂ - l₁) (sub_ne_zero.mpr (Ne.symm h)))
  mkPoint_ax {l₁ l₂} h := by
    have hs := Classical.choose_spec (diff_exists (l₂ - l₁) (sub_ne_zero.mpr (Ne.symm h)))
    refine ⟨?_, ?_⟩
    · change inD (l₁ + _ - l₁) = true
      rw [add_sub_cancel_left]
      exact hs.1
    · change inD (l₁ + _ - l₂) = true
      rw [show ∀ c : C21, l₁ + c - l₂ = c - (l₂ - l₁) from fun c => by ring]
      exact hs.2
  mkLine {p₁ p₂} h := p₁ - Classical.choose (diff_exists (p₁ - p₂) (sub_ne_zero.mpr h))
  mkLine_ax {p₁ p₂} h := by
    have hs := Classical.choose_spec (diff_exists (p₁ - p₂) (sub_ne_zero.mpr h))
    refine ⟨?_, ?_⟩
    · change inD (p₁ - (p₁ - _)) = true
      rw [sub_sub_cancel]
      exact hs.1
    · change inD (p₂ - (p₁ - _)) = true
      rw [show ∀ c : C21, p₂ - (p₁ - c) = c - (p₁ - p₂) from fun c => by ring]
      exact hs.2
  exists_config := ⟨0, 2, 1, 3, 1, 2, by decide⟩

/-- The cyclic plane has order four. -/
theorem order4 : ProjectivePlane.order C21 C21 = 4 := by
  have h1 := card_points_nat (P := C21) (L := C21)
  have h2 : Nat.card C21 = 21 := by
    rw [Nat.card_eq_fintype_card]
    exact ZMod.card 21
  rw [h2] at h1
  rcases lt_trichotomy (ProjectivePlane.order C21 C21) 4 with h | h | h
  · nlinarith
  · exact h
  · nlinarith

variable {K : Type} [Field K]

/-- The endomorphism of `K³` given by an integer matrix. -/
def intMap (K : Type) [Field K] (m : Fin 3 → Fin 3 → ℤ) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  Matrix.mulVecLin (Matrix.of fun i j => (m i j : K))

theorem intMap_apply (m : Fin 3 → Fin 3 → ℤ) (x : Fin 3 → K) (i : Fin 3) :
    intMap K m x i = ∑ j, (m i j : K) * x j := rfl

/-- **Certificates from integer tables.** Integer `3 × 3` labels whose
differences are, modulo `n`, an outer product on flags and invertible on
antiflags, give a certificate with `r = 1` over every field in which `n`
vanishes. -/
def tableCert {P L : Type} [Membership P L] (n : ℤ) (hn : (n : K) = 0)
    (θ : P ⊕ L → Fin 3 → Fin 3 → ℤ) (u w : P → L → Fin 3 → ℤ)
    (γ : P → L → Fin 3 → Fin 3 → ℤ)
    (flag : ∀ p l, p ∈ l → ∀ i j,
      (θ (.inl p) i j - θ (.inr l) i j - u p l i * w p l j) % n = 0)
    (anti : ∀ p l, p ∉ l → ∀ i j,
      (∑ k, γ p l i k * (θ (.inl p) k j - θ (.inr l) k j) - if i = j then 1 else 0) % n = 0) :
    PlaneCert K P L (Fin 3 → K) where
  Θ v := intMap K (θ v)
  r := 1
  pos := Nat.one_pos
  dim := by simp
  flag p l hpl := by
    let g : K →ₗ[K] (Fin 3 → K) :=
      LinearMap.toSpanSingleton K (Fin 3 → K) fun i => (u p l i : K)
    refine (Submodule.finrank_mono ?_).trans (g.finrank_range_le.trans (finrank_self K).le)
    rintro _ ⟨x, rfl⟩
    refine ⟨∑ j, (w p l j : K) * x j, funext fun i => ?_⟩
    have e (j : Fin 3) :
        (θ (.inl p) i j : K) - θ (.inr l) i j - u p l i * w p l j = 0 := by
      have h := cast_zero (K := K) hn (flag p l hpl i j)
      push_cast at h
      exact h
    change (∑ j, (w p l j : K) * x j) * (u p l i : K) =
      ∑ j, (θ (.inl p) i j : K) * x j - ∑ j, (θ (.inr l) i j : K) * x j
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by linear_combination (-(x j)) * e j
  anti p l hpl := (injective_iff_map_eq_zero _).mpr fun x hx => by
    funext i
    have e (j : Fin 3) : ∑ k, (γ p l i k : K) * ((θ (.inl p) k j : K) - θ (.inr l) k j) =
        if i = j then 1 else 0 := by
      have h := cast_zero (K := K) hn (anti p l hpl i j)
      push_cast at h
      exact sub_eq_zero.mp h
    have hk (k : Fin 3) : ∑ j, ((θ (.inl p) k j : K) - θ (.inr l) k j) * x j = 0 := by
      have h := congrFun hx k
      change ∑ j, (θ (.inl p) k j : K) * x j - ∑ j, (θ (.inr l) k j : K) * x j = 0 at h
      rw [← Finset.sum_sub_distrib] at h
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => sub_mul _ _ _
    calc x i = ∑ j, (if i = j then 1 else 0) * x j := by simp
      _ = ∑ j, (∑ k, (γ p l i k : K) * ((θ (.inl p) k j : K) - θ (.inr l) k j)) * x j :=
        Finset.sum_congr rfl fun j _ => by rw [e j]
      _ = ∑ k, (γ p l i k : K) * ∑ j, ((θ (.inl p) k j : K) - θ (.inr l) k j) * x j := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
      _ = 0 := Finset.sum_eq_zero fun k _ => by rw [hk k, mul_zero]

/-- Vertex labels modulo `7`, three bits per entry. -/
def th7 : ℕ :=
  0x48205b6d1b0a61b401e0921acad366b82eacd18866372a91d852829d41814186a06d533924e472dd998352347aa535170c514cc8b1286c26530ad588c19980c092c1e24e118b101000a636eb4943631989245995a6e30b012531c9b16e280caa2783486a6b4dd49e0e44d4ad98cdb7476a7328f50604dd85181538dc9e06e785a56da8510a242c5d18680930d62

/-- Left factors of the flag differences modulo `7`. -/
def u7 : ℕ :=
  0x91440000061000000000000000000003a4014800000000000585e200001c400000000000000000001880066400000000000296880001a1000000000000000000000c40169000000000000221200006440000000000000000000059000c4000000000001124800016100000000000000000000264008114800000000226e2000018400000000000000000000e9000024200000000181a40000109000000000000000000003a4a200640000000004a632000018400000000000000000000006c80102000000000e1c080000c10000000000000000000000110000c800000000485a20000204000000000000000000000084002b20000000009904800014900000000000000000000000a200108000000003646200000a40000000000000000000000348004200000000161a880000b1000000000000000000000035200200000000000a56200002a40000000000000000000000208034200000000119688000048000000000000000000000014200d88000000004c65200003240000000000000000000000a8801a200000000159b88000149888000000000000000000011200948000000004c5b200000031200000000000000000000d4801e2000000001b1d0800000044800000000000000000001220010800000000366021100002e20000000000000000000064800c2000000000c8

/-- Right factors of the flag differences modulo `7`. -/
def w7 : ℕ :=
  0x289000001610000000000000000000007000190000000000068ea40000208000000000000000000009e00614000000000016a9b00000d50000000000000000000060c00020000000000018c5a000022c00000000000000000000a600588000000000017274000017500000000000000000000140011536800000000472a00000394000000000000000000011b000000200000000113c90000015000000000000000000004148200b10000000001436a00005040000000000000000000000c6002000000000012936000002c00000000000000000000000a400d90000000003c4ca0000608000000000000000000000052002c600000000099da00000a100000000000000000000000d2000d0000000000c25000004900000000000000000000000b500124000000000f3020000093000000000000000000000035a00c80000000000316000002d40000000000000000000000c0000c20000000019d0e80000e2000000000000000000000012200808000000005265800000280000000000000000000000c30009c0000000011e98800005b65800000000000000000001d000818000000003d63400000014800000000000000000000ca0002a000000000e3a100000000c00000000000000000000122002680000000043adaeb00000ec000000000000000000003600230000000000a6

/-- Inverses of the antiflag differences modulo `7`. -/
def g7 : ℕ :=
  0x28749d32972270000000b6e7ab9212a594cae30354dd2ded9486a7a34c64a88c4706150da4c2d34a00000002a74d5080000002d21a05ae496b49635a0d8ae49814b2a980000000000000650c7b3d113b1400000028d9928a503c517828569a22a8b7445c28d6f6b41c69a935a238c0c0cf4c3000000006bb5b000000036063ba9a68d668dc74a32c7b1250288618000000000000104183358d9c5b0000000c4505c881a09826925aa4715d298e02d868195ca658530db1880e496015c80000002c59c78800000029b2986056560b1321b0204bb0a68b6c5200000000000004aa88c990aa9480000001036e6f412435249c4ec08a945b902e20a5c6514b7a99206198d5113825c60000000572c5020000000996072b8e9a010467916061425035ab4a00000000000001accf525c6040e0000000430c9eb468998aa2323a48c831e83536068895344234d416d4b14911b8d500000000c6a9cb00000000000000ab9a9c496812334d075016b7a880000000000000058c01c20989680000000d88526201b4a10b559e168a8eb0d80a6f56db658316ae28230613115accc8000000704c5c829b33380000004b293b238406b90476580c19dd700000000000000aeb8110a0a99200000006ecd18660789116c2a52bd4db602863365829a0053c4bd9006e0c3240d98600000000000003766af00000000482e87aa703241c15705300d1c400000000000001428a8e4b304120000000d0ed2b354894b4345a5050250260909550a5a8958e382ea58cced314634e23594e20000001218943000000061268482c51154501b36d87125180000000000001a46dc4e9d12d68000000da6b962b586840d101a22b4968e42c78599c941748123baa3549836b1ce5488135ac0000003aeb2e6000000181a2e893aac2185862e980e6d220000000000000691234a0b1a89a0000002909a84c91dc71594820d562b6618303b0959957560b28194074871aca5b5d79d31900000004438e2800000023681b132937414a74e6e5998c280000000000000b1a01cd98a5d600000005750168128ee149c5ac2c07585d391432d9d0ce1488c48c3068a9a25c4a87766abac000000516471600000009489338dc594882464f4376386000000000000003ca50763a870b60000000dd34af461670d855144a6ea2e2f46f02952a11a6990554b3028d929cdb6d38a5a5d0000000e3ce8840000006700c2114b30ba94d81769c7694000000000000019acecd66992d3000000098c4c42e5d606c89226752743703413b1716c6b0c9674c206a404e82684052acc07800000034d164000000008ea0230d06b76d6db4c399e6194000000000000039551012e98994000000194b1619c4a0c390ecc12e374a1948d052c49d2ab618aa366dd402634aeb93cd94ab00000014174a600000003ce639e896d46a166221a34dd52800000000000011a08c6cdae343000000036d05baf3361536908aad93476b48205d81a08ecd881b6dacd9b9152c9948cb77554000000278a62a000000172a526236953084d8650564cd2600000000000003b8e9aea0976240000002ac4694112b29a95869165a71361d624960101ad4aad0885846584e92a5c51c0d71d00000006bab29400000009b1231b34ced45a17109aa4a1100000000000000b08e448b59dba80000000000000abb00a9b9124f5d84946af58218a3656cecd9c3362225b100cc68021298a40000004162462000000135156ca6b60a084416d17656b6c00000000000001895cd2290153b8665674000000614cc94ca01529b16852f225398e724b04c42d2b581088a304ae9169ab41500000019dc493400000068f50b2cd079d5b583093274eb280000000000001a9cb39b54e9c5822d8d200000017625294909d470506d61152ac1865894aacae98e8659a5aa1d970219892100000002d8daf30000000e5b626ed5800b152d94012886ea00000000000000000000b926516b5ce48c000000511648e0615111a49248129a892c73128a8e330b00c0ac9101b5932844288000000151562340000006914c597a06cb6d317174d944140000000

/-- The label of a vertex. -/
def theta7 (v : C21 ⊕ C21) (i j : Fin 3) : ℤ :=
  look 3 0 th7
    ((Sum.elim (fun p : ZMod 21 => p.val) (fun l : ZMod 21 => 21 + l.val) v * 3 + i) * 3 + j)

theorem flag7 : ∀ (p l : C21), p ∈ l → ∀ i j : Fin 3,
    (theta7 (.inl p) i j - theta7 (.inr l) i j -
      look 3 0 u7 ((ZMod.val (n := 21) p * 21 + ZMod.val (n := 21) l) * 3 + i) *
      look 3 0 w7 ((ZMod.val (n := 21) p * 21 + ZMod.val (n := 21) l) * 3 + j)) % 7 = 0 := by
  decide +kernel

theorem anti7 : ∀ (p l : C21), p ∉ l → ∀ i j : Fin 3,
    (∑ k : Fin 3, look 3 0 g7
        (((ZMod.val (n := 21) p * 21 + ZMod.val (n := 21) l) * 3 + i) * 3 + k) *
      (theta7 (.inl p) k j - theta7 (.inr l) k j) - if i = j then 1 else 0) % 7 = 0 := by
  decide +kernel

/-- A certificate for the plane of order four over every field of
characteristic seven. -/
def pg4Cert (K : Type) [Field K] [CharP K 7] : PlaneCert K C21 C21 (Fin 3 → K) :=
  tableCert 7 (by exact_mod_cast CharP.cast_eq_zero K 7) theta7
    (fun p l i => look 3 0 u7 ((ZMod.val (n := 21) p * 21 + ZMod.val (n := 21) l) * 3 + i))
    (fun p l j => look 3 0 w7 ((ZMod.val (n := 21) p * 21 + ZMod.val (n := 21) l) * 3 + j))
    (fun p l i k => look 3 0 g7
      (((ZMod.val (n := 21) p * 21 + ZMod.val (n := 21) l) * 3 + i) * 3 + k))
    flag7 anti7

/-- **Order four across characteristics, upper bound.** Over a field of
characteristic seven, no linear code on the plane of order four sends more
than `5 / 48` symbols per antiflag per slot. -/
theorem pg4_exact [CharP K 7] {B M : ℕ} {A : C21 ⊕ C21 → Type} [∀ v, AddCommGroup (A v)]
    [∀ v, Module K (A v)] (C : (incPorts C21 C21 (Fin B) (Fin M)).LinearND A K) :
    48 * B ≤ 5 * M := by
  have h := (pg4Cert K).rate C
  rw [order4] at h
  omega

/-- Geodesic routing on the plane of order four, over every field. -/
theorem pg4_attains (K : Type) [Field K] :
    Nonempty ((incPorts C21 C21 (Fin 5) (Fin 48)).LinearND
      (fun _ => Anti C21 C21 × Fin 5 → K) K) :=
  plane_routing K (by rw [Nat.card_fin, order4]) (by rw [Nat.card_fin, order4]; norm_num)

/-- **The plane of order four has linear capacity exactly `5 / 48` in
characteristic seven**, a characteristic other than its own. -/
theorem pg4_capacity (K : Type) [Field K] [CharP K 7] :
    (∀ (B M : ℕ) (A : C21 ⊕ C21 → Type) [∀ v, AddCommGroup (A v)] [∀ v, Module K (A v)],
      (incPorts C21 C21 (Fin B) (Fin M)).LinearND A K → 48 * B ≤ 5 * M) ∧
    Nonempty ((incPorts C21 C21 (Fin 5) (Fin 48)).LinearND
      (fun _ => Anti C21 C21 × Fin 5 → K) K) :=
  ⟨fun _ _ _ _ _ C => pg4_exact C, pg4_attains K⟩

end OrderFour

end RhoFloor.LinearNetworkCapacity
