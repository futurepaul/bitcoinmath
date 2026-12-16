module
public import RhoFloor.Frontier.Track97Derivative
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
noncomputable section
namespace RhoFloor.Track97
open Finset
open scoped Classical

def bucket {s d : ℕ} (tag : Fin s → Fin d) :
    (Fin s → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) where
  toFun v j := ∑ i ∈ univ with tag i = j, v i
  map_add' u v := by ext j; simp [sum_add_distrib]
  map_smul' c v := by ext j; simp [mul_sum]

theorem bucket_onto {s d : ℕ} {tag : Fin s → Fin d} (ht : Function.Surjective tag) :
    Function.Surjective (bucket tag) := by
  choose rep hr using ht
  intro v
  refine ⟨fun i => if rep (tag i) = i then v (tag i) else 0, ?_⟩
  funext j
  change ∑ i ∈ univ with tag i = j, _ = v j
  rw [sum_eq_single (rep j)]
  · simp [hr]
  · intro i hi hne
    simp [(mem_filter.mp hi).2, Ne.symm hne]
  · simp [hr]

theorem kernel_size {K : Type} [Field K] [Fintype K] {s d : ℕ}
    (f : (Fin s → K) →ₗ[K] (Fin d → K)) (h : Function.Surjective f) :
    Module.finrank K f.ker = s-d ∧ Fintype.card f.ker = Fintype.card K ^ (s-d) := by
  have rank := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin] at rank
  have he : Module.finrank K f.ker = s-d := by omega
  exact ⟨he, by rw [Module.card_eq_pow_finrank (K := K), he]⟩

theorem selector_size {s d : ℕ} {tag : Fin s → Fin d} (ht : Function.Surjective tag) :
    Module.finrank (ZMod 2) (bucket tag).ker = s-d ∧
    Fintype.card (bucket tag).ker = 2^(s-d) ∧
    (Fintype.card (bucket tag).ker : ZMod 2) = if d = s then 1 else 0 := by
  obtain ⟨hd,hc⟩ := kernel_size (K := ZMod 2) (bucket tag) (bucket_onto ht)
  rw [ZMod.card] at hc
  refine ⟨hd,hc,?_⟩
  have hds : d ≤ s := by simpa using Fintype.card_le_of_surjective tag ht
  rw [hc, Nat.cast_pow, CharP.cast_eq_zero (ZMod 2) 2]
  split
  · subst d; simp
  · exact zero_pow (by omega)

theorem parity_pin {K : Type} [Zero K] {s d : ℕ} (tag : Fin s → Fin d)
    (x : Fin d → K) (hx : Function.Injective x) (z : Fin s → ZMod 2) :
    ((∑ i, z i) = 0 ∧ ∀ j, x j ≠ 0 → bucket tag z j = 0) ↔ z ∈ (bucket tag).ker := by
  have he : ∑ j, bucket tag z j = ∑ i, z i := sum_fiberwise univ tag z
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨hp,h⟩
    funext j
    by_cases hz : x j = 0
    · rw [sum_eq_single j] at he
      · exact he.trans hp
      · intro k _ hk
        exact h k fun e => hk (hx (e.trans hz.symm))
      · simp
    exact h j hz
  intro h
  rw [h] at he ⊢
  simp [← he]

-- Zero is a unit factor. The extra zero corrects precisely the odd total.
theorem zero_repair {K : Type} [Fintype K] [Zero K] [DecidableEq K] (m : K → ZMod 2)
    (s : ℕ) (total : ∑ x, m x = s) :
    (∀ x, x ≠ 0 → m x = 0) ↔ ∀ x, m x + (if x = 0 then (s:ZMod 2) else 0) = 0 := by
  constructor
  · intro h x
    rw [Fintype.sum_eq_single 0 h] at total
    by_cases hx : x = 0
    · simp [hx, total, CharTwo.add_self_eq_zero]
    simp [hx, h x hx]
  intro h x hx
  simpa [hx] using h x

theorem masked_row {K : Type} [Zero K] [DecidableEq K] {s : ℕ}
    (x : Fin s → K) (z : Fin s → ZMod 2) {a : K} (ha : a ≠ 0) :
    (∑ i, if (if z i = 1 then x i else 0) = a then (1 : ZMod 2) else 0) =
    ∑ i ∈ univ with x i = a, z i := by
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) (z i) with hi|hi <;>
    simp [hi, Ne.symm ha]

-- Inversion is proved directly from column orthogonality over the symbol field.
theorem fourier_invert {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    (L D : I → I → K)
    (orth : ∀ i j, ∑ u, D i u * L u j = if i = j then 1 else 0)
    (x : I → K) (i : I) :
    ∑ u, D i u * (∑ j, L u j * x j) = x i := by
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, orth]
  simp

theorem profile {I J K P : Type} [Fintype I] [DecidableEq I] [Field K]
    (addr : I → I) (pay want : I → P) (phase : P → J → K)
    (sep : Function.Injective phase) (nonzero : ∀ i, phase (want i) ≠ 0)
    (recover : ∀ i j, ∑ u ∈ univ with addr u = i, phase (pay u) j = phase (want i) j) :
    Function.Bijective addr ∧ ∀ u, pay u = want (addr u) := by
  have onto : Function.Surjective addr := by
    intro i
    by_contra hn
    apply nonzero i
    funext j
    rw [← recover]
    apply sum_eq_zero
    intro u hu
    exact (hn ⟨u,(mem_filter.mp hu).2⟩).elim
  have bij := (Fintype.bijective_iff_surjective_and_card addr).mpr ⟨onto,rfl⟩
  refine ⟨bij,?_⟩
  intro u
  apply sep
  funext j
  rw [← recover, sum_eq_single u]
  · intro v hv h
    exact (h (bij.1 (mem_filter.mp hv).2)).elim
  · simp

theorem selector_sum {K : Type} [Zero K] [DecidableEq K] {s d : ℕ}
    (tag : Fin s → Fin d) (ht : Function.Surjective tag)
    (x : Fin d → K) (hx : Function.Injective x) :
    (∑ z : Fin s → ZMod 2, if (∑ i, z i) = 0 ∧
        ∀ j, x j ≠ 0 → bucket tag z j = 0 then (1 : ZMod 2) else 0) =
    if d = s then 1 else 0 := by
  have e := (selector_size ht).2.2
  rw [← e]
  simp_rw [parity_pin tag x hx]
  rw [sum_boole]
  congr 1
  exact (Fintype.card_subtype _).symm

theorem eval_onto {K : Type} [Field K] {s d : ℕ} (h : d ≤ s)
    (x : Fin d → K) (hx : Function.Injective x) (y : Fin d → K) :
    ∃ a : Fin s → K, ∀ i, ∑ j, x i ^ j.val * a j = y i := by
  classical
  let A := Matrix.vandermonde x
  have hu : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    exact hx
  let c := A⁻¹.mulVec y
  have hc : A.mulVec c = y := by
    unfold c
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det A |>.mp hu),
      Matrix.one_mulVec]
  refine ⟨fun j => if hj : j.val < d then c ⟨j.val,hj⟩ else 0,?_⟩
  intro i
  rw [← congrFun hc i]
  change _ = ∑ j : Fin d, A i j * c j
  symm
  refine Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ ?_ ?_
  · intro j hj
    have hn : ¬ j.val < d := fun e => hj ⟨⟨j.val,e⟩,rfl⟩
    simp [hn]
  intro j
  simp [A, Matrix.vandermonde_apply]

def evaluate {K : Type} [Field K] (s : ℕ) {d : ℕ} (x : Fin d → K) :
    (Fin s → K) →ₗ[K] (Fin d → K) where
  toFun a i := ∑ j, x i ^ j.val * a j
  map_add' a b := by ext i; simp [mul_add,sum_add_distrib]
  map_smul' c a := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    apply sum_congr rfl
    intros
    ring

theorem eval_parity {K : Type} [Field K] [CharP K 2] [Fintype K]
    {s d : ℕ} (h : d ≤ s) (x : Fin d → K) (hx : Function.Injective x) :
    Fintype.card (evaluate s x).ker = Fintype.card K ^ (s-d) ∧
    (Fintype.card (evaluate s x).ker : ZMod 2) = if d = s then 1 else 0 := by
  have onto : Function.Surjective (evaluate s x) := by
    intro y
    obtain ⟨a,ha⟩ := eval_onto h x hx y
    exact ⟨a,funext ha⟩
  have e := (kernel_size _ onto).2
  refine ⟨e,?_⟩
  have hc : (Fintype.card K : ZMod 2) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod 2) 2 _).mpr
      ((CharP.cast_eq_zero_iff K 2 _).mp (Nat.cast_card_eq_zero K))
  rw [e,Nat.cast_pow,hc]
  split
  · subst d; simp
  · exact zero_pow (by omega)

end RhoFloor.Track97
