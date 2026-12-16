module

public import RhoFloor.Frontier.Track99Circuit
public import RhoFloor.Frontier.Track99Witnesses

@[expose] public section
open Finset Module
namespace RhoFloor.Track99

/-- The order D+1 difference criterion for degree at most D.
Repeated or dependent increments cancel in pairs in characteristic two. -/
def lowDegree (r D : ℕ) (f : Cube r → ZMod 2) : Prop :=
  ∀ (y : Cube r) (L : Cube (D+1) →ₗ[ZMod 2] Cube r), ∑ z, f (y+L z) = 0

abbrev flatIndex (n r : ℕ) :=
  Cube n × {L : Cube r →ₗ[ZMod 2] Cube n // Function.Injective L}

open scoped Classical in
/-- All affine parametrizations of a fixed dimension. Failure counts
are on descriptions, so redundant random seeds are counted separately. -/
theorem high_degree_circuit (n r J s : ℕ) (ε : ℝ) (pool seed grow : Finset ℕ)
    (F : ℕ → Cube n → ZMod 2) (catalogue : Finset (Cube r → ZMod 2)) (m : ℕ)
    (bill : (s : ℝ) ≤ (1+ε)*n) (valid : ∀ i ∈ pool, realizes n s (F i))
    (complete : ∀ g, lowDegree r (2*J) g → g ∈ catalogue)
    (point : ∀ a : flatIndex n r, ∀ g ∈ catalogue,
      ((pool \ (seed ∪ grow)).filter (fun i => (fun x => F i (a.1 + a.2.val x)) = g)).card ≤ m)
    (slack : seed.card + grow.card + Nat.card (flatIndex n r) * (catalogue.card*m) < pool.card) :
    ∃ f : Cube n → ZMod 2, realizes n s f ∧ (s : ℝ) ≤ (1+ε)*n ∧
      ∀ (x : Cube n) (A : Cube r →ₗ[ZMod 2] Cube n), Function.Injective A →
        ¬ lowDegree r (2*J) (fun z => f (x + A z)) := by
  classical
  have : Finite (Cube r →ₗ[ZMod 2] Cube n) :=
    Finite.of_injective (fun L : Cube r →ₗ[ZMod 2] Cube n => (L : Cube r → Cube n))
      (fun _ _ h => LinearMap.ext (congrFun h))
  let _ := Fintype.ofFinite (flatIndex n r)
  let test := fun g => if lowDegree r (2*J) g then 0 else 2*J+1
  let out := fun i (a : flatIndex n r) x => F i (a.1 + a.2.val x)
  rw [Nat.card_eq_fintype_card] at slack
  obtain ⟨i,hi,pay,ok⟩ := all_flats pool seed grow univ (fun _ => catalogue)
    (fun _ => s) out test n J catalogue.card m ε (fun _ _ => bill)
    (by
      intro a _ c _ h
      apply complete
      by_contra ne
      simp [test,ne] at h)
    (fun _ _ => le_rfl) (fun a _ => point a) (by rwa [card_univ])
  refine ⟨F i,valid i hi,pay,fun x A h bad => ?_⟩
  have high := ok (x,⟨A,h⟩) (mem_univ _)
  change 2*J < if lowDegree _ _ (fun z => F i (x + A z)) then 0 else 2*J+1 at high
  rw [ite_eq_left bad] at high
  omega

def cubicWord (x : Cube 3) : ZMod 2 := (x 0 * x 1) * x 2

theorem cubic_bill : realizes 3 2 cubicWord := by
  let e := fun i : Fin 3 => (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 3 => ZMod 2) i)
  let raw : Cube 3 →ₗ[ZMod 2] Cube 5 := LinearMap.pi ![e 0, e 1, 0, e 2, 0]
  let g := fun (i : ℕ) (x : Cube 3) => if i = 0 then x 0 * x 1 else cubicWord x
  let w := fun (k j : ℕ) => if k = 2*(j+1) then (1:ZMod 2) else 0
  refine ⟨raw,g,0,w,?_⟩
  dsimp only
  constructor
  · intro i x
    fin_cases i <;> simp [raw,e,g,w,cubicWord]
  · intro x
    simp [raw,e,g,w,Finset.sum_range_succ]

theorem cubic_all_flats (x : Cube 3) (L : Cube 3 →ₗ[ZMod 2] Cube 3) (h : Function.Injective L) :
    ¬ lowDegree 3 2 (fun z => cubicWord (x + L z)) := by
  intro low
  have v := low 0 LinearMap.id
  let perm := (Equiv.ofBijective L (Finite.injective_iff_bijective.mp h)).trans (Equiv.addLeft x)
  have e : ∑ z, cubicWord (x + L z) = 1 := cubic_flat_witness perm
  simp only [LinearMap.id_apply,zero_add] at v
  exact one_ne_zero (e.symm.trans v)

theorem finite_flat_bank :
    ∃ f : Cube 3 → ZMod 2, realizes 3 2 f ∧ (2:ℝ) ≤ (1+1/10)*3 ∧
      ∀ (x : Cube 3) (L : Cube 3 →ₗ[ZMod 2] Cube 3), Function.Injective L →
        ¬ lowDegree 3 (2*1) (fun z => f (x + L z)) := by
  classical
  let cat := univ.filter (fun g => lowDegree 3 (2*1) g)
  apply high_degree_circuit 3 3 1 2 (1/10) {0} ∅ ∅ (fun _ => cubicWord) cat 0
    (by norm_num) (fun _ _ => cubic_bill) (fun _ h => mem_filter.mpr ⟨mem_univ _,h⟩)
  · intro a g hg
    have ne : (fun x => cubicWord (a.1+a.2.val x)) ≠ g := by
      intro e
      subst g
      exact cubic_all_flats _ _ a.2.property (mem_filter.mp hg).2
    simp
    exact ne
  simp

end RhoFloor.Track99
