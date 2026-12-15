module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace RhoFloor.Track73
open Finset Module
noncomputable section

abbrev F := ZMod 2
abbrev Bits (n : ℕ) := Fin n → F
variable {m n d e : ℕ}

def volume (n d : ℕ) := ∑ i ∈ range (d+1), n.choose i
def sets (n d : ℕ) := (univ : Finset (Finset (Fin n))).filter fun s => s.card ≤ d

theorem count_sets : Fintype.card ↥(sets n d) = volume n d := by
  rw [Fintype.card_coe, volume]
  have h : Set.MapsTo Finset.card (sets n d : Set (Finset (Fin n))) (range (d+1)) := by
    intro a ha
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ha).2)
  rw [card_eq_sum_card_fiberwise h]
  apply sum_congr rfl
  intro i hi
  have eq : (sets n d).filter (fun a => a.card = i) = powersetCard i univ := by
    ext a
    simp only [sets,mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ]
    exact ⟨And.right, fun he => ⟨he ▸ Nat.le_of_lt_succ (mem_range.mp hi), he⟩⟩
  rw [eq,card_powersetCard,card_univ,Fintype.card_fin]

def mon (s : Finset (Fin n)) (x : Bits n) : F := ∏ i ∈ s, x i

def rm (n d : ℕ) := Submodule.span F (Set.range fun s : sets n d => mon s.val)

theorem mon_mem {s : Finset (Fin n)} (h : s.card ≤ d) : mon s ∈ rm n d :=
  Submodule.subset_span ⟨⟨s,mem_filter.mpr ⟨mem_univ _,h⟩⟩,rfl⟩

theorem bit01 (x : F) : x = 0 ∨ x = 1 := by revert x; decide

theorem mon_mul (s t : Finset (Fin n)) : mon s * mon t = mon (s ∪ t) := by
  funext x
  simp only [Pi.mul_apply,mon]
  rw [← prod_union_inter]
  by_cases h : ∃ i ∈ s ∩ t, x i = 0
  · obtain ⟨i,hi,hx⟩ := h
    rw [prod_eq_zero (mem_union_left t (mem_inter.mp hi).1) hx,zero_mul]
  rw [prod_eq_one (s := s ∩ t) (f := x)
    (fun i hi => (bit01 _).resolve_left fun he => h ⟨i,hi,he⟩),mul_one]

theorem rm_mul {p q : Bits n → F} (hp : p ∈ rm n d) (hq : q ∈ rm n e) :
    p * q ∈ rm n (d+e) := by
  induction hp using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
  | mem a ha =>
    obtain ⟨s,rfl⟩ := ha
    induction hq using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
    | mem b hb =>
      obtain ⟨t,rfl⟩ := hb
      rw [mon_mul]
      exact mon_mem ((card_union_le _ _).trans (Nat.add_le_add
        (mem_filter.mp s.property).2 (mem_filter.mp t.property).2))

def Dense (G : Bits m → Bits n) : Prop := ∀ i, (fun x => G x i) ∈ rm m 2

theorem pull_monomial {G : Bits m → Bits n} (hg : Dense G) (s : Finset (Fin n))
    (h : s.card ≤ d) : (fun x => mon s (G x)) ∈ rm m (2*d) := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    have he : (fun x => mon ∅ (G x)) = mon (n := m) ∅ := by funext x; simp [mon]
    rw [he]; exact mon_mem (Nat.zero_le _)
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at h
    have ht := rm_mul (hg i) (ih (d := d-1) (by omega))
    rw [show 2 + 2*(d-1) = 2*d by omega] at ht
    simpa only [mon,prod_insert hi,Pi.mul_def] using ht

def poly (c : sets n d → F) (y : Bits n) : F := ∑ s, c s * mon s.val y

def indicator (s : Finset (Fin n)) : Bits n := fun i => if i ∈ s then 1 else 0

theorem minimal_witness {c : sets n d → F} (hc : ∃ i, c i ≠ 0) :
    ∃ s : sets n d, poly c (indicator s.val) = 1 := by
  classical
  let U := univ.filter fun i => c i ≠ 0
  obtain ⟨i,hi⟩ := hc
  obtain ⟨s,hs,hmin⟩ := exists_min_image U (fun i => i.val.card)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  refine ⟨s,?_⟩
  rw [poly,sum_eq_single s]
  · rw [(bit01 _).resolve_left (mem_filter.mp hs).2,one_mul]
    exact prod_eq_one fun j hj => ite_eq_left hj
  · intro t _ hne
    by_cases he : c t = 0
    · rw [he,zero_mul]
    have h : ¬ t.val ⊆ s.val := fun hsub => hne (Subtype.ext (eq_of_subset_of_card_le
      hsub (hmin t (mem_filter.mpr ⟨mem_univ _,he⟩))))
    obtain ⟨j,hj,hj'⟩ := not_subset.mp h
    exact mul_eq_zero_of_right _ (prod_eq_zero hj (ite_eq_right hj'))
  simp

/-- A nonzero annihilator together with an avoided vector of weight at most d. -/
def Annihilator (G : Bits m → Bits n) (d : ℕ) :=
  ∃ (c : sets n d → F) (s : sets n d), (∀ x, poly c (G x) = 0) ∧
    poly c (indicator s.val) = 1 ∧ ∀ x, G x ≠ indicator s.val

theorem annihilator {G : Bits m → Bits n} (hg : Dense G)
    (h : volume m (2*d) < volume n d) : Annihilator G d := by
  classical
  let v (s : sets n d) : rm m (2*d) :=
    ⟨_,pull_monomial hg s.val (mem_filter.mp s.property).2⟩
  have hp : finrank F (rm m (2*d)) ≤ volume m (2*d) := by
    rw [← count_sets]
    exact finrank_range_le_card (R := F) (fun s : sets m (2*d) => mon s.val)
  have hli : ¬LinearIndependent F v := by
    intro hi
    have hu := hi.fintype_card_le_finrank
    rw [count_sets] at hu
    exact (not_le.mpr h) (hu.trans hp)
  obtain ⟨c,hc,hn⟩ := Fintype.not_linearIndependent_iff.mp hli
  obtain ⟨s,hs⟩ := minimal_witness hn
  have hz (x) : poly c (G x) = 0 := by
    have he := congrArg (fun z : rm m (2*d) => z.val x) hc
    simpa [v,poly,Submodule.coe_sum,sum_apply] using he
  exact ⟨c,s,hz,hs,fun x he => zero_ne_one ((hz x).symm.trans (he.symm ▸ hs))⟩

theorem threshold18 {G : Bits 8 → Bits 18} (hg : Dense G) :
    volume 17 2 ≤ volume 8 4 ∧ volume 8 4 = 163 ∧ volume 18 2 = 172 ∧
    18 < Nat.choose 8 2 ∧ Annihilator G 2 :=
  ⟨by decide,by decide,by decide,by decide,annihilator hg (by decide)⟩
