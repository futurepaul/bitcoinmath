module

public import RhoFloor.Frontier.Track79Partial

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

namespace Grass
open Matrix Function
variable {J : Type} [LinearOrder J] {k : ℕ}

abbrev Edge (J : Type) (k : ℕ) := {s : Finset J // s.card = k}
abbrev Form (J : Type) (k : ℕ) := Word (Edge J k)
abbrev Frame (J : Type) (k : ℕ) := J → Word (Fin k)

def enumeration (s : Edge J k) := s.val.orderEmbOfFin s.property
@[simp] theorem enum_mem (s : Edge J k) (i : Fin k) : enumeration s i ∈ s.val :=
  (s.val.orderIsoOfFin s.property i).property

theorem enum_range (s : Edge J k) : Set.range (enumeration s) = ↑s.val :=
  range_orderEmbOfFin _ _

def select (A : Frame J k) (t : Fin k → J) := Matrix.of (A ∘ t)
def plucker (A : Frame J k) : Form J k := fun s => (select A (enumeration s)).det
def Cone (p : Form J k) := ∃ A, plucker A = p

def edgeOf (t : Fin k → J) (ht : Injective t) : Edge J k :=
  ⟨univ.image t,by rw [card_image_of_injective _ ht,card_univ,Fintype.card_fin]⟩
def entry (p : Form J k) (t : Fin k → J) : Bit :=
  if ht : Injective t then p (edgeOf t ht) else 0

theorem minor (A : Frame J k) (t : Fin k → J) :
    entry (plucker A) t = (select A t).det := by
  classical
  unfold entry
  split
  next ht =>
    let s := edgeOf t ht
    have er : Set.range t = Set.range (enumeration s) := by
      rw [enum_range]; ext x; simp [s,edgeOf]
    let σ := (Equiv.ofInjective t ht).trans
      ((Set.equivOfEq er).trans (Equiv.ofInjective _ (enumeration s).injective).symm)
    have hs (i : Fin k) : enumeration s (σ i) = t i := by
      exact congrArg Subtype.val ((Equiv.ofInjective _ (enumeration s).injective).apply_symm_apply
        (Set.equivOfEq er (Equiv.ofInjective t ht i)))
    have he : select A t = (select A (enumeration s)).submatrix σ id := by
      ext i j; simp [select,hs]
    rw [he,det_permute]
    change _ = _ * plucker A s
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;>
      simp [h,ZMod.neg_eq_self_mod_two,s]
  next ht =>
    unfold Injective at ht
    push Not at ht
    obtain ⟨i,j,h,hn⟩ := ht
    exact (det_zero_of_row_eq hn (show select A t i = select A t j by funext z; simp [select,h])).symm

theorem entry_enum (s : Edge J k) (p : Form J k) : entry p (enumeration s) = p s := by
  rw [entry,dite_eq_left (enumeration s).injective]
  congr 1
  apply Subtype.ext
  ext x
  change x ∈ univ.image (enumeration s) ↔ _
  simpa [Set.ext_iff] using Set.ext_iff.mp (enum_range s) x

def standard (t : Fin k → J) : Frame J k := fun j i => if j = t i then 1 else 0

theorem standard_id {t : Fin k → J} (ht : Injective t) : select (standard t) t = 1 := by
  ext i j; simp [select,standard,ht.eq_iff,Matrix.one_apply]

theorem basis_form (s : Edge J k) : plucker (standard (enumeration s)) = unitBit s := by
  funext t
  by_cases h : t = s
  · subst t; simp [plucker,standard_id (enumeration s).injective,unitBit]
  have hn : ¬t.val ⊆ s.val := fun he =>
    h (Subtype.ext (eq_of_subset_of_card_le he (by rw [s.property,t.property])))
  obtain ⟨x,hx,hxs⟩ := not_subset.mp hn
  obtain ⟨i,rfl⟩ := (show x ∈ Set.range (enumeration t) by rw [enum_range]; exact hx)
  have hz : ∀ j, select (standard (enumeration s)) (enumeration t) i j = 0 := by
    intro j
    have he : enumeration t i ≠ enumeration s j := fun he => hxs (he.symm ▸ enum_mem s j)
    simp [select,standard,he]
  rw [plucker,det_eq_zero_of_row_eq_zero i hz,unitBit,Pi.single_eq_of_ne h]

theorem origin (hk : 0 < k) : Cone (0 : Form J k) := by
  have : NeZero k := ⟨hk.ne'⟩
  exact ⟨0,funext fun _ => Matrix.det_zero⟩

theorem chart {p : Form J k} (hp : Cone p) {t : Fin k → J} (ht : entry p t = 1) :
    ∃ A, select A t = 1 ∧ plucker A = p := by
  obtain ⟨A,rfl⟩ := hp
  rw [minor] at ht
  let B := (select A t)⁻¹
  let C : Frame J k := Matrix.of A * B
  have e (u : Fin k → J) : select C u = select A u * B :=
    Matrix.submatrix_mul (Matrix.of A) B u id id bijective_id
  refine ⟨C,by rw [e]; exact Matrix.mul_nonsing_inv _ (by rw [ht]; exact isUnit_one),?_⟩
  funext s
  simp [plucker,e,B,Matrix.det_nonsing_inv,ht]

theorem recover {t : Fin k → J} {A : Frame J k} (ha : select A t = 1) (v : J) (i : Fin k) :
    entry (plucker A) (update t i v) = A v i := by
  have he : select A (update t i v) = (select A t).updateRow i (A v) := by
    ext j w
    by_cases h : j = i <;> simp [select,Matrix.updateRow_apply,h]
  rw [minor,he,ha]
  have hv : (∑ j, A v j • (1 : Matrix (Fin k) (Fin k) Bit) j) = A v := by
    funext j
    simp [Matrix.one_apply]
  simpa only [hv,det_one,smul_eq_mul,mul_one] using det_updateRow_sum 1 i (A v)

theorem chart_unique {t : Fin k → J} {A B : Frame J k}
    (ha : select A t = 1) (hb : select B t = 1) (he : plucker A = plucker B) : A = B := by
  funext v i
  rw [← recover ha,← recover hb,he]

variable [Fintype J]
open Classical in
def points (J : Type) [Fintype J] [LinearOrder J] (k : ℕ) : Finset (Form J k) :=
  univ.filter Cone

@[simp] theorem mem_points (p : Form J k) : p ∈ points J k ↔ Cone p := by simp [points]

theorem chart_sum (t : Fin k → J) (f : Form J k → Bit) :
    ∑ p ∈ points J k with entry p t = 1, f p =
      ∑ A : Frame J k with select A t = 1, f (plucker A) := by
  symm
  apply sum_bij (fun A _ => plucker A)
  · intro A h
    exact mem_filter.mpr ⟨(mem_points _).mpr ⟨A,rfl⟩,by rw [minor,(mem_filter.mp h).2,det_one]⟩
  · intro A h B g
    exact chart_unique (mem_filter.mp h).2 (mem_filter.mp g).2
  · intro p h
    obtain ⟨A,ha,hp⟩ := chart ((mem_points _).mp (mem_filter.mp h).1) (mem_filter.mp h).2
    exact ⟨A,mem_filter.mpr ⟨mem_univ _,ha⟩,hp⟩
  · intros; rfl

end Grass

end
end RhoFloor.Track79
