module

public import RhoFloor.Frontier.Track76Cuts
public import Mathlib.Data.Fintype.Sets

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
open Finset
open scoped Classical

structure Pairs (V E : Type) where
  l : E → V
  r : E → V
  ne : ∀ e, l e ≠ r e

variable {V E I J : Type} [Fintype E] [Fintype I] [Fintype J]
variable (G : Pairs V E) (D : Pairs V I)

def crossing (p : V → J) : ℝ := ∑ e : E, if p (G.l e) ≠ p (G.r e) then 1 else 0

def edgeCut (S : Set V) := crossing G (fun v => v ∈ S)

def CutBound (c : ℝ) := ∀ S, c * edgeCut D S ≤ edgeCut G S

def touch (S : Set V) : ℝ := ∑ e : E, if G.l e ∈ S ∨ G.r e ∈ S then 1 else 0

/-- Coordinates are the cuts constant along all surviving edges. -/
def profile (S : Set V) (v : V) : Set (Set V) :=
  {T | v ∈ T ∧ ∀ e, G.l e ∉ S → G.r e ∉ S → (G.l e ∈ T ↔ G.r e ∈ T)}

def forced (S : Set V) := crossing D (profile G S)

omit [Fintype E] in
theorem separated_cut (S : Set V) (u v : V) :
    profile G S u ≠ profile G S v ↔
      ∃ T : Set V, u ∈ T ∧ v ∉ T ∧
        ∀ e, G.l e ∉ S → G.r e ∉ S → (G.l e ∈ T ↔ G.r e ∈ T) := by
  constructor
  · intro h
    obtain ⟨T,ht⟩ := not_forall.mp (mt Set.ext h)
    simp only [profile,Set.mem_ofPred_eq] at ht
    have he : ∀ e, G.l e ∉ S → G.r e ∉ S → (G.l e ∈ T ↔ G.r e ∈ T) := by
      by_contra hn; exact ht (by simp only [hn,and_false])
    by_cases hu : u ∈ T
    · exact ⟨T,hu,fun hv => ht ⟨fun _ => ⟨hv,he⟩,fun _ => ⟨hu,he⟩⟩,he⟩
    exact ⟨Tᶜ,hu,fun hv => ht ⟨fun x => (hu x.1).elim,fun x => (hv x.1).elim⟩,
      fun e hl hr => not_congr (he e hl hr)⟩
  rintro ⟨T,hu,hv,he⟩ eq
  have h : T ∈ profile G S u := ⟨hu,he⟩
  rw [eq] at h
  exact hv h.1

omit [Fintype E] in
theorem ends_forced (S : Set V) {u v : V} (hne : u ≠ v) (h : u ∈ S ∨ v ∈ S) :
    profile G S u ≠ profile G S v := by
  rcases h with h|h
  · apply (separated_cut G S u v).mpr
    refine ⟨{u},rfl,hne.symm,fun e hl hr => ?_⟩
    simp [show G.l e ≠ u by rintro he; exact hl (he.symm ▸ h),
      show G.r e ≠ u by rintro he; exact hr (he.symm ▸ h)]
  apply Ne.symm
  apply (separated_cut G S v u).mpr
  refine ⟨{v},rfl,hne,fun e hl hr => ?_⟩
  simp [show G.l e ≠ v by rintro he; exact hl (he.symm ▸ h),
    show G.r e ≠ v by rintro he; exact hr (he.symm ▸ h)]

theorem touch_exact (S : Set V) : crossing G (profile G S) = touch G S := by
  apply sum_congr rfl
  intro e _
  have he : profile G S (G.l e) ≠ profile G S (G.r e) ↔ G.l e ∈ S ∨ G.r e ∈ S := by
    refine ⟨fun h => ?_,ends_forced G S (G.ne e)⟩
    obtain ⟨T,hl,hr,ht⟩ := (separated_cut ..).mp h
    by_contra! hn
    exact hr ((ht e hn.1 hn.2).mp hl)
  simp only [he]

theorem partition_cuts (p : V → J) :
    ∑ j, edgeCut G {v | p v = j} = 2*crossing G p := by
  unfold edgeCut crossing
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro e _
  simp only [Set.mem_ofPred_eq]
  by_cases he : p (G.l e) = p (G.r e)
  · simp [he]
  trans ∑ j, ((if p (G.l e) = j then (1:ℝ) else 0) + (if p (G.r e) = j then 1 else 0))
  · apply sum_congr rfl
    intro j _
    by_cases hl : p (G.l e) = j
    · subst j; simp [Ne.symm he]
    simp [hl]
  norm_num [sum_add_distrib,he]

theorem partition_touch (p : V → J) :
    ∑ j, touch G {v | p v = j} = Fintype.card E + crossing G p := by
  unfold touch crossing
  rw [sum_comm,← show (∑ _ : E, (1:ℝ)) = Fintype.card E by simp,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp only [Set.mem_ofPred_eq]
  by_cases he : p (G.l e) = p (G.r e)
  · simp [he]
  have h (j : J) : (if p (G.l e) = j ∨ p (G.r e) = j then (1:ℝ) else 0) =
      (if p (G.l e) = j then 1 else 0) + (if p (G.r e) = j then 1 else 0) := by
    by_cases hl : p (G.l e) = j
    · subst j; simp [Ne.symm he]
    simp [hl]
  refine (sum_congr rfl (fun j _ => h j)).trans ?_
  simp [sum_add_distrib,he]

theorem partition_bound {c : ℝ} (hc : CutBound G D c) (p : V → J) :
    c * crossing D p ≤ crossing G p := by
  have h := sum_le_sum (s := univ) fun j _ => hc {v | p v = j}
  rw [← mul_sum,partition_cuts,partition_cuts] at h
  linarith

variable [Fintype V]

theorem subset_bound {c : ℝ} (hc : CutBound G D c) (S : Set V) :
    c * forced G D S ≤ touch G S := by
  rw [← touch_exact]
  exact partition_bound G D hc _

theorem normalization {c : ℝ} (hc : CutBound G D c) :
    c * Fintype.card I ≤ Fintype.card E := by
  have h := partition_bound G D hc id
  simpa [crossing,G.ne,D.ne] using h

end RhoFloor.Track87
