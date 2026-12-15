module

public import RhoFloor.Frontier.Track89Twin
public import Mathlib.Combinatorics.Configuration
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

@[expose] public section
namespace RhoFloor.Track89
open Finset Configuration Configuration.ProjectivePlane
open scoped LinearAlgebra.Projectivization
noncomputable section

variable {A B : Type}

private theorem other_neighbor (p : A → Prop) [Finite A] (h : 2 < Nat.card {x // p x})
    (a b : A) : ∃ c, p c ∧ c ≠ a ∧ c ≠ b := by
  classical
  let := Fintype.ofFinite {x // p x}
  rw [Nat.card_eq_fintype_card] at h
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩,hne⟩ := Fintype.two_lt_card_iff.mp h
  simp only [ne_eq,Subtype.mk.injEq] at hne
  by_contra! hn
  have := hn u hu
  have := hn v hv
  have := hn w hw
  by_cases ha : u = a <;> by_cases hb : v = a <;> by_cases hc : w = a <;> grind

private theorem force_loop : ∀ a b c d e f : TwinColor,
    a ≠ 0 → b ≠ 0 → c ≠ 0 → e ≠ 0 → f ≠ 0 →
    dotTwo a d = 1 → dotTwo b d ≠ 1 → dotTwo b e ≠ 1 →
    dotTwo c e ≠ 1 → dotTwo c f ≠ 1 → dotTwo a f ≠ 1 → False := by
  have same : ∀ x y z : TwinColor, x ≠ 0 → y ≠ 0 → z ≠ 0 →
      dotTwo x z ≠ 1 → dotTwo y z ≠ 1 → x = y := by
    rintro ⟨u,v⟩ ⟨w,q⟩ ⟨l,t⟩
    have splitBit : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
    rcases splitBit u with rfl|rfl <;> rcases splitBit v with rfl|rfl <;>
      rcases splitBit w with rfl|rfl <;> rcases splitBit q with rfl|rfl <;>
      rcases splitBit l with rfl|rfl <;> rcases splitBit t with rfl|rfl <;> decide +kernel
  intro a b c d e f ha hb hc he hf had hbd hbe hce hcf haf
  exact hbd (by rw [same b c e hb hc he hbe hce,same c a f hc ha hf hcf haf]; exact had)

theorem twin_hexagon (R : A → B → Prop) (P : Finset (A × B)) (a b c : A) (d e f : B)
    (had : R a d) (hbd : R b d) (hbe : R b e) (hce : R c e) (hcf : R c f) (haf : R a f)
    (hp : ∀ z ∈ P, R z.1 z.2)
    (h₁ : (a,d) ∈ P) (h₂ : (b,d) ∉ P) (h₃ : (b,e) ∉ P)
    (h₄ : (c,e) ∉ P) (h₅ : (c,f) ∉ P) (h₆ : (a,f) ∉ P)
    (hb : activeL P b) (hc : activeL P c) (he : activeR P e) (hf : activeR P f) :
    ¬ twinHit R P := by
  rintro ⟨u,v,h⟩
  have hl (x) (ha : activeL P x) : u x ≠ 0 := by
    obtain ⟨y,hy⟩ := ha
    intro hz
    have := (h x y (hp _ hy)).mpr hy
    simp [hz,dotTwo] at this
  have hr (y) (ha : activeR P y) : v y ≠ 0 := by
    obtain ⟨x,hx⟩ := ha
    intro hz
    have := (h x y (hp _ hx)).mpr hx
    simp [hz,dotTwo] at this
  exact force_loop _ _ _ _ _ _ (hl a ⟨d,h₁⟩) (hl b hb) (hl c hc) (hr e he) (hr f hf)
    ((h _ _ had).mpr h₁) (mt (h _ _ hbd).mp h₂) (mt (h _ _ hbe).mp h₃)
    (mt (h _ _ hce).mp h₄) (mt (h _ _ hcf).mp h₅) (mt (h _ _ haf).mp h₆)

theorem plane_witness (A B : Type) [Membership A B] [ProjectivePlane A B] [Finite A] [Finite B] :
    ∃ P : Finset (A × B), P.card ≤ 5 ∧ (∀ z ∈ P, z.1 ∈ z.2) ∧
      ¬twinHit (fun a b => a ∈ b) P := by
  classical
  obtain ⟨a,b,c,_,e,_,ha,_,_,hb,ht,_,hc,hn⟩ := @exists_config A B _ _
  have hab : a ≠ b := by rintro rfl; contradiction
  have hac : a ≠ c := by rintro rfl; contradiction
  have hbc : b ≠ c := by rintro rfl; contradiction
  obtain ⟨d,⟨had,hbd⟩,_⟩ := HasLines.existsUnique_line A B a b hab
  obtain ⟨f,⟨haf,hcf⟩,_⟩ := HasLines.existsUnique_line A B a c hac
  have hde : d ≠ e := by rintro rfl; contradiction
  have hfe : f ≠ e := by rintro rfl; contradiction
  have hdf : d ≠ f := by
    rintro rfl
    exact (Nondegenerate.eq_or_eq hbd hcf hb hc).elim hbc hde
  obtain ⟨g,hg,hgd,hge⟩ := other_neighbor (fun l : B => b ∈ l) (two_lt_lineCount B b) d e
  obtain ⟨l,hl,hle,hlf⟩ := other_neighbor (fun l : B => c ∈ l) (two_lt_lineCount B c) e f
  obtain ⟨u,hu,hub,huc⟩ := other_neighbor (fun x : A => x ∈ e) (two_lt_pointCount A e) b c
  obtain ⟨v,hv,hva,hvc⟩ := other_neighbor (fun x : A => x ∈ f) (two_lt_pointCount A f) a c
  let P := ({(a,d),(b,g),(c,l),(u,e),(v,f)} : Finset (A × B))
  have hp : ∀ z ∈ P, z.1 ∈ z.2 := by
    intro z hz
    simp only [P,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl <;> assumption
  refine ⟨P,card_le_five,hp,twin_hexagon _ P a b c d e f had hbd hb hc hcf haf hp
    ?_ ?_ ?_ ?_ ?_ ?_ ⟨g,?_⟩ ⟨l,?_⟩ ⟨u,?_⟩ ⟨v,?_⟩⟩
  all_goals simp only [P,mem_insert,mem_singleton,Prod.mk.injEq]; grind

def missedWeights (R : A → B → Prop) : Set ℕ := {w | ∃ P : Finset (A × B),
  P.card = w ∧ (∀ z ∈ P, R z.1 z.2) ∧ ¬twinHit R P}

theorem plane_minimum (A B : Type) [Membership A B] [ProjectivePlane A B] [Finite A] [Finite B] :
    IsLeast (missedWeights (fun (a : A) (b : B) => a ∈ b)) 5 := by
  have low : ∀ w ∈ missedWeights (fun (a : A) (b : B) => a ∈ b), 5 ≤ w := by
    rintro w ⟨P,rfl,hp,hn⟩
    by_contra h
    exact hn (twin_four _ _ (fun _ _ _ _ => Nondegenerate.eq_or_eq) hp (by omega))
  obtain ⟨P,hc,hp,hn⟩ := plane_witness A B
  exact ⟨⟨P,le_antisymm hc (low _ ⟨P,rfl,hp,hn⟩),hp,hn⟩,fun {_} => low _⟩

theorem projective_minimum (K : Type) [Field K] [Finite K] :
    IsLeast (missedWeights (fun (a b : ℙ K (Fin 3 → K)) => a ∈ b)) 5 := by
  classical
  exact plane_minimum _ _
