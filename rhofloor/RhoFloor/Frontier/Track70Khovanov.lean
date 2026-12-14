module

public import RhoFloor.Frontier.Track70Fourier

@[expose] public section

namespace RhoFloor.Track70.Kh
noncomputable section
open Finset Track58

variable {I : Type} [DecidableEq I]

abbrev Cube (I : Type) := I → Bit
abbrev Labels (I : Type) := Cube I → Bit
abbrev Raw (I : Type) := Finset I → Labels I

def flip (i : I) (x : Cube I) := x + Pi.single i 1

def LinearBit (f : Labels I) (i : I) := ∀ x, f (flip i x) = f x + 1

theorem linear_bit (i : I) (g : Labels I) (hg : ∀ x, g (flip i x) = g x) :
    LinearBit (fun x => x i + g x) i := by
  intro x
  dsimp only
  rw [hg]
  simp [flip,add_right_comm]

/- The component presentation has one generator per vertex, identifying
the two endpoints of each monochromatic edge in the selected directions. -/
open Classical in
def edges (f : Labels I) (s : Finset I) : Set (Labels I) :=
  {v | ∃ i ∈ s, ∃ x, f (flip i x) = f x ∧
    v = Pi.single x 1 + Pi.single (flip i x) 1}

def rel (f : Labels I) (s : Finset I) := Submodule.span Bit (edges f s)
abbrev Fiber (f : Labels I) (s : Finset I) := Labels I ⧸ rel f s

variable {f : Labels I} {i : I} {s t : Finset I}

theorem mono (f : Labels I) (h : s ⊆ t) : rel f s ≤ rel f t := by
  apply Submodule.span_mono
  rintro v ⟨j,hj,x,hx,rfl⟩
  exact ⟨j,h hj,x,hx,rfl⟩

theorem edge_eq (h : LinearBit f i) (s : Finset I) : rel f s = rel f (insert i s) := by
  apply le_antisymm (mono f (subset_insert _ _))
  apply Submodule.span_mono
  rintro v ⟨j,hj,x,hx,rfl⟩
  rcases mem_insert.mp hj with rfl|hj
  · rw [h] at hx
    exact (one_ne_zero (add_left_cancel (hx.trans (add_zero _).symm))).elim
  · exact ⟨j,hj,x,hx,rfl⟩

def merge (f : Labels I) (h : s ⊆ t) : Fiber f s →ₗ[Bit] Fiber f t :=
  (rel f s).mapQ (rel f t) LinearMap.id (fun _ h' => mono f h h')

theorem merge_iso (h : LinearBit f i) (s : Finset I) :
    ∃ e : Fiber f s ≃ₗ[Bit] Fiber f (insert i s),
      e.toLinearMap = merge f (subset_insert i s) := by
  refine ⟨Submodule.quotEquivOfEq _ _ (edge_eq h s),?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

abbrev Total (f : Labels I) := ∀ s, Fiber f s

def project (f : Labels I) (c : Raw I) : Total f := fun s => Submodule.Quotient.mk (c s)

theorem onto (c : Total f) : ∃ a, project f a = c := by
  choose a ha using fun s => Submodule.Quotient.mk_surjective (rel f s) (c s)
  exact ⟨a,funext ha⟩

def delta (f : Labels I) : Total f →ₗ[Bit] Total f where
  toFun c s := ∑ j ∈ s, merge f (erase_subset j s) (c (s.erase j))
  map_add' c d := by funext s; simp [sum_add_distrib]
  map_smul' a c := by funext s; simp [smul_sum]

def rawD (c : Raw I) (s : Finset I) := ∑ j ∈ s, c (s.erase j)

theorem delta_project (f : Labels I) (c : Raw I) :
    delta f (project f c) = project f (rawD c) := by
  funext s
  change _ = (rel f s).mkQ (∑ j ∈ s, c (s.erase j))
  rw [map_sum]
  rfl

theorem raw_square (c : Raw I) : rawD (rawD c) = 0 := by
  funext s
  unfold rawD
  rw [sum_sigma' s (fun j => s.erase j) (fun j k => c ((s.erase j).erase k))]
  apply sum_involution (fun p _ => ⟨p.2,p.1⟩)
  · rintro ⟨j,k⟩ _
    exact (by change c ((s.erase j).erase k) + c ((s.erase k).erase j) = 0
              rw [erase_right_comm,ZModModule.add_self])
  · rintro ⟨j,k⟩ hp _ he
    have hn : k ≠ j := (mem_erase.mp (mem_sigma.mp hp).2).1
    exact hn (congrArg Sigma.fst he)
  · exact fun _ _ => rfl
  · rintro ⟨j,k⟩ hp
    obtain ⟨hj,hk⟩ := mem_sigma.mp hp
    obtain ⟨hne,hk⟩ := mem_erase.mp hk
    rw [mem_sigma,mem_erase]
    exact ⟨hk,Ne.symm hne,hj⟩

theorem square_zero (c : Total f) : delta f (delta f c) = 0 := by
  obtain ⟨a,rfl⟩ := onto c
  rw [delta_project,delta_project,raw_square]
  rfl

def lower (h : LinearBit f i) (c : Total f) : Total f := fun s =>
  if i ∈ s then 0 else (Submodule.quotEquivOfEq _ _ (edge_eq h s)).symm (c (insert i s))

def rawH (i : I) (c : Raw I) (s : Finset I) := if i ∈ s then 0 else c (insert i s)

theorem lower_project (h : LinearBit f i) (a : Raw I) :
    lower h (project f a) = project f (rawH i a) := by
  funext s
  by_cases hi : i ∈ s <;> simp only [lower,project,rawH,hi,↓reduceIte] <;> rfl

theorem raw_contract (i : I) (c : Raw I) : rawD (rawH i c) + rawH i (rawD c) = c := by
  funext s
  rw [Pi.add_apply,rawH]
  by_cases hi : i ∈ s
  · simp only [hi,↓reduceIte,add_zero,rawD]
    rw [sum_eq_single_of_mem i hi]
    · simp [rawH,insert_erase hi]
    · intro j _ hj
      simp [rawH,Ne.symm hj,hi]
  · simp only [hi,↓reduceIte,rawD,sum_insert hi,erase_insert hi]
    have he : ∑ j ∈ s, rawH i c (s.erase j) = ∑ j ∈ s, c ((insert i s).erase j) := by
      apply sum_congr rfl
      intro j hj
      have hne : i ≠ j := by rintro rfl; contradiction
      simp [rawH,hi,erase_insert_of_ne hne]
    rw [he,add_comm (c s),← add_assoc,ZModModule.add_self,zero_add]

theorem contraction (h : LinearBit f i) (c : Total f) :
    delta f (lower h c) + lower h (delta f c) = c := by
  obtain ⟨a,rfl⟩ := onto c
  rw [lower_project,delta_project,delta_project,lower_project]
  exact congrArg (project f) (raw_contract i a)

def degree (f : Labels I) (k : ℕ) : Submodule Bit (Total f) where
  carrier := {c | ∀ s : Finset I, s.card ≠ k → c s = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' {a b} ha hb s hs := by rw [Pi.add_apply,ha s hs,hb s hs,zero_add]
  smul_mem' r a ha s hs := by rw [Pi.smul_apply,ha s hs,smul_zero]

theorem delta_degree {k : ℕ} {c : Total f} (hc : c ∈ degree f k) :
    delta f c ∈ degree f (k+1) := by
  intro s hs
  apply sum_eq_zero
  intro j hj
  have hp := card_pos.mpr (show s.Nonempty from ⟨j,hj⟩)
  rw [hc _ (by rw [card_erase_of_mem hj]; omega),map_zero]

theorem lower_degree (h : LinearBit f i) {k : ℕ} {c : Total f} (hc : c ∈ degree f k) :
    lower h c ∈ degree f (k-1) := by
  intro s hs
  unfold lower
  split
  · rfl
  rename_i hi
  rw [hc _ (by rw [card_insert_of_notMem hi]; omega),map_zero]

/-- Degree k cycles viewed modulo the image of the differential. -/
def homology (f : Labels I) (k : ℕ) :=
  (degree f k ⊓ (delta f).ker : Submodule Bit (Total f)).map (delta f).range.mkQ

theorem vanishing (h : LinearBit f i) (k : ℕ) : homology f k = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨c,⟨_,hc⟩,rfl⟩
  have he := contraction h c
  rw [LinearMap.mem_ker.mp hc,show lower h 0 = 0 by funext s; simp [lower],add_zero] at he
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨lower h c,he⟩

theorem variable_vanishing (i : I) (g : Labels I) (hg : ∀ x, g (flip i x) = g x) (k : ℕ) :
    homology (fun x => x i + g x) k = ⊥ := vanishing (linear_bit i g hg) k

end
end RhoFloor.Track70.Kh
