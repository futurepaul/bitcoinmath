module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Finset.Powerset

/-! The unsigned and signed permutation tensors. A flattening takes
full words on each side and ignores the unused coordinates. Thus all
rows and columns of the ordinary flattening occur, with repetitions. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track72
open Equiv Finset Matrix Submodule
open scoped Classical

abbrev Sym (m : ℕ) := Perm (Fin m)
abbrev Character (m : ℕ) := Sym m →* ℤˣ
abbrev Tuple (m : ℕ) := Fin m → Fin m
variable {m : ℕ}

def weight (χ : Character m) (p : Sym m) : ℚ := ((χ p : ℤ) : ℚ)
def coefficient (χ : Character m) (u : Tuple m) : ℚ :=
  if h : Function.Bijective u then weight χ (Equiv.ofBijective u h) else 0

theorem weight_sq (χ : Character m) (p : Sym m) : weight χ p * weight χ p = 1 := by
  unfold weight
  rcases Int.units_eq_one_or (χ p) with h|h <;> simp [h]

theorem weight_ne (χ : Character m) (p : Sym m) : weight χ p ≠ 0 :=
  left_ne_zero_of_mul (by rw [weight_sq]; exact one_ne_zero)

theorem coeff_perm (χ : Character m) (p : Sym m) : coefficient χ p = weight χ p := by
  rw [coefficient,dite_eq_left p.bijective]
  exact congrArg (weight χ) (Equiv.ext (fun _ => rfl))

theorem coeff_support (χ : Character m) (u : Tuple m) :
    coefficient χ u ≠ 0 ↔ Function.Bijective u := by
  unfold coefficient
  split
  · exact iff_of_true (weight_ne _ _) ‹_›
  · exact iff_of_false (fun h => h rfl) ‹_›

theorem coeff_action (χ : Character m) (u : Tuple m) (p : Sym m) :
    coefficient χ (u ∘ p) = weight χ p * coefficient χ u := by
  by_cases hu : Function.Bijective u
  · let q := Equiv.ofBijective u hu
    change coefficient χ ⇑(q*p) = weight χ p * coefficient χ q
    rw [coeff_perm,coeff_perm]
    simp [weight,mul_comm]
  have hv : ¬ Function.Bijective (u ∘ p) := by
    intro h
    apply hu
    simpa [Function.comp_def] using h.comp p.symm.bijective
  simp only [coefficient,dite_eq_right hu,dite_eq_right hv,mul_zero]

def flatten (χ : Character m) (s : Finset (Fin m)) : Matrix (Tuple m) (Tuple m) ℚ :=
  of fun u v => coefficient χ (s.piecewise u v)

abbrev Blocks (s : Finset (Fin m)) := ↥(powersetCard s.card (univ : Finset (Fin m)))

theorem block_card (s : Finset (Fin m)) : Fintype.card (Blocks s) = m.choose s.card := by
  rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

def block (s : Finset (Fin m)) (p : Sym m) : Blocks s :=
  ⟨s.map p.toEmbedding, mem_powersetCard.mpr ⟨subset_univ _,card_map _⟩⟩

theorem reps (s : Finset (Fin m)) : ∃ r : Blocks s → Sym m, ∀ t, block s (r t) = t := by
  have h (t : Blocks s) : ∃ p, block s p = t := by
    obtain ⟨p,hp⟩ := Perm.exists_map_finset_eq s t.val (mem_powersetCard.mp t.property).2.symm
    exact ⟨p,Subtype.ext hp⟩
  exact ⟨fun t => (h t).choose, fun t => (h t).choose_spec⟩

theorem matching (s : Finset (Fin m)) (p q : Sym m)
    (h : Function.Bijective (s.piecewise (⇑p) (⇑q))) : block s p = block s q := by
  apply Subtype.ext
  apply eq_of_subset_of_card_le _ (by simp [block])
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
  change p i ∈ s.map q.toEmbedding
  refine mem_map.mpr ⟨q.symm (p i),?_,q.apply_symm_apply _⟩
  by_contra hn
  have eq : i = q.symm (p i) := h.1 (by simp [piecewise,hi,hn])
  exact hn (eq ▸ hi)

theorem reroute (s : Finset (Fin m)) (p q : Sym m) (h : block s p = block s q) :
    ∃ ρ : Sym m, ∀ v : Tuple m,
      s.piecewise (⇑p) v = s.piecewise (⇑q) v ∘ ρ := by
  let r : Tuple m := s.piecewise (q.symm ∘ p) id
  have stay (i : Fin m) (hi : i ∈ s) : q.symm (p i) ∈ s := by
    have hp : p i ∈ (block s p).val := mem_map.mpr ⟨i,hi,rfl⟩
    rw [h] at hp
    obtain ⟨j,hj,hq⟩ := mem_map.mp hp
    change q j = p i at hq
    rwa [← hq,q.symm_apply_apply]
  have inj : Function.Injective r := by
    intro i j hij
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [r,hi,hj] at hij
    · exact hij
    · exact (hj (hij ▸ stay i hi)).elim
    · exact (hi (hij.symm ▸ stay j hj)).elim
    · exact hij
  refine ⟨Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩),?_⟩
  intro v
  funext i
  change s.piecewise (⇑p) v i = s.piecewise (⇑q) v (r i)
  by_cases hi : i ∈ s
  · simp [r,piecewise,hi,stay i hi]
  simp [r,piecewise,hi]

theorem flatten_lower (χ : Character m) (s : Finset (Fin m)) :
    m.choose s.card ≤ (flatten χ s).rank := by
  obtain ⟨r,hr⟩ := reps s
  let a : Blocks s → Tuple m := fun t => ⇑(r t)
  have he : (flatten χ s).submatrix a a = diagonal (fun i => weight χ (r i)) := by
    ext i j
    rw [submatrix_apply,diagonal_apply]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      change coefficient χ (s.piecewise (⇑(r i)) (⇑(r i))) = _
      rw [show s.piecewise (⇑(r i)) (⇑(r i)) = ⇑(r i) by funext l; simp [piecewise],coeff_perm]
    rw [ite_eq_right hij]
    by_contra h
    have hm := matching s (r i) (r j) ((coeff_support _ _).mp h)
    rw [hr,hr] at hm
    exact hij hm
  have h := rank_submatrix_le (flatten χ s) a a
  have hd : (diagonal (fun i => weight χ (r i))).det ≠ 0 := by
    rw [det_diagonal]
    exact prod_ne_zero_iff.mpr (fun _ _ => weight_ne _ _)
  rw [he,rank_of_det_ne_zero hd,block_card] at h
  exact h

theorem flatten_rank (χ : Character m) (s : Finset (Fin m)) :
    (flatten χ s).rank = m.choose s.card := by
  refine le_antisymm ?_ (flatten_lower χ s)
  obtain ⟨r,hr⟩ := reps s
  let A := flatten χ s
  let basis := fun t => A.row (r t)
  rw [← block_card,rank_eq_finrank_span_row]
  refine (finrank_mono ?_).trans (finrank_range_le_card basis)
  apply span_le.mpr
  rintro _ ⟨u,rfl⟩
  by_cases hz : A.row u = 0
  · rw [show (flatten χ s).row u = 0 from hz]
    exact zero_mem _
  obtain ⟨v,hv⟩ := Function.ne_iff.mp hz
  have hb := (coeff_support χ (s.piecewise u v)).mp hv
  let p := Equiv.ofBijective _ hb
  obtain ⟨ρ,hρ⟩ := reroute s p (r (block s p)) (hr _).symm
  have he : A.row u = weight χ ρ • basis (block s p) := by
    funext w
    change coefficient χ (s.piecewise u w) =
      weight χ ρ * coefficient χ (s.piecewise (⇑(r (block s p))) w)
    have hu : s.piecewise u w = s.piecewise (⇑p) w := by
      funext i
      by_cases hi : i ∈ s <;> simp [piecewise,hi,p]
    rw [hu,hρ,coeff_action]
  change A.row u ∈ _
  rw [he]
  exact smul_mem _ _ (subset_span ⟨_,rfl⟩)

end RhoFloor.Track72
