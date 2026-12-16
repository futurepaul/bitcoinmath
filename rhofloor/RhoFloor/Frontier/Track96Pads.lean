module

public import RhoFloor.Frontier.Track96Centroid
public import Mathlib.Data.ZMod.Basic

@[expose] public section
namespace RhoFloor.Track96

open Finset
abbrev Bit := ZMod 2

theorem exact_ratio (L s A P : ℚ) (hl : 0 < L) :
    (L+P)/(s+A+P) = (1+P/L)/((s+A)/L+P/L) := by
  rw [← add_div,← div_self hl.ne' (a := L),← add_div,div_div_div_cancel_right₀ hl.ne']

theorem pad_floor (k R : ℕ) : (k-3)/2 ≤ R ↔ k ≤ 4+2*R := by omega

variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]

private theorem transpose_count (s : J → Finset I) [DecidableEq I] :
    ∑ j, (s j).card = ∑ i, (univ.filter (fun j => i ∈ s j)).card := by
  calc
    _ = ∑ j, ∑ i, if i ∈ s j then 1 else 0 := by simp [sum_ite_mem]
    _ = _ := by rw [sum_comm]; simp [sum_boole]

/-- Keep only participating rows, singling out the payload. Every retained
pad is essential somewhere. Checks are onto after projection. -/
theorem parity_necessary [DecidableEq I] [DecidableEq P]
    (A : Option J → Finset I) (B : Option J → Finset P)
    (G : (I → Bit) → (P → Bit) → Option J → Bit)
    (locality : ∀ j, (A j).card + (B j).card ≤ 4)
    (reads : ∀ j x y p q, (∀ i ∈ A j, x i = y i) → (∀ i ∈ B j, p i = q i) →
      G x p j = G y q j)
    (essential : ∀ i, ∃ x p q j, (∀ k, k ≠ i → p k = q k) ∧ G x p j ≠ G x q j)
    (fiber : Function.Surjective (fun p j => G 0 p (some j)))
    (c : Bit) (decodes : ∀ x p, ∑ j, G x p j = (∑ i, x i)+c) :
    (Fintype.card I-3)/2 ≤ Fintype.card P := by
  classical
  have hK := Fintype.card_le_of_surjective _ fiber
  simp only [Fintype.card_fun,Bit,ZMod.card] at hK
  have hk : Fintype.card J ≤ Fintype.card P :=
    le_of_not_gt fun h => hK.not_gt (pow_lt_pow_right₀ (by decide) h)
  have hA (i : I) : 1 ≤ (univ.filter (fun j => i ∈ A j)).card := by
    apply card_pos.mpr
    by_contra h
    have e : (∑ j, G (Pi.single i 1) 0 j) = ∑ j, G 0 0 j := by
      apply sum_congr rfl
      intro j _
      refine reads j _ _ _ _ (fun k h' => ?_) (fun _ _ => rfl)
      have hn : k ≠ i := by rintro rfl; exact h ⟨j,mem_filter.mpr ⟨mem_univ _,h'⟩⟩
      simp [hn]
    rw [decodes,decodes] at e
    simp [Pi.single_apply] at e
  have hB (i : P) : 2 ≤ (univ.filter (fun j => i ∈ B j)).card := by
    obtain ⟨x,p,q,j,he,hj⟩ := essential i
    have mem (a) (h : G x p a ≠ G x q a) : a ∈ univ.filter (fun l => i ∈ B l) := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra hn
      exact h (reads a _ _ _ _ (fun _ _ => rfl) (fun k hi => he k (by rintro rfl; contradiction)))
    have ha : ∃ a, a ≠ j ∧ G x p a ≠ G x q a := by
      by_contra! h
      have eq : (∑ a, (G x p a - G x q a)) = G x p j - G x q j :=
        sum_eq_single_of_mem j (mem_univ _) fun a _ ne => sub_eq_zero.mpr (h a ne)
      rw [sum_sub_distrib,decodes,decodes,sub_self] at eq
      exact hj (sub_eq_zero.mp eq.symm)
    obtain ⟨a,ne,ha'⟩ := ha
    exact one_lt_card_iff.mpr ⟨a,j,mem _ ha',mem _ hj,ne⟩
  have h₁ := sum_le_sum (s := univ) fun i _ => hA i
  have h₂ := sum_le_sum (s := univ) fun i _ => hB i
  have h₃ := sum_le_sum (s := univ) fun i _ => locality i
  rw [sum_add_distrib,transpose_count A,transpose_count B] at h₃
  simp only [sum_const,card_univ,Fintype.card_option,smul_eq_mul] at h₁ h₂ h₃
  omega

def pathRow (x p : ℕ → Bit) (i : ℕ) := x i + (p (i+1) - p i)

theorem parity_path (R : ℕ) (x y : ℕ → Bit) :
    ∃ p : ℕ → Bit, p 0 = 0 ∧ p (R+1) = 0 ∧
    (∀ i < R, pathRow x p i = y i) ∧
    ∑ i ∈ range (R+1), pathRow x p i = ∑ i ∈ range (R+1), x i := by
  let p := fun i => if i ≤ R then ∑ j ∈ range i, (y j-x j) else 0
  have h₀ : p 0 = 0 := by simp [p]
  have h₁ : p (R+1) = 0 := by simp [p]
  refine ⟨p,h₀,h₁,?_,?_⟩
  · intro i hi
    simp [pathRow,p,show i+1 ≤ R from hi,hi.le,sum_range_succ]
    abel
  simp only [pathRow,sum_add_distrib,sum_range_sub,h₀,h₁,sub_self,add_zero]

theorem path_slots (R : ℕ) :
    (∑ i ∈ range (R+1), (4 - (if i = 0 then 0 else 1) - (if i = R then 0 else 1) : ℕ)) =
      4+2*R := by
  have eq (i : ℕ) : (4 - (if i = 0 then 0 else 1) - (if i = R then 0 else 1) : ℕ) =
      2 + (if i = 0 then 1 else 0) + (if i = R then 1 else 0) := by split_ifs <;> decide
  simp only [eq,sum_add_distrib,sum_const,card_range,smul_eq_mul,sum_ite_eq',mem_range]
  simp
  omega

theorem missed_block {k : ℕ} (color : I → Fin (k+2)) (m : Finset I)
    (hm : m.card ≤ k+1) : ∃ j, ∀ i ∈ m, color i ≠ j := by
  classical
  by_contra! hn
  have h := card_le_card (show univ ⊆ m.image color from fun j _ => mem_image.mpr (hn j))
  rw [card_univ,Fintype.card_fin] at h
  exact (Nat.not_succ_le_self (k+1)) (h.trans (card_image_le.trans hm))

theorem monomial_tables {k : ℕ} [DecidableEq I] (color : I → Fin (k+2))
    (balanced : ∀ j, Fintype.card I/(k+2) ≤ (univ.filter (fun i => color i = j)).card)
    (M : Finset (Finset I)) (hm : ∀ m ∈ M, m.card ≤ k+1) :
    ∃ T : Fin (k+2) → Finset (Finset I), (∀ j m, m ∈ T j → ∀ i ∈ m, color i ≠ j) ∧
      (∀ f : Finset I → Bit, ∑ j, ∑ m ∈ T j, f m = ∑ m ∈ M, f m) ∧
      ∑ j, 2^(univ.filter (fun i => color i ≠ j)).card ≤
        (k+2)*2^(Fintype.card I - Fintype.card I/(k+2)) := by
  classical
  have all (m : Finset I) : ∃ j, m ∈ M → ∀ i ∈ m, color i ≠ j := by
    by_cases h : m ∈ M
    · obtain ⟨j,hj⟩ := missed_block color m (hm m h)
      exact ⟨j,fun _ => hj⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose a ha using all
  refine ⟨fun j => M.filter (fun m => a m = j),?_,sum_fiberwise M a,?_⟩
  · intro j m h
    obtain ⟨hh,rfl⟩ := mem_filter.mp h
    exact ha m hh
  apply le_trans (sum_le_sum (g := fun _ => 2^(Fintype.card I-Fintype.card I/(k+2))) ?_)
  · simp
  intro j _
  apply Nat.pow_le_pow_right (by decide)
  have h := card_filter_add_card_filter_not (s := univ) (fun i => color i = j)
  rw [card_univ] at h
  have := balanced j
  simp only [ne_eq]
  omega
