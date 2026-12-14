module

public import RhoFloor.Frontier.Track45WalshUpgrade
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Element distinctness on a flat array of M words of width w. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track49

open Finset Track38 Track45

variable {M w n : ℕ}

def words (M w : ℕ) : Bits (M*w) ≃ (Fin M → Bits w) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

def listDistinctBool (M w : ℕ) (x : Bits (M*w)) : Bool :=
  decide (Function.Injective (words M w x))

def eqWord (x : Fin M → Bits w) (i j : Fin M) : F := if x i = x j then 1 else 0

/-- A matching is encoded by the involution exchanging each pair and fixing
unmatched vertices. List the smaller endpoint of each transposition once. -/
def matchingEdges (σ : Equiv.Perm (Fin M)) : Finset (Fin M × Fin M) :=
  (univ.filter (fun i => i < σ i)).image fun i => (i, σ i)

def simpleMatchings (M : ℕ) : Finset (Finset (Fin M × Fin M)) :=
  (univ.filter (fun σ : Equiv.Perm (Fin M) => σ⁻¹ = σ)).image matchingEdges

private lemma inv_inv_apply {σ : Equiv.Perm (Fin M)} (h : σ⁻¹ = σ) (i : Fin M) :
    σ (σ i) = i := by
  conv_lhs => lhs; rw [← h]
  exact σ.symm_apply_apply i

private lemma edges_mem (σ : Equiv.Perm (Fin M)) (i j : Fin M) :
    (i,j) ∈ matchingEdges σ ↔ i < σ i ∧ σ i = j := by simp [matchingEdges]

private lemma edges_inj :
    Set.InjOn (@matchingEdges M) ↑(univ.filter fun σ : Equiv.Perm (Fin M) => σ⁻¹ = σ) := by
  have recover (σ τ : Equiv.Perm (Fin M)) (hs : σ⁻¹ = σ) (ht : τ⁻¹ = τ)
      (he : matchingEdges σ = matchingEdges τ) (i : Fin M) (hi : σ i ≠ i) : σ i = τ i := by
    rcases lt_or_gt_of_ne hi with h|h
    · have hm := (edges_mem σ (σ i) i).mpr (by simp [inv_inv_apply hs, h])
      rw [he, edges_mem] at hm
      exact (inv_inv_apply ht (σ i)).symm.trans (congrArg τ hm.2)
    · have hm := (edges_mem σ i (σ i)).mpr ⟨h, rfl⟩
      rw [he, edges_mem] at hm
      exact hm.2.symm
  intro σ hs τ ht he
  simp only [SetLike.mem_coe, mem_filter] at hs ht
  refine Equiv.ext fun i => ?_
  by_cases h : σ i = i
  · by_cases k : τ i = i
    · exact h.trans k.symm
    · exact (recover τ σ ht.2 hs.2 he.symm i k).symm
  exact recover σ τ hs.2 ht.2 he i h

private def respects (x : Fin M → Bits w) (σ : Equiv.Perm (Fin M)) : F :=
  if ∀ i, x i = x (σ i) then 1 else 0

private lemma respects_prod (x : Fin M → Bits w) (σ : Equiv.Perm (Fin M)) (hs : σ⁻¹ = σ) :
    respects x σ = ∏ e ∈ matchingEdges σ, eqWord x e.1 e.2 := by
  unfold respects
  split
  next h =>
    symm
    apply prod_eq_one
    rintro ⟨i,j⟩ he
    obtain ⟨_,rfl⟩ := (edges_mem _ _ _).mp he
    simp [eqWord, h i]
  next h =>
    push Not at h
    obtain ⟨i, hi⟩ := h
    symm
    rcases lt_or_gt_of_ne (show i ≠ σ i from fun e => hi (congrArg x e)) with h|h
    · exact prod_eq_zero ((edges_mem σ i (σ i)).mpr ⟨h,rfl⟩) (by simp [eqWord, hi])
    · exact prod_eq_zero ((edges_mem σ (σ i) i).mpr (by simp [inv_inv_apply hs, h]))
        (by simp [eqWord, Ne.symm hi])

private lemma perm_parity (x : Fin M → Bits w) :
    (∑ σ, respects x σ) = boolToZ2 (decide (Function.Injective x)) := by
  by_cases hx : Function.Injective x
  · rw [sum_eq_single 1]
    · simp [respects, hx]
    · intro σ _ h
      have hn : ¬∀ i, x i = x (σ i) := fun hh => h (Equiv.ext fun i => (hx (hh i)).symm)
      simp [respects, hn]
    · simp
  · simp only [hx, decide_false, boolToZ2_false]
    unfold Function.Injective at hx
    push Not at hx
    obtain ⟨i,j,hij,hne⟩ := hx
    have swap (k : Fin M) : x (Equiv.swap i j k) = x k := by
      rw [Equiv.swap_apply_def]; split_ifs <;> grind
    refine sum_ninvolution (fun σ => Equiv.swap i j * σ) ?_ ?_ (fun _ => mem_univ _) ?_
    · intro σ; simp [respects, Equiv.Perm.mul_apply, swap]
    · intro σ _ h
      have he := DFunLike.congr_fun h (σ.symm i)
      simp at he
      exact hne he.symm
    · intro σ; rw [← mul_assoc, Equiv.swap_mul_self, one_mul]

theorem distinctness_matching_identity_f2 (M w : ℕ) (x : Bits (M*w)) :
    boolToZ2 (listDistinctBool M w x) =
      ∑ A ∈ simpleMatchings M, ∏ e ∈ A, eqWord (words M w x) e.1 e.2 := by
  let y := words M w x
  unfold listDistinctBool simpleMatchings
  rw [← perm_parity, sum_image edges_inj,
    ← sum_filter_add_sum_filter_not univ (fun σ : Equiv.Perm (Fin M) => σ⁻¹ = σ)]
  have hz : (∑ σ : Equiv.Perm (Fin M) with ¬σ⁻¹ = σ, respects y σ) = 0 := by
    refine sum_involution (fun σ _ => σ⁻¹) ?_ (fun _ h _ => (mem_filter.mp h).2) ?_
      (fun _ _ => inv_inv _)
    · intro σ _
      have he : (∀ i, y i = y (σ⁻¹ i)) ↔ ∀ i, y i = y (σ i) := by
        constructor
        · intro h i; simpa using (h (σ i)).symm
        · intro h i; simpa using (h (σ⁻¹ i)).symm
      simp only [respects, he, z2_add_self]
    · intro σ h
      simpa [eq_comm] using h
  rw [hz, add_zero]
  exact sum_congr rfl fun σ h => respects_prod y σ (mem_filter.mp h).2

private lemma matching_card (A : Finset (Fin M × Fin M)) (h : A ∈ simpleMatchings M) :
    A.card ≤ M / 2 := by
  obtain ⟨σ, hs, rfl⟩ := mem_image.mp h
  let s := univ.filter (fun i => i < σ i)
  have dis : Disjoint s (s.image σ) := by
    rw [Finset.disjoint_left]
    rintro _ hi hj
    obtain ⟨i, ha, rfl⟩ := mem_image.mp hj
    have he := (mem_filter.mp hi).2
    rw [inv_inv_apply (mem_filter.mp hs).2] at he
    exact (not_lt_of_ge he.le) (mem_filter.mp ha).2
  have hcard := card_le_univ (s ∪ s.image σ)
  rw [card_union_of_disjoint dis, card_image_of_injective _ σ.injective, Fintype.card_fin] at hcard
  exact card_image_le.trans (show s.card ≤ M / 2 by omega)

lemma product_degree {ι : Type} (s : Finset ι) (p : ι → F2Fun n) (d : ℕ)
    (hp : ∀ i ∈ s, p i ∈ PolyLe n d) :
    (∏ i ∈ s, p i) ∈ PolyLe n (s.card * d) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact const_mem_polyLe 1
  | @insert i s h ih =>
    rw [prod_insert h, card_insert_of_notMem h, Nat.succ_mul, add_comm]
    exact polyLe_mul (hp i (by simp)) (ih fun j hj => hp j (by simp [hj]))

private lemma eq_degree (i j : Fin M) :
    (fun x => eqWord (words M w x) i j) ∈ PolyLe (M*w) w := by
  let p : Fin w → (Fin (M*w) → Bool) → ZMod 2 := fun b x =>
    1 + boolToZ2 (words M w x i b) + boolToZ2 (words M w x j b)
  have he : (fun x => eqWord (words M w x) i j) = ∏ b, p b := by
    funext x
    rw [Finset.prod_apply, eqWord]
    split
    next h => exact (prod_eq_one fun b _ => by simp [p, h, add_assoc]).symm
    next h =>
      obtain ⟨b, hb⟩ := Function.ne_iff.mp h
      exact (prod_eq_zero (mem_univ b) (show p b x = 0 by
        unfold p
        cases hi : words M w x i b <;> cases hj : words M w x j b <;> simp_all)).symm
  rw [he]
  simpa using product_degree univ p 1 (fun b _ => Submodule.add_mem _
    (Submodule.add_mem _ (const_mem_polyLe 1) (coord_mem_polyLe le_rfl (finProdFinEquiv (i,b))))
    (coord_mem_polyLe le_rfl (finProdFinEquiv (j,b))))

theorem distinctness_degree_le (M w : ℕ) :
    (fun x => boolToZ2 (listDistinctBool M w x)) ∈ PolyLe (M*w) (M / 2 * w) ∧
    M / 2 * w ≤ M*w / 2 := by
  constructor
  · let p : Fin M × Fin M → (Fin (M*w) → Bool) → ZMod 2 := fun e x => eqWord (words M w x) e.1 e.2
    have he : (fun x => boolToZ2 (listDistinctBool M w x)) =
        ∑ A ∈ simpleMatchings M, ∏ e ∈ A, p e := by
      funext x; simp only [distinctness_matching_identity_f2, Finset.sum_apply, Finset.prod_apply, p]
    rw [he]
    exact Submodule.sum_mem _ fun A h =>
      polyLe_mono (Nat.mul_le_mul_right w (matching_card A h))
        (product_degree A p w fun _ _ => eq_degree _ _)
  · rw [Nat.le_div_iff_mul_le (by decide : 0 < 2), mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

theorem distinctness_weight (M w : ℕ) :
    #{x | listDistinctBool M w x = true} = (2^w).descFactorial M := by
  let e : {x // listDistinctBool M w x = true} ≃ (Fin M ↪ Bits w) :=
    { toFun := fun x => ⟨words M w x, of_decide_eq_true x.property⟩
      invFun := fun f => ⟨(words M w).symm f, by simp [listDistinctBool, f.injective]⟩
      left_inv := by intro x; simp
      right_inv := by intro f; ext i; simp }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_embedding_eq]
  simp [Bits]

private lemma sub_val (i w : ℕ) (hi : 0 < i) (ht : i < 2^w) :
    multiplicity 2 (2^w - i) = multiplicity 2 i := by
  have cut (j : ℕ) (hj : 0 < j) (hlt : j < 2^w) : multiplicity 2 j ≤ w :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.le_of_dvd hj (pow_multiplicity_dvd 2 j)).trans hlt.le)
  have h := Nat.sub_pos_of_lt ht
  apply le_antisymm
  · rw [← multiplicity_dvd_iff_le hi.ne', ← Nat.dvd_sub_iff_right ht.le
      (pow_dvd_pow 2 (cut (2^w-i) h (by omega)))]
    exact pow_multiplicity_dvd _ _
  · rw [← multiplicity_dvd_iff_le h.ne', Nat.dvd_sub_iff_right ht.le (pow_dvd_pow 2 (cut i hi ht))]
    exact pow_multiplicity_dvd _ _

theorem distinctness_weight_valuation (k w : ℕ) (hk : k+1 ≤ 2^w) :
    multiplicity 2 ((2^w).descFactorial (k+1)) = w + (k - (Nat.digits 2 k).sum) := by
  have leg := Nat.prime_two.sub_one_mul_multiplicity_factorial (n := k)
  rw [← leg, show 2-1 = 1 by decide, one_mul]
  clear leg
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.multiplicity_mul (by omega)
      (Nat.descFactorial_pos.mpr (by omega)).ne', ih (by omega), sub_val _ _ (by omega) hk,
      Nat.factorial_succ, Nat.multiplicity_mul (by omega) (Nat.factorial_ne_zero _)]
    omega

private lemma walsh_zero (f : Bits n → Bool) :
    walshSum f (fun _ => false) = (2:ℤ)^n - 2 * #{x | f x = true} := by
  have he (x : V n) : sign (boolToZ2 (f (encode n x)) + dot ((encode n).symm
      (fun _ => false)) x) = 1 - 2 * (if f (encode n x) then (1 : ℤ) else 0) := by
    have h : dot ((encode n).symm (fun _ => false)) x = 0 := by simp [dot_apply, encode]
    rw [h, add_zero]
    cases f (encode n x) <;> decide
  unfold walshSum bias
  simp only [he, sum_sub_distrib, ← mul_sum]
  rw [Equiv.sum_comp (encode n) (fun x => if f x then (1:ℤ) else 0), sum_boole]
  simp

theorem distinctness_unrestricted_mc_floor (hM : 2 ≤ M) (h : M ≤ 2^w)
    (C : MCCircuit (M*w) 1) (hc : C.computes (fun x _ => listDistinctBool M w x)) :
    (M-1)*(w-1) + (Nat.digits 2 (M-1)).sum - 1 ≤ C.mcSize := by
  have hd := walsh_two_adic_divisibility_mc C (fun _ => false)
  rw [show (fun x => C.eval x 0) = listDistinctBool M w from
    funext fun x => congrFun (hc x) 0, walsh_zero, distinctness_weight] at hd
  have hd' := dvd_sub (pow_dvd_pow (2:ℤ) (Nat.sub_le (M*w) C.mcSize)) hd
  rw [sub_sub_cancel] at hd'
  have hn : 2^(M*w-C.mcSize) ∣ 2 * (2^w).descFactorial M := by exact_mod_cast hd'
  have hp := (Nat.descFactorial_pos.mpr h).ne'
  rw [multiplicity_dvd_iff_le (mul_ne_zero (by decide) hp), Nat.multiplicity_mul (by decide) hp,
    Nat.Prime.multiplicity_self] at hn
  have hv := distinctness_weight_valuation (M-1) w (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ M)] at hv
  have hw : 1 ≤ w := by by_contra! hh; interval_cases w; simp at h; omega
  have hs := Nat.digit_sum_le 2 (M-1)
  have hm : M*w = (M-1)*(w-1) + (M-1) + w := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hw, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ M)]
  omega

theorem distinctness_unrestricted_b2_nl_floor (hM : 2 ≤ M) (h : M ≤ 2^w)
    (B : B2Circuit (M*w) 1) (hb : B.computes (fun x _ => listDistinctBool M w x)) :
    (M-1)*(w-1) + (Nat.digits 2 (M-1)).sum - 1 ≤ B.nonlinearGateCount := by
  rw [← b2Circuit_to_mcCircuit_mcSize]
  exact distinctness_unrestricted_mc_floor hM h _ fun x =>
    (b2Circuit_to_mcCircuit_eval B x).trans (hb x)

/-- The minimum is attained, with a lower bound against every depth. -/
def ExactMC (f : Bits n → Bool) (k : ℕ) : Prop :=
  (∃ C : MCCircuit n 1, C.mcSize = k ∧ C.computes (fun x _ => f x)) ∧
  (∀ C : MCCircuit n 1, C.computes (fun x _ => f x) → k ≤ C.mcSize)

private def mask {k : ℕ} (b : Bool) (s : List ℕ) : MCAffine k :=
  ⟨b, fun i => s.contains i.val⟩

private def d22 : MCCircuit 4 1 :=
  ⟨1, .snoc .nil ⟨mask true [0,2], mask true [1,3]⟩, fun _ => mask true [4]⟩

private def d23 : MCCircuit 6 1 :=
  ⟨2, .snoc (.snoc .nil ⟨mask true [0,3], mask true [1,4]⟩)
    ⟨mask false [6], mask true [2,5]⟩, fun _ => mask true [7]⟩

private def detProgram (n : ℕ) : MCProgram n 2 :=
  .snoc (.snoc .nil ⟨mask false [0,2], mask false [3,5]⟩)
    ⟨mask false [1,3], mask false [2,4]⟩

private def d32 : MCCircuit 6 1 := ⟨2, detProgram 6, fun _ => mask false [6,7]⟩

private def d42 : MCCircuit 8 1 :=
  ⟨4, .snoc (.snoc (detProgram 8) ⟨mask true [0,2,4,6], mask true [1,3,5,7]⟩)
    ⟨mask false [8,9], mask false [10]⟩, fun _ => mask false [11]⟩

private lemma exact_distinct (M w : ℕ) (hM : 2 ≤ M) (h : M ≤ 2^w)
    (C : MCCircuit (M*w) 1) (hc : ∀ x, C.eval x 0 = listDistinctBool M w x)
    (k : ℕ) (hs : C.mcSize = k) (hk : k = (M-1)*(w-1) + (Nat.digits 2 (M-1)).sum - 1) :
    ExactMC (listDistinctBool M w) k := by
  refine ⟨⟨C, hs, fun x => funext fun j => ?_⟩, ?_⟩
  · rw [Subsingleton.elim j 0]; exact hc x
  · rw [hk]; exact distinctness_unrestricted_mc_floor hM h

theorem exact_mc_D22_eq_1 : ExactMC (listDistinctBool 2 2) 1 :=
  exact_distinct 2 2 (by decide) (by decide) d22 (by decide +kernel) _ rfl (by decide)

theorem exact_mc_D23_eq_2 : ExactMC (listDistinctBool 2 3) 2 :=
  exact_distinct 2 3 (by decide) (by decide) d23 (by decide +kernel) _ rfl (by decide)

theorem exact_mc_D32_eq_2 : ExactMC (listDistinctBool 3 2) 2 :=
  exact_distinct 3 2 (by decide) (by decide) d32 (by decide +kernel) _ rfl (by decide)

theorem exact_mc_D42_eq_4 : ExactMC (listDistinctBool 4 2) 4 :=
  exact_distinct 4 2 (by decide) (by decide) d42 (by decide +kernel) _ rfl (by decide)

end RhoFloor.Frontier.Track49
