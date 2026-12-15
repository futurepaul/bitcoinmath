module

public import RhoFloor.Frontier.Track73Barrier

@[expose] public section
namespace RhoFloor.Track73
open Matrix Finset
open scoped Matrix
noncomputable section

variable {ι J X : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype J]
  {L T : ℕ} (B E : J → Mat ι)

def reg := (1 : Mat ι) + ∑ i, B i

theorem schedule (hb : ∀ i, Major (B i) (E i)) (hl : 1 ≤ L)
    (ht : T = 27 * L^2 * Fintype.card ι) (hn : Fintype.card J = 2*T) :
    ∃ A : Finset J, A.card = T ∧ ∃ s : J → ℚ, (∀ i, s i ^ 2 = 1) ∧
      ((4/(9*L) : ℚ) • reg B - signedSum E A s).PosDef := by
  have hd : (reg B).PosDef :=
    PosDef.one.add_posSemidef (posSemidef_sum _ fun i _ => (hb i).psd)
  have hdom : (reg B - ∑ i, B i).PosSemidef := by rw [reg,add_sub_cancel_right]; exact .one
  have hL : (1 : ℚ) ≤ L := by exact_mod_cast hl
  have hLp : (0 : ℚ) < L := by linarith
  have ht₀ : 0 < T := by rw [ht]; positivity
  have ht' : (0 : ℚ) < T := by exact_mod_cast ht₀
  have he : (T : ℚ) = 27 * L^2 * Fintype.card ι := by exact_mod_cast ht
  let u (t : ℕ) := (2 : ℚ)/(9*L) + t * (2/(9 * L * T))
  let P : ℚ := 9 * L * Fintype.card ι / 2
  have hp : 0 < P := by unfold P; positivity
  have hz : u 0 = 2/(9*L) := by simp [u]
  have hf : u T = 4/(9*L) := by unfold u; field_simp; ring
  have hstart : Fintype.card ι / u 0 ≤ P := by
    rw [hz]; unfold P; exact le_of_eq (by field_simp)
  suffices h : ∀ t < T, let n := (Fintype.card J : ℚ) - t
      0 < u (t+1) - u t ∧ 2 * P ≤ 1/2 * n ∧
      P ≤ (1-(1/2)^2) * (u (t+1) - u t) * n^2 by
    obtain ⟨A,hA,s,hs,hpd,_⟩ := bss_schedule B E hb hd hdom u T (by omega) hp
      (by rw [hz]; positivity) hstart (fun t ht => ⟨1/2, by norm_num, by norm_num, h t ht⟩)
    rw [hf] at hpd
    exact ⟨A,hA,s,hs,hpd⟩
  intro t hlt n
  have hn' : (T : ℚ) ≤ n := by
    unfold n
    rw [le_sub_iff_add_le]
    exact_mod_cast (show T + t ≤ Fintype.card J by omega)
  have hu : u (t+1) - u t = 2/(9 * L * T) := by unfold u; push_cast; ring
  rw [hu]
  unfold P
  refine ⟨by positivity, ?_, ?_⟩
  · linarith only [he, hn', mul_nonneg (sub_nonneg.mpr hL)
      (show (0 : ℚ) ≤ L * Fintype.card ι by positivity),ht']
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht'.le hn' 2)
    (by norm_num; positivity))
  exact le_of_eq (by field_simp; linarith only [he])

def sign (b : Bool) : ℚ := if b then -1 else 1

def Avoid {Y : Type} (G : X → Y) := ∃ y, ∀ x, G x ≠ y

omit [Fintype J] in
theorem project_avoid {I : Type} (G : X → J → Bool) (a : I → J) (ha : Function.Injective a)
    (h : Avoid (fun x i => G x (a i))) : Avoid G := by
  classical
  obtain ⟨y,hy⟩ := h
  refine ⟨Function.extend a y (fun _ => false), fun x hx => hy x ?_⟩
  funext i
  change G x (a i) = y i
  rw [hx, ha.extend_apply]

/-- The sign vector is extracted from the rational positive definite certificate. -/
theorem matrix_avoid (G : X → J → Bool) (v : X → Vec ι)
    (hb : ∀ i, Major (B i) (E i)) (hl : 1 ≤ L)
    (hv : ∀ x, v x ⬝ᵥ v x = Fintype.card ι)
    (hm : ∀ x i, 1 ≤ sign (G x i) * (v x ⬝ᵥ E i *ᵥ v x))
    (hc : ∀ x i, v x ⬝ᵥ B i *ᵥ v x ≤ L)
    (hn : 54 * L^2 * Fintype.card ι ≤ Fintype.card J) : Avoid G := by
  classical
  let T := 27 * L^2 * Fintype.card ι
  obtain ⟨U,_,hu⟩ := exists_subset_card_eq (s := (univ : Finset J))
    (show 2*T ≤ (univ : Finset J).card by rw [card_univ]; unfold T; linarith)
  have hU : Fintype.card U = 2*T := by rw [Fintype.card_coe,hu]
  let b (i : U) := B i
  let e (i : U) := E i
  obtain ⟨A,hA,s,hs,hpd⟩ := schedule b e (fun i => hb i) hl rfl hU
  apply project_avoid G (fun i : U => i.val) Subtype.val_injective
  refine ⟨fun i => decide (s i ≠ 1), fun x hx => ?_⟩
  have he (i : U) : sign (G x i) = s i := by
    change sign ((fun j : U => G x j) i) = s i
    change (fun j : U => G x j) = _ at hx
    rw [hx]
    rcases sq_eq_one_iff.mp (hs i) with h|h <;> norm_num [sign,h]
  have hlow := sum_le_sum (s := A) fun i _ => hm x (i : J)
  have hhigh := sum_le_sum (s := univ) fun (i : U) _ => hc x (i : J)
  rw [sum_const, hA, nsmul_eq_mul, mul_one] at hlow
  rw [sum_const, card_univ, hU, nsmul_eq_mul] at hhigh
  have h := qnn hpd.posSemidef (v x)
  simp only [reg, signedSum, sub_mulVec, smul_mulVec, add_mulVec, one_mulVec, sum_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_sum, smul_eq_mul, hv,b,e] at h
  simp only [he] at hlow
  have hL : (1 : ℚ) ≤ L := by exact_mod_cast hl
  have hLp : (0 : ℚ) < L := by linarith
  have gap : 4 / (9 * (L : ℚ)) * (Fintype.card ι + ((2*T : ℕ) : ℚ)*L) < T := by
    unfold T
    push_cast
    field_simp
    linarith only [one_le_pow₀ hL (n := 3)]
  linarith only [gap, hlow, h, mul_le_mul_of_nonneg_left hhigh
    (show (0 : ℚ) ≤ 4 / (9 * L) by positivity)]
