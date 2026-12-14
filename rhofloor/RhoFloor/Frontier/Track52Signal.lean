module

public import RhoFloor.Frontier.Track52Tail

/-! The signed response on an error matrix, the cost of conditioning on injective frames,
and two integer exponent comparisons that exclude low-rank approximants. -/

@[expose] public section

namespace RhoFloor.Frontier.Track52

noncomputable section

open Finset

open scoped Classical
variable {m k q r : ℕ}

private def rowBias (S : Matrix (V3 m) (V3 m) F4) (x : V3 m) :=
  avg (V3 m × ZMod 3) fun p => psiF4 (f4OmegaPow p.2 * S x p.1)

private lemma mean_bias (S : Matrix (V3 m) (V3 m) F4) :
    avg _ (rowBias S) = 1 - 4/3 * rectSparsity S / ((3:ℚ)^m)^2 := by
  have h (z : F4) : avg (ZMod 3) (fun e => psiF4 (f4OmegaPow e * z)) =
      1 - 4/3 * indic (z ≠ 0) := by
    rw [avg,psiF4_unit_sum,ZMod.card]
    unfold indic
    by_cases hz : z = 0 <;> norm_num [hz]
  unfold rowBias
  simp only [avg_pair, h]
  rw [← avg_pair (fun p : V3 m × V3 m => 1 - 4/3 * indic (S p.1 p.2 ≠ 0))]
  unfold avg indic rectSparsity
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_boole,
    Fintype.card_prod,v3_card]
  push_cast
  field_simp

private def response (S : Matrix (V3 m) (V3 m) F4) (a : Frame m k) :=
  avg (V3 k) fun e => avg (V3 m) (signedVec S a e)

private lemma mean_response (S : Matrix (V3 m) (V3 m) F4) :
    avg (Frame m k) (response S) = avg (V3 m) fun x => rowBias S x ^ k := by
  rw [avg_col]
  let E := Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => V3 m) (fun _ => ZMod 3)
  let f (p : (Fin k → V3 m) × V3 k) := avg (V3 m) (signedVec S (frameEquiv m k p.1) p.2)
  rw [show avg (Fin k → V3 m) (fun y => response S (frameEquiv m k y)) = avg _ f from
      (avg_pair f).symm, ← avg_equiv E f]
  unfold f
  rw [avg_swap (fun y => signedVec S (frameEquiv m k (E y).1) (E y).2)]
  apply congrArg (avg (V3 m))
  funext x
  simp only [signedVec,psi_sum,col_equiv]
  exact avg_tensor k (fun p : V3 m × ZMod 3 => psiF4 (f4OmegaPow p.2 * S x p.1))

private lemma response_le (S : Matrix (V3 m) (V3 m) F4) (a : Frame m k) :
    response S a ≤ 1 := by
  refine le_trans (avg_mono (g := fun _ => 1) ?_) (avg_const _).le
  intro e
  refine le_trans (avg_mono (g := fun _ => 1) ?_) (avg_const _).le
  intro x
  unfold signedVec psiF4
  split <;> norm_num

private lemma loss_small (hk : 4*k ≤ m) (hk' : 1 ≤ k) {c : ℚ} (hc : 13/15 ≤ c) :
    loss m k < 1/10 * c^k := by
  have h1 := (bad_frames (k := k) (m := m) (by omega)).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 3*k ≤ m-k by omega))
  rw [pow_mul] at h1
  have h2 : ((3:ℚ)⁻¹^3)^k < (1/5*c)^k :=
    pow_lt_pow_left₀ (by linarith) (by norm_num) (by omega)
  rw [mul_pow] at h2
  have h3 := mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/5) (by norm_num) hk')
    (show 0 ≤ c^k from pow_nonneg (by linarith) _)
  unfold loss
  rw [pow_one] at h3
  linarith

theorem correlation_lower_bound_f4 (hq : 1 ≤ q) (hm : 4*(2*q) ≤ m)
    (L S : Matrix (V3 m) (V3 m) F4) (hEq : dftF3F4 m = L + S)
    {c : ℚ} (hc : 13/15 ≤ c)
    (hS : c ≤ 1 - 4/3 * rectSparsity S / ((3:ℚ)^m)^2) :
    9/10 * c^(2*q) < avg (ProbeF4 m (2*q)) (fun a =>
      normInnerG (probeVec L a) (probeVec (dftF3F4 m) a)) := by
  let k := 2*q
  have hk : k ≤ m := by unfold k; omega
  have h (a : ProbeF4 m k) (x : V3 m) :
      probeVec L a x * probeVec (dftF3F4 m) a x = signedVec S a.1.val a.2 x := by
    rw [hEq]
    unfold probeVec signedVec
    rw [← psiF4_add,← sum_add_distrib]
    simp only [Matrix.add_apply,mul_add,← add_assoc,f4_double,zero_add]
  rw [avg_pair]
  simp only [normInnerG,h]
  rw [← mean_bias] at hS
  have h0 : 0 ≤ c := by linarith
  have h1 := (pow_le_pow_left₀ h0 hS (2*q)).trans (avg_even_pow _ q hq)
  rw [← mean_response,split_frames hk] at h1
  have h2 : (Fintype.card (Frame m k) : ℚ)⁻¹ *
      ∑ a : {a : Frame m k // ¬ Function.Injective a}, response S a.val ≤ loss m k := by
    unfold loss
    rw [avg_indic]
    exact mul_le_mul_of_nonneg_left
      ((sum_le_sum fun a _ => response_le S a.val).trans_eq (by simp)) (by positivity)
  let y := avg (Good m k) fun a => response S a.val
  have h3 : 9/10 * c^k < (1-loss m k)*y := by
    have hh := loss_small (k := k) hm (by unfold k; omega) hc
    change c^k ≤ (1-loss m k)*y + _ at h1
    linarith
  have hy : 0 ≤ y := nonneg_of_mul_nonneg_right
    ((show 0 ≤ 9/10 * c^k by positivity).trans h3.le) (by linarith [loss_half hk])
  exact h3.trans_le (mul_le_of_le_one_left hy (sub_le_self _ (loss_nonneg m k)))

lemma outputs_le (L : Matrix (V3 m) (V3 m) F4) (hL : HasRectRankLe r L) :
    (univ.image (probeVec (k := k) L)).card ≤ 4^r := by
  obtain ⟨U,V,rfl⟩ := hL
  let g (v : Fin r → F4) (x : V3 m) := psiF4 (∑ j, U x j * v j)
  have hs : univ.image (probeVec (k := k) (U*V)) ⊆ univ.image g := by
    intro y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨fun j => ∑ i, f4OmegaPow (a.2 i) * V j (col a.1.val i),
      mem_univ _,?_⟩
    funext x
    simp only [g, probeVec,signedVec,Matrix.mul_apply,mul_sum]
    rw [sum_comm]
    exact congrArg psiF4 (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  exact (card_le_card hs).trans (card_image_le.trans (by rw [card_univ,Fintype.card_fun,
    Fintype.card_fin,f4_card]))

private lemma balance {d a b g : ℕ} {c : ℚ} (_hc : 0 ≤ c)
    (hd : d ≠ 0) (h1 : (2:ℚ)^a ≤ (3*c^4)^d) (h2 : (3:ℚ)^d ≤ 2^b)
    (h3 : b+2*r*d+g*d ≤ a*(g*k)) :
    (4:ℚ)^r * (3 * (3:ℚ)⁻¹^(g*k)) ≤ (9/10 * c^k)^(2*(2*g)) := by
  have h : (3:ℚ)*4^r*((10/9)^4)^g ≤ (3*c^4)^(g*k) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hd).mp
    calc
      _ = (3:ℚ)^d * 2^(2*r*d) * ((10/9)^4)^(g*d) := by
        rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_assoc 2 r d,pow_mul (2:ℚ) 2]
        norm_num
      _ ≤ 2^b * 2^(2*r*d) * 2^(g*d) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right h2 (by positivity))
          (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)
      _ ≤ (2^a : ℚ)^(g*k) := by
        rw [← pow_add,← pow_add,← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) h3
      _ ≤ _ := by
        rw [← pow_mul (3*c^4),mul_comm (g*k) d,pow_mul (3*c^4)]
        exact pow_le_pow_left₀ (by positivity) h1 _
  apply (mul_le_mul_iff_right₀ (by positivity :
    (0:ℚ) < 3^(g*k)*((10/9)^4)^g)).mp
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · rw [inv_pow]; field_simp
  · rw [mul_pow, mul_pow (9/10:ℚ), ← pow_mul c k,
      show k*(2*(2*g))=4*(g*k) by ring, pow_mul c,
      show 2*(2*g)=4*g by ring,pow_mul (9/10:ℚ)]
    rw [mul_assoc ((3:ℚ)^(g*k)), ← mul_assoc (((10/9:ℚ)^4)^g),← mul_pow ((10/9:ℚ)^4)]
    norm_num

private theorem rigid (L S : Matrix (V3 m) (V3 m) F4)
    (hEq : dftF3F4 m = L + S) (hL : HasRectRankLe r L)
    (hq : 1 ≤ q) (hm : 4*(2*q) ≤ m) {c : ℚ} (hc : 13/15 ≤ c)
    (hS : c ≤ 1 - 4/3 * rectSparsity S / ((3:ℚ)^m)^2)
    (hb : (4:ℚ)^r * (3 * (3:ℚ)⁻¹^((m-2*(2*q))*(2*q))) ≤
      (9/10 * c^(2*q))^(2*(2*(m-2*(2*q))))) : False := by
  have := good_nonempty (k := 2*q) (m := m) (by omega)
  have hk : 2*(2*q) < m := by omega
  have h0 : 0 ≤ c := by linarith
  have hu := small_output_overlap_rat (probeVec (k := 2*q) (dftF3F4 m)) (probeVec L)
    (4^r) (2*(m-2*(2*q))) (by omega) (probe_unit _) (probe_unit _) (outputs_le L hL)
  rw [Nat.cast_pow,Nat.cast_ofNat] at hu
  have hl := (correlation_lower_bound_f4 hq hm L S hEq hc hS).trans_le (le_abs_self _)
  have ht := (pow_lt_pow_left₀ hl (by positivity) (by omega : 2*(2*(m-2*(2*q))) ≠ 0)).trans_le hu
  exact ht.not_ge (le_trans (mul_le_mul_of_nonneg_left (sup'_le _ _ fun a _ =>
    (high_moment_overlap_f4 hk a).le) (by positivity)) hb)

theorem dftF3F4_superlog_rigid_f4 (m : ℕ) (hm : 24 ≤ m)
    (L S : Matrix (V3 m) (V3 m) F4) (hEq : dftF3F4 m = L + S)
    (hL : HasRectRankLe (m^2/16) L) (hS : 50 * rectSparsity S ≤ (3^m)^2) : False := by
  refine rigid L S hEq hL (q := m/8) (by omega) (by omega) (c := 73/75) (by norm_num) ?_
    (balance (d := 3) (a := 4) (b := 5) (by norm_num) (by decide) (by norm_num)
      (by norm_num) ?_)
  · have hh : 50 * (rectSparsity S:ℚ) ≤ ((3:ℚ)^m)^2 := by exact_mod_cast hS
    field_simp
    linarith
  · generalize hr : m^2/16 = r
    have h : 16*r ≤ m^2 := by omega
    obtain ⟨u,t,hu,ht,he⟩ : ∃ u t : ℕ, 3 ≤ u ∧ t ≤ 7 ∧ m = 8*u+t :=
      ⟨m/8,m%8,by omega,by omega,by omega⟩
    rw [show m/8=u by omega,show m-2*(2*u)=4*u+t by omega]
    rw [he] at h
    nlinarith [Nat.mul_le_mul_right u hu,Nat.mul_le_mul_right t hu,Nat.mul_le_mul_right t ht]

theorem dftF3F4_high_error (m : ℕ) (hm : 48 ≤ m)
    (L S : Matrix (V3 m) (V3 m) F4) (hEq : dftF3F4 m = L + S)
    (hL : HasRectRankLe (m^2/30) L) (hS : 10 * rectSparsity S ≤ (3^m)^2) : False := by
  refine rigid L S hEq hL (q := m/8) (by omega) (by omega) (c := 13/15) le_rfl ?_
    (balance (d := 4) (a := 3) (b := 7) (by norm_num) (by decide) (by norm_num)
      (by norm_num) ?_)
  · have hh : 10 * (rectSparsity S:ℚ) ≤ ((3:ℚ)^m)^2 := by exact_mod_cast hS
    field_simp
    linarith
  · generalize hr : m^2/30 = r
    have h : 30*r ≤ m^2 := by omega
    obtain ⟨u,t,hu,ht,he⟩ : ∃ u t : ℕ, 6 ≤ u ∧ t ≤ 7 ∧ m = 8*u+t :=
      ⟨m/8,m%8,by omega,by omega,by omega⟩
    rw [show m/8=u by omega,show m-2*(2*u)=4*u+t by omega]
    rw [he] at h
    nlinarith [Nat.mul_le_mul_right u hu,Nat.mul_le_mul_right t hu,Nat.mul_le_mul_right t ht]
