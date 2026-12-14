module

public import RhoFloor.Frontier.Track52Fourier

/-! A count over all linear maps bounds intersection tails after conditioning on injectivity.
The two choices of sign on a nonzero injection pay for that conditioning. -/

@[expose] public section

namespace RhoFloor.Frontier.Track52

noncomputable section

open Finset

open Module
open scoped Classical
local notation "T" => ZMod 3
variable {m k t : ℕ}

def frameEquiv (m k : ℕ) : (Fin k → V3 m) ≃ Frame m k :=
  ((Pi.basisFun T (Fin k)).constr T).toEquiv

instance frameFinite : Fintype (Frame m k) := Fintype.ofEquiv _ (frameEquiv m k)

lemma avg_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℚ) :
    avg A (fun x => f (e x)) = avg B f := by
  unfold avg
  rw [Fintype.card_congr e, Equiv.sum_comp]

lemma col_equiv (y : Fin k → V3 m) (i : Fin k) : col (frameEquiv m k y) i = y i :=
  (Pi.basisFun T (Fin k)).constr_basis T y i

lemma avg_col (f : Frame m k → ℚ) :
    avg _ f = avg (Fin k → V3 m) fun y => f (frameEquiv m k y) :=
  (avg_equiv _ _).symm

def indic (P : Prop) [Decidable P] : ℚ := if P then 1 else 0

lemma indic_nonneg (P : Prop) [Decidable P] : 0 ≤ indic P := by unfold indic; split <;> norm_num

lemma avg_indic {A : Type*} [Fintype A] (P : A → Prop) [DecidablePred P] :
    avg A (fun a => indic (P a)) = (Fintype.card A : ℚ)⁻¹ * Fintype.card {a // P a} := by
  simp only [avg, indic, sum_boole, Fintype.card_subtype]

private lemma precompose (e : Frame k t) (he : Function.Injective e)
    (f : Frame m t → ℚ) :
    avg (Frame m k) (fun a => f (a.comp e)) = avg _ f := by
  obtain ⟨g,hg⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
  have h (b : Frame m t) : avg (Frame m k) (fun a => f (a.comp e + b)) =
      avg (Frame m k) (fun a => f (a.comp e)) := by
    simpa only [show ∀ a, Equiv.addRight (b.comp g) a = a + b.comp g from fun _ => rfl, LinearMap.add_comp, LinearMap.comp_assoc, hg,
      LinearMap.comp_id] using avg_equiv (Equiv.addRight (b.comp g))
        (fun a : Frame m k => f (a.comp e))
  have H := avg_swap (fun (b : Frame m t) (a : Frame m k) => f (a.comp e + b))
  have h' (a : Frame m k) : avg (Frame m t) (fun b => f (a.comp e + b)) = avg _ f :=
    avg_equiv (Equiv.addLeft _) f
  simpa only [h,h',avg_const] using H

private lemma all_cols (W : Submodule T (V3 m)) (b : Frame m t) :
    indic (∀ i, col b i ∈ W) = ∏ i, indic (col b i ∈ W) := by
  by_cases h : ∀ i, col b i ∈ W
  · simp [indic,h]
  rw [show indic (∀ i, col b i ∈ W) = 0 from ite_eq_right h]
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

private def hits (W : Submodule T (V3 m)) (a : Frame m k) (e : Frame k t) :=
  if Function.Injective e then indic (∀ i, col (a.comp e) i ∈ W) else 0

private lemma hit_prob (W : Submodule T (V3 m)) (e : Frame k t) :
    avg (Frame m k) (fun a => hits W a e) ≤
      (((3:ℚ)^m)⁻¹ * 3^(finrank T W))^t := by
  unfold hits
  by_cases he : Function.Injective e
  · simp only [he,ite_true]
    rw [precompose e he (fun b => indic (∀ i, col b i ∈ W)),avg_col]
    simp only [all_cols]
    simp only [col_equiv]
    rw [avg_tensor t (fun x => indic (x ∈ W)),avg_indic, v3_card,
      Module.card_eq_pow_finrank (K := T) (V := W), ZMod.card]
    norm_cast
  · simp only [he,ite_false,avg_const]
    positivity

private lemma two_hits (W : Submodule T (V3 m)) (a : Frame m k) (ht : 0 < t)
    (hd : t ≤ finrank T (W.comap a)) : 2 ≤ ∑ e : Frame k t, hits W a e := by
  let D := W.comap a
  let b := Pi.basisFun T (Fin t)
  let v := (finBasis T D) ∘ Fin.castLE hd
  let e := D.subtype.comp (b.constr T v)
  have hi : Function.Injective e := D.subtype_injective.comp
    (b.injective_constr_of_linearIndependent ((finBasis T D).linearIndependent.comp _
      (Fin.castLE_injective hd)))
  have hn : Function.Injective (-e) := fun _ _ h => hi (neg_injective h)
  have hne : e ≠ -e := by
    intro hh
    let i : Fin t := ⟨0,ht⟩
    have h : e (b i) = e (-(b i)) :=
      (congrArg (fun f : Frame k t => f (b i)) hh).trans (map_neg e _).symm
    have h1 : (1:T) = -1 := by
      simpa [b] using congrFun (hi h) i
    exact (by decide : (1:T) ≠ -1) h1
  have hp : ∀ i, col (a.comp e) i ∈ W := fun i => (b.constr T v (b i)).property
  have hm : ∀ i, col (a.comp (-e)) i ∈ W := by
    intro i
    simpa only [col,LinearMap.comp_apply,LinearMap.neg_apply,map_neg] using W.neg_mem (hp i)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ {e,-e}) fun f _ _ => ?_)
  · rw [sum_pair hne]
    simp only [hits,hi,hn,hp,hm,indic,ite_true]
    norm_num
  · unfold hits
    split
    · exact indic_nonneg _
    · exact le_rfl

lemma raw_tail (W : Submodule T (V3 m)) (ht : 0 < t) (h : finrank T W + k ≤ m) :
    2 * avg (Frame m k) (fun a => indic (t ≤ finrank T (W.comap a))) ≤
      (3:ℚ)⁻¹ ^ ((m - (finrank T W + k))*t) := by
  let H (a : Frame m k) := ∑ e : Frame k t, hits W a e
  have h1 (a : Frame m k) : 2 * indic (t ≤ finrank T (W.comap a)) ≤ H a := by
    unfold indic
    split
    · rw [mul_one]; exact two_hits W a ht ‹_›
    · rw [mul_zero]
      refine sum_nonneg fun e _ => ?_
      unfold hits
      split
      · exact indic_nonneg _
      · exact le_rfl
  have ha := avg_mono h1
  unfold H avg at ha
  rw [← mul_sum,mul_left_comm,sum_comm,mul_sum _ (fun e => ∑ a, hits W a e)] at ha
  refine ha.trans ((sum_le_sum fun e _ => hit_prob W e).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_congr (frameEquiv k t).symm,
    Fintype.card_fun,Fintype.card_fin,v3_card,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    ← mul_pow,pow_mul]
  apply le_of_eq
  apply congrArg (· ^ t)
  rw [inv_pow]
  have hn : (3:ℚ)^m = (3:ℚ)^(m-(finrank T W+k))*3^(finrank T W)*3^k := by
    rw [← pow_add,← pow_add, show m-(finrank T W+k)+finrank T W+k=m by omega]
  rw [hn]
  field_simp

lemma bad_frames (h : k ≤ m) :
    2 * avg (Frame m k) (fun a => indic (¬ Function.Injective a)) ≤
      (3:ℚ)⁻¹ ^ (m-k) := by
  have hh := raw_tail (m := m) (k := k) ⊥ (by decide : 0 < 1) (by simpa using h)
  simp only [finrank_bot,zero_add,mul_one] at hh
  refine le_trans (mul_le_mul_of_nonneg_left (avg_mono ?_) (by norm_num)) hh
  intro a
  have he : (⊥ : Submodule T (V3 m)).comap a = LinearMap.ker a := rfl
  rw [he]
  unfold indic
  split
  · rename_i hne
    have hh' : 1 ≤ finrank T (LinearMap.ker a) := Nat.pos_of_ne_zero
      (fun h0 => hne (LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp h0)))
    rw [ite_eq_left hh']
  · split <;> norm_num

def loss (m k : ℕ) := avg (Frame m k) fun a => indic (¬ Function.Injective a)

lemma loss_nonneg (m k : ℕ) : 0 ≤ loss m k :=
  (avg_const (A := Frame m k) 0).symm.le.trans (avg_mono fun _ => indic_nonneg _)

lemma loss_half (h : k ≤ m) : loss m k ≤ 1/2 := by
  have hh : (3:ℚ)⁻¹^(m-k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold loss
  linarith only [bad_frames h,hh]

lemma good_nonempty (h : k ≤ m) : Nonempty (Good m k) := by
  let b := Pi.basisFun T (Fin k)
  exact ⟨⟨_, b.injective_constr_of_linearIndependent (R₂ := T)
    ((Pi.basisFun T (Fin m)).linearIndependent.comp _ (Fin.castLE_injective h))⟩⟩

lemma split_frames (h : k ≤ m) (f : Frame m k → ℚ) :
    avg _ f = (1-loss m k)*avg (Good m k) (fun a => f a.val) +
      (Fintype.card (Frame m k) : ℚ)⁻¹ * ∑ a : {a : Frame m k // ¬ Function.Injective a}, f a.val := by
  have := good_nonempty h
  have hc : (Fintype.card (Frame m k) : ℚ) ≠ 0 := by positivity
  have hg : (Fintype.card (Good m k) : ℚ) ≠ 0 := by positivity
  have he : 1-loss m k = (Fintype.card (Frame m k) : ℚ)⁻¹ * Fintype.card (Good m k) := by
    unfold loss
    rw [avg_indic,Fintype.card_subtype_compl, Nat.cast_sub (Fintype.card_subtype_le _),
      mul_sub,inv_mul_cancel₀ hc,sub_sub_cancel]
  rw [he]
  unfold avg
  rw [← Fintype.sum_subtype_add_sum_subtype (fun a : Frame m k => Function.Injective a) f,
    mul_add, mul_assoc, mul_inv_cancel_left₀ hg]

theorem subspace_intersection_tail_f3 (hk : 2*k < m) (a : ProbeF4 m k) (t : ℕ) :
    avg (ProbeF4 m k) (fun b =>
      indic (t ≤ finrank T ↥(probeSpan a ⊓ probeSpan b))) ≤
      (3:ℚ)⁻¹ ^ ((m-2*k)*t) := by
  have := good_nonempty (m := m) (k := k) (by omega)
  by_cases ht : t = 0
  · simp [ht, indic]
  let W := probeSpan a
  have hd : finrank T W = k := by
    rw [show W = LinearMap.range a.1.val from rfl, LinearMap.finrank_range_of_inj a.1.property,
      finrank_pi,Fintype.card_fin]
  let f (b : Frame m k) := indic (t ≤ finrank T (W.comap b))
  have hf (b) : 0 ≤ f b := indic_nonneg _
  have hh := raw_tail (k := k) W (Nat.pos_of_ne_zero ht) (by omega)
  rw [hd,← two_mul,split_frames (by omega) f] at hh
  have hle : avg (Good m k) (fun b => f b.val) ≤ (3:ℚ)⁻¹ ^ ((m-2*k)*t) := by
    refine le_trans ?_ hh
    have hn : 0 ≤ avg (Good m k) (fun b => f b.val) :=
      (avg_const (A := Good m k) 0).symm.le.trans (avg_mono fun b => hf b.val)
    have he := mul_nonneg (sub_nonneg.mpr (loss_half (k := k) (m := m) (by omega))) hn
    rw [mul_add]
    exact le_add_of_le_of_nonneg (by linarith only [he])
      (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (sum_nonneg fun _ _ => hf _)))
  rw [avg_pair]
  refine le_trans (avg_mono ?_) hle
  intro b
  rw [← avg_const (A := V3 k) (f b.val)]
  refine avg_mono fun _ => ?_
  have hh' := Submodule.finrank_map_le b.val (W.comap b.val)
  rw [Submodule.map_comap_eq, inf_comm] at hh'
  change indic (t ≤ finrank T ↥(W ⊓ b.val.range)) ≤ indic (t ≤ finrank T (W.comap b.val))
  unfold indic
  split <;> split <;> first | omega | norm_num

private lemma geometric (k : ℕ) : ∑ i ∈ range (k+1), (16/27 : ℚ)^i < 3 := by
  have h (n : ℕ) : (11/27 : ℚ) * ∑ i ∈ range n, (16/27 : ℚ)^i = 1-(16/27:ℚ)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,mul_add,ih,pow_succ]; ring
  linarith only [h (k+1), show 0 ≤ (16/27:ℚ)^(k+1) by positivity]

lemma avg_sum {A I : Type*} [Fintype A] (s : Finset I) (f : A → I → ℚ) :
    avg A (fun a => ∑ i ∈ s, f a i) = ∑ i ∈ s, avg A (fun a => f a i) := by
  unfold avg
  rw [sum_comm,mul_sum]

lemma avg_mul {A : Type*} [Fintype A] (f : A → ℚ) (c : ℚ) :
    avg A (fun a => f a * c) = avg A f * c := by
  unfold avg
  rw [← sum_mul,mul_assoc]

theorem high_moment_overlap_f4 (hk : 2*k < m) (a : ProbeF4 m k) :
    avg (ProbeF4 m k) (fun b =>
      |normInnerG (probeVec (dftF3F4 m) a) (probeVec (dftF3F4 m) b)| ^ (2*(m-2*k))) <
      3 * (3:ℚ)⁻¹ ^ ((m-2*k)*k) := by
  let g := m-2*k
  let d (b : ProbeF4 m k) := finrank T ↥(probeSpan a ⊓ probeSpan b)
  let f (b : ProbeF4 m k) (i : ℕ) := indic (k-i ≤ d b) * ((4/9:ℚ)^i)^(2*g)
  have h (b : ProbeF4 m k) : |normInnerG (probeVec (dftF3F4 m) a)
      (probeVec (dftF3F4 m) b)| ^ (2*g) ≤ ∑ i ∈ range (k+1), f b i := by
    refine (pow_le_pow_left₀ (abs_nonneg _) (overlap_bound_f4 a b) _).trans ?_
    refine le_trans (b := f b (k-d b)) ?_ (single_le_sum
      (fun i _ => mul_nonneg (indic_nonneg _) (by positivity)) (mem_range.mpr (by omega)))
    simp only [f,indic,show k-(k-d b) ≤ d b by omega,ite_true,one_mul]
    exact le_rfl
  refine lt_of_le_of_lt (avg_mono h) ?_
  rw [avg_sum, mul_comm 3]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (geometric k) (by positivity :
    0 < (3:ℚ)⁻¹ ^ (g*k)))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' : i ≤ k := by simpa using hi
  unfold f
  rw [avg_mul]
  refine (mul_le_mul_of_nonneg_right (subspace_intersection_tail_f3 hk a (k-i))
    (by positivity : 0 ≤ ((4/9:ℚ)^i)^(2*g))).trans ?_
  change (3:ℚ)⁻¹ ^ (g*(k-i)) * _ ≤ (3:ℚ)⁻¹ ^ (g*k) * _
  have hgi : i ≤ g*i := Nat.le_mul_of_pos_left i (by unfold g; omega)
  refine le_trans (b := (3:ℚ)⁻¹ ^ (g*k) * (16/27:ℚ)^(g*i)) ?_
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hgi)
      (by positivity))
  rw [← pow_mul,show i*(2*g)=2*(g*i) by ring,pow_mul (4/9:ℚ),
    show g*k=g*(k-i)+g*i by rw [← mul_add,Nat.sub_add_cancel hi'],pow_add,mul_assoc,← mul_pow]
  norm_num
