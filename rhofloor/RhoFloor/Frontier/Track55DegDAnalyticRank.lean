module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Binary differences and rational averages. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Frontier.Track55
open Finset
open scoped Classical BigOperators

abbrev F := ZMod 2
abbrev V (n : ℕ) := Fin n → F
abbrev Args (X : Type) (d : ℕ) := Fin d → X
abbrev Ten (X : Type) (d : ℕ) := Args X d → F

lemma bit (x : F) : x = 0 ∨ x = 1 := by revert x; decide
@[simp] lemma twice (x : F) : x + x = 0 := by revert x; decide

def sign (b : F) : ℚ := if b = 0 then 1 else -1
@[simp] lemma sign_zero : sign 0 = 1 := rfl
lemma sign_add (a b : F) : sign (a + b) = sign a * sign b := by
  rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;> simp [sign]

variable {X : Type} [AddCommGroup X] {k d n r m : ℕ}

def diff (h : X → F) (a x : X) := h x + h (x + a)

def derivs : (k : ℕ) → (X → F) → Args X k → X → F
  | 0, h, _ => h
  | k+1, h, y => diff (derivs k h (Fin.tail y)) (y 0)

def phiD (d : ℕ) (h : X → F) : Ten X d := fun y => derivs d h y 0

def Deg (d : ℕ) (h : X → F) := ∀ y x, derivs d h y x = phiD d h y

lemma derivs_add (k : ℕ) (h g : X → F) (y : Args X k) (x : X) :
    derivs k (h+g) y x = derivs k h y x + derivs k g y x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [derivs, diff, ih]; abel

lemma phi_add (h g : X → F) : phiD d (h+g) = phiD d h + phiD d g :=
  funext fun y => derivs_add d h g y 0

lemma Deg.add {h g : X → F} (a : Deg d h) (b : Deg d g) : Deg d (h+g) := by
  intro y x
  rw [derivs_add, a, b, phi_add]; rfl

lemma derivs_diff (k : ℕ) (h : X → F) (a : X) (y : Args X k) (x : X) :
    derivs k (diff h a) y x = diff (derivs k h y) a x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [derivs,diff] at *
    rw [ih, ih, add_right_comm x a]
    abel

def Multi : (k : ℕ) → Ten X k → Prop
  | 0, _ => True
  | k+1, T => (∀ a b y, T (Fin.cons (a+b) y) = T (Fin.cons a y) + T (Fin.cons b y)) ∧
    ∀ a, Multi k (fun y => T (Fin.cons a y))

lemma derivs_cons (h : X → F) (a : X) (y : Args X k) (x : X) :
    derivs (k+1) h (Fin.cons a y) x = diff (derivs k h y) a x := by
  simp [derivs]

lemma Deg.multi {h : X → F} (hh : Deg d h) : Multi d (phiD d h) := by
  induction d generalizing h with
  | zero => trivial
  | succ k ih =>
    have he (a : X) (y : Args X k) (x : X) :
        diff (derivs k h y) a x = phiD (k+1) h (Fin.cons a y) := by
      rw [← derivs_cons, hh]
    constructor
    · intro a b y
      rw [← he _ _ 0, ← he a _ 0, ← he b _ a]
      simp only [diff, zero_add]
      have aux (u v w : F) : u + w = u + v + (v+w) := by
        rw [← add_assoc, add_assoc u v, twice, add_zero]
      exact aux ..
    · intro a
      have he' : phiD k (diff h a) = fun y => phiD (k+1) h (Fin.cons a y) :=
        funext fun y => (derivs_diff k h a y 0).trans (he a y 0)
      rw [← he']
      apply ih
      intro y x
      rw [derivs_diff, he, he']

def cube : (k : ℕ) → (X → ℚ) → Args X k → X → ℚ
  | 0, f, _ => f
  | k+1, f, y => fun x => cube k f (Fin.tail y) x * cube k f (Fin.tail y) (x+y 0)

variable [Fintype X]

def gowers (k : ℕ) (f : X → ℚ) := 𝔼 y, 𝔼 x, cube k f y x
def gowersG (n k : ℕ) (f : V n → ℚ) := gowers k f
def tensorBias (T : Ten X d) := 𝔼 y, sign (T y)

omit [AddCommGroup X] in
lemma splitAvg (f : Args X (k+1) → ℚ) :
    (𝔼 y, f y) = 𝔼 a : X, 𝔼 y : Args X k, f (Fin.cons a y) := by
  rw [← expect_product', univ_product_univ]
  exact (Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (k+1) => X) _ f (fun _ => rfl)).symm

lemma shiftAvg (f : X → ℚ) (x : X) : (𝔼 y, f (x+y)) = 𝔼 y, f y :=
  Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)

lemma gowers_step (k : ℕ) (f : X → ℚ) : gowers k f ^ 2 ≤ gowers (k+1) f := by
  have h (g : X → ℚ) : (𝔼 a, 𝔼 x, g x * g (x+a)) = (𝔼 x, g x)^2 := by
    rw [expect_comm, sq, expect_mul]
    apply expect_congr rfl
    intro x _
    rw [← mul_expect, shiftAvg]
  unfold gowers
  conv_rhs => rw [splitAvg, expect_comm]
  simp only [cube, Fin.tail_cons, Fin.cons_zero, h]
  simpa using expect_mul_sq_le_sq_mul_sq univ (fun y => 𝔼 x, cube k f y x) (fun _ => 1)

theorem gowersSum_step_sq_le (n k : ℕ) (f : V n → ℚ) :
    gowersG n k f ^ 2 ≤ gowersG n (k+1) f := gowers_step k f

theorem gowersG_eq_tensorBias_of_deg_le {h : X → F} (hh : Deg d h) :
    gowers d (sign ∘ h) = tensorBias (phiD d h) := by
  have e (k : ℕ) (y : Args X k) (x : X) : cube k (sign ∘ h) y x = sign (derivs k h y x) := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => simp only [cube,derivs,diff,sign_add,ih]
  unfold Deg at hh
  simp only [gowers,tensorBias,e,hh,Fintype.expect_const]

lemma bias_of_mean {h : X → F} (hh : Deg d h) (hm : 1/2 ≤ 𝔼 x, sign (h x)) :
    (1/2 : ℚ) ^ (2^d) ≤ tensorBias (phiD d h) := by
  rw [← gowersG_eq_tensorBias_of_deg_le hh]
  clear hh
  induction d with
  | zero => simpa [gowers, cube] using hm
  | succ d ih =>
    rw [pow_succ, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) ih 2).trans (gowers_step _ _)


omit [Fintype X] in
lemma derivs_zero (k : ℕ) (y : Args X k) (x : X) : derivs k 0 y x = 0 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [derivs,diff,ih]

omit [Fintype X] in
lemma killed {h : X → F} (a : Deg k h) (hd : k < d) :
    ∀ y x, derivs d h y x = 0 := by
  induction d, hd using Nat.le_induction with
  | base => unfold Deg at a; simp [derivs,diff,a]
  | succ j _ ih => simp [derivs,diff,ih]

omit [Fintype X] in
lemma deg_of_killed {h : X → F} (a : ∀ y x, derivs d h y x = 0) :
    Deg d h ∧ phiD d h = 0 := by
  unfold Deg phiD; simp [a,funext_iff]

lemma four_signs (a b : F) :
    sign (a*b) + sign (a*b+a) + sign (a*b+b) + sign (a*b+a+b+1) = 2 := by
  rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;> simp [sign] <;> norm_num

theorem rm_product_coset_bias_ge {u v : X → F} (hd : 1 ≤ d)
    (hu : Deg d u) (hv : Deg d v) (hp : Deg d (u*v)) :
    ∃ a b : F, (1/2 : ℚ) ^ (2^d) ≤
      tensorBias (phiD d (u*v) + a • phiD d u + b • phiD d v) := by
  have hm : (𝔼 x, sign ((u*v) x)) + (𝔼 x, sign ((u*v+u) x)) +
      (𝔼 x, sign ((u*v+v) x)) + (𝔼 x, sign ((u*v+u+v+1) x)) = 2 := by
    simp only [← expect_add_distrib,Pi.add_apply,Pi.mul_apply,Pi.one_apply,four_signs,
      Fintype.expect_const]
  by_cases a : 1/2 ≤ 𝔼 x, sign ((u*v) x)
  · exact ⟨0,0,by simpa using bias_of_mean hp a⟩
  by_cases b : 1/2 ≤ 𝔼 x, sign ((u*v+u) x)
  · exact ⟨1,0,by simpa [phi_add] using bias_of_mean (hp.add hu) b⟩
  by_cases c : 1/2 ≤ 𝔼 x, sign ((u*v+v) x)
  · exact ⟨0,1,by simpa [phi_add] using bias_of_mean (hp.add hv) c⟩
  have ho := deg_of_killed (killed (show Deg 0 (1 : X → F) from fun _ _ => rfl) hd)
  have t : 1/2 ≤ 𝔼 x, sign ((u*v+u+v+1) x) := by linarith
  exact ⟨1,1,by simpa [phi_add,ho.2] using bias_of_mean (((hp.add hu).add hv).add ho.1) t⟩

lemma char_avg (f : X → F) (hf : ∀ x y, f (x+y) = f x + f y) :
    (𝔼 x, sign (f x)) = if f = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h
  have e := shiftAvg (sign ∘ f) x
  simp only [Function.comp_apply,hf,sign_add,← mul_expect,show sign (f x) = -1 from
    ite_eq_right hx] at e
  linarith

omit [Fintype X] in
lemma Multi.plus {T U : Ten X d} (h : Multi d T) (g : Multi d U) : Multi d (T+U) := by
  induction d with
  | zero => trivial
  | succ d ih =>
    constructor
    · intro a b y
      simp only [Pi.add_apply,h.1,g.1]; abel
    · exact fun a => ih (h.2 a) (g.2 a)

lemma fourierCoeff_sliceBias_nonneg (f g : X → F)
    (hf : ∀ x y, f (x+y) = f x + f y) (hg : ∀ x y, g (x+y) = g x + g y) :
    0 ≤ 𝔼 x, sign (f x + g x) := by
  rw [char_avg (fun x => f x + g x) (by intro x y; rw [hf,hg]; abel)]
  split <;> norm_num

lemma bias_nonneg {T : Ten X (k+1)} (h : Multi (k+1) T) : 0 ≤ tensorBias T := by
  rw [tensorBias,splitAvg,expect_comm]
  refine expect_nonneg fun y _ => ?_
  rw [char_avg _ (fun a b => h.1 a b y)]
  split <;> norm_num

lemma correlate (f g : X → F)
    (hf : ∀ x y, f (x+y) = f x + f y) (hg : ∀ x y, g (x+y) = g x + g y) :
    (𝔼 x, sign (f x)) * (𝔼 x, sign (g x)) ≤ 𝔼 x, sign (f x + g x) := by
  by_cases h : f = 0
  · simp [h]
  rw [char_avg _ hf, ite_eq_right h, zero_mul]
  exact fourierCoeff_sliceBias_nonneg f g hf hg

lemma bias_pair {T U : Ten X d} (h : Multi d T) (g : Multi d U) :
    tensorBias T * tensorBias U ≤ tensorBias (T+U) := by
  induction d with
  | zero =>
    have a (t : Ten X 0) : tensorBias t = sign (t 0) := by
      simpa [tensorBias] using expect_congr (s := univ) (t := univ) (f := fun y => sign (t y))
        (g := fun _ => sign (t 0)) rfl (fun y _ => by rw [Subsingleton.elim y 0])
    simp [a,sign_add]
  | succ k ih =>
    have q (t : Ten X (k+1)) :
        tensorBias t = 𝔼 y : Args X k, 𝔼 a : X, sign (t (Fin.cons a y)) := by
      rw [tensorBias,splitAvg,expect_comm]
    rw [q T,q U,expect_mul_expect]
    let t (a : X) (y : Args X k) := T (Fin.cons a y)
    let u (a : X) (y : Args X k) := U (Fin.cons a y)
    refine le_trans (b := 𝔼 y : Args X k, 𝔼 z : Args X k,
      𝔼 a, sign (t a y + u a z)) ?_ ?_
    · exact expect_le_expect fun y _ => expect_le_expect fun z _ =>
        correlate _ _ (fun a b => h.1 a b y) (fun a b => g.1 a b z)
    conv_lhs => enter [2,y]; rw [expect_comm]
    rw [expect_comm]
    simp_rw [sign_add, ← mul_expect, ← expect_mul]
    rw [tensorBias,splitAvg]
    exact expect_le_expect fun a _ => ih (h.2 a) (g.2 a)


@[simp] lemma bias_zero : tensorBias (0 : Ten X d) = 1 := by simp [tensorBias]

omit [Fintype X] in
lemma multi_zero (d : ℕ) : Multi d (0 : Ten X d) := by
  induction d with
  | zero => trivial
  | succ k ih => exact ⟨by simp,fun _ => ih⟩

theorem multilin_tensorBias_mul_le_add {I : Type} (s : Finset I) (T : I → Ten X (k+1))
    (h : ∀ i, Multi (k+1) (T i)) :
    ∏ i ∈ s, tensorBias (T i) ≤ tensorBias (∑ i ∈ s, T i) := by
  suffices Multi (k+1) (∑ i ∈ s, T i) ∧
      ∏ i ∈ s, tensorBias (T i) ≤ tensorBias (∑ i ∈ s, T i) from this.2
  induction s using Finset.induction_on with
  | empty => simp [multi_zero]
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact ⟨(h i).plus ih.1,(mul_le_mul_of_nonneg_left ih.2
      (bias_nonneg (h i))).trans (bias_pair (h i) ih.1)⟩

theorem tensorBias_floor {T : Ten (V n) (k+2)} (h : Multi (k+2) T) :
    (1/2 : ℚ)^n ≤ tensorBias T := by
  have e : (fun y => T (Fin.cons 0 y)) = (0 : Ten (V n) (k+1)) := by
    ext y
    simpa using h.1 0 0 y
  rw [tensorBias,splitAvg,expect_eq_sum_div_card,card_univ,Fintype.card_fun,
      Fintype.card_fin,ZMod.card,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans (b := tensorBias (fun y => T (Fin.cons 0 y))) (by rw [e,bias_zero]) ?_
  exact single_le_sum (f := fun a => tensorBias (fun y => T (Fin.cons a y)))
    (fun i _ => bias_nonneg (h.2 i)) (mem_univ 0)


section Circuit

lemma cancel_bit {Y : Type} (f : Y → F) : f + f = 0 := funext fun x => twice (f x)

def affineSpace (X : Type) [AddCommGroup X] : Submodule F (X → F) where
  carrier := {f | Deg 1 f}
  zero_mem' := (deg_of_killed (derivs_zero 1)).1
  add_mem' := fun h g => Deg.add h g
  smul_mem' := by
    intro a f h
    rcases bit a with rfl|rfl
    · rw [zero_smul]; exact (deg_of_killed (derivs_zero 1)).1
    · rwa [one_smul]

def extend (W : Submodule F (X → F)) (p : X → F) : Submodule F (X → F) where
  carrier := {f | f ∈ W ∨ f+p ∈ W}
  zero_mem' := Or.inl W.zero_mem
  add_mem' := by
    intro f g hf hg
    rcases hf with a|a <;> rcases hg with b|b
    · exact Or.inl (W.add_mem a b)
    · exact Or.inr (by rw [add_assoc]; exact W.add_mem a b)
    · exact Or.inr (by rw [add_right_comm]; exact W.add_mem a b)
    · exact Or.inl (by simpa [add_add_add_comm f p g p, cancel_bit] using W.add_mem a b)
  smul_mem' := by
    intro a f h
    rcases bit a with rfl|rfl
    · rw [zero_smul]; exact Or.inl W.zero_mem
    · rwa [one_smul]

/-- Each step adjoins a product of two available wires. -/
inductive Gates (d : ℕ) : ℕ → Submodule F (X → F) → Prop
  | start : Gates d 0 (affineSpace X)
  | gate {m W u v} : Gates d m W → u ∈ W → v ∈ W → Deg d (u*v) →
      Gates d (m+1) (extend W (u*v))

structure Circuit (X : Type) [AddCommGroup X] where
  mcSize : ℕ
  wires : Submodule F (X → F)

def IsDegDProgram (d : ℕ) (C : Circuit X) := Gates d C.mcSize C.wires

def combine (f : Fin r → X → F) (c : V r) := ∑ i, c i • f i

omit [Fintype X] [AddCommGroup X] in
lemma combine_add (f : Fin r → X → F) (a b : V r) :
    combine f (a+b) = combine f a + combine f b := by
  simp [combine,add_smul,sum_add_distrib]

variable {W : Submodule F (X → F)}

lemma prefix_bias (hd : 2 ≤ d) (h : Gates d m W) :
    ∀ f ∈ W, Deg d f ∧ (1/2 : ℚ)^(2^d*m) ≤ tensorBias (phiD d f) := by
  induction h with
  | start =>
    intro f hf
    obtain ⟨a,b⟩ := deg_of_killed (killed (show Deg 1 f from hf) hd)
    exact ⟨a,by simp [b]⟩
  | @gate m W u v _ hu hv hp ih =>
    intro f hf
    rcases hf with hf|hf
    · refine ⟨(ih f hf).1, le_trans ?_ (ih f hf).2⟩
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_left _ (by omega))
    have hu' := (ih u hu).1
    have hv' := (ih v hv).1
    obtain ⟨a,b,hb⟩ := rm_product_coset_bias_ge (by omega : 1 ≤ d) hu' hv' hp
    let p := u*v + a • u + b • v
    have hh : f+p ∈ W := by
      unfold p
      rw [← add_assoc, ← add_assoc]
      exact W.add_mem (W.add_mem hf (W.smul_mem _ hu)) (W.smul_mem _ hv)
    have hx (t : X → F) (ht : Deg d t) (z : F) : Deg d (z • t) ∧
        phiD d (z • t) = z • phiD d t := by
      rcases bit z with rfl|rfl
      · simp only [zero_smul]; exact deg_of_killed (derivs_zero d)
      · simp [ht]
    have hp' := (hp.add (hx u hu' a).1).add (hx v hv' b).1
    have he : phiD d p = phiD d (u*v) + a • phiD d u + b • phiD d v := by
      unfold p; rw [phi_add,phi_add,(hx u hu' a).2,(hx v hv' b).2]
    rw [← he] at hb
    obtain ⟨hh',hl⟩ := ih _ hh
    have eq : f+p+p = f := by rw [add_assoc,cancel_bit,add_zero]
    refine ⟨eq ▸ hh'.add hp', ?_⟩
    rw [Nat.mul_succ,pow_add]
    have hb' := (mul_le_mul hl hb (by positivity) ((by positivity : (0:ℚ) ≤
      (1/2 : ℚ)^(2^d*m)).trans hl)).trans (bias_pair hh'.multi hp'.multi)
    rwa [← phi_add,eq] at hb'

omit [Fintype X] in
/-- Two combinations agreeing on a suffix have a sum in the preceding prefix. -/
lemma suffix_collision (h : Gates d m W) (t : ℕ) (ht : t ≤ m)
    (S : Finset (V r)) (hs : 2^t < S.card) (g : V r → X → F) (hg : ∀ i ∈ S, g i ∈ W) :
    ∃ a b, a ≠ b ∧ ∃ U, Gates d (m-t) U ∧ g a + g b ∈ U := by
  induction t generalizing m W S g with
  | zero =>
    rw [pow_zero] at hs
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hs
    exact ⟨a,b,hab,W,h,W.add_mem (hg a ha) (hg b hb)⟩
  | succ t ih =>
    cases h with
    | start => omega
    | @gate m W u v h _ _ _ =>
      let p := u*v
      let P := fun i => g i ∈ W
      have aux (z : X → F) (Q : V r → Prop) [DecidablePred Q]
          (hq : 2^t < (S.filter Q).card) (hz : ∀ i ∈ S.filter Q, g i + z ∈ W) :
          ∃ a b, a ≠ b ∧ ∃ U, Gates d (m+1-(t+1)) U ∧ g a + g b ∈ U := by
        obtain ⟨a,b,hab,U,hU,hh⟩ := ih h (by omega) _ hq (fun i => g i + z) hz
        rw [add_add_add_comm,cancel_bit,add_zero] at hh
        exact ⟨a,b,hab,U,by simpa using hU,hh⟩
      by_cases h1 : 2^t < (S.filter P).card
      · exact aux 0 P h1 (fun i hi => by rw [add_zero]; exact (mem_filter.mp hi).2)
      have count := card_filter_add_card_filter_not (s := S) P
      rw [pow_succ] at hs
      apply aux p (fun i => ¬ P i) (by omega)
      intro i hi
      obtain ⟨hi,hni⟩ := mem_filter.mp hi
      exact (show g i ∈ W ∨ g i + p ∈ W from hg i hi).resolve_left hni

theorem isDegDProgram_arbitrary_depth_bias_prefix_lb {A : ℕ} {C : Circuit X}
    (hd : 2 ≤ d) (hr : 1 ≤ r) (ha : 1 ≤ A) (h : IsDegDProgram d C)
    (f : Fin r → X → F) (hf : ∀ i, f i ∈ C.wires)
    (hb : ∀ c ≠ 0, tensorBias (phiD d (combine f c)) ≤ (1/2 : ℚ)^A) :
    r + (A + 2^d - 1) / 2^d - 1 ≤ C.mcSize := by
  let t := min (r-1) C.mcSize
  have hS : 2^t < (univ : Finset (V r)).card := by
    rw [card_univ,Fintype.card_fun,ZMod.card,Fintype.card_fin]
    exact pow_lt_pow_right₀ (by decide) (by unfold t; omega)
  obtain ⟨a,b,hab,U,hU,hg⟩ := suffix_collision h t (min_le_right ..) _ hS (combine f)
    (fun c _ => C.wires.sum_mem fun i _ => C.wires.smul_mem _ (hf i))
  have hn : a+b ≠ 0 := by
    intro e
    apply hab
    calc
      a = a+b+b := by rw [add_assoc,cancel_bit,add_zero]
      _ = b := by rw [e,zero_add]
  rw [← combine_add] at hg
  have ha' : A ≤ 2^d * (C.mcSize-t) := by
    by_contra! lt
    exact (pow_lt_pow_right_of_lt_one₀ (by norm_num : (0:ℚ) < 1/2) (by norm_num) lt).not_ge
      ((prefix_bias hd hU _ hg).2.trans (hb _ hn))
  have ht : t < C.mcSize := by
    by_contra! h'
    rw [Nat.sub_eq_zero_of_le h',mul_zero] at ha'
    omega
  have hq : (A + 2^d - 1) / 2^d < (C.mcSize-t)+1 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),Nat.succ_mul,mul_comm _ (2^d)]
    have : 0 < 2^d := by positivity
    omega
  unfold t at *
  omega
end Circuit


section Blocks
open Matrix

def monomial (d : ℕ) (x : V d) := ∏ i, x i

lemma monomial_indicator (x : V d) : monomial d x = if x = 1 then 1 else 0 := by
  split_ifs with h
  · simp [h,monomial]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) ((bit _).resolve_right hi)

lemma derivs_expand (h : V n → F) (y : Args (V n) k) (x : V n) :
    derivs k h y x = ∑ c : V k, h (x + ∑ i, c i • y i) := by
  induction k generalizing x with
  | zero => simp [derivs]
  | succ k ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (k+1) => F),Fintype.sum_prod_type]
    have two (f : F → F) : (∑ a, f a) = f 0 + f 1 := Fin.sum_univ_two f
    rw [two]
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
      zero_smul,one_smul,zero_add,derivs,diff,ih,Fin.tail,add_assoc]

theorem monomial_det (y : Args (V d) d) (x : V d) :
    derivs d (monomial d) y x = (of y).det := by
  let M := (of y)ᵀ
  have he (c : V d) : (∑ i, c i • y i) = M *ᵥ c := by
    ext j
    simp [M,mulVec,dotProduct,mul_comm]
  rw [derivs_expand]
  simp_rw [he, monomial_indicator]
  by_cases h : (of y).det = 0
  · rw [h]
    have hn : ¬ Function.Injective M.mulVec := by
      rw [mulVec_injective_iff_isUnit,isUnit_iff_isUnit_det,det_transpose,h]
      simp
    obtain ⟨a,b,hab,hn⟩ := Function.not_injective_iff.mp hn
    have nz : a+b ≠ 0 := fun e => hn (by
      have hh := congrArg (· + b) e
      simpa [add_assoc,cancel_bit] using hh)
    apply sum_involution (fun c _ => c+(a+b))
    · intro c _
      simp only [mulVec_add,hab,cancel_bit,add_zero,twice]
    · exact fun c _ _ e => nz (add_left_cancel (e.trans (add_zero c).symm))
    · exact fun _ _ => mem_univ _
    · intro c _
      rw [add_assoc,cancel_bit,add_zero]
  · have hu : IsUnit M := by
      rw [isUnit_iff_isUnit_det,det_transpose]; exact isUnit_iff_ne_zero.mpr h
    let e := (Equiv.ofBijective M.mulVec ⟨mulVec_injective_iff_isUnit.mpr hu,
      mulVec_surjective_iff_isUnit.mpr hu⟩).trans (Equiv.addLeft x)
    rw [(bit _).resolve_left h]
    exact (e.sum_comp (fun z => if z = 1 then (1 : F) else 0)).trans (by simp)

lemma det_count (d : ℕ) :
    (univ.filter fun y : Args (V d) d => (of y).det ≠ 0).card =
      ∏ i : Fin d, (2^d - 2^i.val : ℕ) := by
  let e : {y : Args (V d) d // (of y).det ≠ 0} ≃ GL (Fin d) F := {
    toFun := fun y => ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr y.2)).unit
    invFun := fun g => ⟨of.symm g.val, isUnit_iff_ne_zero.mp
      ((isUnit_iff_isUnit_det g.val).mp g.isUnit)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => Units.ext rfl }
  rw [← Fintype.card_subtype,← Nat.card_eq_fintype_card,Nat.card_congr e,card_GL_field,ZMod.card]

lemma det_density (d : ℕ) :
    ((∏ i : Fin d, (2^d - 2^i.val : ℕ) : ℕ) : ℚ) / (2^d : ℚ)^d =
      ∏ i : Fin d, (1 - (1/2 : ℚ)^(i.val+1)) := by
  rw [Nat.cast_prod,← Equiv.prod_comp Fin.revPerm (fun i : Fin d => 1 - (1/2 : ℚ)^(i.val+1))]
  have h : (2^d : ℚ)^d = ∏ _ : Fin d, (2^d : ℚ) := by simp
  rw [h,← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide) i.isLt.le),Nat.cast_pow,Nat.cast_pow,
    Nat.cast_ofNat,Fin.revPerm_apply,Fin.val_rev,div_pow,one_pow]
  have he : (2:ℚ)^i.val * 2^(d-(i.val+1)+1) = 2^d := by
    rw [← pow_add,show i.val+(d-(i.val+1)+1) = d by omega]
  field_simp
  linarith

theorem block_bias (k : ℕ) :
    tensorBias (phiD (k+1) (monomial (k+1))) =
      1 - ∏ i : Fin k, (1 - (1/2 : ℚ)^(i.val+2)) := by
  let d := k+1
  have aux (b : F) : sign b = 1 - 2 * (if b ≠ 0 then (1:ℚ) else 0) := by
    rcases bit b with rfl|rfl <;> norm_num [sign]
  have hc : (Fintype.card (Args (V d) d) : ℚ) = (2^d : ℚ)^d := by
    simp [Args,V,ZMod.card,F]
  have h : tensorBias (phiD d (monomial d)) =
      1 - 2 * ∏ i : Fin d, (1 - (1/2 : ℚ)^(i.val+1)) := by
    simp only [tensorBias,phiD,monomial_det,aux,expect_sub_distrib,Fintype.expect_const,
      ← mul_expect]
    rw [expect_eq_sum_div_card,sum_boole,card_univ,hc,det_count,det_density]
  dsimp [d] at h
  rw [Fin.prod_univ_succ] at h
  simp only [Fin.val_zero,Fin.val_succ,zero_add,pow_one] at h
  rw [h]; ring

theorem block_bias_bound (k : ℕ) :
    tensorBias (phiD (k+1) (monomial (k+1))) ≤ 1/2 - (1/2 : ℚ)^(k+1) ∧
    1/2 - (1/2 : ℚ)^(k+1) < 1/2 := by
  rw [block_bias]
  refine ⟨?_,sub_lt_self _ (by positivity)⟩
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    have h : (1/2:ℚ)^(k+1) ≤ 1/2 := by
      simpa using pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num)
        (show 1 ≤ k+1 by omega)
    rw [pow_succ _ (k+1)]
    nlinarith [mul_nonneg (by positivity : (0:ℚ) ≤ (1/2:ℚ)^(k+1))
      (sub_nonneg.mpr h), mul_le_mul_of_nonneg_right
      (show 1/2 + (1/2:ℚ)^(k+1) ≤ ∏ i : Fin k, (1 - (1/2 : ℚ)^(i.val+2)) by linarith)
      (show 0 ≤ 1 - (1/2:ℚ)^(k+1)*(1/2) by linarith)]


end Blocks

section Lift

variable {Y : Type} [AddCommGroup Y] [Fintype Y]

lemma restrict_bias (e : Y →+ X) {T : Ten X d} (h : Multi d T) :
    tensorBias T ≤ tensorBias (fun y : Args Y d => T (e ∘ y)) := by
  induction d with
  | zero =>
    have a (Z : Type) [Fintype Z] [AddCommGroup Z] (t : Ten Z 0) :
        tensorBias t = sign (t 0) := by
      simpa [tensorBias] using expect_congr (s := univ) (t := univ) (f := fun y => sign (t y))
        (g := fun _ => sign (t 0)) rfl (fun y _ => by rw [Subsingleton.elim y 0])
    rw [a,a,show e ∘ (0 : Args Y 0) = 0 from Subsingleton.elim ..]
  | succ k ih =>
    have sub (f : X → F) (hf : ∀ a b, f (a+b) = f a + f b) :
        (𝔼 x, sign (f x)) ≤ 𝔼 y, sign (f (e y)) := by
      rw [char_avg _ hf, char_avg (fun y => f (e y)) (by intro a b; rw [map_add,hf])]
      by_cases a : f = 0
      · subst f; simp [show (fun _ : Y => (0:F)) = 0 from rfl]
      · rw [ite_eq_right a]; split <;> norm_num
    unfold tensorBias
    rw [splitAvg,expect_comm]
    refine le_trans (expect_le_expect fun y _ => sub _ (fun a b => h.1 a b y)) ?_
    rw [expect_comm,splitAvg]
    apply expect_le_expect
    intro a _
    have q (y : Args Y k) : e ∘ Fin.cons a y = Fin.cons (e a) (e ∘ y) := by
      funext i; cases i using Fin.cases <;> simp
    simp only [q]
    exact ih (h.2 (e a))

omit [Fintype X] [Fintype Y] in
lemma derivs_comp (e : Y →+ X) (f : X → F) (y : Args Y d) (x : Y) :
    derivs d (f ∘ e) y x = derivs d f (e ∘ y) (e x) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    simp only [derivs,diff,ih,map_add]; rfl

lemma on_block (hd : 2 ≤ d) (f : X → F) (hf : Deg d f) (e : V d →+ X)
    (he : f ∘ e = monomial d) :
    tensorBias (phiD d f) ≤ 1/2 := by
  have hz : (fun y : Args (V d) d => phiD d f (e ∘ y)) = phiD d (monomial d) := by
    rw [← he]; ext; simp [phiD,derivs_comp]
  have h := restrict_bias e hf.multi
  rw [hz] at h
  cases d with
  | zero => omega
  | succ k => exact h.trans ((block_bias_bound k).1.trans (block_bias_bound k).2.le)

omit [Fintype X] in
lemma derivs_sum {I : Type} (s : Finset I) (f : I → X → F) (y : Args X d) (x : X) :
    derivs d (∑ i ∈ s, f i) y x = ∑ i ∈ s, derivs d (f i) y x := by
  induction s using Finset.induction_on with
  | empty => simp [derivs_zero]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,derivs_add,ih]

def blocks (p : Fin k → X → F) (x : Fin k → X) := ∑ i, p i (x i)

lemma block_product (p : Fin k → X → F) (d : ℕ) :
    tensorBias (phiD d (blocks p)) = ∏ i, tensorBias (phiD d (p i)) := by
  let e : (Fin k → Args X d) ≃ Args (Fin k → X) d :=
    ⟨fun y a i => y i a,fun y i a => y a i,fun _ => rfl,fun _ => rfl⟩
  let pr (i : Fin k) : (Fin k → X) →+ X :=
    ⟨⟨fun x => x i,rfl⟩,fun _ _ => rfl⟩
  have hp : blocks p = ∑ i, p i ∘ pr i := by ext; simp [blocks,pr]
  have hsign (s : Finset (Fin k)) (v : Fin k → F) :
      sign (∑ i ∈ s, v i) = ∏ i ∈ s, sign (v i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,sign_add,ih]
  have h (y : Fin k → Args X d) :
      sign (phiD d (blocks p) (e y)) = ∏ i, sign (phiD d (p i) (y i)) := by
    rw [hp,phiD,derivs_sum,hsign]
    apply prod_congr rfl
    intro i _
    rw [derivs_comp]; rfl
  unfold tensorBias
  rw [← Fintype.expect_equiv e _ (fun y => sign (phiD d (blocks p) y)) (fun y => (h y).symm)]
  simp only [expect_eq_sum_div_card,card_univ,prod_div_distrib,Fintype.prod_sum,
    Fintype.card_fun,prod_const,Fintype.card_fin,Nat.cast_pow]

def liftCode (G : Fin r → Fin k → X → F) : Fin r → (Fin k → X) → F :=
  fun j => blocks (G j)

omit [Fintype X] [AddCommGroup X] in
lemma combine_blocks (G : Fin r → Fin k → X → F) (c : V r) :
    combine (liftCode G) c = blocks (fun i => combine (fun j => G j i) c) := by
  ext x
  simp [combine,liftCode,blocks,mul_sum]
  rw [sum_comm]

/-- A distance witness may isolate a monomial on a different subspace at each active block. -/
theorem code_lifted_floor {A : ℕ} {C : Circuit (Fin k → X)} (hd : 2 ≤ d)
    (hr : 1 ≤ r) (ha : 1 ≤ A) (h : IsDegDProgram d C)
    (G : Fin r → Fin k → X → F) (hf : ∀ i, liftCode G i ∈ C.wires)
    (hg : ∀ c : V r, ∀ i, Deg d (combine (fun j => G j i) c))
    (dist : ∀ c : V r, c ≠ 0 → ∃ S : Finset (Fin k), A ≤ S.card ∧
      ∀ i ∈ S, ∃ e : V d →+ X, combine (fun j => G j i) c ∘ e = monomial d) :
    r + (A + 2^d - 1) / 2^d - 1 ≤ C.mcSize := by
  apply isDegDProgram_arbitrary_depth_bias_prefix_lb hd hr ha h _ hf
  intro c hc
  obtain ⟨S,hs,he⟩ := dist c hc
  rw [combine_blocks,block_product]
  let p (i : Fin k) := combine (fun j => G j i) c
  have hp (i) : 0 ≤ tensorBias (phiD d (p i)) := by
    cases d with
    | zero => omega
    | succ d => exact bias_nonneg (hg c i).multi
  calc
    _ ≤ ∏ i : Fin k, if i ∈ S then (1/2:ℚ) else 1 := by
      refine prod_le_prod₀ (fun i _ => hp i) fun i _ => ?_
      split_ifs with hi
      · obtain ⟨e,he⟩ := he i hi
        exact on_block hd _ (hg c i) e he
      · exact expect_le univ_nonempty (by intros; unfold sign; split <;> norm_num)
    _ = (1/2:ℚ)^S.card := by rw [← prod_filter]; simp
    _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs


theorem disjoint_block_floor {C : Circuit (Fin k → V d)} (hd : 2 ≤ d) (hk : 1 ≤ k)
    (h : IsDegDProgram d C) (hf : blocks (fun _ => monomial d) ∈ C.wires) :
    (k + 2^d - 1) / 2^d ≤ C.mcSize := by
  have hb (c : V 1) (hc : c ≠ 0) :
      tensorBias (phiD d (combine (fun _ : Fin 1 => blocks (fun _ : Fin k => monomial d)) c))
        ≤ (1/2 : ℚ)^k := by
    have h1 : c 0 = 1 := (bit _).resolve_left (fun e => hc (by ext i; fin_cases i; exact e))
    simp only [combine,Fin.sum_univ_one,h1,one_smul,block_product,prod_const,card_univ,
      Fintype.card_fin]
    cases d with
    | zero => omega
    | succ d =>
      have hdeg : Deg (d+1) (monomial (d+1)) := by
        intro y x; simp only [phiD,monomial_det]
      exact pow_le_pow_left₀ (bias_nonneg hdeg.multi)
        ((block_bias_bound d).1.trans (block_bias_bound d).2.le) k
  have := isDegDProgram_arbitrary_depth_bias_prefix_lb hd (by decide : 1 ≤ 1) hk h _
    (fun _ => hf) hb
  omega

variable {s : ℕ}

def pick (a : Fin d → Fin s) : (Fin d → V s) →+ V d where
  toFun x i := x i (a i)
  map_zero' := rfl
  map_add' _ _ := rfl

def isolate (a : Fin d → Fin s) : V d →+ (Fin d → V s) where
  toFun x i j := if j = a i then x i else 0
  map_zero' := by ext; simp
  map_add' x y := by ext; simp; split <;> simp

def patterns (a : Fin r ↪ (Fin d → Fin s)) (i : Fin r) := monomial d ∘ pick (a i)

lemma pattern_deg (a : Fin r ↪ (Fin d → Fin s)) (c : V r) :
    Deg d (combine (patterns a) c) := by
  intro y x
  unfold phiD combine
  rw [derivs_sum,derivs_sum]
  apply sum_congr rfl
  intro i _
  rcases bit (c i) with h|h
  · simp only [h,zero_smul,derivs_zero]
  · simp only [h,one_smul,patterns,derivs_comp,monomial_det]

lemma pattern_extract (a : Fin r ↪ (Fin d → Fin s)) (c : V r) (i : Fin r) (hi : c i = 1) :
    combine (patterns a) c ∘ isolate (a i) = monomial d := by
  funext x
  simp only [Function.comp_apply,combine]
  rw [Finset.sum_apply,Fintype.sum_eq_single i,hi,one_smul]
  · have e : pick (a i) (isolate (a i) x) = x := by ext; simp [pick,isolate]
    simp [patterns,e]
  · intro j hj
    obtain ⟨b,hb⟩ := Function.ne_iff.mp (a.injective.ne hj)
    rw [Pi.smul_apply,smul_eq_mul]
    apply mul_eq_zero_of_right
    exact prod_eq_zero (mem_univ b) (ite_eq_right hb)

def repeated (k : ℕ) (a : Fin r ↪ (Fin d → Fin s)) (j : Fin r) :=
  blocks (fun _ : Fin k => patterns a j)

/-- Repetition on disjoint blocks with many different coordinate selections in each. -/
theorem repeated_gt_inputs (hd : 2 ≤ d) (hk : 2^d < k) (hs : k*d ≤ s) :
    ∃ a : Fin (k*d*s) ↪ (Fin d → Fin s), ∀ C : Circuit (Fin k → Fin d → V s),
      IsDegDProgram d C → (∀ j, repeated k a j ∈ C.wires) → k*d*s < C.mcSize := by
  have hk' : 0 < k := lt_trans (by positivity) hk
  have hd' : 0 < d := by omega
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hcard : Fintype.card (Fin (k*d*s)) ≤ Fintype.card (Fin d → Fin s) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,Fintype.card_fin]
    exact (Nat.mul_le_mul_right s hs).trans ((sq s).ge.trans
      (Nat.pow_le_pow_right hs' hd))
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨a,fun C h hf => ?_⟩
  have lb := code_lifted_floor hd (show 1 ≤ k*d*s by exact Nat.succ_le_of_lt (by positivity))
    hk' h (fun j _ => patterns a j) hf (fun c _ => pattern_deg a c) (by
      intro c hc
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hc
      exact ⟨univ,by simp,fun _ _ => ⟨isolate (a j),
        pattern_extract a c j ((bit _).resolve_left hj)⟩⟩)
  have : 2 ≤ (k + 2^d - 1) / 2^d := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    omega
  omega
end Lift

section Distance
variable {l a s : ℕ}

abbrev Packet (k l : ℕ) := Fin k → V l

def mix (G : Fin r → Packet k l) (c : V r) := ∑ j, c j • G j

lemma uniform_mean {I Z : Type} [Fintype I] [Nonempty I] [Fintype Z] [AddCommGroup Z]
    (m : I → Z) (f : Z → ℚ) (e : Z → Equiv.Perm I) (h : ∀ y i, m (e y i) = m i + y) :
    (𝔼 i, f (m i)) = 𝔼 y, f y := by
  have g (y : Z) : (𝔼 i, f (m i + y)) = 𝔼 i, f (m i) :=
    Fintype.expect_equiv (e y) _ _ (fun i => congrArg f (h y i).symm)
  have p (i : I) : (𝔼 y, f (m i + y)) = 𝔼 y, f y :=
    Fintype.expect_equiv (Equiv.addLeft (m i)) _ _ (fun _ => rfl)
  calc
    _ = 𝔼 y, 𝔼 i, f (m i + y) := by simp only [g,Fintype.expect_const]
    _ = _ := by rw [expect_comm]; simp only [p,Fintype.expect_const]

lemma mix_uniform (c : V r) (hc : c ≠ 0) (f : Packet k l → ℚ) :
    (𝔼 G : Fin r → Packet k l, f (mix G c)) = 𝔼 y, f y := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hc
  have he : c j = 1 := (bit _).resolve_left hj
  have shift (y : Packet k l) (G : Fin r → Packet k l) :
      mix (G + Pi.single j y) c = mix G c + y := by
    simp only [mix,Pi.add_apply,smul_add,sum_add_distrib]
    congr 1
    rw [Fintype.sum_eq_single j,Pi.single_eq_same,he,one_smul]
    intro i hi
    rw [Pi.single_eq_of_ne hi,smul_zero]
  exact uniform_mean (fun G => mix G c) f (fun y => Equiv.addRight (Pi.single j y)) shift

def cost (y : Packet k l) : ℚ := ∏ i, ((if y i = 0 then (2:ℚ)^l else 0) + 1)

lemma cost_mean (k l : ℕ) : (𝔼 y : Packet k l, cost y) = 2^k := by
  have h : (∑ z : V l, ((if z = 0 then (2:ℚ)^l else 0) + 1)) = 2*2^l := by
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _),sum_const,card_univ,nsmul_eq_mul,
      mul_one,two_mul]
    simp [V,F,ZMod.card]
  rw [expect_eq_sum_div_card,card_univ]
  unfold cost
  rw [← Fintype.prod_sum (fun _ : Fin k => fun z : V l => ((if z = 0 then (2:ℚ)^l else 0) + 1))]
  simp only [h,prod_const,card_univ,Fintype.card_fin,Packet,Fintype.card_fun,Nat.cast_pow,F,ZMod.card,Nat.cast_ofNat]
  rw [mul_pow,mul_div_cancel_right₀ _ (by positivity)]

lemma cost_leads (y : Packet k l) (ha : a ≤ #{i | y i = 0}) :
    (2:ℚ)^(l*a) ≤ cost y := by
  calc
    _ ≤ (2:ℚ)^(l*#{i | y i = 0}) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ ha)
    _ = ∏ i, if y i = 0 then (2:ℚ)^l else 1 := by rw [pow_mul,← prod_filter,prod_const]
    _ ≤ _ := by
      apply prod_le_prod₀
      · intro i _; split <;> positivity
      · intro i _; split <;> simp

theorem packet_distance (ha : r + 2*a < l*a) :
    ∃ G : Fin r → Packet (2*a) l, ∀ c ≠ 0, a ≤ #{i | mix G c i ≠ 0} := by
  let S := (univ : Finset (V r)).erase 0
  let val (G : Fin r → Packet (2*a) l) := ∑ c ∈ S, cost (mix G c)
  have hmean : (𝔼 G, val G) < (2:ℚ)^(l*a) := by
    unfold val
    rw [expect_sum_comm]
    calc
      _ ≤ ∑ _c ∈ S, (2:ℚ)^(2*a) := by
        refine sum_le_sum fun c hc => ?_
        rw [mix_uniform c (mem_erase.mp hc).1,cost_mean]
      _ ≤ ∑ _c : V r, (2:ℚ)^(2*a) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
      _ = 2^(r+2*a) := by simp [V,F,ZMod.card,pow_add]
      _ < _ := pow_lt_pow_right₀ (by norm_num) ha
  obtain ⟨G,hG⟩ : ∃ G, val G < (2:ℚ)^(l*a) := by
    by_contra! h
    exact hmean.not_ge (le_expect univ_nonempty (fun i _ => h i))
  refine ⟨G,fun c hc => ?_⟩
  have h : cost (mix G c) ≤ val G := by
    apply single_le_sum _ (show c ∈ S from mem_erase.mpr ⟨hc,mem_univ _⟩)
    intro i _
    exact prod_nonneg fun j _ => by split <;> positivity
  have hn : ¬ a ≤ #{i | mix G c i = 0} := fun e => hG.not_ge ((cost_leads _ e).trans h)
  have he := card_filter_add_card_filter_not (s := univ) (fun i => mix G c i = 0)
  rw [card_univ,Fintype.card_fin] at he
  simp only [ne_eq]
  omega


def coded (p : Fin l ↪ (Fin d → Fin s)) (G : Fin r → Packet k l)
    (j : Fin r) (i : Fin k) := combine (patterns p) (G j i)

lemma combine_coded (p : Fin l ↪ (Fin d → Fin s)) (G : Fin r → Packet k l)
    (i : Fin k) (c : V r) :
    combine (fun j => coded p G j i) c = combine (patterns p) (mix G c i) := by
  ext x
  simp [coded,combine,mix,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

/-- At fixed degree and fixed group size, the excess grows linearly in the input count. -/
theorem linear_excess (hd : 2 ≤ d) (hs : 4*d ≤ s) (ha : 2^d < a) :
    ∃ (p : Fin (4*d*s) ↪ (Fin d → Fin s)) (G : Fin (2*a*d*s) → Packet (2*a) (4*d*s)),
      (∀ c ≠ 0, a ≤ #{i | mix G c i ≠ 0}) ∧ (∀ c i, Deg d (combine (fun j => coded p G j i) c)) ∧
      ∀ C : Circuit (Fin (2*a) → Fin d → V s), IsDegDProgram d C →
      (∀ j, liftCode (coded p G) j ∈ C.wires) →
      2*a*d*s + (a + 2^d - 1) / 2^d - 1 ≤ C.mcSize ∧ 2*a*d*s < C.mcSize := by
  have ha' : 0 < a := lt_trans (by positivity) ha; have hd' : 0 < d := by omega
  have hs' : 0 < s := by omega
  have cap : Fintype.card (Fin (4*d*s)) ≤ Fintype.card (Fin d → Fin s) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    exact (Nat.mul_le_mul_right s hs).trans ((sq s).ge.trans (Nat.pow_le_pow_right hs' hd))
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le cap
  have gap : 2*a*d*s + 2*a < 4*d*s*a := by
    have h : 1 < d*s := lt_of_lt_of_le (show 1 < d by omega) (Nat.le_mul_of_pos_right d hs')
    have h' := Nat.mul_lt_mul_of_pos_left h (show 0 < 2*a by positivity)
    rw [mul_one] at h'; have e : 4*d*s*a = 2*a*d*s + 2*a*(d*s) := (by ring); rw [e]; omega
  obtain ⟨G,hG⟩ := packet_distance (a := a) gap
  have hdeg : ∀ c i, Deg d (combine (fun j => coded p G j i) c) :=
    fun c i => by rw [combine_coded]; exact pattern_deg p _
  refine ⟨p, G, hG, hdeg, fun C h hf => ?_⟩
  have lb := code_lifted_floor hd (show 1 ≤ 2*a*d*s by exact Nat.succ_le_of_lt (by positivity))
    ha' h (coded p G) hf hdeg (by
      intro c hc
      refine ⟨_,hG c hc,fun i hi => ?_⟩
      obtain ⟨j,hj⟩ := Function.ne_iff.mp (mem_filter.mp hi).2
      rw [combine_coded]
      exact ⟨isolate (p j),pattern_extract p _ j ((bit _).resolve_left hj)⟩)
  have : 2 ≤ (a + 2^d - 1) / 2^d := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    omega
  exact ⟨lb,by omega⟩
end Distance


section Mobius
def supportF (x : V n) := univ.filter fun i => x i ≠ 0

/-- Evaluating an elementary symmetric function on binary inputs counts subsets. -/
def elementary (d : ℕ) (x : V n) : F := (supportF x).card.choose d

def entries (h : V n → F) (a : Fin d → Fin n) : F :=
  phiD d h (fun i => Pi.single (a i) 1)

lemma elementary_entries (a : Fin d → Fin n) :
    entries (elementary d) a = if Function.Injective a then 1 else 0 := by
  let v (c : V d) : V n := ∑ i, c i • (Pi.single (a i) 1 : V n)
  have sub (c) : supportF (v c) ⊆ (supportF c).image a := by
    intro j hj
    by_contra hn
    apply (mem_filter.mp hj).2
    unfold v
    rw [Finset.sum_apply]
    apply sum_eq_zero
    intro i _
    by_cases h : a i = j
    · have hh : c i = 0 := by
        by_contra hh
        exact hn (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hh⟩,h⟩)
      simp [hh]
    · simp [Ne.symm h]
  have eq (c) (h : d ≤ (supportF (v c)).card) : c = 1 ∧ Function.Injective a := by
    have h1 := h.trans (card_le_card (sub c))
    have h2 := h1.trans card_image_le
    have h3 := (card_eq_iff_eq_univ (supportF c)).mp
      (le_antisymm (card_le_univ _) (by simpa using h2))
    rw [h3] at h1
    have h4 := card_image_iff.mp (le_antisymm card_image_le
      (by simpa using h1 : (univ : Finset (Fin d)).card ≤ (univ.image a).card))
    refine ⟨?_,fun i j hij => h4 (mem_univ i) (mem_univ j) hij⟩
    ext i
    exact (bit _).resolve_left (mem_filter.mp (show i ∈ supportF c by rw [h3]; simp)).2
  rw [entries,phiD,derivs_expand]
  simp only [zero_add]
  change (∑ c, elementary d (v c)) = _
  rw [Fintype.sum_eq_single 1]
  · split_ifs with ha
    · have he : supportF (v 1) = univ.image a := by
        apply Subset.antisymm
        · exact (sub 1).trans (image_mono a (subset_univ _))
        · intro j hj
          obtain ⟨i,_,rfl⟩ := mem_image.mp hj
          apply mem_filter.mpr
          refine ⟨mem_univ _,?_⟩
          simp [v,Pi.single_apply,ha.eq_iff]
      simp [elementary,he,card_image_of_injective _ ha]
    · have h : (supportF (v 1)).card < d := lt_of_not_ge fun h => ha (eq _ h).2
      simp [elementary,Nat.choose_eq_zero_of_lt h]
  · intro c hc
    have h : (supportF (v c)).card < d := lt_of_not_ge fun h => hc (eq _ h).1
    simp [elementary,Nat.choose_eq_zero_of_lt h]

abbrev QuadArray (n : ℕ) := Fin n → Fin n → Fin n → Fin n → F
def diag (a b : Fin n) : F := if a = b then 1 else 0
def mobius (n : ℕ) : QuadArray n := fun a b c e =>
  1 + diag a b + diag a c + diag a e + diag b c + diag b e + diag c e +
    diag a b * diag c e + diag a c * diag b e + diag a e * diag b c

def phi4e4 (n : ℕ) : QuadArray n := fun a b c e => entries (elementary 4) ![a,b,c,e]

lemma four_distinct (a b c e : Fin n) :
    Function.Injective ![a,b,c,e] ↔
      a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e := by
  constructor
  · intro h
    exact ⟨h.ne (show (0:Fin 4) ≠ 1 by decide),h.ne (show (0:Fin 4) ≠ 2 by decide),
      h.ne (show (0:Fin 4) ≠ 3 by decide),h.ne (show (1:Fin 4) ≠ 2 by decide),
      h.ne (show (1:Fin 4) ≠ 3 by decide),h.ne (show (2:Fin 4) ≠ 3 by decide)⟩
  · rintro ⟨h1,h2,h3,h4,h5,h6⟩ i j
    fin_cases i <;> fin_cases j <;> simp <;> grind

lemma mobius_ten_term (n : ℕ) : phi4e4 n = mobius n := by
  funext a b c e
  rw [phi4e4,elementary_entries,mobius]
  simp only [diag,four_distinct]
  split_ifs <;> first | decide | grind

inductive PartPiece : QuadArray n → Prop
  | first (l : Fin n → F) (h : Fin n → Fin n → Fin n → F) :
      PartPiece (fun a b c e => l a * h b c e)
  | second (l : Fin n → F) (h : Fin n → Fin n → Fin n → F) :
      PartPiece (fun a b c e => l b * h a c e)
  | third (l : Fin n → F) (h : Fin n → Fin n → Fin n → F) :
      PartPiece (fun a b c e => l c * h a b e)
  | fourth (l : Fin n → F) (h : Fin n → Fin n → Fin n → F) :
      PartPiece (fun a b c e => l e * h a b c)
  | ab (g h : Fin n → Fin n → F) : PartPiece (fun a b c e => g a b * h c e)
  | ac (g h : Fin n → Fin n → F) : PartPiece (fun a b c e => g a c * h b e)
  | ae (g h : Fin n → Fin n → F) : PartPiece (fun a b c e => g a e * h b c)

def HasPartRank (T : QuadArray n) (r : ℕ) :=
  ∃ p : Fin r → QuadArray n, (∀ i, PartPiece (p i)) ∧ T = ∑ i, p i

theorem mobius_phi4_e4_partRank_le_seven (n : ℕ) : HasPartRank (phi4e4 n) 7 := by
  let p : Fin 7 → QuadArray n := ![
    fun _ b c e => 1 * (1 + diag b c + diag b e + diag c e),
    fun a _ c e => 1 * (diag a c + diag a e),
    fun a b _ _ => 1 * diag a b, fun _ _ _ _ => 1 * 0,
    fun a b c e => diag a b * diag c e, fun a b c e => diag a c * diag b e,
    fun a b c e => diag a e * diag b c]
  refine ⟨p,?_,?_⟩
  · intro i
    fin_cases i
    · exact .first (fun _ => 1) (fun b c e => 1 + diag b c + diag b e + diag c e)
    · exact .second (fun _ => 1) (fun a c e => diag a c + diag a e)
    · exact .third (fun _ => 1) (fun a b _ => diag a b)
    · exact .fourth (fun _ => 1) (fun _ _ _ => 0)
    · exact .ab diag diag
    · exact .ac diag diag
    · exact .ae diag diag
  · rw [mobius_ten_term]
    funext a b c e
    simp [p,mobius,Fin.sum_univ_succ]
    abel
end Mobius


section Quartic
open Matrix Module
omit [Fintype X]

lemma deg_succ_iff (f : X → F) : Deg (d+1) f ↔ ∀ a, Deg d (diff f a) := by
  constructor
  · intro hf a y x
    rw [derivs_diff,← derivs_cons,hf,phiD,phiD,derivs_diff,derivs_cons]
  · intro h y x
    simp only [phiD,derivs,← derivs_diff]; exact h _ _ _

lemma Deg.mul {a b : ℕ} {f g : X → F} (hf : Deg a f) (hg : Deg b g) :
    Deg (a+b) (f*g) := by
  induction a generalizing f b g with
  | zero =>
    have he : f = fun _ => f 0 := funext fun x => hf 0 x
    rw [he,zero_add]
    rcases bit (f 0) with hh|hh <;> rw [hh]
    · rw [show (fun _ : X => (0:F)) = 0 from rfl,zero_mul]
      exact (deg_of_killed (derivs_zero b)).1
    · rwa [show (fun _ : X => (1:F)) = 1 from rfl,one_mul]
  | succ a ih =>
    induction b generalizing g with
    | zero =>
      have he : g = fun _ => g 0 := funext fun x => hg 0 x
      rw [he]
      rcases bit (g 0) with hh|hh <;> rw [hh]
      · rw [show (fun _ : X => (0:F)) = 0 from rfl,mul_zero]
        exact (deg_of_killed (derivs_zero _)).1
      · rwa [show (fun _ : X => (1:F)) = 1 from rfl,mul_one]
    | succ b ihb =>
      rw [Nat.add_succ,deg_succ_iff]
      intro t
      have eq : diff (f*g) t = diff f t * g + f * diff g t + diff f t * diff g t := by
        ext; simp only [diff,Pi.mul_apply,Pi.add_apply]; grind
      rw [eq,Nat.succ_add]
      have hf' := (deg_succ_iff _).mp hf t
      have hg' := (deg_succ_iff _).mp hg t
      have h1 := ih hf' hg
      have h2 := ihb hg'
      rw [Nat.succ_add] at h2
      exact (h1.add h2).add (deg_of_killed (killed (ih hf' hg') (by omega))).1

abbrev PairIdx (k : ℕ) := Fin k ⊕ Fin k
abbrev Half (k : ℕ) := PairIdx k → F
abbrev Both (k : ℕ) := Half k × Half k
def quad (x : Half k) := ∑ i, x (.inl i) * x (.inr i)
def qLeft (k : ℕ) (x : Both k) := quad x.1
def qRight (k : ℕ) (x : Both k) := quad x.2

lemma quad_deg (p : X →+ Half k) : Deg 2 (quad ∘ p) := by
  let g (i : PairIdx k) : X → F := fun x => p x i
  have he (i) : Deg 1 (g i) := by
    intro y x
    simp [derivs,phiD,diff,g,← add_assoc]
  have e : quad ∘ p = ∑ i, g (.inl i) * g (.inr i) := by ext; simp [quad,g]
  rw [e]
  intro y x
  rw [phiD,derivs_sum,derivs_sum]
  exact sum_congr rfl fun i _ => (he (.inl i)).mul (he (.inr i)) y x

def swapH (k : ℕ) : Matrix (PairIdx k) (PairIdx k) F :=
  of fun i j => if j = Sum.swap i then 1 else 0

lemma polar_quad (x y : Half k) :
    quad x + quad y + quad (x+y) = x ⬝ᵥ (swapH k *ᵥ y) := by
  have h (i) : (swapH k *ᵥ y) i = y (Sum.swap i) := by
    simp [mulVec,dotProduct,swapH,ite_mul]
  simp only [dotProduct,h,Fintype.sum_sum_type,Sum.swap_inl,Sum.swap_inr,quad,
    Pi.add_apply,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  grind

lemma polar_nonzero (L : Half k →ₗ[F] V r) (hr : r < k) :
    ∃ x y, L x = 0 ∧ L y = 0 ∧ x ⬝ᵥ (swapH k *ᵥ y) ≠ 0 := by
  by_contra! h
  let W := LinearMap.ker L
  let t := finrank F W
  let e : (Fin t → F) ≃ₗ[F] W := (Module.finBasis F W).equivFun.symm
  let B := LinearMap.toMatrix' (W.subtype.comp e.toLinearMap)
  have hb (z) : B *ᵥ z = (e z).val := LinearMap.toMatrix'_mulVec _ _
  have hrank : B.rank = t := by
    have hi : Function.Injective B.mulVecLin := by
      intro x y he
      rw [mulVecLin_apply,mulVecLin_apply,hb,hb] at he
      exact e.injective (Subtype.ext he)
    rw [Matrix.rank,LinearMap.finrank_range_of_inj hi,finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hc (i) : L (B.col i) = 0 := by
    simpa [mulVec_single] using (show L (B *ᵥ Pi.single i 1) = 0 from
      by rw [hb]; exact (e _).property)
  have hz : Bᵀ * (swapH k * B) = 0 := by
    ext i j
    exact h _ _ (hc i) (hc j)
  have he : swapH k * swapH k = 1 := by
    ext i j
    simp only [swapH,Matrix.mul_apply,of_apply,ite_mul,zero_mul,one_mul,
      Finset.sum_ite_eq',mem_univ,↓reduceIte,Sum.swap_swap,Matrix.one_apply]
    split_ifs <;> grind
  have card : Fintype.card (PairIdx k) = k+k := by simp [PairIdx]
  have h0 := rank_add_rank_le_card_of_mul_eq_zero hz
  rw [rank_transpose,hrank,card] at h0
  have h1 := rank_mul_le_right (swapH k) (swapH k * B)
  rw [← Matrix.mul_assoc,he,Matrix.one_mul,hrank] at h1
  have h2 : finrank F L.range + t = k+k := by
    simpa [Half,PairIdx] using L.finrank_range_add_finrank_ker
  have h3 := L.range.finrank_le
  rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at h3
  omega

lemma separated_deriv (x y u v : Half k) :
    phiD 4 (qLeft k * qRight k) ![(x,0),(y,0),(0,u),(0,v)] =
      (x ⬝ᵥ (swapH k *ᵥ y)) * (u ⬝ᵥ (swapH k *ᵥ v)) := by
  have hz : quad (0 : Half k) = 0 := by simp [quad]
  rw [← polar_quad,← polar_quad]
  simp [phiD,derivs,diff,qLeft,qRight,hz,Fin.tail]
  ring

def KilledOn (T : Ten X 4) (r : ℕ) [Module F X] :=
  ∃ L : X →ₗ[F] V r, ∀ y, (∀ i, L (y i) = 0) → T y = 0

def sliceRank (T : Ten X 4) [Module F X] := sInf {r | KilledOn T r}

def exteriorPart (T : Ten X 4) (s : ℕ) :=
  ∃ u v : Fin s → X → F, (∀ i, Deg 2 (u i) ∧ Deg 2 (v i)) ∧
    T = ∑ i, phiD 4 (u i * v i)

def partRank (T : Ten X 4) := sInf {r | exteriorPart T r}

lemma no_slice (hk : r < k) : ¬ KilledOn (phiD 4 (qLeft k * qRight k)) r := by
  rintro ⟨L,h⟩
  obtain ⟨x,y,hx,hy,hxy⟩ := polar_nonzero (L.comp (LinearMap.inl ..)) hk
  obtain ⟨u,v,hu,hv,huv⟩ := polar_nonzero (L.comp (LinearMap.inr ..)) hk
  have e := h ![(x,0),(y,0),(0,u),(0,v)] (by
    intro i; fin_cases i
    · exact hx
    · exact hy
    · exact hu
    · exact hv)
  rw [separated_deriv] at e
  exact mul_ne_zero hxy huv e

theorem quartic_product_sliceRank_blowup (hk : 1 ≤ k) :
    Deg 2 (qLeft k) ∧ Deg 2 (qRight k) ∧ Deg 4 (qLeft k * qRight k) ∧
    k ≤ sliceRank (phiD 4 (qLeft k * qRight k)) ∧
    partRank (phiD 4 (qLeft k * qRight k)) = 1 := by
  have hl : Deg 2 (qLeft k) := quad_deg ⟨⟨Prod.fst,rfl⟩,fun _ _ => rfl⟩
  have hr : Deg 2 (qRight k) := quad_deg ⟨⟨Prod.snd,rfl⟩,fun _ _ => rfl⟩
  let T := phiD 4 (qLeft k * qRight k)
  have nz : T ≠ 0 := fun e => no_slice hk ⟨0,fun y _ => congrFun e y⟩
  have hh : KilledOn T (finrank F (Both k)) := by
    let b := (Module.finBasis F (Both k)).equivFun
    refine ⟨b.toLinearMap,fun y hy => ?_⟩
    have e : y = 0 := funext fun i => b.injective ((hy i).trans (map_zero b).symm)
    rw [e]
    simp [T,phiD,derivs,diff]
  have hp : exteriorPart T 1 := ⟨fun _ => qLeft k,fun _ => qRight k,fun _ => ⟨hl,hr⟩,
    by rw [Fin.sum_univ_one]⟩
  refine ⟨hl,hr,hl.mul hr,?_,le_antisymm (Nat.sInf_le hp) ?_⟩
  · exact le_csInf ⟨_,hh⟩ (fun _ h => le_of_not_gt (fun h' => no_slice h' h))
  · apply le_csInf ⟨_,hp⟩
    rintro (_|s) ⟨u,v,_,e⟩
    · exact (nz (by simpa using e)).elim
    · omega
end Quartic
end RhoFloor.Frontier.Track55
