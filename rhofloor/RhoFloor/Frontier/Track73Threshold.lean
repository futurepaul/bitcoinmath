module

public import RhoFloor.Frontier.Track73Peeling

@[expose] public section
namespace RhoFloor.Track73
open Finset
noncomputable section

variable {α ι J : Type}

abbrev Poly (α : Type) := Terms (Option α)
def evalQ (p : Poly α) (x : Cube α) := value p (liftSign x)

def DegreeTwo (f : Cube α → Bool) :=
  ∃ p : Poly α, ∀ x, 1 ≤ sign (f x) * evalQ p x

def Biased (f : Cube α → Bool) :=
  ∃ (a b : Poly α) (p δ : ℚ), 0 < p ∧ p < 1 ∧ 0 < δ ∧
    ∀ x, (f x = false → 1 ≤ evalQ a x) ∧ (f x = true → 1 ≤ evalQ b x) ∧
      p * evalQ a x + (1-p) * evalQ b x ≤ 1-δ

def scaleQ (c : ℚ) (a : Poly α) : Poly α := a.map fun t => (c*t.1,t.2)

theorem scale_eval (c : ℚ) (a : Poly α) (x : Cube α) :
    evalQ (scaleQ c a) x = c * evalQ a x := by
  induction a with
  | nil => simp [evalQ,value,scaleQ]
  | cons t a ih =>
    change _ * _ * _ + evalQ (scaleQ c a) x = c * (_ * _ * _ + evalQ a x)
    rw [ih]; ring

theorem tightness (f : Cube α → Bool) : Biased f ↔ DegreeTwo f := by
  constructor
  · rintro ⟨a,b,p,d,hp,hp',hd,h⟩
    refine ⟨scaleQ d⁻¹ (a ++ scaleQ (-1) b), fun x => ?_⟩
    have he : evalQ (a ++ scaleQ (-1) b) x = evalQ a x + evalQ (scaleQ (-1) b) x := by
      simp [evalQ,value]
    rw [scale_eval,he,scale_eval,mul_left_comm,le_inv_mul_iff₀ hd]
    obtain ⟨ha,hb,hh⟩ := h x
    cases e : f x
    · have ht : evalQ b x < 1 := by
        by_contra! hn
        linarith only [hd, hh,mul_le_mul_of_nonneg_left (ha e) hp.le,
          mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hp'.le)]
      norm_num [sign]
      linarith only [ha e,hh,mul_nonneg hp.le (sub_nonneg.mpr (ht.le.trans (ha e)))]
    · have ht : evalQ a x < 1 := by
        by_contra! hn
        linarith only [hd, hh,mul_le_mul_of_nonneg_left hn hp.le,
          mul_le_mul_of_nonneg_left (hb e) (sub_nonneg.mpr hp'.le)]
      norm_num [sign]
      linarith only [hb e,hh,mul_nonneg (sub_nonneg.mpr hp'.le)
        (sub_nonneg.mpr (ht.le.trans (hb e)))]
  rintro ⟨a,h⟩
  refine ⟨a,scaleQ (-1) a,1/2,1,by norm_num,by norm_num,by norm_num,fun x => ?_⟩
  rw [scale_eval]
  specialize h x
  cases e : f x <;> rw [e] at h <;> norm_num [sign] at h ⊢ <;> linarith

def xorAnd (x : Cube (Option α)) (s : List α) : Bool :=
  x none ^^ s.all (fun i => x (some i))

def xorTerms (s : List α) : Poly (Option α) :=
  ((s.length : ℚ)-1,some none,none) ::
    s.map (fun i => (1, some none, some (some i)))

private theorem tail_sum (s : List α) (x : Cube (Option α)) :
    value (s.map (fun i => ((1 : ℚ), some none, some (some i)))) (liftSign x) =
      sign (x none) * (s.map fun i => sign (x (some i))).sum := by
  induction s with
  | nil => simp [value]
  | cons i s ih =>
    simp only [value,List.map_cons,List.sum_cons,one_mul,liftSign,Option.elim_some,mul_add] at *
    rw [ih]

private theorem tail_bound (s : List α) (y : α → Bool) :
    let v := (s.length : ℚ) + (s.map fun i => sign (y i)).sum
    (s.all y = true → v = 0) ∧ (s.all y = false → 2 ≤ v) := by
  induction s with
  | nil => simp
  | cons i s ih =>
    dsimp only at ih
    cases e : y i <;> cases h : s.all y <;>
      simp [e,h,sign] at * <;> linarith

theorem xor_and_ptf (s : List α) (hs : 1 ≤ s.length) :
    PTF (2*s.length-1) (fun x => xorAnd x s) := by
  refine ⟨xorTerms s,?_,fun x => ?_⟩
  · have he : ((s.map fun i => ((1 : ℚ),some (none : Option α),some (some i))).map
        fun t => |t.1|).sum = s.length := by
      simp [Function.comp_def,List.map_const']
    have hp : (1 : ℚ) ≤ s.length := by exact_mod_cast hs
    simp only [cost,xorTerms,List.map_cons,List.sum_cons,he,abs_of_nonneg (sub_nonneg.mpr hp),
      Nat.cast_sub (show 1 ≤ 2 * s.length by omega)]
    push_cast
    linarith
  change 1 ≤ sign (xorAnd x s) * (((s.length : ℚ)-1) * sign (x none) * 1 +
    value (s.map (fun i => ((1 : ℚ), some none, some (some i)))) (liftSign x))
  rw [tail_sum]
  have h := tail_bound s (fun i => x (some i))
  unfold xorAnd
  cases e : x none <;> cases h' : s.all (fun i => x (some i)) <;>
    simp [e,h',sign] at * <;> linarith

theorem xor_and_avoid [Fintype J] [Fintype ι] (s : List α) (hs : 1 ≤ s.length)
    (w : J → Option α → ι)
    (hn : 54 * (2*s.length-1)^2 * (Fintype.card ι + 1) ≤ Fintype.card J) :
    Avoid (fun (x : Cube ι) i => xorAnd (x ∘ w i) s) :=
  by classical exact gershgorin_avoid (L := 2*s.length-1) (by omega) _ w (fun _ => xor_and_ptf s hs) hn

theorem constants : 54 * (2*2-1)^2 = 486 ∧ 54 * (2*3-1)^2 = 1350 ∧
    54 * 9^2 = 4374 ∧ 54 * 19^2 = 19494 := by decide
