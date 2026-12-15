module

public import RhoFloor.Frontier.Track81Balance

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset
variable {I J : Type}

/-- Read a quadratic on a signed wiring without changing its cost. -/
def pullQ (w : Fin 4 → I) (z : Four) (q : Poly (Fin 4)) : Poly I :=
  q.map fun u => (u.1 * sign (bit z u.2.1) * sign (bit z u.2.2),u.2.1.map w,u.2.2.map w)

def wires (w : Fin 4 → I) (z : Four) (x : Cube I) : Four := fun k => x (w k) ^^ z k

theorem pull_spec (w : Fin 4 → I) (z : Four) (q : Poly (Fin 4)) (x : Cube I) :
    cost (pullQ w z q) = cost q ∧ evalQ (pullQ w z q) x = evalQ q (wires w z x) := by
  have e (i : Slot) : liftSign (wires w z x) i = liftSign x (i.map w) * sign (bit z i) := by
    cases i with
    | none => norm_num [liftSign,bit,sign]
    | some i => exact signed_xor _ _
  have hs (b) : |sign b| = 1 := by cases b <;> norm_num [sign]
  constructor
  · simp [cost,pullQ,Function.comp_def,abs_mul,hs]
  simp only [evalQ,value,pullQ,List.map_map,Function.comp_def,e]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _; ring

theorem pin_data (r : Record) (hr : r ∈ core) (hp : singlePin r = true) :
    ∃ k : Fin 4, ∃ q : Poly (Fin 4), cost q ≤ 14 ∧ ∀ x,
      1 ≤ sign (table r.t x) * evalQ q x + r.tier * sign (x k) := by
  have h : core.all (fun u => !singlePin u || decide (∃ k : Fin 4,
      u.a = [(pairCol none (some k), (u.tier:ℤ)*u.den)])) = true := by decide +kernel
  have he := List.all_eq_true.mp h r hr
  simp [hp] at he
  obtain ⟨k,hk⟩ := he
  have hpr := List.all_eq_true.mp certificates.2.2.2 r hr
  obtain ⟨hm,hc,_⟩ := decode_offset _ hpr
  refine ⟨k,_,hc,fun x => ?_⟩
  have hh : ∀ j : Fin 4, slots (pairCol none (some j)) = (none,some j) := by decide +kernel
  have hd : 0 < r.den := by
    simp only [primalOK,Bool.and_eq_true,decide_eq_true_eq] at hpr; exact hpr.1.1.1.1
  simpa [hk,decode,evalQ,value,hh,liftSign,mul_div_cancel_right₀ _ (show (r.den:ℚ) ≠ 0 by positivity)]
    using hm x

variable [Fintype I] [Fintype J]

theorem paired_pins (f : Four → Bool) (k : Fin 4) (q : Poly (Fin 4)) (c : ℚ)
    {L : ℕ} (hl : 1 ≤ L) (hc : cost q ≤ L)
    (h : ∀ x, 1 ≤ sign (f x) * evalQ q x + c * sign (x k))
    (w v : J → Fin 4 → I) (z t : J → Four)
    (hs : ∀ j, w j k = v j k ∧ z j k ≠ t j k)
    (hn : 108 * L^2 * (Fintype.card I + 1) ≤ 2 * Fintype.card J) :
    Avoid (fun x => ((fun j => f (wires (w j) (z j) x)),fun j => f (wires (v j) (t j) x))) := by
  apply opposite_avoid _ _ id (fun j => pullQ (w j) (z j) q) (fun j => pullQ (v j) (t j) q)
    (fun x j => c * sign (wires (w j) (z j) x k)) hl _ _ _ hn
  · intro j
    simp only [(pull_spec _ _ _ (fun _ => false)).1]; exact ⟨hc,hc⟩
  · intro x j; rw [(pull_spec ..).2]; exact h _
  intro x j
  have he : sign (wires (w j) (z j) x k) = -sign (wires (v j) (t j) x k) := by
    have e : ∀ u b d : Bool, b ≠ d → sign (u ^^ b) = -sign (u ^^ d) := by decide +kernel
    unfold wires; rw [(hs j).1]; exact e _ _ _ (hs j).2
  rw [(pull_spec ..).2,he,mul_neg,sub_neg_eq_add]
  exact h _

def uses (w : J → Fin 4 → I) (v : I) [DecidableEq I] : ℚ :=
  ∑ j, ∑ i, if w j i = v then (1:ℚ) else 0

def pins (w : J → Fin 4 → I) (k : Fin 4) (v : I) [DecidableEq I] : ℚ :=
  ∑ j, if w j k = v then (1:ℚ) else 0

def active (x : Cube I) (v : I) : ℚ := if x v then 1 else 0

private theorem totals [DecidableEq I] (w : J → Fin 4 → I) (k : Fin 4) (x : Cube I) :
    (∑ v, active x v * uses w v) = (∑ j, ∑ i, active x (w j i)) ∧
    (∑ v, active x v * pins w k v) = (∑ j, active x (w j k)) := by
  simp only [uses,pins,Finset.mul_sum,mul_ite,mul_one,mul_zero]
  constructor
  · rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]; simp
  rw [sum_comm]; simp

private theorem occupancy (f : Four → Bool) (u v : Four) (h : f u ≠ f v) :
    1 ≤ (∑ i, active u i) + ∑ i, active v i := by
  have he : ∃ i, u i ≠ v i := by
    by_contra! hh; exact h (congrArg f (funext hh))
  obtain ⟨i,hi⟩ := he
  have pos (x : Four) (j) : 0 ≤ active x j := by unfold active; split <;> norm_num
  apply le_trans _ (add_le_add (single_le_sum (fun j _ => pos u j) (mem_univ i))
    (single_le_sum (fun j _ => pos v j) (mem_univ i)))
  unfold active; cases hu : u i <;> cases hv : v i <;> simp_all

theorem bounded_ratio [DecidableEq I] (f : Four → Bool) (k : Fin 4) (q : Poly (Fin 4))
    {L Λ : ℚ} (hl : 1 ≤ L) (hΛ : 0 < Λ) (hc : cost q ≤ L)
    (h : ∀ x, 1 ≤ sign (f x) * evalQ q x + sign (x k))
    (w v : J → Fin 4 → I)
    (hr : ∀ i, uses w i + uses v i ≤ Λ * (pins w k i + pins v k i))
    (hn : (864*(2*L)*Λ)^2 * (Fintype.card I + 1 : ℚ) ≤ Fintype.card J) :
    Avoid (fun x : Cube I => ((fun j => f (x ∘ w j)),fun j => f (x ∘ v j))) := by
  let p j := liftQ (w j) q ++ scaleQ (-1) (liftQ (v j) q)
  have hp (j) : cost (p j) ≤ 2*L := by
    unfold p
    rw [(add_poly ..).1,scale_cost,(lift_eval _ _ (fun _ => false)).2,
      (lift_eval _ _ (fun _ => false)).2]
    norm_num; linarith
  obtain ⟨s,hs⟩ := signing_budget p (by linarith) hΛ hp hn
  refine ⟨(s,fun j => !s j),fun x hx => ?_⟩
  obtain ⟨hw,hv⟩ := Prod.mk.inj hx
  have hsum := sum_le_sum (s := univ) fun j _ => occupancy f (x ∘ w j) (x ∘ v j) (by
    change (fun j => f (x ∘ w j)) j ≠ (fun j => f (x ∘ v j)) j
    rw [hw,hv]; simp)
  have hq := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hr i)
    (show 0 ≤ active x i by unfold active; split <;> norm_num)
  simp only [mul_left_comm (active x _) Λ,mul_add,sum_add_distrib,← Finset.mul_sum,
    (totals w k x).1,(totals v k x).1,(totals w k x).2,(totals v k x).2] at hq
  have he (b) : sign (!b) = -sign b := by cases b <;> norm_num [sign]
  have ha (i) : sign (x i) = 1-2*active x i := by
    unfold active; cases x i <;> norm_num [sign]
  have low (j) : 2 * (active x (w j k) + active x (v j k)) ≤ sign (s j)*evalQ (p j) x := by
    have h₁ := h (x ∘ w j)
    have h₂ := h (x ∘ v j)
    rw [congrFun hw j,Function.comp_apply,ha] at h₁
    rw [congrFun hv j,Function.comp_apply,ha] at h₂
    simp only [he] at h₂
    unfold p
    rw [(add_poly ..).2,scale_eval,(lift_eval ..).1,(lift_eval ..).1]
    linarith only [h₁,h₂]
  have hh := sum_le_sum (s := univ) fun j _ => low j
  rw [← Finset.mul_sum,sum_add_distrib] at hh
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,sum_add_distrib] at hsum
  have eq (j i) (a : J → Fin 4 → I) : active (x ∘ a j) i = active x (a j i) := rfl
  simp only [eq] at hsum
  linarith only [hs x,hsum,hq,mul_le_mul_of_nonneg_left hh hΛ.le,
    Nat.cast_nonneg (α := ℚ) (Fintype.card J)]
