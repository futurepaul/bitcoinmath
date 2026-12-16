module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
open Finset Module
namespace RhoFloor.Track100

variable {n s : ℕ}

/-- One ternary Boolean consistency indicator per receiving gate. -/
def gateOK (op : Fin s → Bool → Bool → Bool) (src : Fin s → Bool → Fin n ⊕ Fin s)
    (x : Fin n → Bool) (t : Fin s → Bool) (i : Fin s) : Prop :=
  t i = op i (Sum.elim x t (src i false)) (Sum.elim x t (src i true))

theorem dag_trace (op : Fin s → Bool → Bool → Bool) (src : Fin s → Bool → Fin n ⊕ Fin s)
    (early : ∀ i a j, src i a = Sum.inr j → j < i) (x : Fin n → Bool) :
    ∃! t, ∀ i, gateOK op src x t i := by
  have agree (i) (p q : Fin s → Bool) (h : ∀ j < i, p j = q j) (a : Bool) :
      Sum.elim x p (src i a) = Sum.elim x q (src i a) := by
    cases he : src i a with
    | inl => rfl
    | inr j => exact h j (early i a j he)
  have build (k : ℕ) : ∃ t, ∀ i : Fin s, i.val < k → gateOK op src x t i := by
    induction k with
    | zero => exact ⟨fun _ => false,by intros; omega⟩
    | succ k ih =>
      obtain ⟨t,ht⟩ := ih
      by_cases h : k < s
      · let j : Fin s := ⟨k,h⟩
        have eqj : j.val = k := rfl
        let u := Function.update t j (op j (Sum.elim x t (src j false)) (Sum.elim x t (src j true)))
        refine ⟨u,fun i hi => ?_⟩
        have pre : ∀ l < i, u l = t l := fun l hl => Function.update_of_ne (by omega) _ _
        unfold gateOK
        rw [agree _ u t pre,agree _ u t pre]
        by_cases ij : i = j
        · subst i; exact Function.update_self ..
        rw [show u i = t i from Function.update_of_ne ij _ _]
        exact ht i (by omega)
      exact ⟨t,fun i _ => ht i (by omega)⟩
  obtain ⟨t,ht⟩ := build s
  refine ⟨t,fun i => ht i i.isLt,fun u hu => ?_⟩
  ext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [hu i,ht i i.isLt,agree _ u t ih,agree _ u t ih]

theorem pin_output (op : Fin s → Bool → Bool → Bool) (src : Fin s → Bool → Fin n ⊕ Fin s)
    (early : ∀ i a j, src i a = Sum.inr j → j < i) (x : Fin n → Bool)
    (out : Fin n ⊕ Fin s) (t : Fin s → Bool) (valid : ∀ i, gateOK op src x t i) :
    (∃! u, (∀ i, gateOK op src x u i) ∧ Sum.elim x u out = true) ↔ Sum.elim x t out = true := by
  have uniq := dag_trace op src early x
  constructor
  · rintro ⟨u,⟨hu,ho⟩,_⟩
    rwa [← uniq.unique hu valid]
  exact fun h => ⟨t,⟨valid,h⟩,fun _ a => uniq.unique a.1 valid⟩

/-- For fanout d the binary copy tree has d-1 nodes when d is positive.
Count every port (also repeated inputs), one pin and unused exterior legs. -/
theorem trivalent_bill (uses : Fin (n+s) → ℕ) (unused : ℕ)
    (ports : ∑ i, uses i = 2*s+1) (loose : unused ≤ n) :
    let tables := s+1+unused+∑ i, (uses i-1)
    tables ≤ 3*s+n+2 ∧ 3*tables ≤ 9*s+3*n+6 := by
  have h : ∑ i, (uses i-1) ≤ ∑ i, uses i := sum_le_sum fun _ _ => Nat.sub_le ..
  dsimp
  omega

def width (w : ℕ) := 2*w*2^w

theorem maximal_width (w L : ℕ) (hw : 0 < w) (fits : width w ≤ L)
    (maximal : L < width (w+1)) :
    width w ≤ L ∧ w*L < 2*(w+1)*width w ∧ L < 4*width w := by
  refine ⟨fits,?_,?_⟩
  · have h := Nat.mul_lt_mul_of_pos_left maximal hw
    unfold width at *
    rw [pow_succ] at h
    nlinarith
  apply maximal.trans_le
  unfold width
  rw [pow_succ]
  nlinarith [Nat.mul_le_mul_right (2^w) hw]

def distinctTable (w : ℕ) (row : Fin (2^w) → Fin (2^(2*w))) : Bool :=
  decide (Function.Injective row)

/-- The volume premise is only for specializations agreeing on the whole
table. L is the padded width, z the chosen logarithmic power and c=1/(8C).
The premise scales the lower bound to the units of the compiled network. -/
theorem global_avoid {Key : Type} (w L : ℕ)
    (E : Key → (Fin (2^w) → Fin (2^(2*w))) → Bool) (S V : Key → ℝ)
    (C z : ℝ) (hw : 0 < w) (fits : width w ≤ L) (maximal : L < width (w+1))
    (hc : 0 < C) (hz : 8*C ≤ z)
    (compile : ∀ a, V a ≤ C*(S a+L))
    (volume : ∀ a, E a = distinctTable w → (width w : ℝ)*z ≤ V a)
    (small : ∀ a, S a < (L : ℝ)*z/(8*C)) :
    ∀ a, ∃ row, E a row ≠ distinctTable w row := by
  have lt : (L : ℝ) < 4*width w := by exact_mod_cast (maximal_width w L hw fits maximal).2.2
  intro a
  by_contra! h
  have lim := (lt_div_iff₀ (by positivity : (0:ℝ) < 8*C)).mp (small a)
  have v := (volume a (funext h)).trans (compile a)
  nlinarith [mul_lt_mul_of_pos_right lt (show 0 < z by linarith),
    mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) L)]

def muxLeaves (b a : ℕ) : ℕ := 2^a+2*b*(2^a-1)

theorem mux_budget (a b L : ℕ) (data : 2^a ≤ L) (address : a*b ≤ L) (ha : a ≤ L) :
    muxLeaves b (a+1) = 2*muxLeaves b a + 2*b ∧
    a*muxLeaves b a ≤ 3*L^2 := by
  unfold muxLeaves
  have h : 1 ≤ 2^a := Nat.one_le_two_pow
  rw [pow_succ]
  constructor
  · have eq : 2^a*2-1 = (2^a-1)*2+1 := by omega
    rw [eq]; ring
  have h₁ := Nat.mul_le_mul ha data
  have h₂ := Nat.mul_le_mul address ((Nat.sub_le (2^a) 1).trans data)
  nlinarith

theorem avoid_witness :
    let E := fun (_ : Unit) (_ : Fin (2^1) → Fin (2^(2*1))) => true
    (∀ a, E a = distinctTable 1 → (width 1 : ℝ)*8 ≤ 4) ∧
    (4 : ℝ) ≤ 1*(0+4) ∧ (0 : ℝ) < 4*8/(8*1) ∧
    width 1 ≤ 4 ∧ 4 < width 2 ∧ muxLeaves 4 2 = 28 := by
  intro E
  refine ⟨?_,by norm_num,by norm_num,by decide,by decide,by decide⟩
  intro a eq
  have c := congrFun eq (fun _ => 0)
  simp [E,distinctTable] at c

end RhoFloor.Track100
