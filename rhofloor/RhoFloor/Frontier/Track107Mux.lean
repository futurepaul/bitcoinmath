module
public import RhoFloor.Frontier.Track107Regimes

@[expose] public section
noncomputable section
namespace RhoFloor.Track107
open Finset Module Track104
open scoped Classical

def mux (b x y : Bool) := ((!b && x) || (b && y))

theorem mux_value (b x y : Bool) : mux b x y = if b then y else x := by
  cases b <;> simp [mux]

theorem mux_cost (m : ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun _ t => t+t+3) m = 3*(2^m-1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [ih,pow_succ]
    have : 0 < 2^m := by positivity
    omega

-- At every height the interval meeting both sides of a cut contains
-- the last selected leaf on the left. Its ancestor there is unique.
theorem mux_width (m c : ℕ) (live : Finset (Fin m × ℕ × Fin 3))
    (crosses : ∀ a ∈ live, a.2.1 * 2^a.1.val ≤ c ∧ c < (a.2.1+1) * 2^a.1.val) :
    #live ≤ 3*m := by
  let idAt (x : Fin m × ℕ × Fin 3) := (x.1,x.2.2)
  have index (a) (h : a ∈ live) : c / 2^a.1.val = a.2.1 := by
    obtain ⟨lo,hi⟩ := crosses a h
    exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hi))
      ((Nat.le_div_iff_mul_le (by positivity)).mpr lo)
  have inj : Set.InjOn idAt (live : Set _) := by
    rintro ⟨i,a,x⟩ ha ⟨j,b,y⟩ hb eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have h : a = b := (index _ ha).symm.trans (index _ hb)
    rw [h]
  rw [← card_image_of_injOn inj]
  simpa [mul_comm] using card_le_univ (live.image idAt)

theorem private_tables (P R : ℕ) :
    Fintype.card (Fin P → Tape R) = 2^(P*R) := by
  rw [Fintype.card_fun,tape_count,Fintype.card_fin,← pow_mul,mul_comm]

theorem formula_enumeration (s d t N C : ℕ)
    (widthBound : d+2 ≤ 2^t) (clock : s+6*s+t*(s+1) ≤ C*N) :
    (s+1)*4^s*16^s*(d+2)^(s+1) ≤ 2^(C*N) := by
  have e : s+1 ≤ 2^s := Nat.lt_two_pow_self
  calc
    _ ≤ 2^s*(2^2)^s*(2^4)^s*(2^t)^(s+1) := by
      rw [show (2:ℕ)^2 = 4 by decide,show (2:ℕ)^4 = 16 by decide]
      gcongr
    _ ≤ _ := by
      simp only [← pow_mul,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      omega

def variableMux {R t : ℕ} (label : Fin R → Fin t) (i : Fin R) (x : Tape t) := x (label i)

theorem formula_distinct (R t : ℕ) :
    #(univ.image (variableMux (R := R) (t := t))) = t^R := by
  have inj : Function.Injective (variableMux (R := R) (t := t)) := by
    intro a b eq
    funext i
    have := congrFun (congrFun eq i) (fun j => decide (j = b i))
    simpa [variableMux] using this
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

def logLeaves (n : ℕ) := Nat.log 2 (5*n/3+1)

theorem formula_failure (C : ℕ) :
    ∀ᶠ n in Filter.atTop, let r := logLeaves n
                         3*(2^r-1) ≤ 5*n ∧
                         2^(C*n) < (width n (5*n)-r)^(2^r) := by
  filter_upwards [address_grows (fun n => 5*n) (2^2^(2*C+1)),Filter.eventually_ge_atTop 1]
    with n hn h
  intro r
  have lo : 2^r ≤ 5*n/3+1 := Nat.pow_log_le_self 2 (by omega)
  have hi : 5*n/3+1 < 2^(r+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at hi
  have base : 2^(2*C+1) ≤ width n (5*n)-r := by
    have a : 2^(r+2^(2*C+1)) ≤ 2^width n (5*n) := by
      rw [pow_add]
      have lower := (exact_scale n (5*n) (by omega)).2.2.2
      rw [mul_comm]
      exact (Nat.mul_le_mul hn (by omega : 2^r ≤ 5*n)).trans
        ((Nat.mul_le_mul_right _ (show addr n (5*n) ≤ 4*addr n (5*n) by omega)).trans lower.le)
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp a
    omega
  refine ⟨by omega,lt_of_lt_of_le ?_ (Nat.pow_le_pow_left base _)⟩
  rw [← pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  have u := Nat.mul_le_mul_left C (show n ≤ 2*2^r by omega)
  have : 0 < 2^r := by positivity
  nlinarith

end RhoFloor.Track107
