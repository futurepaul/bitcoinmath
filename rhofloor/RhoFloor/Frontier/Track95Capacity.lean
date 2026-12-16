module

public import RhoFloor.Frontier.Track88Leaves
public import RhoFloor.Frontier.Track88Transfer

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88
open Finset hiding val
open scoped BigOperators

theorem clause_capacity (k m B : ℕ) (hk : 0 < k) :
    (m*(k-1)+(m-1) = k*m-1) ∧ (k*m-1 ≤ B ↔ m ≤ (B+1)/k) ∧
    (2*m ≤ B ↔ m ≤ B/2) ∧ (∀ p ≤ B+1, p+2*m-1 ≤ B ↔ m ≤ (B+1-p)/2) := by
  refine ⟨?_,?_,by omega,by intros; omega⟩
  · rw [Nat.mul_sub, mul_one,mul_comm k]
    have : m ≤ m*k := by simpa using Nat.mul_le_mul_left m hk
    by_cases e : m = 0
    · simp [e]
    omega
  rw [Nat.le_div_iff_mul_le hk,mul_comm m]; omega

theorem three_capacity (m N : ℕ) :
    (3*m-1 ≤ 3*N ↔ m ≤ N) ∧ (3*m-1 ≤ 6*N ↔ m ≤ 2*N) ∧
    (2*m ≤ 3*N ↔ m ≤ 3*N/2) ∧ (2*m ≤ 6*N ↔ m ≤ 3*N) ∧
    (m ≤ N → m-1 ≤ 3*N) := by omega

theorem degree_floor {V : Type} [AddCommGroup V] {k s : ℕ} {f : V → F}
    (desc : Chain V s 1 f) (a : Cube k → V) (lin : ∀ x y, a (x+y) = a x+a y)
    (single : ∃ c, ∀ x, f (a x) = if x = c then 1 else 0) : k-1 ≤ s := by
  by_contra! low
  obtain ⟨c,h⟩ := single
  have bad := parity_zero ((chain_degree desc).pre a lin) (by omega : 1+s < k)
  simp [h] at bad

theorem xor_capacity {r s : ℕ} (h : Chain (Cube r) s 1 (fun x => ∏ i, x i)) :
    r-1 ≤ s := by
  refine degree_floor (k := r) h id (fun _ _ => rfl) ⟨1,fun x => ?_⟩
  split
  next e => simp [e]
  next e =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp e
    exact prod_eq_zero (mem_univ i) ((bit _).resolve_right hi)

def carryStep (a b c : F) := c+(a+c)*(b+c)

theorem carry_bit (a b c : F) :
    carryStep a b c = a*b+(a+b)*c ∧
    (a+b+c).val+2*(carryStep a b c).val = a.val+b.val+c.val := by
  revert a b c; decide

def carry (a b : ℕ → F) : ℕ → F :=
  Nat.rec (motive := fun _ => F) 0 fun i z => carryStep (a i) (b i) z

private theorem carry_succ (a b : ℕ → F) (i : ℕ) :
    carry a b (i+1) = carryStep (a i) (b i) (carry a b i) := rfl

def high (w : ℕ) (x : (ℕ → F) × (ℕ → F)) := x.1 w + x.2 w + carry x.1 x.2 w

private theorem carry_restriction {w : ℕ} (x : Cube (w+1)) (i : ℕ) (hi : 1 ≤ i)
    (hw : i ≤ w) :
    let a := fun j => if h : j < w then x ⟨j,by omega⟩ else 0
    let b := fun j => if j = 0 then x ⟨w,by omega⟩ else 0
    carry a b i = 1 ↔ x ⟨w,by omega⟩ = 1 ∧ ∀ j : Fin (w+1), j.val < i → x j = 1 := by
  intro a b
  induction i with
  | zero => omega
  | succ i ih =>
    rw [carry_succ,(carry_bit ..).1]
    have h : i < w := by omega
    rw [show a i = x ⟨i,by omega⟩ by simp [a,h]]
    by_cases e : i = 0
    · subst i
      simp only [b,ite_true,show carry a b 0 = 0 by rfl,mul_zero,add_zero]
      rw [show ∀ x y : F, x*y = 1 ↔ y = 1 ∧ x = 1 by decide]
      exact and_congr_right fun _ => ⟨fun he j hj => by
        rw [show j = ⟨0,by omega⟩ by apply Fin.ext; exact Nat.lt_one_iff.mp hj]; exact he,fun he => he _ (by simp)⟩
    specialize ih (by omega) (by omega)
    dsimp only at ih
    rw [show b i = 0 by simp [b,e],mul_zero,zero_add,add_zero,
      show ∀ x y : F, x*y = 1 ↔ y = 1 ∧ x = 1 by decide,ih]
    refine ⟨fun ⟨⟨he,hj⟩,hk⟩ => ⟨he,fun j hj' => ?_⟩,fun ⟨he,hj⟩ =>
      ⟨⟨he,fun j hj' => hj j (by omega)⟩,hj _ (by simp)⟩⟩
    by_cases eq : j.val = i
    · rw [show j = ⟨i,by omega⟩ by ext; exact eq]; exact hk
    exact hj j (by omega)

theorem addition_minimum {w s : ℕ} (desc : Chain _ s 1 (high w)) : w ≤ s := by
  by_cases hw : w = 0
  · omega
  let e := fun x : Cube (w+1) =>
    ((fun j => if h : j < w then x ⟨j,by omega⟩ else 0),
     (fun j : ℕ => if j = 0 then x ⟨w,by omega⟩ else 0))
  have lin (x y) : e (x+y) = e x + e y := by
    apply Prod.ext <;> funext j <;> simp [e] <;> split <;> simp
  suffices ∀ x, high w (e x) = if x = 1 then 1 else 0 from
    degree_floor desc e lin ⟨1,this⟩
  intro x
  have h : high w (e x) = 1 ↔ x = 1 := by
    have g := carry_restriction x w (by omega) le_rfl
    simp only [high,e,lt_self_iff_false,dite_false,hw,ite_false,add_zero,zero_add]
    refine g.trans ⟨fun ⟨hx,hy⟩ => ?_,by intro h; simp [h]⟩
    funext i
    by_cases e' : i.val = w
    · rw [show i = ⟨w,by omega⟩ by ext; exact e']; exact hx
    exact hy i (by omega)
  split
  next he => exact h.mpr he
  next he => exact (bit _).resolve_right (mt h.mp he)

def schedule (N m r state cmp c d : ℕ) :=
  3*m*r = state ∧ state+N-1 = cmp ∧ 3*N/(3*m) = c ∧ 6*N/(3*m) = d ∧
    3*N < state ∧ 3*N < cmp ∧ cmp ≤ 6*N

theorem picnic_bills :
    schedule 128 10 20 600 727 12 25 ∧ schedule 192 10 30 900 1091 19 38 ∧
    schedule 256 10 38 1140 1395 25 51 ∧ schedule 129 43 4 516 644 3 6 ∧
    schedule 192 64 4 768 959 3 6 ∧ schedule 255 85 4 1020 1274 3 6 := by unfold schedule; decide

theorem primitive_bills :
    (16*32*10,40*32,68*64,32*63,31*63,80*4*31,16*31,24*1600,127*126/2*81) =
    (5120,1280,4352,2016,1953,9920,496,38400,648081) := by rfl

end RhoFloor.Track95
