module
public import RhoFloor.Frontier.Track109Moments

@[expose] public section
noncomputable section
namespace RhoFloor.Track109

open Finset

abbrev Strings := List Bool

def hits : Strings → Strings → ℕ :=
  List.rec (motive := fun _ => Strings → ℕ) (fun _ => 0)
    fun a _ r y => (a && y.headD false).toNat + r y.tail

private theorem hit_cons (x y : Strings) (a b : Bool) :
    hits (a::x) (b::y) = (a && b).toNat + hits x y := rfl

def disjointSum : ℕ → (Strings → Strings → ℕ) → ℕ :=
  Nat.rec (motive := fun _ => (Strings → Strings → ℕ) → ℕ) (fun f => f [] [])
    fun _ r f => r fun x y =>
      f (false::x) (false::y) + f (false::x) (true::y) + f (true::x) (false::y)

private theorem disjoint_step (n : ℕ) (f : Strings → Strings → ℕ) :
    disjointSum (n+1) f = disjointSum n fun x y =>
      f (false::x) (false::y) + f (false::x) (true::y) + f (true::x) (false::y) := rfl

theorem disjoint_mono (n : ℕ) (f g : Strings → Strings → ℕ)
    (h : ∀ x y, x.length = n → y.length = n → hits x y = 0 → f x y ≤ g x y) :
    disjointSum n f ≤ disjointSum n g := by
  induction n generalizing f g with
  | zero => exact h [] [] rfl rfl rfl
  | succ n ih =>
    rw [disjoint_step,disjoint_step]
    apply ih
    intro x y hx hy e
    exact Nat.add_le_add (Nat.add_le_add
      (h _ _ (by simp [hx]) (by simp [hy]) (by simp [hit_cons,e]))
      (h _ _ (by simp [hx]) (by simp [hy]) (by simp [hit_cons,e])))
      (h _ _ (by simp [hx]) (by simp [hy]) (by simp [hit_cons,e]))

theorem disjoint_add (n : ℕ) (f g : Strings → Strings → ℕ) :
    disjointSum n (fun x y => f x y+g x y) = disjointSum n f + disjointSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [disjoint_step]
    rw [← ih]
    congr 1
    funext x y
    omega

def area (a b : Strings → Bool) (x y : Strings) := (a x && b y).toNat

theorem unique_rectangle (n : ℕ) (A B : Strings → Bool)
    (avoid : ∀ x y, x.length = n → y.length = n → hits x y = 1 → (A x && B y) = false) :
    disjointSum n (area A B) ≤ 2^n := by
  induction n generalizing A B with
  | zero =>
    change (A [] && B []).toNat ≤ 1
    cases A [] <;> cases B [] <;> decide
  | succ n ih =>
    let a := fun i x => A (i::x)
    let b := fun i y => B (i::y)
    let l := fun x => a false x || a true x
    let r := fun y => b false y || b true y
    have hl := ih l (b false) (by
      intro x y hx hy e
      have g (i) := avoid (i::x) (false::y) (by simp [hx]) (by simp [hy]) (by simp [hit_cons,e])
      simp only [l,a,b,Bool.and_or_distrib_right,g,Bool.false_or])
    have hr := ih (a false) r (by
      intro x y hx hy e
      have g (i) := avoid (false::x) (i::y) (by simp [hx]) (by simp [hy]) (by simp [hit_cons,e])
      simp only [r,a,b,Bool.and_or_distrib_left,g,Bool.false_or])
    rw [pow_succ,mul_two,disjoint_step]
    apply le_trans _ (Nat.add_le_add hl hr)
    rw [← disjoint_add]
    apply disjoint_mono
    intro x y hx hy e
    have u := avoid (true::x) (true::y) (by simp [hx]) (by simp [hy]) (by simp [hit_cons,e])
    have localPay : ∀ i j k t : Bool, (j && t) = false →
        (i && k).toNat + (i && t).toNat + (j && k).toNat ≤
          ((i || j) && k).toNat + (i && (k || t)).toNat := by decide
    exact localPay (a false x) (a true x) (b false y) (b true y) u

theorem disjoint_total (n k : ℕ) : disjointSum n (fun _ _ => k) = 3^n*k := by
  induction n generalizing k with
  | zero => simp [disjointSum]
  | succ n ih => rw [disjoint_step,ih,pow_succ]; ring

theorem unique_completion {I : Type} (s : Finset I) (n : ℕ) (A B : I → Strings → Bool)
    (avoid : ∀ i ∈ s, ∀ x y, x.length = n → y.length = n → hits x y = 1 → (A i x && B i y) = false)
    (cover : ∀ x y, x.length = n → y.length = n → hits x y = 0 →
      1 ≤ ∑ i ∈ s, area (A i) (B i) x y) : 3^n ≤ #s*2^n := by
  classical
  have lo := disjoint_mono n (fun _ _ => 1) (fun x y => ∑ i ∈ s, area (A i) (B i) x y) cover
  rw [disjoint_total,mul_one] at lo
  apply lo.trans
  clear cover lo
  induction s using Finset.induction_on with
  | empty => simp [disjoint_total]
  | @insert i s hi ih =>
    simp only [sum_insert hi,disjoint_add,card_insert_of_notMem hi,add_mul,one_mul]
    rw [add_comm (#s*2^n)]
    exact Nat.add_le_add (unique_rectangle _ _ _ (avoid i (mem_insert_self ..)))
      (ih (fun j hj => avoid j (mem_insert_of_mem hj)))

theorem query_depth {m q : ℕ} (hm : 2 ≤ m) (pay : m*(m-q) ≤ m.choose 2) :
    (m+2)/2 ≤ q := by
  rw [Nat.choose_two_right] at pay
  by_contra! h
  have e : m-1 < (m-q)*2 := by omega
  have w := Nat.mul_lt_mul_of_pos_left e (show 0 < m by omega)
  rw [← mul_assoc] at w
  omega

theorem two_banks_depth {m q : ℕ} (hm : 0 < m) (pay : 2*m*(m+1-q) ≤ m*m) :
    1+(m+1)/2 ≤ q := by
  by_contra! h
  have w := Nat.mul_lt_mul_of_pos_left (show m < 2*(m+1-q) by omega) hm
  nlinarith

theorem pair_filler (m : ℕ) (hm : 2 ≤ m) :
    let q := (m+2)/2
    let old := 2*((m:ℝ)-q)/(m-1)
    0 ≤ 1-old ∧ old + (1-old) = 1 := by
  intro q old
  have h : (m:ℝ)+1 ≤ 2*(q:ℝ) := by exact_mod_cast (show m+1 ≤ 2*q by unfold q; omega)
  have g : (1:ℝ) < m := by exact_mod_cast hm
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < (m:ℝ)-1)).mpr (by linarith)),by ring⟩

end RhoFloor.Track109
