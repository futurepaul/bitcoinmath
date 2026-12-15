module

public import RhoFloor.Frontier.Track86Schur
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor

@[expose] public section
namespace RhoFloor.Track86
open Matrix Finset Track73
open scoped Matrix
noncomputable section

/-- One rational bisection per level. The initial interval is common to all blocks. -/
def bracket (q : ℚ) : ℕ → ℚ → ℚ → ℚ × ℚ
  | 0, a, b => (a,b)
  | n+1, a, b =>
    let c := (a+b)/2
    if (1-c^2)*q ≤ c then bracket q n a c else bracket q n c b

private theorem bracket_spec (q : ℚ) (n : ℕ) (a b : ℚ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b < 1) (h1 : a ≤ (1-a^2)*q) (h2 : (1-b^2)*q ≤ b) :
    let p := bracket q n a b
    0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 1 ∧ p.1 ≤ (1-p.1^2)*q ∧
    (1-p.2^2)*q ≤ p.2 ∧ p.2-p.1 = (b-a)/2^n := by
  induction n generalizing a b with
  | zero => exact ⟨ha,hab,hb,h1,h2, by simp [bracket]⟩
  | succ n ih =>
    simp only [bracket]
    split
    · rename_i h
      have h' := ih a ((a+b)/2) ha (by linarith) (by linarith) h1 h
      refine ⟨h'.1,h'.2.1,h'.2.2.1,h'.2.2.2.1,h'.2.2.2.2.1,?_⟩
      rw [h'.2.2.2.2.2,pow_succ]; ring
    rename_i h
    have h' := ih ((a+b)/2) b (by linarith) (by linarith) hb (le_of_not_ge h) h2
    refine ⟨h'.1,h'.2.1,h'.2.2.1,h'.2.2.2.1,h'.2.2.2.2.1,?_⟩
    rw [h'.2.2.2.2.2,pow_succ]; ring

def bits (P : ℚ) := 26 + (Nat.log2 ⌈P⌉₊ + 1)

def roundUp (P q : ℚ) := (bracket q (bits P) 0 (P/(P+1/2))).2

def mesh : ℚ := 1/10000000

theorem rounded {P q : ℚ} (hq : 0 ≤ q) (hp : q ≤ P) :
    let c := roundUp P q
    0 ≤ c ∧ c < 1 ∧ (1-c^2)*q ≤ c ∧
    ∃ a, 0 ≤ a ∧ a < 1 ∧ a ≤ (1-a^2)*q ∧ c ≤ a + mesh ∧ (c-q)*P ≤ mesh := by
  have h := hq.trans hp
  have hb : P/(P+1/2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hb' : 0 ≤ P/(P+1/2) := by positivity
  have hg : (1-(P/(P+1/2))^2)*q ≤ P/(P+1/2) := by
    apply (mul_le_mul_of_nonneg_left hp (by nlinarith : 0 ≤ 1-(P/(P+1/2))^2)).trans
    field_simp
    nlinarith
  obtain ⟨a,b,c,d,e,f⟩ := bracket_spec q (bits P) 0 _ le_rfl hb' hb (by simpa) hg
  refine ⟨a.trans b,c,e,_,a,b.trans_lt c,d,?_⟩
  let k := Nat.log2 ⌈P⌉₊ + 1
  have ht : P ≤ (2:ℚ)^k := by
    apply (Nat.le_ceil P).trans
    exact_mod_cast (Nat.lt_log2_self (n := ⌈P⌉₊)).le
  have hk : (1:ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have ha : (bracket q (bits P) 0 (P/(P+1/2))).1 ≤ q :=
    d.trans (mul_le_of_le_one_left hq (sub_le_self _ (sq_nonneg _)))
  have he : (roundUp P q - (bracket q (bits P) 0 (P/(P+1/2))).1) * 2^k ≤ mesh := by
    unfold roundUp
    rw [f,show bits P = 26+k from rfl,pow_add,sub_zero]
    unfold mesh
    field_simp
    linarith only [h]
  have hn := sub_nonneg.mpr b
  constructor
  · unfold roundUp at *
    linarith only [he,mul_le_mul_of_nonneg_left hk hn]
  apply le_trans _ he
  apply mul_le_mul _ ht h hn
  exact sub_le_sub_left ha _

/-- Uniform certificates use positive prices. Individual cycle fees can be negative. -/
structure Rate where
  u : ℚ
  m : ℚ
  h : ℚ

def Envelope (w : Rate) (B t : ℚ) :=
  ∀ P q : ℚ, 0 ≤ q → q ≤ P → (w.u + roundUp P q)*B - t ≤ w.m*q - w.h

def Cubic (w : Rate) (B t r : ℚ) :=
  let a := t - w.h - (w.u+mesh)*B
  let s := 2*r - a/B
  0 < B ∧ 0 ≤ w.m ∧ 0 ≤ s ∧ 0 ≤ a - B*r^2*s ∧ 0 ≤ w.m - B*(1-r)^2*(1+s)

theorem cubic_identity (B t r u m h c : ℚ) (hb : 0 < B) :
    let a := t - h - u*B
    let s := 2*r - a/B
    m*c - ((u+c)*B - t + h)*(1-c^2) =
      B*(c-r)^2*(c+s) + (a-B*r^2*s)*(1-c) + (m-B*(1-r)^2*(1+s))*c := by
  dsimp only
  field_simp
  ring

theorem cubic_bound {w : Rate} {B t r : ℚ} (hc : Cubic w B t r) : Envelope w B t := by
  obtain ⟨hb,hm,hs,h0,h1⟩ := hc
  intro P q hq hp
  obtain ⟨_,_,_,a,ha,ha',hk,hr,_⟩ := rounded hq hp
  have ht : 0 ≤ w.m*a - ((w.u+mesh+a)*B - t + w.h)*(1-a^2) := by
    rw [cubic_identity B t r _ _ _ _ hb]
    exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hb.le (sq_nonneg _))
      (add_nonneg ha hs)) (mul_nonneg h0 (by linarith))) (mul_nonneg h1 ha)
  have hv : 0 < 1-a^2 := by nlinarith
  apply le_of_mul_le_mul_right _ hv
  linarith only [ht,mul_le_mul_of_nonneg_left hk hm,
    mul_le_mul_of_nonneg_right hr (mul_nonneg hb.le hv.le)]

theorem constant_greedy (d u : ℚ) (N : ℕ) (hu : 0 < u) (hn : 0 < N) :
    let q := d/u/N
    let ψ := fun n : ℕ => (n:ℚ)*q
    ψ N = d/u ∧ ∀ n : ℕ, ψ n = ψ (n+1)-q ∧ q = ψ (n+1)/(n+1:ℕ) := by
  dsimp only
  constructor
  · field_simp
  intro n
  push_cast
  constructor
  · ring
  field_simp
