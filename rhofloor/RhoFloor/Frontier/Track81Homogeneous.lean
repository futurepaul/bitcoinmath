module

public import RhoFloor.Frontier.Track81Test
public import RhoFloor.Frontier.Track81Eleven
public import RhoFloor.Frontier.Track81Sampling

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset
open scoped Classical

variable {M J : Type}

abbrev Feature := {c : ℕ // c ∈ quadratic}

def leftWire (c : Feature) (w : Fin 4 → M) := (slots c.val).1.map w
def rightWire (c : Feature) (w : Fin 4 → M) := (slots c.val).2.map w

def gate (p : ℕ) (x : Cube M) (w : Fin 4 → M) := table p (x ∘ w)

def liftBits (x : Cube M) (k : Option M) := k.elim false x

variable [Fintype M] [DecidableEq M] [Nonempty M]

omit [DecidableEq M] in
theorem goldreich_gap (u : Row) (hu : u ∈ rows) (hp : notParity u.rep = true)
    (r : ℕ) (hr : r < 16) :
    MeanGap leftWire rightWire (gate (M := M) (negateInputs u.rep r)) := by
  intro x
  let p := negateInputs u.rep r
  obtain ⟨t,h0,h1,he⟩ := law_of_four x
  obtain ⟨c,hc,h⟩ := moment_floor u hu hp r hr h0 h1
  let a : Feature := ⟨c,hc⟩
  let s := liftBits x
  have lift (w : Fin 4 → M) (i : Option (Fin 4)) :
      sign (s (i.map w)) = liftSign (x ∘ w) i := by cases i <;> rfl
  have e :
      bilinearScore (leftWire a) (rightWire a) (gate p x) (sign ∘ s) (sign ∘ s) =
      (Fintype.card (Fin 4 → M):ℚ) * ((controls (p ^^^ c)).atPoint t / 12) := by
    rw [← he]
    apply sum_congr rfl
    intro w _
    simp only [gate,table,Nat.testBit_xor,signed_xor,Function.comp_apply,leftWire,rightWire,lift,a]
    rw [← column _ hc]; rfl
  have hv := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℚ) (Fintype.card (Fin 4 → M)))
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℚ) (Fintype.card (Fin 4 → M))),
    ← abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℚ) (Fintype.card (Fin 4 → M))),← e] at hv
  change ∃ (b : Feature) (v w : Cube (Option M)), _ ≤
    bilinearScore (leftWire b) (rightWire b) (gate p x) (sign ∘ v) (sign ∘ w)
  rw [abs_eq_max_neg,le_max_iff] at hv
  rcases hv with hl|hl
  · exact ⟨a,s,s,by linarith only [hl]⟩
  refine ⟨a,fun i => !(s i),s,?_⟩
  have flip (b : Bool) : sign (!b) = -sign b := by cases b <;> rfl
  simp only [bilinearScore,Function.comp_apply,flip,neg_mul,mul_neg,sum_neg_distrib] at hl ⊢
  linarith only [hl]

variable [Fintype J] [DecidableEq J]

theorem homogeneous_bound (u : Row) (hu : u ∈ rows) (hp : notParity u.rep = true)
    (r : ℕ) (hr : r < 16) :
    (((univ : Finset (J → Fin 4 → M)).filter
      (Miss leftWire rightWire (gate (negateInputs u.rep r)))).card:ℚ) *
      (1+(1/10000:ℚ)^2)^Fintype.card J ≤
      Fintype.card (Cube M) * (Fintype.card (Fin 4 → M):ℚ)^Fintype.card J :=
  random_wiring _ _ _ (goldreich_gap u hu hp r hr)

omit [Nonempty M] [DecidableEq J] in
theorem image_bound (G : Cube M → Cube J) :
    (univ.image G).card ≤ 2 ^ Fintype.card M := by
  apply card_image_le.trans
  simp [Cube]

abbrev featureSet : Fintype Feature := Fintype.subtype quadratic.toFinset (by simp)

omit [Nonempty M] in
theorem false_positive (w : J → Fin 4 → M) (hn : 0 < Fintype.card J) :
    ((univ.filter (High (fun c => leftWire c ∘ w) (fun c => rightWire c ∘ w))).card:ℚ) *
      (1+(1/1000000000:ℚ)^2)^Fintype.card J ≤
      11 * ((2:ℚ)^(Fintype.card M+1) * 2^(Fintype.card M+1)) * 2^Fintype.card J := by
  let _ := featureSet
  have h : Fintype.card Feature = 11 := by decide +kernel
  simpa only [Fintype.card_prod,h,Cube,Fintype.card_fun,Fintype.card_bool,Fintype.card_option,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
    uniform_output (fun c => leftWire c ∘ w) (fun c => rightWire c ∘ w) hn

theorem linear_tail {n : ℕ} {p b u : ℚ} (hp : 0 ≤ p) (h : p*(1+u^2)^n ≤ b)
    (k d : ℕ) (hd : 1 ≤ (d:ℚ)*u^2) (hn : d*k ≤ n) : p*2^k ≤ b := by
  have e (j : ℕ) : 1 + (j:ℚ)*u^2 ≤ (1+u^2)^j := by
    induction j with
    | zero => simp
    | succ i ih =>
      rw [pow_succ (1+u^2) i,Nat.cast_succ]
      linarith only [mul_le_mul_of_nonneg_right ih (by positivity : (0:ℚ) ≤ 1+u^2),
        show (0:ℚ) ≤ (i:ℚ)*u^4 by positivity]
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ hp
  apply le_trans _ (pow_le_pow_right₀ (by linarith only [sq_nonneg u] : 1 ≤ 1+u^2) hn)
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith only [e d,hd]) _
