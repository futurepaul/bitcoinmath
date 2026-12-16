module
public import RhoFloor.Frontier.Track114Geometry
public import RhoFloor.Frontier.Track114Transfer

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

open Filter
def walk {C Aux G State I : Type}
    (init : G → State) (step : State → (I → ℕ) → State)
    (other : C → Aux → State → I → ℕ) (part : C → State → I → ℕ)
    (x y : C) (a : Aux) (g : G) : ℕ → State
  | 0 => init g
  | n+1 =>
    let s := walk init step other part x y a g n
    step s (fun i => other x a s i + part y s i)

/-- At each shared value there are two marginals. The state can store
the entire preceding transcript. Only the Y portion changes upon splicing. -/
theorem adaptive_splice {C Aux State : Type} [Fintype C] (N b q h : ℕ)
    (init : Cube b → State)
    (step : State → (Bool × Cube h → ℕ) → State)
    (other : C → Aux → State → Bool × Cube h → ℕ) (part : C → State → Bool × Cube h → ℕ)
    (bounded : ∀ x a s i, other x a s i + part x s i ≤ 2^N)
    (accept : State → Prop)
    (complete : ∀ x, ∃ a g, accept (walk init step other part x x a g q))
    (sound : ∀ x y a g, accept (walk init step other part x y a g q) → x = y) :
    Fintype.card C ≤ 2^b*(2^N+1)^(4*q*2^h) := by
  choose a g pass using complete
  let diag (x) := walk init step other part x x (a x) (g x)
  let logEntry (x : C) (j : Fin q) (i : Bool × Cube h) : Fin (2^N+1) × Fin (2^N+1) :=
    let s := diag x j
    (⟨other x (a x) s i + part x s i,Nat.lt_succ_of_le (bounded ..)⟩,
     ⟨part x s i,Nat.lt_succ_of_le (le_trans (Nat.le_add_left ..) (bounded x (a x) s i))⟩)
  let record (x : C) := (g x,logEntry x)
  have inj : Function.Injective record := by
    intro x y he
    obtain ⟨guess,logEq⟩ := Prod.mk.inj he
    let splice := walk init step other part x y (a x) (g x)
    have agree (j : ℕ) (hj : j ≤ q) : diag x j = diag y j ∧ splice j = diag x j := by
      induction j with
      | zero => exact ⟨congrArg init guess,rfl⟩
      | succ j ih =>
        obtain ⟨e,r⟩ := ih (by omega)
        have full (i : Bool × Cube h) :
            other x (a x) (diag x j) i + part x (diag x j) i =
            other y (a y) (diag y j) i + part y (diag y j) i :=
          congrArg (fun p => p.1.val) (congrFun (congrFun logEq ⟨j,hj⟩) i)
        have same (i : Bool × Cube h) : part x (diag x j) i = part y (diag y j) i :=
          congrArg (fun p => p.2.val) (congrFun (congrFun logEq ⟨j,hj⟩) i)
        constructor
        · exact congr (f₁ := step (diag x j)) (f₂ := step (diag y j)) (congrArg step e) (funext full)
        change step (splice j) (fun i => other x (a x) (splice j) i + part y (splice j) i) =
          step (diag x j) (fun i => other x (a x) (diag x j) i + part x (diag x j) i)
        rw [r]
        congr 1
        funext i
        rw [same,e]
    apply sound x y (a x) (g x)
    change accept (splice q)
    rw [(agree q le_rfl).2]
    exact pass x
  apply (Fintype.card_le_of_injective record inj).trans
  simp only [Cube,Bit,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    Fintype.card_bool,← pow_two,← pow_mul]
  exact le_of_eq (by congr 2; ring)

theorem transcript_bits (M N b q h : ℕ) (pos : 0 < M)
    (cap : M ≤ 2^b*(2^N+1)^(4*q*2^h)) :
    Real.logb 2 M ≤ b+4*(q:ℝ)*2^h*Real.logb 2 (2^N+1) := by
  have bound : (M:ℝ) ≤ 2^b*(2^N+1)^(4*q*2^h) := by exact_mod_cast cap
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) bound
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at h
  push_cast at h
  simpa using h

theorem rank_pressure (r h p : ℕ) (b q L : ℝ) (mass : (2:ℝ)^r ≤ L)
    (cap : L ≤ b+q*2^h) (overhead : b+q ≤ 2^p) (guess : 0 ≤ b) : r ≤ h+p := by
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
  rw [pow_add]
  have ge : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left overhead (show (0:ℝ) ≤ 2^h by positivity)]

theorem reference_bit (b : ℤ) (τ a c r t : Bit) :
    b*value (τ+(a+r)+(c+t)) ≤ b*value (τ+a+c)+|b| *value (r+t) := by
  have h : ∀ τ a c r t : Bit, value (τ+(a+r)+(c+t)) = value (τ+a+c) ∧ value (r+t) = 0 ∨
      value (r+t) = 1 ∧ (value (τ+(a+r)+(c+t)) = 1 ∧ value (τ+a+c) = 0 ∨
        value (τ+(a+r)+(c+t)) = 0 ∧ value (τ+a+c) = 1) := by
    unfold Bit value; decide +kernel
  rcases h τ a c r t with ⟨e,f⟩|⟨f,⟨e,g⟩|⟨e,g⟩⟩
  · simp [e,f]
  · simpa [e,f,g] using le_abs_self b
  rw [e,f,g]; linarith [neg_le_abs b]

theorem hierarchy_rank {Path : Type} (yes : ℕ → Prop) (accept : ℕ → Path → Prop)
    (rank : ℕ → Path → ℕ) (B : ℕ) (fast : Set (ℕ → Prop))
    (simulation : (fun m => ∃ p, accept m p ∧ rank m p + B*Nat.clog 2 m ≤ m) ∈ fast)
    (sound : ∀ m p, accept m p → yes m)
    (hierarchy : ∀ L ∈ fast, ¬ ∀ᶠ m in atTop, yes m ↔ L m) :
    ∃ᶠ m in atTop, yes m ∧ ∀ p, accept m p → m < rank m p+B*Nat.clog 2 m := by
  by_contra h
  apply hierarchy _ simulation
  filter_upwards [not_frequently.mp h] with m bad
  constructor
  · intro good
    by_contra! n
    exact bad ⟨good,fun p hp => n p hp⟩
  rintro ⟨p,hp,_⟩
  exact sound _ _ hp

end
end RhoFloor.Track114
