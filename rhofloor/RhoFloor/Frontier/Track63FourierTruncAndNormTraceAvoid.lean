module

public import RhoFloor.RangeAvoidanceDeepFloor
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Rational certificates for signed local gates. The trace proof uses
log-convexity of rational quadratic forms and coordinate tests. -/
@[expose] public section
namespace RhoFloor.Track63
open Finset Matrix
open scoped Classical

def sign (b : Bool) : ℚ := if b then -1 else 1

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

private theorem sign_xor (x y : Bool) : sign (x ^^ y) = sign x * sign y := by
  cases x <;> cases y <;> norm_num [sign]

private theorem sign_and (x y : Bool) :
    sign (x && y) = (1 + sign x + sign y - sign x * sign y) / 2 := by
  cases x <;> cases y <;> norm_num [sign]

theorem andXor_fourTerm_fourier_eq (a b c α β γ : Bool) :
    sign (((a ^^ α) && (b ^^ β)) ^^ c ^^ γ) =
    sign γ / 2 * (sign c + sign α * sign c * sign a + sign β * sign c * sign b -
      sign α * sign β * sign c * sign a * sign b) := by
  simp only [sign_xor, sign_and]
  ring

theorem goldreich4_fourTerm_fourier_eq (a b c d α β γ : Bool) :
    sign (((a ^^ α) && (b ^^ β)) ^^ c ^^ d ^^ γ) =
    sign γ / 2 * (sign c * sign d + sign α * sign c * sign d * sign a +
      sign β * sign c * sign d * sign b - sign α * sign β * sign c * sign d * sign a * sign b) := by
  simp only [sign_xor, sign_and]
  ring

variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

def diagInv (d : L → ℕ) : Matrix L L ℚ := diagonal fun i => (d i : ℚ)⁻¹
private def mass (d : L → ℕ) : Matrix L L ℚ := diagonal fun i => (d i : ℚ)

private theorem cancelDiag (d : L → ℕ) (hd : ∀ i, 1 ≤ d i) :
    mass d * diagInv d = 1 := by
  unfold mass diagInv
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  exact mul_inv_cancel₀ (by exact_mod_cast Nat.ne_of_gt (hd i))

private def Good (T : Matrix L L ℚ) :=
  Tᵀ = T ∧ ∀ x, 0 ≤ x ⬝ᵥ T *ᵥ x

private theorem goodMass (d : L → ℕ) : Good (mass d) := by
  refine ⟨diagonal_transpose _, fun x => ?_⟩
  simp only [mass, dotProduct, mulVec_diagonal]
  exact sum_nonneg fun i _ => by rw [mul_left_comm, ← sq]; positivity

omit [DecidableEq L] [DecidableEq R] in
private theorem goodCongr {T : Matrix L L ℚ} (h : Good T) (B : Matrix L R ℚ) :
    Good (Bᵀ * T * B) := by
  refine ⟨by rw [transpose_mul, transpose_mul, transpose_transpose, h.1, Matrix.mul_assoc],
    fun x => ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]
  exact h.2 _

omit [DecidableEq L] in
private theorem goodCS {T : Matrix L L ℚ} (h : Good T) (x y : L → ℚ) :
    (x ⬝ᵥ T *ᵥ y)^2 ≤ (x ⬝ᵥ T *ᵥ x) * (y ⬝ᵥ T *ᵥ y) := by
  have sym : y ⬝ᵥ T *ᵥ x = x ⬝ᵥ T *ᵥ y := by
    simpa only [h.1] using dotProduct_transpose_mulVec T y x
  have p (t : ℚ) : 0 ≤ (x ⬝ᵥ T *ᵥ x) * (t*t) + (2*(x ⬝ᵥ T *ᵥ y))*t + y ⬝ᵥ T *ᵥ y := by
    have e := h.2 (t • x + y)
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, sym] at e
    linarith
  have e := discrim_le_zero p
  unfold discrim at e
  linarith

private theorem powerGood (A B : Matrix L L ℚ) (hA : Good A)
    (hB : Good (A * B)) (n : ℕ) : Good (A * B^n) := by
  have adj : Bᵀ * A = A * B := by
    simpa only [transpose_mul, hA.1] using hB.1
  induction n using Nat.twoStepInduction with
  | zero => simpa
  | one => simpa
  | more n ih _ =>
    have e : Bᵀ * (A * B^n) * B = A * B^(n+2) := by
      rw [← Matrix.mul_assoc, adj, pow_succ, pow_succ' B n]
      simp only [Matrix.mul_assoc]
    rw [← e]
    exact goodCongr ih B

private theorem logConvex (A B : Matrix L L ℚ) (hA : Good A)
    (hB : Good (A * B)) (z : L → ℚ) (n : ℕ) :
    (z ⬝ᵥ (A * B^(n+1)) *ᵥ z)^2 ≤
      (z ⬝ᵥ (A * B^n) *ᵥ z) * (z ⬝ᵥ (A * B^(n+2)) *ᵥ z) := by
  have h := goodCS (powerGood A B hA hB n) z (B *ᵥ z)
  have e : Bᵀ * A = A * B := by simpa only [transpose_mul, hA.1] using hB.1
  have shift (y) : (B *ᵥ z) ⬝ᵥ y = z ⬝ᵥ Bᵀ *ᵥ y := by
    rw [dotProduct_transpose_mulVec, dotProduct_comm]
  rw [shift, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, e] at h
  simp only [Matrix.mul_assoc, ← pow_succ, ← pow_succ'] at h
  exact h

private theorem grow (f : ℕ → ℚ) (hf : ∀ n, 0 ≤ f n)
    (hl : ∀ n, f (n+1)^2 ≤ f n * f (n+2)) {a : ℚ} (ha : 0 ≤ a)
    (h : a*f 0 ≤ f 1) (q : ℕ) : a^q * f 0 ≤ f q := by
  have step (n) : a * f n ≤ f (n+1) := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rcases (hf n).eq_or_lt with hn | hn
      · have hz : f (n+1) = 0 := by
          have h0 := hl n
          rw [← hn, zero_mul] at h0
          exact sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))
        rw [hz, mul_zero]; exact hf _
      apply le_of_mul_le_mul_left _ hn
      exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_right ih (hf (n+1))] :
        f n * (a * f (n+1)) ≤ f (n+1)^2) (hl n)
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih ha).trans (step q)

private theorem massEval (d : L → ℕ) (x : L → ℚ) (hx : ∀ i, x i ^ 2 = 1) :
    x ⬝ᵥ mass d *ᵥ x = ((∑ i, d i : ℕ) : ℚ) := by
  simp only [mass, dotProduct, mulVec_diagonal, Nat.cast_sum]
  exact sum_congr rfl fun i _ => by rw [mul_left_comm, ← sq, hx, mul_one]

private theorem traceBound (d : L → ℕ) (hd : ∀ i, 1 ≤ d i)
    (M : Matrix L L ℚ) (hm : Good (mass d * M)) (x : L → ℚ) :
    x ⬝ᵥ (mass d * M) *ᵥ x ≤ (x ⬝ᵥ mass d *ᵥ x) * M.trace := by
  let a := x ⬝ᵥ (mass d * M) *ᵥ x
  have step (i : L) : (M *ᵥ x) i * (d i * (M *ᵥ x) i) ≤ a * M i i := by
    have h := goodCS hm (Pi.single i 1) x
    rw [single_dotProduct, one_mul, single_dotProduct, one_mul,
      ← mulVec_mulVec, ← mulVec_mulVec, mass, mulVec_diagonal, mulVec_diagonal,
      mulVec_single, mulVec_mulVec _ (diagonal _) M] at h
    change ((d i : ℚ) * (M *ᵥ x) i)^2 ≤ (d i * (M i i * (1 : ℚ))) * a at h
    apply le_of_mul_le_mul_left _ (show (0 : ℚ) < d i by exact_mod_cast hd i)
    linarith
  have bound : (M *ᵥ x) ⬝ᵥ mass d *ᵥ (M *ᵥ x) ≤ a * M.trace := by
    simp only [dotProduct, mass, mulVec_diagonal, trace, diag_apply, Finset.mul_sum]
    exact sum_le_sum fun i _ => step i
  have ht : 0 ≤ M.trace := by
    apply sum_nonneg
    intro i _
    have h := hm.2 (Pi.single i 1)
    rw [single_dotProduct, one_mul, ← mulVec_mulVec, mass, mulVec_diagonal, mulVec_single] at h
    change 0 ≤ (d i : ℚ) * (M i i * (1 : ℚ)) at h
    rw [mul_one] at h
    exact nonneg_of_mul_nonneg_right h (by exact_mod_cast hd i : (0 : ℚ) < d i)
  have h := (goodCS (goodMass d) x (M *ᵥ x)).trans
    (mul_le_mul_of_nonneg_left bound ((goodMass d).2 x))
  rw [mulVec_mulVec] at h
  rcases (hm.2 x).eq_or_lt with e | e
  · rw [← e]; exact mul_nonneg ((goodMass d).2 x) ht
  apply le_of_mul_le_mul_left _ e
  exact le_trans (le_of_eq (sq _).symm) (h.trans_eq (by unfold a; ring))

private theorem growthBound {f : ℕ → ℚ} (hf : ∀ n, 0 ≤ f n)
    (hl : ∀ n, f (n+1)^2 ≤ f n * f (n+2)) {t : ℚ} {q : ℕ} (hq : 1 ≤ q)
    (last : f q ≤ f 0 * t) : f 1 ^ q ≤ f 0 ^ q * t := by
  rcases (hf 0).eq_or_lt with h | h
  · have e := hl 0
    rw [← h, zero_mul] at e
    have hz := sq_eq_zero_iff.mp (le_antisymm e (sq_nonneg _))
    simp [hz, ← h, Nat.ne_of_gt hq]
  have hy := (grow f hf hl (div_nonneg (hf 1) h.le)
    (div_mul_cancel₀ (f 1) h.ne').le q).trans last
  rw [mul_comm (f 0) t] at hy
  have hh := le_of_mul_le_mul_right hy h
  rw [div_pow, div_le_iff₀ (pow_pos h q), mul_comm] at hh
  exact hh

private theorem normalizedGram (W : Matrix L R ℚ)
    (r : L → ℕ) (c : R → ℕ) (hr : ∀ i, 1 ≤ r i) (hc : ∀ i, 1 ≤ c i) :
    mass r * (diagInv r * W * diagInv c * Wᵀ) =
      (diagInv c * Wᵀ)ᵀ * mass c * (diagInv c * Wᵀ) := by
  have h : (diagInv c)ᵀ * mass c = 1 := by
    simpa only [transpose_mul, mass, diagonal_transpose, transpose_one] using
      congrArg Matrix.transpose (cancelDiag c hc)
  rw [transpose_mul, transpose_transpose, Matrix.mul_assoc W _ (mass c), h,
    Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    cancelDiag r hr, Matrix.one_mul, Matrix.mul_assoc]

theorem degreeNormalized_trace_pureRat_sound {q : ℕ} (hq : 1 ≤ q)
    (W : Matrix L R ℚ) (r : L → ℕ) (c : R → ℕ)
    (hr : ∀ i, 1 ≤ r i) (hc : ∀ i, 1 ≤ c i)
    (x : L → ℚ) (y : R → ℚ) (hx : ∀ i, x i ^ 2 = 1) (hy : ∀ i, y i ^ 2 = 1) :
    (∑ i, ∑ j, x i * W i j * y j)^(2*q) ≤
      ((∑ i, r i : ℕ) : ℚ)^q * ((∑ j, c j : ℕ) : ℚ)^q *
        trace ((diagInv r * W * diagInv c * Wᵀ)^q) := by
  let B := diagInv c * Wᵀ
  let M := diagInv r * W * diagInv c * Wᵀ
  have hg : Good (mass r * M) := by
    rw [normalizedGram W r c hr hc]
    exact goodCongr (goodMass c) B
  let f := fun n : ℕ => x ⬝ᵥ (mass r * M^n) *ᵥ x
  have f0 : f 0 = ((∑ i, r i : ℕ) : ℚ) := by simp [f, massEval r x hx]
  have f1 : f 1 = (B *ᵥ x) ⬝ᵥ mass c *ᵥ (B *ᵥ x) := by
    unfold f M
    rw [pow_one, normalizedGram W r c hr hc, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_transpose_mulVec, dotProduct_comm]
  have eq : ∑ i, ∑ j, x i * W i j * y j = y ⬝ᵥ mass c *ᵥ (B *ᵥ x) := by
    unfold B
    rw [mulVec_mulVec, ← Matrix.mul_assoc, cancelDiag c hc, Matrix.one_mul,
      dotProduct_transpose_mulVec]
    simp only [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hs := goodCS (goodMass c) y (B *ᵥ x)
  rw [← eq, massEval c y hy, ← f1] at hs
  have hq' := powerGood _ _ (goodMass r) hg q
  have fin : f q ≤ f 0 * trace (M^q) := by
    rw [f0, ← massEval r x hx]
    exact traceBound _ hr _ hq' x
  have bound := growthBound (f := f) (fun n => (powerGood _ _ (goodMass r) hg n).2 x)
    (logConvex _ _ (goodMass r) hg x) hq fin
  rw [f0] at bound
  rw [pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) hs q).trans ?_
  rw [mul_pow, mul_comm _ (f 1 ^ q), mul_assoc, mul_comm _ (trace _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right bound (by positivity)

/-- Completion count for an even set partition with n positions left,
a odd blocks and b positive even blocks. Start a block, or append the
next position to one of the a or b existing blocks. -/
def evenParts : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => if a = 0 then 1 else 0
  | n+1, a, b => evenParts n (a+1) b + a * evenParts n (a-1) (b+1) +
      b * evenParts n (a+1) (b-1)

private def pairings : ℕ → ℕ → ℕ
  | 0, a => if a = 0 then 1 else 0
  | n+1, a => pairings n (a+1) + a * pairings n (a-1)

private theorem pairs_le (n a b : ℕ) : pairings n a ≤ evenParts n a b := by
  induction n generalizing a b with
  | zero => simp [pairings, evenParts]
  | succ n ih =>
    rw [pairings, evenParts]
    exact le_add_right (Nat.add_le_add (ih _ _) (Nat.mul_le_mul_left _ (ih _ _)))

variable {E Ω : Type} [Fintype E] [Fintype Ω]

def average (f : Ω → ℚ) : ℚ := (∑ i, f i) / Fintype.card Ω

def IndependentSigns (σ : Ω → E → ℚ) (k : ℕ) : Prop :=
  (∀ ω e, σ ω e ^ 2 = 1) ∧
    ∀ S : Finset E, S.Nonempty → S.card ≤ k → average (fun ω => ∏ e ∈ S, σ ω e) = 0

def degree (l : E → L) (i : L) := #{e | l e = i}

def signed (l : E → L) (r : E → R) (s : E → ℚ) : Matrix L R ℚ :=
  of fun i j => ∑ e with l e = i, if r e = j then s e else 0

omit [Fintype L] [Fintype R] in
theorem signed_flip (l : E → L) (r : E → R) (s : E → ℚ) :
    (signed l r s)ᵀ = signed r l s := by
  ext i j
  simp only [transpose_apply, signed, of_apply, sum_filter]
  exact sum_congr rfl fun e _ => by split_ifs <;> rfl

private theorem stepEval (l : E → L) (r : E → R) (s : E → ℚ) (z : R → ℚ) (i : L) :
    ((diagInv (degree l) * signed l r s) *ᵥ z) i =
      (∑ e with l e = i, s e * z (r e)) / degree l i := by
  rw [← mulVec_mulVec, diagInv, mulVec_diagonal, div_eq_inv_mul]
  congr 1
  simp only [mulVec, dotProduct, signed, of_apply, Finset.sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

private def budget (D n a : ℕ) : ℚ := pairings n a / (D : ℚ)^((n+a)/2)

private theorem budget_step {D k : ℕ} (hD : 1 ≤ D) (h : D ≤ k) (n a : ℕ) :
    ((k : ℚ) * budget D n (a+1) + a * budget D n (a-1)) / k ≤ budget D (n+1) a := by
  have hk : (0 : ℚ) < k := by exact_mod_cast hD.trans h
  have eq : n+(a+1) = n+1+a := by omega
  unfold budget
  rw [pairings, Nat.cast_add, Nat.cast_mul, add_div, mul_div_cancel_left₀ _ hk.ne',
    eq, add_div]
  apply add_le_add le_rfl
  by_cases ha : a = 0
  · simp [ha]
  rw [show (n+1+a)/2 = (n+(a-1))/2+1 by omega, pow_succ,
    ← mul_div_assoc, div_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity))

/-- Expose one edge. Only labels of odd current multiplicity need to be
remembered. The remaining labels cost at most the whole row degree. -/
private theorem nextBound [Nonempty Ω] {D n k : ℕ} (σ : Ω → E → ℚ)
    (ind : IndependentSigns σ k) (l : E → L) (r : E → R)
    (hD : 1 ≤ D) (hl : ∀ i, D ≤ degree l i) (z : Ω → R → ℚ)
    (recB : ∀ (S : Finset E), n + S.card ≤ k → ∀ j,
      average (fun ω => (∏ e ∈ S, σ ω e) * z ω j) ≤ budget D n S.card)
    (S : Finset E) (hs : n+1+S.card ≤ k) (i : L) :
    average (fun ω => (∏ e ∈ S, σ ω e) *
      ((diagInv (degree l) * signed l r (σ ω)) *ᵥ z ω) i) ≤ budget D (n+1) S.card := by
  let T := univ.filter (fun e => l e = i)
  let f := fun e => average (fun ω => (∏ j ∈ S, σ ω j) * σ ω e * z ω (r e))
  have e : average (fun ω => (∏ e ∈ S, σ ω e) *
      ((diagInv (degree l) * signed l r (σ ω)) *ᵥ z ω) i) =
      (∑ e ∈ T, f e) / degree l i := by
    simp only [stepEval, average, f, ← mul_div_assoc, Finset.mul_sum, ← mul_assoc,
      ← sum_div, div_div]
    rw [sum_comm, mul_comm (degree l i : ℚ)]
  rw [e]
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity))
    (budget_step hD (hl i) n S.card)
  let b := budget D n (S.card+1)
  let c := budget D n (S.card-1)
  have hb : 0 ≤ b := by unfold b budget; positivity
  have hc : 0 ≤ c := by unfold c budget; positivity
  have step (e : E) : f e ≤ b + (if e ∈ S then c else 0) := by
    by_cases he : e ∈ S
    · rw [ite_eq_left he]
      refine le_add_of_nonneg_of_le hb ?_
      have h := recB (S.erase e) (by rw [card_erase_of_mem he]; omega) (r e)
      have eq (ω) : (∏ j ∈ S, σ ω j) * σ ω e = ∏ j ∈ S.erase e, σ ω j := by
        rw [← prod_erase_mul _ _ he, mul_assoc, ← sq, ind.1, mul_one]
      simp only [f, eq, c, ← card_erase_of_mem he]
      exact h
    · rw [ite_eq_right he, add_zero]
      have h := recB (insert e S) (by rw [card_insert_of_notMem he]; omega) (r e)
      simp only [card_insert_of_notMem he, prod_insert he, mul_comm (σ _ e)] at h
      exact h
  refine (sum_le_sum fun e _ => step e).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (fun e he => (mem_filter.mp he).2))) hc)

private theorem walkBound [Nonempty Ω] {D k : ℕ} (σ : Ω → E → ℚ)
    (ind : IndependentSigns σ k) (l : E → L) (r : E → R)
    (hD : 1 ≤ D) (hl : ∀ i, D ≤ degree l i) (hr : ∀ j, D ≤ degree r j)
    (z : L → ℚ) (hz : ∀ i, z i ≤ 1) (q : ℕ)
    (S : Finset E) (hs : 2*q+S.card ≤ k) (i : L) :
    average (fun ω => (∏ e ∈ S, σ ω e) *
      (((diagInv (degree l) * signed l r (σ ω)) *
        (diagInv (degree r) * signed r l (σ ω)))^q *ᵥ z) i) ≤ budget D (2*q) S.card := by
  induction q generalizing S i with
  | zero =>
    simp only [pow_zero, one_mulVec, zero_add, mul_zero] at hs ⊢
    rcases S.eq_empty_or_nonempty with he | he
    · subst S; simpa [average, budget, pairings, mul_div_cancel_left₀] using hz i
    · have e := ind.2 S he hs
      simp only [average, ← Finset.sum_mul, mul_div_right_comm _ (z i)] at e ⊢
      rw [e, zero_mul]
      unfold budget; positivity
  | succ q ih =>
    rw [Nat.mul_succ] at hs ⊢
    let A := fun ω => diagInv (degree l) * signed l r (σ ω)
    let B := fun ω => diagInv (degree r) * signed r l (σ ω)
    let v := fun ω => (A ω * B ω)^q *ᵥ z
    have first := nextBound (n := 2*q) σ ind r l hD hr v ih
    have second := nextBound (n := 2*q+1) σ ind l r hD hl (fun ω => B ω *ᵥ v ω) first S hs i
    simp only [v, A, B, mulVec_mulVec, ← Matrix.mul_assoc] at second
    simpa only [pow_succ', ← Matrix.mul_assoc] using second

private theorem leftTrace [Nonempty Ω] {D q : ℕ} (σ : Ω → E → ℚ)
    (ind : IndependentSigns σ (2*q)) (l : E → L) (r : E → R)
    (hD : 1 ≤ D) (hl : ∀ i, D ≤ degree l i) (hr : ∀ j, D ≤ degree r j) :
    average (fun ω => trace (((diagInv (degree l) * signed l r (σ ω)) *
      (diagInv (degree r) * signed r l (σ ω)))^q)) ≤
      evenParts (2*q) 0 0 * (Fintype.card L : ℚ) / D^q := by
  let M := fun ω => ((diagInv (degree l) * signed l r (σ ω)) *
      (diagInv (degree r) * signed r l (σ ω)))^q
  have step (i : L) : average (fun ω => M ω i i) ≤ budget D (2*q) 0 := by
    have h := walkBound σ ind l r hD hl hr (Pi.single i 1)
      (by intro j; simp [Pi.single_apply]; split <;> norm_num) q ∅ (by simp) i
    simpa only [prod_empty, one_mul, card_empty, mulVec_single, MulOpposite.op_one,
      one_smul, col_apply] using h
  change average (fun ω => ∑ i, M ω i i) ≤ _
  have e : average (fun ω => ∑ i, M ω i i) = ∑ i, average (fun ω => M ω i i) := by
    simp only [average, ← sum_div]
    rw [sum_comm]
  rw [e]
  refine (sum_le_sum (fun i _ => step i)).trans ?_
  simp only [sum_const, card_univ, nsmul_eq_mul, budget, add_zero, Nat.mul_div_cancel_left
    _ (by decide : 0 < 2), ← mul_div_assoc]
  rw [mul_comm]
  gcongr
  exact pairs_le _ _ _

private theorem flipTrace (A : Matrix L R ℚ) (B : Matrix R L ℚ) {q : ℕ} (hq : 1 ≤ q) :
    trace ((A*B)^q) = trace ((B*A)^q) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_pow_mul, trace_mul_cycle, pow_succ']

theorem asymmetric_rect_normTrace_exp_le [Nonempty Ω] {DL DR q : ℕ}
    (hq : 1 ≤ q) (σ : Ω → E → ℚ) (ind : IndependentSigns σ (2*q))
    (l : E → L) (r : E → R)
    (hdl : 1 ≤ DL) (hdr : 1 ≤ DR)
    (hl : ∀ i, DL ≤ degree l i) (hr : ∀ j, DR ≤ degree r j) :
    average (fun ω => trace ((diagInv (degree l) * signed l r (σ ω) *
      diagInv (degree r) * (signed l r (σ ω))ᵀ)^q)) ≤
      (evenParts (2*q) 0 0 : ℚ) * (min (Fintype.card L) (Fintype.card R) : ℕ) /
        ((min DL DR : ℕ) : ℚ)^q := by
  have hD := le_min hdl hdr
  have a := fun i => (min_le_left DL DR).trans (hl i)
  have b := fun j => (min_le_right DL DR).trans (hr j)
  simp only [signed_flip, Matrix.mul_assoc (diagInv (degree l) * _) (diagInv (degree r))]
  rcases le_total (Fintype.card L) (Fintype.card R) with h | h
  · rw [min_eq_left h]
    exact leftTrace σ ind l r hD a b
  · rw [min_eq_right h]
    simp_rw [flipTrace _ _ hq (L := L)]
    exact leftTrace σ ind r l hD b a

variable {m N d q : ℕ}

def Core (v : Fin 3 → E → Fin m) (d : ℕ) (S : Finset E) : Prop :=
  ∀ t, ∀ e ∈ S, d ≤ #{j ∈ S | v t j = v t e}

private def live (v : Fin 3 → E → Fin m) (S : Finset E) :=
  univ.filter fun p : Fin 3 × Fin m => ∃ e ∈ S, v p.1 e = p.2

omit [Fintype E] in
private theorem peel (v : Fin 3 → E → Fin m) (d : ℕ) (S : Finset E) :
    ∃ T ⊆ S, Core v d T ∧ S.card ≤ T.card + (live v S).card * (d-1) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ok : Core v d S
    · exact ⟨S, Subset.rfl, ok, Nat.le_add_right ..⟩
    unfold Core at ok
    push Not at ok
    obtain ⟨t,e,he,low⟩ := ok
    let A := S.filter fun j => v t j = v t e
    let B := S.filter fun j => ¬v t j = v t e
    have size : A.card + B.card = S.card := card_filter_add_card_filter_not ..
    have small : A.card < d := low
    have hB : B ⊂ S := ⟨filter_subset _ _, fun h => (mem_filter.mp (h he)).2 rfl⟩
    have lt : (live v B).card < (live v S).card := by
      apply card_lt_card
      constructor
      · intro p hp
        obtain ⟨i,hi,eq⟩ := (mem_filter.mp hp).2
        exact mem_filter.mpr ⟨mem_univ _, i, hB.1 hi, eq⟩
      · intro sub
        have mem : (t,v t e) ∈ live v S := mem_filter.mpr ⟨mem_univ _, e, he, rfl⟩
        obtain ⟨i,hi,eq⟩ := (mem_filter.mp (sub mem)).2
        exact (mem_filter.mp hi).2 eq
    obtain ⟨T, hT, core, cost⟩ := ih B hB
    refine ⟨T, hT.trans hB.1, core, ?_⟩
    have bill := Nat.mul_le_mul_right (d-1) lt
    rw [Nat.succ_mul] at bill
    omega

theorem kCore_peeling_edgeLoss_le (v : Fin 3 → E → Fin m) (_hd : 1 ≤ d)
    (budgetN : 3*m*(d-1) < Fintype.card E) :
    ∃ S : Finset E, S.Nonempty ∧ Core v d S ∧
      Fintype.card E - S.card ≤ 3*m*(d-1) := by
  obtain ⟨S,_,h,cost⟩ := peel v d univ
  have hsize : (live v univ).card ≤ 3*m := by
    simpa using card_le_univ (live v univ)
  rw [card_univ] at cost
  have := Nat.mul_le_mul_right (d-1) hsize
  exact ⟨S, card_pos.mp (by omega), h, by omega⟩

omit [Fintype L] [Fintype R] in
theorem greedy_bipartite_matchingColor_le (l : E → L) (r : E → R)
    (hd : 2 ≤ d) (hl : ∀ i, degree l i < d) (hr : ∀ j, degree r j < d) :
    ∃ color : E → Fin (2*d-3), ∀ e f, color e = color f →
      l e = l f ∨ r e = r f → e = f := by
  classical
  have : Nonempty (Fin (2*d-3)) := ⟨⟨0, by omega⟩⟩
  suffices ∀ S : Finset E, ∃ c : E → Fin (2*d-3), ∀ e ∈ S, ∀ f ∈ S,
      c e = c f → l e = l f ∨ r e = r f → e = f by
    simpa using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary _, by simp⟩
  | @insert e S he ih =>
    obtain ⟨c,hc⟩ := ih
    let A := S.filter fun j => l j = l e
    let B := S.filter fun j => r j = r e
    have bound {X : Type} [DecidableEq X] (f : E → X) (hf : degree f (f e) < d) :
        #{j ∈ S | f j = f e} ≤ d-2 := by
      have h : #{j ∈ S | f j = f e} < degree f (f e) := by
        apply card_lt_card
        refine ⟨filter_subset_filter _ (subset_univ _), ?_⟩
        exact fun sub => he (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ e,rfl⟩))).1
      omega
    have size : ((A ∪ B).image c).card < (univ : Finset (Fin (2*d-3))).card := by
      rw [card_univ, Fintype.card_fin]
      have ha : A.card ≤ d-2 := bound l (hl _)
      have hb : B.card ≤ d-2 := bound r (hr _)
      exact card_image_le.trans_lt ((card_union_le A B).trans_lt (by omega))
    obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card size
    have diff (f) (hf : f ∈ S) (eq : l f = l e ∨ r f = r e) : c f ≠ k := fun h =>
      hk (mem_image.mpr ⟨f, by simpa [A,B,hf] using eq, h⟩)
    refine ⟨Function.update c e k, ?_⟩
    intro i hi j hj
    simp only [mem_insert] at hi hj
    rcases hi with rfl | hi <;> rcases hj with rfl | hj
    · simp
    · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hj he)]
      exact fun eq h => (diff _ hj (h.imp Eq.symm Eq.symm) eq.symm).elim
    · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hi he)]
      exact fun eq h => (diff _ hi h eq).elim
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi he),
        Function.update_of_ne (ne_of_mem_of_not_mem hj he)]
      exact hc _ hi _ hj

/-- The pointwise Fourier test is independent of how the first three
terms were bounded. It applies to either four-term expansion. -/
theorem fourTerm_avoids {X : Type} (G : X → E → Bool) (y : E → Bool)
    (T₁ T₂ T₃ T₄ : X → ℚ)
    (expand : ∀ x, ∑ e, sign (y e) * sign (G x e) = T₁ x + T₂ x + T₃ x + T₄ x)
    (tail : ∀ x, |T₄ x| ≤ (Fintype.card E : ℚ)/2)
    (small : ∀ x, |T₁ x| + |T₂ x| + |T₃ x| < (Fintype.card E : ℚ)/2) :
    y ∉ Set.range G := by
  rintro ⟨x,rfl⟩
  have h := expand x
  simp only [← sq, sign_sq, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  linarith [small x, tail x, le_abs_self (T₁ x), le_abs_self (T₂ x),
    le_abs_self (T₃ x), le_abs_self (T₄ x)]

private theorem sumDeg (l : E → L) : (∑ i, degree l i) = Fintype.card E := by
  simpa [degree] using sum_fiberwise univ l (fun _ => (1 : ℕ))

private theorem signedForm (l : E → L) (r : E → R) (s : E → ℚ)
    (x : L → ℚ) (y : R → ℚ) :
    ∑ i, ∑ j, x i * signed l r s i j * y j = ∑ e, s e * x (l e) * y (r e) := by
  rw [← sum_fiberwise univ l (fun e => s e * x (l e) * y (r e))]
  refine sum_congr rfl fun i _ => ?_
  simp only [signed, of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  simp [mul_ite, (mem_filter.mp he).2, mul_comm]

/-- Score on the active vertices. Isolated vertices never enter the inverse degrees. -/
noncomputable def score (l : E → L) (r : E → R) (q : ℕ) (s : E → ℚ) :=
  let a := Set.rangeFactorization l
  let b := Set.rangeFactorization r
  let W := signed a b s
  trace ((diagInv (degree a) * W * diagInv (degree b) * Wᵀ)^q)

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
def SmallForm (l : E → L) (r : E → R) (s : E → ℚ) :=
  ∀ x : L → ℚ, ∀ y : R → ℚ, (∀ i, x i ^ 2 = 1) → (∀ j, y j ^ 2 = 1) →
    3 * |∑ e, s e * x (l e) * y (r e)| < (Fintype.card E : ℚ)

omit [Fintype L] in
private theorem activeDegree (l : E → L) (hl : ∀ e, d ≤ degree l (l e)) :
    ∀ i, d ≤ degree (Set.rangeFactorization l) i := by
  rintro ⟨_,e,rfl⟩
  exact (hl e).trans (card_le_card fun j hj =>
    mem_filter.mpr ⟨mem_univ _, Subtype.ext (mem_filter.mp hj).2⟩)

omit [Fintype L] in
private theorem activePos (l : E → L) : ∀ i, 1 ≤ degree (Set.rangeFactorization l) i :=
  activeDegree l fun e => card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

omit [Fintype L] [Fintype R] in
private theorem scoreBound (l : E → L) (r : E → R) (s : E → ℚ)
    (hq : 1 ≤ q) (x : L → ℚ) (y : R → ℚ) (hx : ∀ i, x i ^ 2 = 1) (hy : ∀ i, y i ^ 2 = 1) :
    (∑ e, s e * x (l e) * y (r e))^(2*q) ≤
      (Fintype.card E : ℚ)^(2*q) * score l r q s := by
  let a := Set.rangeFactorization l
  let b := Set.rangeFactorization r
  have h := degreeNormalized_trace_pureRat_sound hq (signed a b s)
    (degree a) (degree b) (activePos l) (activePos r)
    (fun i => x i.val) (fun j => y j.val) (fun i => hx _) (fun j => hy _)
  rw [signedForm, sumDeg, sumDeg, ← pow_add, ← two_mul] at h
  exact h

omit [Fintype L] [Fintype R] in
theorem scoreCertificate [Nonempty E] (l : E → L) (r : E → R) (s : E → ℚ)
    (hq : 1 ≤ q) :
    0 ≤ score l r q s ∧ ((3 : ℚ)^(2*q) * score l r q s < 1 → SmallForm l r s) := by
  constructor
  · have h := scoreBound l r s hq (fun _ => 1) (fun _ => 1) (by simp) (by simp)
    exact nonneg_of_mul_nonneg_right (((even_two_mul q).pow_nonneg _).trans h) (by positivity)
  intro hs x y hx hy
  have h := scoreBound l r s hq x y hx hy
  by_contra! hh
  have e := pow_le_pow_left₀ (by positivity) hh (2*q)
  rw [mul_pow, (even_two_mul q).pow_abs] at e
  have bad := e.trans (mul_le_mul_of_nonneg_left h (by positivity))
  rw [mul_left_comm] at bad
  exact (mul_lt_mul_of_pos_left hs (show (0 : ℚ) < (Fintype.card E : ℚ)^(2*q) by
    positivity)).not_ge (by simpa using bad)

omit [Fintype L] in
theorem scoreAverage [Nonempty Ω] (l : E → L) (r : E → R)
    (σ : Ω → E → ℚ) (ind : IndependentSigns σ (2*q)) (hq : 1 ≤ q)
    (hd : 1 ≤ d) (hl : ∀ e, d ≤ degree l (l e)) (hr : ∀ e, d ≤ degree r (r e)) :
    average (fun ω => score l r q (σ ω)) ≤
      (evenParts (2*q) 0 0 : ℚ) * Fintype.card R / (d : ℚ)^q := by
  have h := asymmetric_rect_normTrace_exp_le hq σ ind _ _ hd hd
    (activeDegree l hl) (activeDegree r hr)
  rw [min_self] at h
  refine h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (by positivity)) (by positivity))
  exact (min_le_right _ _).trans (Fintype.card_le_of_injective _
    (Subtype.val_injective : Function.Injective (@Subtype.val R (· ∈ Set.range r))))

/-- A full cube is always available. The extraction below also works
with a much smaller sampler with the same character cancellations. -/
theorem cubeIndependent (E : Type) [Fintype E] [DecidableEq E] (k : ℕ) :
    IndependentSigns (fun (ω : E → Bool) e => sign (ω e)) k := by
  classical
  refine ⟨fun _ _ => sign_sq _, ?_⟩
  intro S hs _
  obtain ⟨i, hi⟩ := hs
  let flip := fun ω : E → Bool => Function.update ω i (!(ω i))
  have inv : Function.Involutive flip := by
    intro ω
    simp [flip]
  let f := fun ω : E → Bool => ∏ j ∈ S, sign (ω j)
  have neg (ω) : f (flip ω) = -f ω := by
    unfold f
    rw [← prod_erase_mul _ _ hi, ← prod_erase_mul S (fun j => sign (ω j)) hi]
    have e : ∏ j ∈ S.erase i, sign (flip ω j) = ∏ j ∈ S.erase i, sign (ω j) :=
      prod_congr rfl fun j hj => by rw [show flip ω j = ω j from
        Function.update_of_ne (mem_erase.mp hj).1 _ _]
    rw [e]
    cases hi : ω i <;> simp [flip, sign, hi]
  have e := Equiv.sum_comp (inv.toPerm) f
  change ∑ ω, f (flip ω) = ∑ ω, f ω at e
  simp only [neg, sum_neg_distrib] at e
  exact div_eq_zero_iff.mpr (.inl (show ∑ ω, f ω = 0 by linarith))

omit [Fintype E] in
theorem independent_restrict_sign (σ : Ω → E → ℚ) (ind : IndependentSigns σ q)
    (S : Finset E) (a : E → Bool) :
    IndependentSigns (fun ω (e : S) => σ ω e * sign (a e)) q := by
  classical
  refine ⟨fun ω e => by rw [mul_pow, ind.1, sign_sq, mul_one], ?_⟩
  intro T ht hq
  have he := ind.2 (T.image Subtype.val) (ht.image _) (card_image_le.trans hq)
  simp only [prod_image (Subtype.val_injective.injOn), average] at he
  simp only [average, prod_mul_distrib, ← Finset.sum_mul, mul_div_right_comm, he, zero_mul]

private theorem markovThree [Nonempty Ω] {K : ℚ} (hK : 0 < K) (a b c : Ω → ℚ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i)
    (cost : K^(2*q) * (average a + average b + average c) < 1) :
    ∃ i, K^(2*q) * a i < 1 ∧ K^(2*q) * b i < 1 ∧
      K^(2*q) * c i < 1 := by
  suffices ∃ i, K^(2*q) * (a i + b i + c i) < 1 by
    obtain ⟨i,hi⟩ := this
    refine ⟨i, ?_, ?_, ?_⟩ <;>
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith [ha i, hb i, hc i])
        (by positivity)) hi
  by_contra! hf
  have h := sum_le_sum (s := univ) (fun i _ => hf i)
  simp only [← Finset.mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_one] at h
  unfold average at cost
  rw [← add_div, ← add_div, ← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at cost
  exact cost.not_ge h

structure AndXorGen (m N : ℕ) where
  v : Fin 3 → Fin N → Fin m
  α : Fin N → Bool
  β : Fin N → Bool
  γ : Fin N → Bool

def AndXorGen.eval (G : AndXorGen m N) (x : Fin m → Bool) (i : Fin N) :=
  ((x (G.v 1 i) ^^ G.α i) && (x (G.v 2 i) ^^ G.β i)) ^^ x (G.v 0 i) ^^ G.γ i

def AndXorGen.Avoids (G : AndXorGen m N) (y : Fin N → Bool) := y ∉ Set.range G.eval

def AndXorGen.target (G : AndXorGen m N) (σ : Fin N → Bool) := fun i => σ i ^^ G.γ i

def masked (S : Finset (Fin N)) (σ a : Fin N → Bool) : S → ℚ :=
  fun i => sign (σ i) * sign (a i)

/-- The witness records the actual three rational scores on the core. -/
noncomputable def TraceTests (G : AndXorGen m N) (S : Finset (Fin N)) (q : ℕ)
    (σ : Fin N → Bool) :=
  let v := fun t (i : S) => G.v t i
  let K := (3 : ℚ)^(2*q)
  K * score (v 0) (fun _ => ()) q (masked S σ (fun _ => false)) < 1 ∧
  K * score (v 0) (v 1) q (masked S σ G.α) < 1 ∧
  K * score (v 0) (v 2) q (masked S σ G.β) < 1

private theorem coreDegree (v : Fin 3 → Fin N → Fin m) {S : Finset (Fin N)}
    (h : Core v d S) (t : Fin 3) (i : S) :
    d ≤ degree (fun j : S => v t j) (v t i) := by
  refine (h t i i.property).trans ?_
  unfold degree
  apply card_le_card_of_injOn (fun j => if hj : j ∈ S then (⟨j,hj⟩ : S) else i)
  · intro j hj
    obtain ⟨hj,hij⟩ := mem_filter.mp hj
    simp [hj, hij]
  intro j hj k hk eq
  simp [(mem_filter.mp hj).1,(mem_filter.mp hk).1] at eq
  exact eq

private theorem selectTests [Nonempty Ω] (G : AndXorGen m N)
    (σ : Ω → Fin N → Bool) (ind : IndependentSigns (fun ω i => sign (σ ω i)) (2*q))
    (S : Finset (Fin N)) (hs : S.Nonempty) (core : Core G.v d S)
    (hd : 1 ≤ d) (hq : 1 ≤ q)
    (cost : (3 : ℚ)^(2*q) * evenParts (2*q) 0 0 * (1 + 2*(m : ℚ)) < (d : ℚ)^q) :
    ∃ ω, TraceTests G S q (σ ω) := by
  have : Nonempty S := hs.to_subtype
  let v := fun t (i : S) => G.v t i
  let u := fun _ : S => ()
  let a := fun ω => score (v 0) u q (masked S (σ ω) (fun _ => false))
  let b := fun ω => score (v 0) (v 1) q (masked S (σ ω) G.α)
  let c := fun ω => score (v 0) (v 2) q (masked S (σ ω) G.β)
  refine markovThree (K := 3) (q := q) (by norm_num) a b c
    (fun _ => (scoreCertificate _ _ _ hq).1)
    (fun _ => (scoreCertificate _ _ _ hq).1)
    (fun _ => (scoreCertificate _ _ _ hq).1) ?_
  have h := coreDegree _ core
  have hu (i) : d ≤ degree u (u i) :=
    (h 0 i).trans (card_le_card fun j _ => mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have hi := independent_restrict_sign _ ind S
  have ha := scoreAverage (v 0) u _ (hi fun _ => false) hq hd (h 0) hu
  have hb := scoreAverage (v 0) (v 1) _ (hi G.α) hq hd (h 0) (h 1)
  have hc := scoreAverage (v 0) (v 2) _ (hi G.β) hq hd (h 0) (h 2)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha hb) hc)
    (by positivity)) ?_
  rw [Fintype.card_unit, Fintype.card_fin, Nat.cast_one, ← add_div, ← add_div,
    ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  linarith

private theorem gateLower (a b c α β γ σ : Bool)
    (h : (((a ^^ α) && (b ^^ β)) ^^ c ^^ γ) = (σ ^^ γ)) :
    1 ≤ sign σ * sign false * sign c * 1 +
      sign σ * sign α * sign c * sign a + sign σ * sign β * sign c * sign b := by
  have e := congrArg sign h
  rw [sign_xor, sign_xor σ γ] at e
  have nz : sign γ ≠ 0 := by cases γ <;> norm_num [sign]
  have f := mul_right_cancel₀ nz e
  rw [← f]
  cases a <;> cases b <;> cases c <;> cases α <;> cases β <;> norm_num [sign]

theorem andXor_traceTests_sound (G : AndXorGen m N) {S : Finset (Fin N)}
    (hs : S.Nonempty) (hq : 1 ≤ q) (σ : Fin N → Bool) (tests : TraceTests G S q σ) :
    G.Avoids (G.target σ) := by
  have : Nonempty S := hs.to_subtype
  rintro ⟨x,hx⟩
  let v := fun t (i : S) => G.v t i
  let z := fun j => sign (x j)
  have hz := fun j => sign_sq (x j)
  have h1 := (scoreCertificate (v 0) (fun _ => ()) (masked S σ (fun _ => false)) hq).2
    tests.1 z (fun _ => 1) hz (by simp)
  have h2 := (scoreCertificate (v 0) (v 1) (masked S σ G.α) hq).2 tests.2.1 z z hz hz
  have h3 := (scoreCertificate (v 0) (v 2) (masked S σ G.β) hq).2 tests.2.2 z z hz hz
  have h := sum_le_sum (s := univ) fun (i : S) _ =>
    gateLower (x (v 1 i)) (x (v 2 i)) (x (v 0 i)) (G.α i) (G.β i)
      (G.γ i) (σ i) (congrFun hx i)
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  simp only [masked, z, mul_one] at h1 h2 h3
  have small (a : ℚ) (ha : 3 * |a| < (Fintype.card S : ℚ)) :
      3*a < (Fintype.card S : ℚ) := by linarith [le_abs_self a]
  linarith only [small _ h1, small _ h2, small _ h3,h]

/-- Polynomial-size independent sign families may be substituted directly.
The conclusion retains the seed, the nonempty core, its loss, and all tests. -/
theorem andXor_polyTime_mPow1PlusInvQ_avoid [Nonempty Ω] (G : AndXorGen m N)
    (σ : Ω → Fin N → Bool) (ind : IndependentSigns (fun ω i => sign (σ ω i)) (2*q))
    (hm : 3 ≤ m) (hq : 2 ≤ q) (hd : 1 ≤ d) (hN : 12*m*d ≤ N)
    (scale : (3 : ℚ)^(2*q) * evenParts (2*q) 0 0 * (3*(m : ℚ)) ≤ (d : ℚ)^q) :
    ∃ S : Finset (Fin N), ∃ ω : Ω, ∃ y, S.Nonempty ∧ Core G.v d S ∧
      N - S.card ≤ 3*m*(d-1) ∧ TraceTests G S q (σ ω) ∧
      y = G.target (σ ω) ∧ G.Avoids y := by
  have budgetN : 3*m*(d-1) < Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
      ((Nat.mul_le_mul_right d (by omega : 3*m ≤ 12*m)).trans hN)
  obtain ⟨S,hs,hc,loss⟩ := kCore_peeling_edgeLoss_le G.v hd budgetN
  rw [Fintype.card_fin] at loss
  have cost : (3 : ℚ)^(2*q) * evenParts (2*q) 0 0 * (1 + 2*(m : ℚ)) < (d : ℚ)^q := by
    by_cases h : evenParts (2*q) 0 0 = 0
    · rw [h, Nat.cast_zero, mul_zero, zero_mul]; positivity
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (by
      have : (3 : ℚ) ≤ m := by exact_mod_cast hm
      linarith) (by positivity)) scale
  obtain ⟨ω,hω⟩ := selectTests G σ ind S hs hc hd (by omega : 1 ≤ q) cost
  exact ⟨S,ω,_,hs,hc,loss,hω,rfl,andXor_traceTests_sound G hs (by omega) _ hω⟩

/-- Unconditional existence with the same, independently verifiable
rational tests. The full cube here makes no efficiency claim. -/
theorem andXor_certified_exists (G : AndXorGen m N)
    (hm : 3 ≤ m) (hq : 2 ≤ q) (hd : 1 ≤ d) (hN : 12*m*d ≤ N)
    (scale : (3 : ℚ)^(2*q) * evenParts (2*q) 0 0 * (3*(m : ℚ)) ≤ (d : ℚ)^q) :
    ∃ S : Finset (Fin N), ∃ σ, S.Nonempty ∧ Core G.v d S ∧ N - S.card ≤ 3*m*(d-1) ∧
      TraceTests G S q σ ∧ G.Avoids (G.target σ) := by
  obtain ⟨S,σ,_,hs,hc,loss,h,rfl,hy⟩ :=
    andXor_polyTime_mPow1PlusInvQ_avoid G id (cubeIndependent _ _) hm hq hd hN scale
  exact ⟨S,σ,hs,hc,loss,h,hy⟩


/-- The paired linear term can also be used with arbitrary coincidences
among the four input indices. -/
def goldreich4 (G : AndXorGen m N) (u : Fin N → Fin m)
    (x : Fin m → Bool) (i : Fin N) :=
  ((x (G.v 1 i) ^^ G.α i) && (x (G.v 2 i) ^^ G.β i)) ^^
    x (G.v 0 i) ^^ x (u i) ^^ G.γ i

def pairVertex (G : AndXorGen m N) (u : Fin N → Fin m) (i : Fin N) :=
  (G.v 0 i, u i)

noncomputable def PairTests (G : AndXorGen m N) (u : Fin N → Fin m)
    (q : ℕ) (σ : Fin N → Bool) :=
  let p := pairVertex G u
  let K := (3 : ℚ)^(2*q)
  K * score (G.v 0) u q (fun i => sign (σ i)) < 1 ∧
  K * score p (G.v 1) q (fun i => sign (σ i) * sign (G.α i)) < 1 ∧
  K * score p (G.v 2) q (fun i => sign (σ i) * sign (G.β i)) < 1

theorem goldreich4_pairTests_sound (G : AndXorGen m N) (u : Fin N → Fin m)
    (hn : 1 ≤ N) (hq : 1 ≤ q) (σ : Fin N → Bool) (ht : PairTests G u q σ) :
    G.target σ ∉ Set.range (goldreich4 G u) := by
  have : NeZero N := ⟨Nat.ne_of_gt hn⟩
  rintro ⟨x,hx⟩
  let p := pairVertex G u
  let z := fun j => sign (x j)
  let zz := fun a : Fin m × Fin m => z a.1 * z a.2
  have hz := fun j => sign_sq (x j)
  have hzz (a) : zz a ^ 2 = 1 := by simp [zz,z,mul_pow,sign_sq]
  have h1 := (scoreCertificate (G.v 0) u (fun i => sign (σ i)) hq).2 ht.1 z z hz hz
  have h2 := (scoreCertificate p (G.v 1) (fun i => sign (σ i) * sign (G.α i)) hq).2
    ht.2.1 zz z hzz hz
  have h3 := (scoreCertificate p (G.v 2) (fun i => sign (σ i) * sign (G.β i)) hq).2
    ht.2.2 zz z hzz hz
  have h (i) : 1 ≤ sign (σ i) * z (G.v 0 i) * z (u i) +
      sign (σ i) * sign (G.α i) * zz (p i) * z (G.v 1 i) +
      sign (σ i) * sign (G.β i) * zz (p i) * z (G.v 2 i) := by
    have e := congrFun hx i
    simp only [goldreich4, AndXorGen.target, Bool.xor_assoc] at e
    have g := gateLower (x (G.v 1 i)) (x (G.v 2 i)) (x (G.v 0 i) ^^ x (u i))
      (G.α i) (G.β i) (G.γ i) (σ i) (by simpa only [Bool.xor_assoc] using e)
    rw [sign_xor, show sign false = 1 from rfl, mul_one, mul_one, ← mul_assoc (sign (σ i))] at g
    exact g
  have total := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one, sum_add_distrib, sum_add_distrib] at total
  have small (a : ℚ) (ha : 3 * |a| < (Fintype.card (Fin N) : ℚ)) :
      3*a < (Fintype.card (Fin N) : ℚ) := by linarith [le_abs_self a]
  linarith only [small _ h1, small _ h2, small _ h3,total]

omit [Fintype E] in
private theorem signedMask (σ : Ω → E → ℚ)
    (hi : IndependentSigns σ q) (a : E → Bool) :
    IndependentSigns (fun ω e => σ ω e * sign (a e)) q := by
  refine ⟨fun ω e => by rw [mul_pow, hi.1, sign_sq, mul_one], ?_⟩
  intro S hs hq
  have h := hi.2 S hs hq
  unfold average at h
  simp only [average, prod_mul_distrib, ← Finset.sum_mul, mul_div_right_comm, h, zero_mul]

/-- High-codegree case. No factor counting the distinct pairs occurs
in the size test. -/
theorem goldreich4_pairCore_avoid [Nonempty Ω] (G : AndXorGen m N) (u : Fin N → Fin m)
    (σ : Ω → Fin N → Bool) (ind : IndependentSigns (fun ω i => sign (σ ω i)) (2*q))
    (hn : 1 ≤ N) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (hv : ∀ t i, d ≤ degree (G.v t) (G.v t i)) (hu : ∀ i, d ≤ degree u (u i))
    (hp : ∀ i, d ≤ degree (pairVertex G u) (pairVertex G u i))
    (cost : (3 : ℚ)^(2*q) * evenParts (2*q) 0 0 * (3*(m : ℚ)) < (d : ℚ)^q) :
    ∃ ω, PairTests G u q (σ ω) ∧ G.target (σ ω) ∉ Set.range (goldreich4 G u) := by
  have : NeZero N := ⟨Nat.ne_of_gt hn⟩
  let p := pairVertex G u
  let a := fun ω => score (G.v 0) u q (fun i => sign (σ ω i))
  let b := fun ω => score p (G.v 1) q (fun i => sign (σ ω i) * sign (G.α i))
  let c := fun ω => score p (G.v 2) q (fun i => sign (σ ω i) * sign (G.β i))
  have sel : ∃ ω, PairTests G u q (σ ω) := by
    refine markovThree (K := 3) (q := q) (by norm_num) a b c
      (fun _ => (scoreCertificate _ _ _ hq).1)
      (fun _ => (scoreCertificate _ _ _ hq).1)
      (fun _ => (scoreCertificate _ _ _ hq).1) ?_
    have ha := scoreAverage (G.v 0) u _ ind hq hd (hv 0) hu
    have hb := scoreAverage p (G.v 1) _ (signedMask _ ind G.α) hq hd hp (hv 1)
    have hc := scoreAverage p (G.v 2) _ (signedMask _ ind G.β) hq hd hp (hv 2)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha hb) hc)
      (by positivity)) ?_
    rw [Fintype.card_fin, ← add_div, ← add_div, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨ω,hω⟩ := sel
  exact ⟨ω, hω, goldreich4_pairTests_sound G u hn hq _ hω⟩

/-- Buckets of the low-codegree part after coloring. The diagonal is
exactly the edge count. Off-diagonal products retain their signs. -/
theorem matchingBucket_square_le (bucket : E → L) (s : E → ℚ) (z : L → ℚ)
    (hs : ∀ i, s i ^ 2 = 1) (hz : ∀ i, z i ^ 2 = 1) :
    (∑ i, z (bucket i) * s i)^2 ≤
      Fintype.card L * ((Fintype.card E : ℚ) +
      ∑ b, ∑ i with bucket i = b, ∑ j with bucket j = b ∧ j ≠ i, s i * s j) := by
  let T := fun b => univ.filter (fun i => bucket i = b)
  let f := fun b => ∑ i ∈ T b, s i
  have e : ∑ i, z (bucket i) * s i = ∑ b, z b * f b := by
    rw [← sum_fiberwise univ bucket (fun i => z (bucket i) * s i)]
    simp only [f, T, Finset.mul_sum]
    exact sum_congr rfl fun b _ => sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [e]
  have h := sum_mul_sq_le_sq_mul_sq univ z f
  simp only [hz, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  refine h.trans_eq (congrArg (fun a => (Fintype.card L : ℚ) * a) ?_)
  have decomp (b) : f b ^ 2 = (degree bucket b : ℚ) +
      ∑ i ∈ T b, ∑ j with bucket j = b ∧ j ≠ i, s i * s j := by
    unfold f
    rw [sq, sum_mul_sum]
    have size : (degree bucket b : ℚ) = ∑ _i ∈ T b, (1 : ℚ) := by simp [degree,T]
    rw [size, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← add_sum_erase _ _ hi, ← sq, hs]
    congr 1
    apply sum_congr _ (fun _ _ => rfl)
    ext j
    simp [T, and_comm]
  simp_rw [decomp]
  rw [sum_add_distrib, ← Nat.cast_sum, sumDeg]


/-! Arbitrary three-input truth tables. A homogeneous subfamily suffices.
Three pair matrices control all seven proper Walsh characters. -/

abbrev Triple := Bool × Bool × Bool

def paritySign (p : Triple) := sign p.1 * sign p.2.1 * sign p.2.2
def IsParity (f : Triple → Bool) :=
  ∃ c : ℚ, ∀ p, sign (f p) = c * paritySign p

def readTriple (v : Fin 3 → E → Fin m) (x : Fin m → Bool) (e : E) : Triple :=
  (x (v 0 e), x (v 1 e), x (v 2 e))

private theorem phase_sq (p) : paritySign p ^ 2 = 1 := by
  simp [paritySign, mul_pow, sign_sq]

private theorem deltaBit (a b) : 1 + sign a * sign b = if a = b then 2 else 0 := by
  cases a <;> cases b <;> norm_num [sign]

private theorem deltaTriple (p t : Triple) :
    (1 + sign t.1 * sign p.1) * (1 + sign t.2.1 * sign p.2.1) *
      (1 + sign t.2.2 * sign p.2.2) = if t = p then (8 : ℚ) else 0 := by
  simp only [deltaBit, Prod.ext_iff]
  split_ifs <;> norm_num <;> tauto

omit [Fintype L] [Fintype R] in
private theorem tight [Nonempty E] (l : E → L) (r : E → R)
    (σ : E → ℚ) (hq : 1 ≤ q) (test : (32 : ℚ)^(2*q) * score l r q σ < 1)
    (x : L → ℚ) (y : R → ℚ) (hx : ∀ i, x i ^ 2 = 1) (hy : ∀ i, y i ^ 2 = 1) :
    |∑ e, σ e * x (l e) * y (r e)| < (Fintype.card E : ℚ) / 32 := by
  rw [lt_div_iff₀ (by norm_num), mul_comm]
  by_contra! hh
  have h := scoreBound l r σ hq x y hx hy
  have e := pow_le_pow_left₀ (by positivity) hh (2*q)
  rw [mul_pow, (even_two_mul q).pow_abs] at e
  have bad := e.trans (mul_le_mul_of_nonneg_left h (by positivity))
  rw [mul_left_comm] at bad
  exact (mul_lt_mul_of_pos_left test (show (0 : ℚ) < (Fintype.card E : ℚ)^(2*q) by
    positivity)).not_ge (by simpa using bad)

noncomputable def WalshTests (v : Fin 3 → E → Fin m) (q : ℕ) (σ : E → Bool) :=
  let S := fun i j => (32 : ℚ)^(2*q) * score (v i) (v j) q (fun e => sign (σ e))
  S 0 1 < 1 ∧ S 0 2 < 1 ∧ S 1 2 < 1

private theorem seven (s a b c : E → ℚ) {u : ℚ}
    (hs : |∑ e, s e| < u)
    (ha : |∑ e, s e * a e| < u) (hb : |∑ e, s e * b e| < u)
    (hc : |∑ e, s e * c e| < u) (hab : |∑ e, s e * a e * b e| < u)
    (hac : |∑ e, s e * a e * c e| < u) (hbc : |∑ e, s e * b e * c e| < u) :
    |(∑ e, s e * ((1 + a e) * (1 + b e) * (1 + c e))) -
      ∑ e, s e * a e * b e * c e| < 7*u := by
  have eq (e) : s e * ((1 + a e) * (1 + b e) * (1 + c e)) =
      s e + s e * a e + s e * b e + s e * c e +
      s e * a e * b e + s e * a e * c e + s e * b e * c e + s e * a e * b e * c e := by ring
  simp only [eq, sum_add_distrib, add_sub_cancel_right]
  rw [abs_lt] at *
  constructor <;> linarith

private theorem histogram [Nonempty E] {v : Fin 3 → E → Fin m} {σ : E → Bool}
    (hq : 1 ≤ q) (tests : WalshTests v q σ) (x : Fin m → Bool)
    (f : Triple → Bool) (hit : ∀ e, σ e = f (readTriple v x e)) (p : Triple) :
    |8 * (#{e | readTriple v x e = p} : ℚ) -
      sign (f p) * paritySign p * (∑ e, sign (σ e) * paritySign (readTriple v x e))| <
      7*((Fintype.card E : ℚ)/32) := by
  let s := fun e => sign (σ e)
  let z := fun (t : Bool) (i : Fin m) => sign (x i) * sign t
  have hz (t i) : z t i ^ 2 = 1 := by simp [z, mul_pow, sign_sq]
  let a := z p.1
  let b := z p.2.1
  let c := z p.2.2
  let o := fun _ : Fin m => (1 : ℚ)
  have ho : ∀ i, o i ^ 2 = 1 := by simp [o]
  have ab := tight (v 0) (v 1) s hq tests.1
  have ac := tight (v 0) (v 2) s hq tests.2.1
  have bc := tight (v 1) (v 2) s hq tests.2.2
  have h := seven s (a ∘ v 0) (b ∘ v 1) (c ∘ v 2)
    (u := (Fintype.card E : ℚ)/32)
    (by simpa [o] using ab o o ho ho) (by simpa [o] using ab a o (hz _) ho)
    (by simpa [o] using ab o b ho (hz _)) (by simpa [o] using ac o c ho (hz _))
    (ab a b (hz _) (hz _)) (ac a c (hz _) (hz _)) (bc b c (hz _) (hz _))
  have low (e) : s e * ((1+(a ∘ v 0) e) * (1+(b ∘ v 1) e) * (1+(c ∘ v 2) e)) =
      sign (f p) * (8 * (if readTriple v x e = p then 1 else 0)) := by
    change s e * ((1 + sign (readTriple v x e).1 * sign p.1) *
      (1 + sign (readTriple v x e).2.1 * sign p.2.1) *
      (1 + sign (readTriple v x e).2.2 * sign p.2.2)) = _
    rw [deltaTriple]
    split <;> simp_all only [s, mul_one, mul_zero]
  have high (e) : s e * (a ∘ v 0) e * (b ∘ v 1) e * (c ∘ v 2) e =
      paritySign p * (sign (σ e) * paritySign (readTriple v x e)) := by
    simp only [s, Function.comp_apply, a,b,c,z,paritySign,readTriple]
    ring
  simp only [low, high, ← Finset.mul_sum, sum_boole] at h
  have eq (a b : ℚ) : |sign (f p) * a - paritySign p * b| =
      |a - sign (f p) * paritySign p * b| := by
    have hz : |sign (f p)| = 1 := by cases f p <;> norm_num [sign]
    rw [← one_mul (|sign (f p) * a - paritySign p * b|), ← hz, ← abs_mul,
      mul_sub, ← mul_assoc, ← sq, sign_sq, one_mul, ← mul_assoc]
  rw [eq] at h
  exact h

/-- If every proper Walsh coefficient is small, a hit forces the chosen
truth table to be parity or its complement on all eight patterns. -/
theorem walshTests_force_parity [Nonempty E] {v : Fin 3 → E → Fin m} {σ : E → Bool}
    (hq : 1 ≤ q) (tests : WalshTests v q σ) (x : Fin m → Bool)
    (f : Triple → Bool) (hit : ∀ e, σ e = f (readTriple v x e)) : IsParity f := by
  have hp := Fintype.card_pos (α := E)
  obtain ⟨p, hp'⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (readTriple v x)
    (n := Fintype.card E / 16) (by
      rw [show Fintype.card Triple = 8 by simp [Triple]]
      omega)
  let a := fun p => sign (f p) * paritySign p
  have hsq (t) : a t ^ 2 = 1 := by simp [a, mul_pow, sign_sq, phase_sq]
  have big : (Fintype.card E : ℚ) < 16 * #{e | readTriple v x e = p} := by
    exact_mod_cast (show Fintype.card E < 16 * #{e | readTriple v x e = p} by omega)
  refine ⟨a p, fun t => ?_⟩
  have eq : a t = a p := by
    by_contra ne
    have h0 : (a t - a p) * (a t + a p) = 0 := by nlinarith [hsq p, hsq t]
    have neg : a t = -a p := eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ne))
    have ep := (abs_lt.mp (histogram hq tests x f hit p)).2
    have et := (abs_lt.mp (histogram hq tests x f hit t)).2
    unfold a at neg
    rw [neg] at et
    linarith only [ep, et, big, Nat.cast_nonneg (α := ℚ) #{e | readTriple v x e = t}]
  rw [← eq]
  unfold a
  rw [mul_assoc, ← sq, phase_sq, mul_one]

private theorem walshSelect [Nonempty Ω] {v : Fin 3 → Fin N → Fin m}
    (σ : Ω → Fin N → Bool) (ind : IndependentSigns (fun ω i => sign (σ ω i)) (2*q))
    (S : Finset (Fin N)) (hs : S.Nonempty) (core : Core v d S)
    (hd : 1 ≤ d) (hq : 1 ≤ q)
    (cost : (32 : ℚ)^(2*q) * evenParts (2*q) 0 0 * (3*(m : ℚ)) < (d : ℚ)^q) :
    ∃ ω, WalshTests (fun t (i : S) => v t i) q (fun i => σ ω i) := by
  have : Nonempty S := hs.to_subtype
  let w := fun t (i : S) => v t i
  let s := fun ω (i : S) => sign (σ ω i)
  let a := fun i j ω => score (w i) (w j) q (s ω)
  have hi : IndependentSigns s (2*q) := by
    simpa [s,sign] using independent_restrict_sign _ ind S (fun _ => false)
  have non (i j ω) : 0 ≤ a i j ω := (scoreCertificate _ _ _ hq).1
  have h := coreDegree _ core
  have avg (i j) := scoreAverage (w i) (w j) s hi hq hd (h i) (h j)
  refine markovThree (K := 32) (q := q) (by norm_num) (a 0 1) (a 0 2) (a 1 2)
    (non 0 1) (non 0 2) (non 1 2) ?_
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (avg 0 1) (avg 0 2)) (avg 1 2)) (by positivity)) ?_
  rw [Fintype.card_fin, ← add_div, ← add_div, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  linarith

private def atom (v : Fin 3 → E → Fin m) (e : E) (i : Fin m) (b : Bool) :=
  (if i = v 0 e then sign b else 1) * (if i = v 1 e then sign b else 1) *
    (if i = v 2 e then sign b else 1)

private theorem parityProducts (v : Fin 3 → E → Fin m) (h : m < Fintype.card E) :
    ∃ P Q : Finset E, P ≠ Q ∧ ∀ x : Fin m → Bool,
      ∏ e ∈ P, paritySign (readTriple v x e) = ∏ e ∈ Q, paritySign (readTriple v x e) := by
  let c := fun (P : Finset E) i => ∏ e ∈ P, atom v e i true
  have sqc (P i) : c P i ^ 2 = 1 := by
    unfold c
    rw [← prod_pow]
    apply prod_eq_one
    intro e _
    simp only [atom, mul_pow]
    split_ifs <;> norm_num [sign]
  obtain ⟨P,Q,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun P i => decide (c P i = 1)) (by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_finset]
      exact Nat.pow_lt_pow_right (by decide) h)
  have same (i) : c P i = c Q i := by
    have iff : c P i = 1 ↔ c Q i = 1 := by simpa using congrFun eq i
    rcases sq_eq_one_iff.mp (sqc P i) with he | he
    · exact he.trans (iff.mp he).symm
    rcases sq_eq_one_iff.mp (sqc Q i) with he' | he'
    · exact (iff.mpr he').trans he'.symm
    exact he.trans he'.symm
  have e (x : Fin m → Bool) (i : E) :
      paritySign (readTriple v x i) = ∏ j, atom v i j (x j) := by
    simp only [atom, prod_mul_distrib, paritySign, readTriple]
    simp
  refine ⟨P,Q,ne,fun x => ?_⟩
  simp_rw [e]
  rw [prod_comm, prod_comm (s := Q)]
  exact prod_congr rfl fun i _ => by
    cases x i
    · simp [atom,sign]
    · exact same i

def ParityCheck (v : Fin 3 → E → Fin m) (f : Triple → Bool) (y : E → Bool) :=
  let c := sign (f (false,false,false))
  ∃ P Q : Finset E,
    (∀ x : Fin m → Bool, ∏ e ∈ P, paritySign (readTriple v x e) =
      ∏ e ∈ Q, paritySign (readTriple v x e)) ∧
    (∏ e ∈ P, sign (y e) * c) ≠ ∏ e ∈ Q, sign (y e) * c

theorem parityCheck_exists (v : Fin 3 → E → Fin m) (f : Triple → Bool)
    (h : m < Fintype.card E) : ∃ y, ParityCheck v f y := by
  classical
  obtain ⟨P,Q,ne,eq⟩ := parityProducts v h
  obtain ⟨j,hj⟩ : ∃ j, ¬(j ∈ P ↔ j ∈ Q) := by
    by_contra! e
    exact ne (Finset.ext e)
  let b := f (false,false,false)
  let y := fun i => if i = j then !b else b
  have s (i) : sign (y i) * sign b = if i = j then -1 else 1 := by
    unfold y
    split <;> cases b <;> norm_num [sign]
  refine ⟨y,P,Q,eq,?_⟩
  change (∏ e ∈ P, sign (y e) * sign b) ≠ ∏ e ∈ Q, sign (y e) * sign b
  simp only [s,prod_ite_eq']
  split_ifs <;> norm_num <;> tauto

omit [Fintype E] in
theorem parityCheck_sound {v : Fin 3 → E → Fin m} {f : Triple → Bool} {y : E → Bool}
    (hf : IsParity f) (check : ParityCheck v f y) :
    ∀ x, ¬∀ e, y e = f (readTriple v x e) := by
  obtain ⟨P,Q,eq,diff⟩ := check
  obtain ⟨c,hc⟩ := hf
  have e : sign (f (false,false,false)) = c := by
    rw [hc]; simp [paritySign,sign]
  have sqc : c^2 = 1 := e ▸ sign_sq _
  intro x hit
  have sub (i) : sign (y i) * sign (f (false,false,false)) = paritySign (readTriple v x i) := by
    rw [hit, e, hc, mul_right_comm, ← sq, sqc, one_mul]
  apply diff
  simp_rw [sub, eq x]

def local3 (v : Fin 3 → Fin N → Fin m) (F : Fin N → Triple → Bool)
    (x : Fin m → Bool) (i : Fin N) := F i (readTriple v x i)

/-- All truth tables, with a repeated-table core and a checkable alternative
between a parity relation and three simultaneous rational trace tests. -/
theorem all256_local3_avoid [Nonempty Ω] (v : Fin 3 → Fin N → Fin m)
    (F : Fin N → Triple → Bool) (σ : Ω → Fin N → Bool)
    (ind : IndependentSigns (fun ω i => sign (σ ω i)) (2*q))
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hq : 1 ≤ q) (size : 256*(12*m*d) ≤ N)
    (cost : (32 : ℚ)^(2*q) * evenParts (2*q) 0 0 * (3*(m : ℚ)) < (d : ℚ)^q) :
    ∃ (y : Fin N → Bool) (S : Finset (Fin N)) (f : Triple → Bool),
      m < S.card ∧ Core v d S ∧ (∀ i ∈ S, F i = f) ∧
      ((IsParity f ∧ ParityCheck (fun t (i : S) => v t i) f (fun i => y i)) ∨
        (¬IsParity f ∧ (∃ ω, y = σ ω) ∧
          WalshTests (fun t (i : S) => v t i) q (fun i => y i))) ∧
      y ∉ Set.range (local3 v F) := by
  obtain ⟨f,hf⟩ := Fintype.exists_le_card_fiber_of_mul_le_card F (n := 12*m*d)
    (by simpa [Triple] using size)
  let T := univ.filter (fun i => F i = f)
  obtain ⟨S,sub,core,loss⟩ := peel v d T
  have hT : 12*m*d ≤ T.card := hf
  have hsize : (live v T).card ≤ 3*m := by simpa using card_le_univ (live v T)
  have big : m < S.card := by
    have h := Nat.mul_le_mul_right (d-1) hsize
    have h' : 3*m*(d-1) ≤ 3*m*d := Nat.mul_le_mul_left _ (by omega)
    have md : m ≤ m*d := Nat.le_mul_of_pos_right _ hd
    rw [mul_assoc] at hT
    rw [mul_assoc 3 m d] at h'
    omega
  have mem := fun i hi => (mem_filter.mp (sub (show i ∈ S from hi))).2
  let w := fun t (i : S) => v t i
  have rest {y x} (e : local3 v F x = y) (i : S) : y i = f (readTriple w x i) := by
    rw [← e]
    exact congrFun (mem _ i.property) _
  by_cases par : IsParity f
  · obtain ⟨z,hz⟩ := parityCheck_exists w f (by simpa using big)
    let y := Function.extend (@Subtype.val _ (· ∈ S)) z (fun _ => false)
    have eq : (fun i : S => y i) = z :=
      funext fun i => Subtype.val_injective.extend_apply z _ i
    refine ⟨y,S,f,big,core,mem,.inl ⟨par,eq.symm ▸ hz⟩,?_⟩
    rintro ⟨x,hx⟩
    exact parityCheck_sound par hz x (fun i => (congrFun eq i).symm.trans (rest hx i))
  · have hs := card_pos.mp (hm.trans big.le)
    have : Nonempty S := hs.to_subtype
    obtain ⟨ω,hω⟩ := walshSelect σ ind S hs core hd hq cost
    refine ⟨σ ω,S,f,big,core,mem,.inr ⟨par,⟨_,rfl⟩,hω⟩,?_⟩
    rintro ⟨x,hx⟩
    exact par (walshTests_force_parity hq hω x f (rest hx))

end RhoFloor.Track63
