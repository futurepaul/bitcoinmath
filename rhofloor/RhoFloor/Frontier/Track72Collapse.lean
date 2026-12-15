module

public import RhoFloor.Frontier.Track72Separation
public import RhoFloor.Frontier.Track72Bounds

/-! Amortization as the infimum over positive integers. The strict gaps
are witnessed at a specified finite batch size as well. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track72
open Track67 Submodule
variable {X A I J : Type} {S P Q : Space X} {n m j k b : ℕ}

def amort (c : ℕ → ℕ) : ℝ := ⨅ k : {i : ℕ // 0 < i}, (c k : ℝ) / (k.val : ℝ)

theorem rate_le (c : ℕ → ℕ) (hk : 0 < k) : amort c ≤ (c k : ℝ) / k := by
  apply ciInf_le (f := fun i : {a : ℕ // 0 < a} => (c i : ℝ) / (i.val : ℝ)) _ ⟨k,hk⟩
  refine ⟨0,?_⟩
  rintro _ ⟨i,rfl⟩
  positivity

theorem rate_lower {c : ℕ → ℕ} {a : ℝ} (h : ∀ k : ℕ, 0 < k → (k : ℝ)*a ≤ c k) :
    a ≤ amort c := by
  let _ : Nonempty {i : ℕ // 0 < i} := ⟨⟨1,by decide⟩⟩
  apply le_ciInf
  intro k
  rw [le_div_iff₀ (by exact_mod_cast k.property),mul_comm]
  exact h _ k.property

theorem rate_nat {c : ℕ → ℕ} (h : ∀ k, k * n ≤ c k) : (n : ℝ) ≤ amort c :=
  rate_lower fun k _ => by exact_mod_cast h k

theorem rate_zero (c : ℕ → ℕ) (h : c 1 = 0) : amort c = 0 := by
  refine le_antisymm ?_ (rate_lower fun k _ => by simp)
  simpa [h] using rate_le c (k := 1) (by decide)

def poly (n : ℕ) : ℝ := (cubic4 n : ℝ)/4

theorem poly_formula (n : ℕ) :
    poly n = (n : ℝ)^3/2 + 7*n^2/4 + 23*n/4 + 3 := by
  unfold poly cubic4
  push_cast
  ring

theorem scalar_ceiling (f : Cube n → B) : amort (costAt f) ≤ poly n := by
  by_cases hn : 1 ≤ n
  · refine (rate_le _ (k := 2^n) (by positivity)).trans ?_
    rw [poly,div_le_div_iff₀ (by positivity) (by norm_num),mul_comm, mul_comm (cubic4 n : ℝ)]
    exact_mod_cast (Nat.mul_le_mul_left 4 (mc_le (batch_cost (scalar f)))).trans
      (gates_scalar hn)
  have hz : MC₁ f = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply mc_le
    refine ⟨_,.start,aff_le (aff_one _) (fun i => ?_)⟩
    have : n = 0 := by omega
    subst n
    convert constant (aff_one (coords (id : Cube 0 → Cube 0))) (f 0) using 1
    funext x
    exact congrArg f (Subsingleton.elim x 0)
  have q : costAt f 1 = 0 := Nat.eq_zero_of_le_zero
    ((copies_le 1 _).trans (by change 1 * MC₁ f ≤ 0; rw [hz,mul_zero]))
  rw [rate_zero _ q,poly]
  positivity

theorem scalar_sandwich (f : Cube n → B) :
    (max (degree f - 1) (if 2 ≤ degree f then 1 else 0) : ℕ) ≤ amort (costAt f) ∧
    amort (costAt f) ≤ min (MC₁ f : ℝ) (poly n) := by
  refine ⟨rate_nat (degree_lower f),le_min ?_ (scalar_ceiling f)⟩
  have h : costAt f 1 ≤ MC₁ f := (copies_le 1 _).trans (one_mul _).le
  exact (by simpa using rate_le (costAt f) (k := 1) (by decide) :
    amort (costAt f) ≤ (costAt f 1 : ℝ)).trans (by exact_mod_cast h)

theorem erased (f : Cube n → B) (h : MC₁ f = degree f - 1) :
    amort (costAt f) = MC₁ f :=
  le_antisymm ((scalar_sandwich f).2.trans (min_le_left ..))
    (rate_nat fun k => (zero_savings f h k).ge)

theorem and_amort (n : ℕ) : amort (costAt (@conjunction n)) = ((n-1 : ℕ) : ℝ) := by
  rw [erased _ (by rw [conjunction_degree,conjunction_cost]),conjunction_cost]

theorem identity_amort (n : ℕ) : amort (cleanAt (Equiv.refl (Cube n))) = 0 :=
  rate_zero _ (identity_clean 1 n)

theorem clean_ceiling (F : Equiv.Perm (Cube n)) : amort (cleanAt F) ≤ reversible n := by
  by_cases hn : 1 ≤ n
  · refine (rate_le _ (k := 2^n) (by positivity)).trans ?_
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast (clean_batch F).trans (gates_perm hn)
  have h : n = 0 := by omega
  subst n
  rw [show F = Equiv.refl _ by ext x : 1; exact Subsingleton.elim ..,identity_amort]
  positivity

theorem clean_sandwich (F : Equiv.Perm (Cube n)) (h : independent F) :
    (n : ℝ) ≤ amort (cleanAt F) ∧ amort (cleanAt F) ≤ (3*n^3+13*n^2+28*n+8 : ℝ) := by
  refine ⟨rate_nat (clean_linear h), (clean_ceiling F).trans ?_⟩
  unfold reversible
  push_cast
  linarith

/-- Additivity on disjoint copies already suffices. -/
theorem additive_limit {c : ℕ → ℕ} (φ : ℕ → ℝ)
    (add : ∀ i j, φ (i+j) = φ i + φ j) (bound : ∀ i, φ i ≤ c i) :
    φ 1 ≤ amort c := by
  apply rate_lower
  intro k hk
  clear hk
  suffices (k : ℝ)*φ 1 = φ k from this.le.trans (bound _)
  induction k with
  | zero => symm; simpa using (add 0 0).symm
  | succ k ih => rw [Nat.cast_succ,add_mul,one_mul,ih,add]

theorem scalar_barrier (f : Cube n → B) (φ : ℕ → ℝ)
    (add : ∀ i j, φ (i+j) = φ i + φ j) (bound : ∀ i, φ i ≤ costAt f i) :
    φ 1 ≤ poly n := (additive_limit φ add bound).trans (scalar_ceiling f)

theorem clean_barrier (F : Equiv.Perm (Cube n)) (φ : ℕ → ℝ)
    (add : ∀ i j, φ (i+j) = φ i + φ j) (bound : ∀ i, φ i ≤ cleanAt F i) :
    φ 1 ≤ reversible n := (additive_limit φ add bound).trans (clean_ceiling F)

theorem scalar_gap (hn : 27 ≤ n) :
    ∃ f : Cube n → B, amort (costAt f) < MC₁ f ∧ costAt f (2^n) < 2^n * MC₁ f := by
  obtain ⟨f,hf⟩ := hard_scalar (scalar_growth hn)
  have h : cubic4 n < 4*MC₁ f := by omega
  refine ⟨f,(scalar_ceiling f).trans_lt ?_,?_⟩
  · rw [poly,div_lt_iff₀ (by norm_num),mul_comm]
    exact_mod_cast h
  have le := (Nat.mul_le_mul_left 4 (mc_le (batch_cost (scalar f)))).trans
    (gates_scalar (by omega))
  have lt := le.trans_lt (Nat.mul_lt_mul_of_pos_left h (by positivity))
  rw [mul_left_comm (2^n) 4] at lt
  exact Nat.lt_of_mul_lt_mul_left lt

theorem clean_gap (hn : 28 ≤ n) :
    ∃ F : Equiv.Perm (Cube n), amort (cleanAt F) < Tclean F ∧
      cleanAt F (2^n) < 2^n * Tclean F := by
  obtain ⟨F,hF⟩ := hard_perm (perm_growth hn)
  exact ⟨F,(clean_ceiling F).trans_lt (by exact_mod_cast hF),
    ((clean_batch F).trans (gates_perm (by omega))).trans_lt
      (Nat.mul_lt_mul_of_pos_left hF (by positivity))⟩

end RhoFloor.Track72
