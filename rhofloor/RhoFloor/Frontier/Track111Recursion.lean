module
public import RhoFloor.Frontier.Track111Paths
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace RhoFloor.Track111
open Finset Real Filter

/-- The earliest bad advice suffices, even when the eventual threshold
for the selected language depends on its algorithm. -/
theorem first_failure {Y : Type} (table : ℕ → ℕ → Y) (limit : ℕ → ℕ)
    (cheap : ℕ → Y → Prop) (fallback : Y)
    (collapse : ∀ pick : ℕ → Y,
      (∀ n, pick n = fallback ∨ ∃ j < limit n, pick n = table n j ∧
        ∀ i < j, cheap n (table n i)) → ∀ᶠ n in atTop, cheap n (pick n)) :
    ∀ᶠ n in atTop, ∀ j < limit n, cheap n (table n j) := by
  classical
  let bad := fun n => ∃ j < limit n, ¬cheap n (table n j)
  let pick := fun n => if h : bad n then table n (Nat.find h) else fallback
  have ok : ∀ᶠ n in atTop, cheap n (pick n) := by
    apply collapse
    intro n
    by_cases h : bad n
    · right
      refine ⟨_,(Nat.find_spec h).1,by simp [pick,h],?_⟩
      intro i hi
      by_contra e
      exact Nat.find_min h hi ⟨hi.trans (Nat.find_spec h).1,e⟩
    exact .inl (by simp [pick,h])
  filter_upwards [ok] with n hn j hj
  by_contra fail
  have h : bad n := ⟨j,hj,fail⟩
  exact (Nat.find_spec h).2 (by simpa [pick,h] using hn)

theorem unary_slices (cost : ℕ → ℕ) (C : ℕ)
    (slices : ∀ D : ℕ, 0 < D → ∀ᶠ n in atTop, cost n ≤ C*(n/D)) :
    ∀ k : ℕ, ∀ᶠ n in atTop, k*cost n ≤ n := by
  intro k
  filter_upwards [slices (k*C+1) (by omega)] with n hn
  calc
    _ ≤ k*(C*(n/(k*C+1))) := Nat.mul_le_mul_left _ hn
    _ ≤ (k*C+1)*(n/(k*C+1)) := by rw [← mul_assoc]; gcongr; omega
    _ ≤ n := Nat.mul_div_le _ _

def commonWidth (C K m : ℕ) :=
  (2*C-1)*m + 2*C + Nat.clog 2 (2*C) + Nat.clog 2 ((m+2)^4) + K

theorem width_increases {C : ℕ} (pos : 0 < C) (K : ℕ) :
    StrictMono (commonWidth C K) := by
  intro m n h
  have a := Nat.mul_lt_mul_of_pos_left h (show 0 < 2*C-1 by omega)
  have b := Nat.clog_mono_right 2 (show (m+2)^4 ≤ (n+2)^4 by gcongr)
  unfold commonWidth
  omega

theorem poly_absorb (K : ℝ) (pos : 0 < K) (k : ℕ) {ε : ℝ} (eps : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, K*(n:ℝ)^k ≤ (2:ℝ)^(ε*n) := by
  have bound := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
    (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) eps)).bound (one_div_pos.mpr pos)
  filter_upwards [bound] with n hn
  simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^k),
    abs_of_nonneg (by positivity : 0 ≤ ((2:ℝ)^ε)^n)] at hn
  rw [Real.rpow_mul_natCast (by norm_num)]
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ pos,mul_comm] at hn
  exact hn

theorem width_slack (C K : ℕ) :
    ∀ᶠ m in atTop, 2*commonWidth C K m ≤ 2*((2*C-1)*m)+m := by
  have pow := poly_absorb 1 (by norm_num) 4 (show (0:ℝ) < 1/4 by norm_num)
  filter_upwards [eventually_ge_atTop (4*(2*C + Nat.clog 2 (2*C) + K)+8),
    (tendsto_add_atTop_nat 2).eventually pow] with m hm hp
  rw [one_mul] at hp
  have bound : (m+2)^4 ≤ 2^(m/4+2) := by
    have h := hp.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show (1:ℝ)/4 * (↑(m+2 : ℕ)) ≤ ↑(m/4+2 : ℕ) by
        have : m+2 ≤ 4*(m/4+2) := by omega
        have b : (↑(m+2 : ℕ):ℝ) ≤ 4*↑(m/4+2 : ℕ) := by exact_mod_cast this
        linarith))
    rw [Real.rpow_natCast] at h
    exact_mod_cast h
  have := Nat.clog_le_of_le_pow bound
  unfold commonWidth
  omega

theorem width_contract {C K m n : ℕ} (pos : 0 < C) (large : 2 ≤ m)
    (slice : 2*C*m ≤ n) (slack : 2*commonWidth C K m ≤ 2*((2*C-1)*m)+m) :
    4*C*max (commonWidth C K m) (C*m+1) ≤ (4*C-1)*n := by
  have h := Nat.mul_le_mul_left (4*C-1) slice
  rw [Nat.sub_mul,one_mul] at h
  rw [Nat.sub_mul,one_mul] at slack
  have a : m ≤ 2*C*m := by nlinarith
  have b : 2*C*m ≤ 4*C*(2*C*m) := by nlinarith
  have eq := Nat.sub_add_cancel a
  have eq' := Nat.sub_add_cancel b
  have k : 2*commonWidth C K m + m ≤ 4*C*m := by linarith
  have l : 2*(C*m+1)+m ≤ 4*C*m := by nlinarith
  have d : 2*max (commonWidth C K m) (C*m+1)+m ≤ 4*C*m := by omega
  nlinarith [Nat.mul_le_mul_left (2*C) d]

def contraction (C : ℝ) := 1-1/(4*C)

theorem alpha_range {C : ℝ} (h : 1 ≤ C) : 0 < contraction C ∧ contraction C < 1 := by
  have c : 0 < 4*C := by linarith
  unfold contraction
  constructor
  · rw [sub_pos,div_lt_iff₀ c]
    linarith
  exact sub_lt_self _ (by positivity)

/-- One eventual recurrence per language. The auxiliary names and the
polynomial may both depend on that language. -/
def Simulation {I : Type} (S : I → ℕ → ℝ) (α : ℝ) : Prop :=
  ∀ i, ∃ (l r : I) (u v : ℕ → ℕ) (K : ℝ) (k : ℕ), 0 < K ∧
    Tendsto u atTop atTop ∧ Tendsto v atTop atTop ∧
    ∀ᶠ n in atTop, (u n:ℝ) ≤ α*n ∧ (v n:ℝ) ≤ α*n ∧
      S i n ≤ K*(n:ℝ)^k*(1+S l (u n)+S r (v n))

theorem fixed_depth {I : Type} (S : I → ℕ → ℝ) {α : ℝ} (pos : 0 < α) (small : α < 1)
    (sim : Simulation S α)
    (leaf : ∀ i, ∃ (K : ℝ) (k : ℕ), 0 < K ∧ ∀ᶠ n in atTop, S i n ≤ K*(n:ℝ)^k*2^n)
    (j : ℕ) (i : I) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, S i n ≤ (2:ℝ)^((α^j+ε)*n) := by
  induction j generalizing i ε with
  | zero =>
    obtain ⟨K,k,h,a⟩ := leaf i
    filter_upwards [a,poly_absorb K h k he] with n hn hp
    rw [pow_zero,add_mul,one_mul,Real.rpow_add (by norm_num),Real.rpow_natCast,mul_comm]
    exact hn.trans (mul_le_mul_of_nonneg_right hp (by positivity))
  | succ j ih =>
    obtain ⟨l,r,u,v,K,k,h,hu,hv,step⟩ := sim i
    filter_upwards [step,hu.eventually (ih l (ε/2) (by positivity)),
      hv.eventually (ih r (ε/2) (by positivity)),
      poly_absorb (3*K) (by positivity) k (show 0 < ε/2 by positivity)] with n hn hl hr hp
    let B := (2:ℝ)^((α^(j+1)+ε/2)*n)
    have bd (a : ℕ) (ha : (a:ℝ) ≤ α*n) :
        (2:ℝ)^((α^j+ε/2)*a) ≤ B := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ α^j+ε/2 by positivity),
        mul_nonneg (show 0 ≤ 1-α by linarith) (show 0 ≤ ε*(n:ℝ) by positivity)]
    have one : 1 ≤ B := Real.one_le_rpow (by norm_num) (by positivity)
    have bl := hl.trans (bd _ hn.1)
    have br := hr.trans (bd _ hn.2.1)
    calc
      _ ≤ _ := hn.2.2
      _ ≤ K*(n:ℝ)^k*(3*B) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 3*K*(n:ℝ)^k*B := by ring
      _ ≤ (2:ℝ)^((ε/2)*n)*B := mul_le_mul_of_nonneg_right hp (by linarith)
      _ = _ := by unfold B; rw [← Real.rpow_add (by norm_num)]; congr 1; ring

theorem subexponential {I : Type} (S : I → ℕ → ℝ) {α : ℝ} (pos : 0 < α) (small : α < 1)
    (sim : Simulation S α)
    (leaf : ∀ i, ∃ (K : ℝ) (k : ℕ), 0 < K ∧ ∀ᶠ n in atTop, S i n ≤ K*(n:ℝ)^k*2^n)
    (i : I) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, S i n ≤ (2:ℝ)^(ε*n) := by
  obtain ⟨j,h⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one pos.le small).eventually
    (gt_mem_nhds he)).exists
  simpa only [add_sub_cancel] using fixed_depth S pos small sim leaf j i (ε-α^j) (sub_pos.mpr h)

theorem conditional_cap {s wires n C : ℕ} (price : s ≤ C*n) (replace : wires ≤ 2*s)
    (networkLower : 2*C*n < wires) : False := by linarith

theorem avoid_consequence {X Y : Type} (compile : X → Y)
    (accessible : Y → Prop) (collapse : ∀ y, accessible y → y ∈ Set.range compile)
    (fpnp : (X → Y) → Y) (inClass : accessible (fpnp compile))
    (avoid : ∀ x, compile x ≠ fpnp compile) : False := by
  obtain ⟨x,h⟩ := collapse _ inClass
  exact avoid _ h

end RhoFloor.Track111
