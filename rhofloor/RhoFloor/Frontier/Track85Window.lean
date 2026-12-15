module

public import RhoFloor.Frontier.Track77Cuts
public import RhoFloor.Frontier.Track77Product
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace RhoFloor.Track85.Window
open Track71 Track77 Real Finset

variable {n ctrl : ℕ} {α : ℚ} {K c : ℝ} {C : BoolCircuit n ctrl}
  {enc : Fin n → Fin ctrl → Bool}

/-- The hypothesis can depend on the number of terminals. -/
def atSize (n : ℕ) (α : ℚ) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] [NeZero n]
    (G : UGraph W) (X Y : Fin n → W), MaxDeg G 4 → Function.Injective X →
    Function.Injective Y → ProductProtocol G X Y →
    Nonempty (MCFlow G (productPairs X Y) ((1 / α) / n))

private theorem bridge (ha : 0 < α) (net : atSize n α) (hc : C.ComputesShift enc)
    {d : ℕ} (hn : 4 * 3^d ≤ n) : (n : ℚ) * (d + 1) ≤ 8 * α * C.size := by
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
  have : NeZero n := ⟨hp.ne'⟩
  have hy : Function.Injective C.outputNode :=
    fun _ _ h => C.computesShift_outWire_injective hc (Sum.inl.inj h)
  have hx : Function.Injective C.inputNode :=
    fun _ _ h => Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h))
  obtain ⟨F⟩ := net _ _ _ C.balanced_bounds.1 hx hy (circuitProduct hc)
  let D := productPairs C.inputNode C.outputNode
  let L := ∑ ij, clippedDist C.balancedGraph d (D ij).1 (D ij).2
  have hf : 1 / α / (n : ℚ) * L ≤ 4 * (C.size : ℚ) :=
    (flow_capacity F d).trans (by exact_mod_cast C.balanced_edges)
  have hl : (n : ℚ) * (n * (d + 1)) ≤ 2 * L := by
    exact_mod_cast product_distance (X := C.inputNode) C.balanced_bounds.1 hn hy
  have hn' : (0 : ℚ) < n := by exact_mod_cast hp
  field_simp at hf
  apply le_of_mul_le_mul_left _ hn'
  linarith

theorem circuit (hn : 4 ≤ n) (ha : 0 < α) (net : atSize n α)
    (hc : C.ComputesShift enc) (lo : 1/2 < c) (hi : c < 1)
    (loss : (α:ℝ) ≤ K * (log n)^c) :
    0 < 1-c ∧ 1-c < 1/2 ∧
    n * (log n)^(1-c) ≤ 8 * (log 4 + log 3) * K * C.size := by
  refine ⟨by linarith,by linarith,?_⟩
  let d := Nat.log 3 (n/4)
  have hd : 4 * 3^d ≤ n := by
    have h : 3^d ≤ n/4 := Nat.pow_log_le_self 3 (by omega)
    omega
  have hu : n ≤ 4 * 3^(d+1) := by
    have h : n/4 < 3^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
    omega
  have hp : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have h4 : 0 < log 4 := log_pos (by norm_num)
  have h3 : 0 < log 3 := log_pos (by norm_num)
  have he : log n ≤ (log 4 + log 3) * (d + 1 : ℝ) := by
    have h := log_le_log (by linarith : 0 < (n:ℝ))
      (show (n:ℝ) ≤ 4 * 3^(d+1) by exact_mod_cast hu)
    rw [log_mul (by norm_num) (by positivity), log_pow] at h
    push_cast at h
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) h4.le]
  have hb : (n:ℝ) * (d + 1 : ℝ) ≤ 8 * (α:ℝ) * C.size := by
    exact_mod_cast bridge ha net hc hd
  rw [rpow_sub (log_pos hp), rpow_one, ← mul_div_assoc, div_le_iff₀
    (rpow_pos_of_pos (log_pos hp) c)]
  calc
    _ ≤ n * ((log 4 + log 3) * (d + 1 : ℝ)) := by gcongr
    _ = (log 4 + log 3) * (n * (d + 1 : ℝ)) := by ring
    _ ≤ (log 4 + log 3) * (8 * (α:ℝ) * C.size) := by gcongr
    _ ≤ (log 4 + log 3) * (8 * (K * (log n)^c) * C.size) := by gcongr
    _ = _ := by ring

theorem global (h : ProductLiLi α) : atSize n α :=
  fun G X Y => h G X Y

theorem ceiling {γ b : ℝ} (hb : 1 < b) (hg : 0 < γ) (h : γ^2 ≤ b) :
    flat γ b ≤ 1/2 := by
  have hl := log_le_log (by positivity) h
  rw [log_pow] at hl
  norm_num at hl
  exact (div_le_iff₀ (log_pos hb)).mpr (by linarith)

theorem tensor (r : ℕ) {N E b : ℝ} (hn : 0 < N) (he : 0 < E) :
    N^(r+1) * ((r+1 : ℝ)*b) / ((r+1 : ℝ)*N^r*E) = N*b/E := by
  rw [pow_succ]
  field_simp

end RhoFloor.Track85.Window
