module

public import RhoFloor.Frontier.Track77Chains

@[expose] public section
noncomputable section
namespace RhoFloor.Track77
open Real Filter Topology

/-- Nodes are numbered topologically. Repeated parent indices are legal.
The heavier parent is listed first, breaking ties either way. -/
structure AdditionChain where
  exponent : ℕ → ℕ
  heavy : ℕ → ℕ
  light : ℕ → ℕ
  seed : exponent 0 = 1
  earlier : ∀ i, 0 < i → heavy i < i ∧ light i < i
  order : ∀ i, 0 < i → exponent (light i) ≤ exponent (heavy i)
  merge : ∀ i, 0 < i → exponent i = exponent (heavy i) + exponent (light i)

def AdditionChain.spine (C : AdditionChain) (i : ℕ) : List ℕ :=
  if _h : 0 < i then C.exponent (C.light i) :: C.spine (C.heavy i) else []
termination_by i
decreasing_by exact (C.earlier i _h).1

theorem spine_laws (C : AdditionChain) (i : ℕ) :
    Legal (C.spine i) ∧ degree (C.spine i) = C.exponent i ∧ 0 < C.exponent i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [AdditionChain.spine]
    split
    · rename_i hi
      obtain ⟨hh,hl⟩ := C.earlier i hi
      obtain ⟨leg,deg,pos⟩ := ih _ hh
      have pp := (ih _ hl).2.2
      rw [Legal,degree_step,deg,C.merge i hi]
      exact ⟨⟨pp,C.order i hi,leg⟩,rfl,by omega⟩
    · have : i = 0 := by omega
      rw [this,C.seed]
      simp [Legal,degree]

theorem addition_chain_optimal (C : AdditionChain) (i : ℕ) (hi : 0 < i) :
    2*C.exponent i ≤ cost (C.spine i) + 2 ∧
    2 ≤ factor (C.spine i) ∧ (factor (C.spine i) = 2 ↔ Balanced (C.spine i)) := by
  obtain ⟨hl,hd,_⟩ := spine_laws C i
  have hp := (spine_laws C (C.heavy i)).2.2
  have hq := (spine_laws C (C.light i)).2.2
  rw [← hd]
  exact ⟨(spine_optimal _ hl).1,unique_minimum hl (by rw [hd,C.merge i hi]; omega)⟩

/-- Accumulate a lower bound along exactly the selected spine. The error
term is per step, so no logarithmic bound on arbitrary chain depth is needed. -/
theorem spine_growth (C : AdditionChain) (L : ℕ → ℝ) (b K : ℝ)
    (step : ∀ i, 0 < i → L (C.heavy i) + C.exponent i * log b - K ≤ L i)
    (i : ℕ) :
    L 0 + cost (C.spine i) * log b - (C.spine i).length * K ≤ L i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : 0 < i
    · have hh := ih _ (C.earlier i hi).1
      have he := (spine_laws C i).2.1
      rw [AdditionChain.spine,dite_eq_left hi] at he ⊢
      rw [cost,he,List.length_cons]
      push_cast
      linarith [step i hi]
    · have : i = 0 := by omega
      rw [this,AdditionChain.spine]
      simp [cost]

/-- Layer t contains L t copies. Only the final layer retains its physical
edges. The hypothesis on b^(r+1) is the distance used in the certificate. -/
theorem flat_accounting (L : ℕ → ℝ) {m k : ℝ} (b : ℝ) (hm : 0 < m) (hk : 0 < k)
    (hl : 0 < L 0) (balance : ∀ t, L (t+1) * k = L t * m) (r : ℕ) :
    L 0 * k * b^(r+1) / (L r * m) = (k*b/m)^(r+1) := by
  have h : L r = L 0 * (m/k)^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [(eq_div_iff hk.ne').mpr (balance r),ih,pow_succ]
      ring
  rw [h,div_pow,div_pow,mul_pow]
  field_simp
  ring

theorem flat_cover {n : ℕ → ℝ} {b K : ℝ} (hb : 1 < b) (γ : ℝ)
    (lo : ∀ r : ℕ, 0 < r → exp (-K) * r * b^r ≤ log (n r))
    (hi : ∀ r : ℕ, 0 < r → log (n r) ≤ exp K * r * b^r) :
    Tendsto (fun r : ℕ => log (γ^r) / log (log (n r))) atTop (𝓝 (flat γ b)) := by
  apply flat_exponent γ hb (K := K)
  intro r hr
  have bp : 0 < b := by linarith
  have hp : 0 < exp (-K) * r * b^r := by positivity
  have l := log_le_log hp (lo r hr)
  have u := log_le_log (hp.trans_le (lo r hr)) (hi r hr)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_exp,log_pow] at l u
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem tensor_ceiling {n b γ : ℕ → ℝ} {K : ℝ} (hg : CoverGrowth n b K)
    (hb : ∀ j, b (j+1) = b j ^ 2) (hγ : ∀ j, γ (j+1) = γ j ^ 2)
    (h : 1 < b 0) (hp : 0 < γ 0) (hc : γ 0 ≤ b 0) :
    Tendsto (fun j => log (γ j) / log (log (n j))) atTop (𝓝 (binary (γ 0) (b 0))) ∧
    Tendsto (fun j => log (γ j) / (2 * log (log (n j)))) atTop
      (𝓝 (binary (γ 0) (b 0) / 2)) ∧
    binary (γ 0) (b 0) ≤ 1/2 ∧ binary (γ 0) (b 0) / 2 ≤ 1/4 ∧ (1:ℝ)/2 < 1 := by
  have t := binary_exponent hg hb hγ h
  refine ⟨t,?_,binary_ceiling h hp hc⟩
  apply (t.div_const 2).congr'
  filter_upwards with j
  ring

theorem leaf_seed_ceiling {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype I] (D : I → V × V) (A : E → V × V) (b : ℝ)
    (hd : ∀ i, (D i).1 ≠ (D i).2) (he : ∀ e, (A e).1 ≠ (A e).2)
    (h : ∀ s, cut s D (fun _ => 1) ≤ cut s A (fun _ => 1))
    (hk : 0 < Fintype.card I) (hb : 1 < b) :
    let k := (Fintype.card I : ℝ)
    let m := Fintype.card E + 2*k
    k*b/m ≤ b/3 ∧ flat (k*b/m) b ≤ 1 - log 3 / log b ∧ 1 - log 3 / log b < 1 := by
  exact dense_seed_flat (by exact_mod_cast hk) (by exact_mod_cast random_core_density D A hd he h) hb

end RhoFloor.Track77
