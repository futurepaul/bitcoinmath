module
public import RhoFloor.Frontier.Track97Charge

@[expose] public section
noncomputable section
namespace RhoFloor.Track97
open Real Filter Finset

abbrev Operand (s : ℕ) := (i : Fin s) → ((j : Fin s) → j < i → ZMod 2) → ZMod 2

def Consistent {s : ℕ} (L R : Operand s) (p : Fin s → ZMod 2) : Prop :=
  ∀ i, p i = L i (fun j _ => p j) * R i (fun j _ => p j)

theorem triangular {s : ℕ} (L R : Operand s) :
    ∃! p, Consistent L R p := by
  let step := fun i f => L i f * R i f
  have wf : WellFounded (fun i j : Fin s => i < j) := wellFounded_lt
  let p := wf.fix (C := fun _ => ZMod 2) step
  have hp : Consistent L R p := fun i => wf.fix_eq step i
  refine ⟨p,hp,?_⟩
  intro q hq
  funext i
  induction i using wf.induction with
  | h i ih =>
    have he : (fun j (_ : j < i) => q j) = (fun j (_ : j < i) => p j) := by
      funext j hj
      exact ih j hj
    rw [hq i, hp i, he]

theorem close_history {s : ℕ} (L R : Operand s) (out : (Fin s → ZMod 2) → ZMod 2)
    [DecidablePred (Consistent L R)] {p : Fin s → ZMod 2} (hp : Consistent L R p) :
    (∑ q, if Consistent L R q then out q else 0) = out p := by
  rw [Fintype.sum_eq_single p]
  · simp [hp]
  intro q hq
  exact ite_eq_right fun h => hq ((triangular L R).unique h hp)

-- The context may identify arbitrary legs within or across columns.
theorem substitution {X Y : Type} [Fintype X] [Fintype Y]
    (network : X → Y → ZMod 2) (graph context : X → ZMod 2)
    (eq : ∀ x, ∑ y, network x y = graph x) :
    ∑ x, ∑ y, context x * network x y = ∑ x, context x * graph x := by
  simp_rw [← mul_sum, eq]

theorem self_loop : (∑ p : ZMod 2, if p = p * 1 then (1 : ZMod 2) else 0) = 0 := by
  simp [ZMod.card]
  decide

abbrev Cost := ℕ → ℕ → ℝ

def VolumeGap (vol : Cost) (δ σ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → (t:ℝ) ≤ (2:ℝ)^((n:ℝ)^σ) →
    t*(n:ℝ)^(1+δ) < vol n t

-- Realization of a padded history with simultaneous graph substitution.
def HistoryBridge (mc vol : Cost) (v : Price) (C : ℝ) : Prop :=
  ∀ n u q : ℕ, 1 ≤ n → 1 ≤ u → 4*max ((u:ℝ)*n) (mc n u) ≤ q →
    ∃ B, ∀ t : ℕ, 1 ≤ t → vol n (u*t) ≤ v q B t + C*t*q

theorem mc_power {v : Price} {mc vol : Cost}
    {ports : Prop} (yes : ports) (rank : Rectangular) (compile : Wired v)
    (clock : ports → ∃ δ σ : ℝ, 0 < δ ∧ 0 < σ ∧ VolumeGap vol δ σ)
    {C : ℝ} (hc : 0 ≤ C) (bridge : HistoryBridge mc vol v C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A l : ℝ, 0 ≤ A → 0 < l → l < δ →
    ∀ᶠ n : ℕ in atTop, ∀ u : ℕ, 1 ≤ u → (u:ℝ) ≤ (n:ℝ)^A →
      u*(n:ℝ)^(1+l) < mc n u := by
  obtain ⟨δ,σ,hd,hs,hgap⟩ := clock yes
  refine ⟨δ,hd,?_⟩
  intro A l hA hl hld
  let D := A+(1+l)
  have hD : 0 < D := by unfold D; positivity
  let ε := (δ-l)/(2*D)
  have he : 0 < ε := div_pos (by linarith) (by positivity)
  have hes : 1+l+D*ε < 1+δ := by
    have : D*ε = (δ-l)/2 := by unfold ε; field_simp
    linarith
  obtain ⟨k,hk,hcheap⟩ := graph_price rank compile he
  obtain ⟨N,hN⟩ := eventually_atTop.1 hcheap
  have bt := poly_batch (A+D*k) ((5:ℝ)^k) hs (by positivity)
  have st := absorb ((2+C)*5*(5:ℝ)^ε) hes
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop N, hgap,
    tendsto_natCast_atTop_atTop.eventually bt, tendsto_natCast_atTop_atTop.eventually st]
    with n hn hnN gap batch small
  intro u hu huA
  by_contra! bad
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu1 : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hn0 : (0:ℝ) < n := by linarith
  have hu0 : (0:ℝ) < u := by linarith
  let x := (u:ℝ)*(n:ℝ)^(1+l)
  have hnX : (n:ℝ) ≤ x := by
    have h := rpow_le_rpow_of_exponent_le hn1 (show (1:ℝ) ≤ 1+l by linarith)
    rw [rpow_one] at h
    exact h.trans (le_mul_of_one_le_left (by positivity) hu1)
  let q := ⌈4*x⌉₊
  have hq : 4*x ≤ (q:ℝ) := Nat.le_ceil _
  have hnq : n ≤ q := by exact_mod_cast (show (n:ℝ) ≤ q by linarith)
  have hq1 : 1 ≤ q := hn.trans hnq
  have hq0 : (0:ℝ) < q := by linarith
  have hq5 : (q:ℝ) ≤ 5*x := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4*x by linarith)
    unfold q
    linarith
  have hdq : (q:ℝ) ≤ 5*(n:ℝ)^D := by
    unfold D
    rw [rpow_add hn0]
    exact hq5.trans (by unfold x; gcongr)
  have hmx : 4*max ((u:ℝ)*n) (mc n u) ≤ q := by
    refine le_trans (mul_le_mul_of_nonneg_left (max_le ?_ bad) (by norm_num)) hq
    apply mul_le_mul_of_nonneg_left _ hu0.le
    simpa using rpow_le_rpow_of_exponent_le hn1 (show (1:ℝ) ≤ 1+l by linarith)
  obtain ⟨B,hB⟩ := bridge n u q hn hu hmx
  let t := q^k
  have ht : 1 ≤ t := one_le_pow₀ hq1
  have ht0 : (0:ℝ) < t := by exact_mod_cast ht
  have htB : ((u*t:ℕ):ℝ) ≤ (2:ℝ)^((n:ℝ)^σ) := by
    refine le_trans ?_ batch
    unfold t
    rw [Nat.cast_mul, Nat.cast_pow, rpow_add hn0, rpow_mul_natCast hn0.le]
    calc
      _ ≤ (n:ℝ)^A * (5*(n:ℝ)^D)^k := by gcongr
      _ = _ := by rw [mul_pow]; ring
  have lo := gap (u*t) (Nat.mul_pos hu ht) htB
  rw [Nat.cast_mul] at lo
  have hi := (hB t ht).trans (add_le_add_left (hN q (hnN.trans hnq) B t le_rfl) _)
  have hqe : (q:ℝ)^ε ≤ (5:ℝ)^ε*(n:ℝ)^(D*ε) := by
    rw [rpow_mul hn0.le, ← mul_rpow (by norm_num) (by positivity)]
    exact rpow_le_rpow hq0.le hdq he.le
  have hge := Real.one_le_rpow (show (1:ℝ) ≤ q by exact_mod_cast hq1) he.le
  have pay : 2*t*(q:ℝ)^(1+ε) + C*t*q ≤
      (u:ℝ)*t * ((2+C)*5*(5:ℝ)^ε * (n:ℝ)^(1+l+D*ε)) := by
    rw [rpow_add hq0, rpow_one, rpow_add hn0 (1+l)]
    calc
      _ ≤ (2+C)*t*q*(q:ℝ)^ε := by
        have hx := mul_le_mul_of_nonneg_left hge (show 0 ≤ C*t*q by positivity)
        linarith only [hx]
      _ ≤ (2+C)*t*(5*x)*((5:ℝ)^ε*(n:ℝ)^(D*ε)) := by gcongr
      _ = _ := by unfold x; ring
  exact (not_lt_of_ge (hi.trans (pay.trans
    (mul_le_mul_of_nonneg_left small.le (by positivity))))) lo

theorem single_mc {mc : Cost} {l : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, ∀ u : ℕ, 1 ≤ u → (u:ℝ) ≤ (n:ℝ)^(0:ℝ) →
      u*(n:ℝ)^(1+l) < mc n u) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1+l) < mc n 1 := by
  filter_upwards [h] with n hn
  simpa using hn 1 le_rfl (by simp)

end RhoFloor.Track97
