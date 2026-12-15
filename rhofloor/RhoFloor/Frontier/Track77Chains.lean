module

public import RhoFloor.Frontier.Track77Growth
public import Mathlib.Analysis.SpecificLimits.Fibonacci

@[expose] public section
noncomputable section
namespace RhoFloor.Track77
open Filter Topology Real

/-- A heavy spine is read from the seed upwards. Each entry is the
exponent of the lighter parent. Sharing in the original DAG is immaterial. -/
def degree (l : List ℕ) := 1 + l.sum

def cost : List ℕ → ℕ
  | [] => 0
  | q :: l => degree (q :: l) + cost l

def Legal : List ℕ → Prop
  | [] => True
  | q :: l => 0 < q ∧ q ≤ degree l ∧ Legal l

def Balanced : List ℕ → Prop
  | [] => True
  | q :: l => q = degree l ∧ Balanced l

theorem degree_step (q : ℕ) (l : List ℕ) : degree (q :: l) = degree l + q := by
  simp [degree,add_comm q,add_assoc]

/-- Sharp finite inequality including the endpoint correction. -/
theorem spine_optimal (l : List ℕ) (h : Legal l) :
    2 * degree l ≤ cost l + 2 ∧ (cost l + 2 = 2 * degree l ↔ Balanced l) := by
  induction l with
  | nil => simp [degree,cost,Balanced]
  | cons q l ih =>
    obtain ⟨_,hq,hl⟩ := h
    obtain ⟨hi,he⟩ := ih hl
    rw [cost,degree_step,Balanced,← he]
    constructor
    · omega
    · omega

theorem balanced_degree (l : List ℕ) (h : Balanced l) : degree l = 2 ^ l.length := by
  induction l with
  | nil => simp [degree]
  | cons q l ih =>
    obtain ⟨hq,hl⟩ := h
    rw [degree_step,hq,ih hl,List.length_cons,pow_succ]
    omega

/-- A block of steps repeated at successively scaled exponents pays
cost/(degree-1) per net unit of growth. -/
def factor (l : List ℕ) := (cost l : ℝ) / (degree l - 1 : ℝ)

theorem unique_minimum {l : List ℕ} (h : Legal l) (hd : 1 < degree l) :
    2 ≤ factor l ∧ (factor l = 2 ↔ Balanced l) := by
  have hp : 0 < (degree l : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hd)
  obtain ⟨hi,he⟩ := spine_optimal l h
  rw [factor, le_div_iff₀ hp, div_eq_iff hp.ne', ← he]
  have hc : 2 * (degree l : ℝ) ≤ cost l + 2 := by exact_mod_cast hi
  refine ⟨by linarith,?_⟩
  rw [← Nat.cast_inj (R := ℝ)]
  push_cast
  constructor <;> intro e <;> linarith

def repeatBlock (l : List ℕ) : ℕ → List ℕ
  | 0 => []
  | j+1 => (l.map (fun q => q * degree (repeatBlock l j))) ++ repeatBlock l j

theorem block_accounting (l a : List ℕ) :
    let u := l.map (fun q => q * degree a) ++ a
    degree u = degree l * degree a ∧ cost u = cost l * degree a + cost a := by
  induction l with
  | nil => simp [degree,cost]
  | cons q l ih =>
    simp only [List.map_cons,List.cons_append,cost,degree_step]
    obtain ⟨hd,hc⟩ := ih
    rw [hd,hc]
    constructor <;> ring

theorem repeat_cost (l : List ℕ) (j : ℕ) :
    degree (repeatBlock l j) = degree l ^ j ∧
    cost (repeatBlock l j) * (degree l - 1 : ℝ) =
      cost l * ((degree l : ℝ)^j - 1) := by
  induction j with
  | zero => simp [repeatBlock,degree,cost]
  | succ j ih =>
    obtain ⟨hd,hc⟩ := block_accounting l (repeatBlock l j)
    change degree (repeatBlock l (j+1)) = _ at hd
    change cost (repeatBlock l (j+1)) = _ at hc
    rw [hd,hc,ih.1,pow_succ,pow_succ]
    push_cast
    exact ⟨mul_comm _ _,by linarith [ih.2]⟩

theorem repeat_limit (l : List ℕ) (hd : 1 < degree l) :
    Tendsto (fun j => (cost (repeatBlock l j) : ℝ) / degree (repeatBlock l j))
      atTop (𝓝 (factor l)) := by
  have hp : (1:ℝ) < degree l := by exact_mod_cast hd
  have hn := sub_pos.mpr hp
  have z := tendsto_const_nhds.div_atTop (a := (1:ℝ)) (tendsto_pow_atTop_atTop_of_one_lt hp)
  have t := (z.const_sub 1).const_mul (factor l)
  rw [sub_zero,mul_one] at t
  apply t.congr'
  filter_upwards with j
  rw [(repeat_cost l j).1,Nat.cast_pow,factor]
  have dp : (0:ℝ) < degree l := by linarith
  field_simp
  linarith [(repeat_cost l j).2]

theorem example_factors :
    factor [1] = 2 ∧ factor [1,1] = 5/2 ∧ (2:ℝ) < 5/2 := by
  norm_num [factor,degree,cost]

theorem fixed_base (j : ℕ) :
    degree (List.replicate j 1) = j+1 ∧ 2 * cost (List.replicate j 1) = j * (j+3) := by
  induction j with
  | zero => simp [degree,cost]
  | succ j ih =>
    rw [List.replicate_succ,cost,degree_step,ih.1]
    exact ⟨rfl,by linarith [ih.2]⟩

/-- With Fibonacci parents the running spine cost telescopes. -/
theorem fibonacci_cost (j : ℕ) :
    (∑ i ∈ Finset.range j, Nat.fib (i+3)) + 3 = Nat.fib (j+4) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Finset.sum_range_succ,show j+1+4 = j+3+2 by omega,Nat.fib_add_two (n := j+3),show j+3+1 = j+4 by omega]
    omega

theorem fibonacci_limit :
    Tendsto (fun j : ℕ =>
      ((∑ i ∈ Finset.range j, Nat.fib (i+3) : ℕ) : ℝ) / Nat.fib (j+2))
      atTop (𝓝 (Real.goldenRatio + 1)) := by
  have f : Tendsto (fun j : ℕ => (Nat.fib (j+2) : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
      (show Tendsto (fun j : ℕ => Nat.fib (j+2)) atTop atTop from ?_)
    apply tendsto_atTop_mono' _ _ tendsto_id
    filter_upwards [eventually_ge_atTop 3] with j hj
    exact le_trans (Nat.le_add_right j 2) (Nat.le_fib_self (by omega))
  have t := ((tendsto_fib_succ_div_fib_atTop.comp (tendsto_add_atTop_nat 2)).add_const 1).sub
    (tendsto_const_nhds.div_atTop (a := (3:ℝ)) f)
  rw [sub_zero] at t
  apply t.congr'
  filter_upwards with j
  have hp : 0 < (Nat.fib (j+2) : ℝ) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have e := fibonacci_cost j
  rw [Nat.fib_add_two (n := j+2)] at e
  have eq : ((∑ i ∈ Finset.range j, Nat.fib (i+3) : ℕ) : ℝ) + 3 =
      Nat.fib (j+2) + (Nat.fib (j+3) : ℝ) := by exact_mod_cast e
  simp only [Function.comp_apply]
  field_simp
  linarith

theorem fixed_base_limit :
    Tendsto (fun j : ℕ => (cost (List.replicate j 1) : ℝ) /
      degree (List.replicate j 1)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ (tendsto_natCast_atTop_atTop.atTop_div_const
    (by norm_num : (0:ℝ) < 2))
  filter_upwards with j
  rw [(fixed_base j).1,Nat.cast_add,Nat.cast_one]
  have h : 2 * (cost (List.replicate j 1) : ℝ) = j * (j + 3 : ℝ) := by
    exact_mod_cast (fixed_base j).2
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem fibonacci_factor {φ : ℝ} (hp : 1 < φ) (he : φ^2 = φ+1) :
    φ / (φ-1) = φ+1 ∧ 5/2 < φ+1 := by
  rw [div_eq_iff (sub_pos.mpr hp).ne']
  exact ⟨by linarith,by nlinarith⟩

end RhoFloor.Track77
