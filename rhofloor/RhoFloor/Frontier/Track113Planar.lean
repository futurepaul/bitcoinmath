module
public import Mathlib.Tactic.LinearCombination
public import RhoFloor.Frontier.Track113Adaptive
public import RhoFloor.Frontier.Track113Width
public import RhoFloor.Frontier.Track113Mixtures
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace RhoFloor.Track113

open Real Finset

theorem zigzag_size (k : ℕ) (hk : 2 ≤ k) :
    (5*(k/2)-4) + (5*((k+1)/2)-4) + 4 = 5*k-4 := by omega

theorem zigzag_induction (lam : ℕ → ℝ) (base : lam 1 = 0) (nonneg : ∀ k, 0 ≤ lam k)
    (step : ∀ k, 2 ≤ k → lam k ≤ (max (lam (k/2)) (lam ((k+1)/2)))^2 + 2/1000 + 1/10^6)
    (k : ℕ) (hk : 0 < k) : lam k ≤ 1/100 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases e : k = 1
    · rw [e,base]; norm_num
    have a : max (lam (k/2)) (lam ((k+1)/2)) ≤ 1/100 :=
      max_le (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))
    have b := pow_le_pow_left₀ ((nonneg _).trans (le_max_left _ _)) a 2
    linarith [step k (by omega)]

def layerEdge (k a b : Fin 5) := b = a+k ∨ a = b+k

theorem two_banks : ∀ a b : Fin 5, ¬ (layerEdge 1 a b ∧ layerEdge 2 a b) ∧
    ¬layerEdge 1 a a ∧ ¬layerEdge 2 a a := by unfold layerEdge; decide +kernel

theorem partition_mass {I : Type} [Fintype I] (p q : I → ℝ) (hp : Law p) (hq : Law q)
    (thin : ∀ i, q i ≤ 5/1000) :
    (∑ i, (p i*q i + √(p i)*√(q i)/100)) ≤ 0.015 := by
  have cs := Real.sum_sqrt_mul_sqrt_le univ hp.1 hq.1
  rw [hp.2,hq.2,sqrt_one] at cs
  have u := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (thin i) (hp.1 i)
  rw [← sum_mul,hp.2] at u
  simp only [sum_add_distrib,div_eq_mul_inv,← sum_mul]
  linarith

theorem greedy_tail (k : ℕ) (pos : 0 < k) (a b : ℝ)
    (mass : a ≤ 0.015) (keep : 1/2 ≤ b) :
    a/b ≤ 0.03 ∧ (5*exp 1*0.03)^k < 1 := by
  constructor
  · rw [div_le_iff₀ (by linarith)]; linarith
  exact pow_lt_one₀ (by positivity) (by linarith [exp_one_lt_three]) pos.ne'

theorem hit_formula (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
    (a:ℤ)+b-a*b = if a+b = 0 then 0 else 1 := by
  interval_cases a <;> interval_cases b <;> decide

theorem disk_series : HasSum (fun j : ℕ => ((j:ℝ)+1)^2*(1/2:ℝ)^j) 12 := by
  have h : ‖(1/2:ℝ)‖ < 1 := by norm_num
  have e := ((hasSum_sq_mul_geometric_of_norm_lt_one h).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one h).mul_left 2)).add
    (hasSum_geometric_of_norm_lt_one h)
  convert e using 1
  · funext j; ring
  · norm_num

theorem selector_tree (n c : ℝ) (hn : 0 ≤ n) (hc : 0 ≤ c) (h : ℕ)
    (bill : ℕ → ℝ) (node : ∀ j < h, bill j ≤ c*n*((j:ℝ)+1)^2*(1/2:ℝ)^j) :
    4*(∑ j ∈ range h, bill j) ≤ 48*c*n := by
  have u := sum_le_sum (s := range h) fun j hj => node j (mem_range.mp hj)
  simp only [mul_assoc,← mul_sum] at u
  have b := sum_le_hasSum (range h) (fun i _ => by positivity) disk_series
  linarith [mul_le_mul_of_nonneg_left b (mul_nonneg hc hn)]

-- The primal/dual edge remainder and the number of affected root paths.
theorem surface_paths (v e f g r : ℕ) (tree : 1 ≤ v) (dual : 1 ≤ f)
    (euler : v+f+2*g = e+2) :
    e-(v-1)-(f-1) = 2*g ∧ (3+2*(2*g))*(r+1) ≤ 4*(g+1)*(r+1) := by
  exact ⟨by omega,Nat.mul_le_mul_right _ (by omega)⟩

theorem genus_separator (v G k : ℝ) (hg : 0 < G) (big : G ≤ v)
    (lower : √v ≤ k*√G) (upper : k*√G ≤ √v+√G) :
    v/k + 4*G*(k+1) ≤ 13*√(G*v) := by
  have hv := hg.trans_le big
  have pk : 0 < k := pos_of_mul_pos_left ((sqrt_pos.mpr hv).trans_le lower) (sqrt_nonneg _)
  rw [sqrt_mul hg.le]
  have a : v/k ≤ √G*√v := by
    rw [div_le_iff₀ pk]
    nlinarith [mul_le_mul_of_nonneg_right lower (sqrt_nonneg v),sq_sqrt hv.le]
  have b := mul_le_mul_of_nonneg_left upper (sqrt_nonneg G)
  have d := mul_le_mul_of_nonneg_left (sqrt_le_sqrt big) (sqrt_nonneg G)
  nlinarith [sq_sqrt hg.le,congrArg (fun u => k*u) (sq_sqrt hg.le)]

theorem recursive_separator (s : ℕ → ℝ) (K ρ : ℝ) (h : ℕ) (hk : 0 ≤ K)
    (r : 0 ≤ ρ) (small : ρ < 1) (level : ∀ j < h, s j ≤ K*ρ^j) :
    (∑ j ∈ range h, s j) ≤ K/(1-ρ) := by
  apply (sum_le_sum (s := range h) fun i hi => level i (mem_range.mp hi)).trans
  rw [← mul_sum,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ hk
  exact sum_le_hasSum _ (fun i _ => by positivity) (hasSum_geometric_of_lt_one r small)

theorem genus_floor (n g V K : ℝ) (ng : 0 ≤ g) (input : n ≤ V) (hn : 0 ≤ n)
    (expose : n ≤ K*√((g+1)*V)) :
    n+n^2/(g+1) ≤ (1+K^2)*V := by
  have v := hn.trans input
  have a := pow_le_pow_left₀ hn expose 2
  rw [mul_pow,sq_sqrt (by positivity)] at a
  have b : n^2/(g+1) ≤ K^2*V := by rw [div_le_iff₀ (by positivity)]; linarith
  linarith

theorem planar_rates (n S P K C : ℝ) (hn : 0 ≤ n) (term : n ≤ S)
    (tree : S ≤ 48*C*n) (positive : n ≤ K*√P) (p0 : 0 ≤ P)
    (edgeCircuit : P ≤ 10*(C*n)^2) :
    n ≤ S ∧ S ≤ 48*C*n ∧ n^2 ≤ K^2*P ∧ P ≤ 10*C^2*n^2 := by
  have h := pow_le_pow_left₀ hn positive 2
  rw [mul_pow,sq_sqrt p0] at h
  exact ⟨term,tree,h,by linarith⟩

theorem tied_loss (B N moved s c crossings : ℕ) (many : B*N ≤ crossings+B*moved)
    (tie : moved ≤ c*s) : B*N ≤ crossings+B*(c*s) :=
  many.trans (Nat.add_le_add_left (Nat.mul_le_mul_left B tie) _)

theorem dense_piece (n k a b info : ℕ) (kn : k = n/4) (size : 0 < n)
    (before : 16*a < n) (small : 32*b ≤ n) (stop : n ≤ 16*(a+b))
    (density : k*(a+b) ≤ n*info) :
    32*(a+b) ≤ 3*n ∧ k ≤ 16*info ∧ 4*k ≤ n := by
  have h := Nat.mul_le_mul_left k stop
  refine ⟨by omega,?_,by omega⟩
  apply le_of_mul_le_mul_left _ size
  nlinarith

theorem distance_projection {C A B : Type} (left : C → A) (right : C → B)
    (dist : C → C → ℕ) (n s : ℕ) (short : 32*s ≤ 3*n)
    (distance : ∀ x y, x ≠ y → n < 8*dist x y)
    (localize : ∀ x y, right x = right y → dist x y ≤ s) :
    Function.Injective right ∧ ∀ x y, right x = right y → left x = left y := by
  have inj : Function.Injective right := by
    intro x y e
    by_contra h
    have := distance x y h
    have := localize x y e
    omega
  exact ⟨inj,fun _ _ h => congrArg left (inj h)⟩

theorem code_fidelity {I J : Type} [Fintype I] [Fintype J] (u : I → ℝ)
    (v : J → ℝ) (M : I → J → ℝ) (k : ℕ)
    (hu : ∑ i, u i^2 = 1) (hv : ∑ j, v j^2 = 1)
    (rows : ∀ i, ∑ j, M i j^2 ≤ 1/(2:ℝ)^((k:ℝ)/16))
    (orth : ∀ i t, i ≠ t → ∀ j, M i j * M t j = 0) :
    ∑ j, (∑ i, u i*M i j)*v j ≤ √(1/(2:ℝ)^((k:ℝ)/16)) := by
  classical
  have sq (j) : (∑ i, u i*M i j)^2 = ∑ i, u i^2*M i j^2 := by
    rw [sq,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,sum_eq_single i]
    · ring
    · intro t _ ne
      linear_combination u i*u t*orth i t ne.symm j
    · simp
  apply le_sqrt_of_sq_le
  apply (sum_mul_sq_le_sq_mul_sq univ (fun j => ∑ i, u i*M i j) v).trans
  simp_rw [hv,mul_one,sq]
  rw [sum_comm]
  simp_rw [← mul_sum]
  apply (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (rows i) (sq_nonneg (u i)))).trans
  rw [← sum_mul,hu,one_mul]

end RhoFloor.Track113
