module
public import RhoFloor.Frontier.Track106Split
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
noncomputable section
namespace RhoFloor.Track106
open Finset Real

open scoped Classical
variable {I Ω : Type} [Fintype I] [Fintype Ω]

theorem expose_power (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) {G p : ℝ}
    (hg : 0 ≤ G) (hp : 1 < p) :
    G^(p-1) * ∑ i ∈ univ.filter (fun i => G < x i), x i ≤ ∑ i, x i^p := by
  rw [mul_sum]
  refine (sum_le_sum (g := fun i => x i^p) ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => rpow_nonneg (hx i) _)
  intro i hi
  have h := (mem_filter.mp hi).2
  have u := hg.trans_lt h
  apply (mul_le_mul_of_nonneg_right (rpow_le_rpow hg h.le (sub_nonneg.mpr hp.le)) u.le).trans
  rw [rpow_sub_one u.ne',div_mul_cancel₀ _ u.ne']

theorem moment_iteration (L : ℕ → ℝ) {R C : ℝ} (step : ∀ i, L (i+1) ≤ L i + C*R^i)
    (n : ℕ) : L n ≤ L 0 + C * ∑ i ∈ range n, R^i := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,mul_add,← add_assoc]; exact (step n).trans (by gcongr)

theorem moment_regimes (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    let S := ∑ i ∈ range (n+1), R^i
    (R < 1 → 1 ≤ S ∧ S ≤ 1/(1-R)) ∧ (R = 1 → S = n+1) ∧
      (1 < R → R^n ≤ S ∧ S ≤ R^n * (R/(R-1))) := by
  dsimp only
  refine ⟨fun h => ⟨?_,?_⟩,fun h => by simp [h],fun h => ⟨?_,?_⟩⟩
  · simpa using single_le_sum (f := fun i => R^i) (fun _ _ => by positivity)
      (show 0 ∈ range (n+1) by simp)
  · rw [le_div_iff₀ (by linarith),geom_sum_mul_neg]; exact sub_le_self _ (by positivity)
  · exact single_le_sum (f := fun i => R^i) (fun _ _ => by positivity) (by simp)
  rw [← mul_div_assoc,le_div_iff₀ (by linarith),geom_sum_mul,pow_succ]
  linarith

-- Two Cauchy estimates for the absolute first moment, via the third.
theorem fourth_moment {h a b d : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (cs₁ : h^2 ≤ a*b) (cs₂ : b^2 ≤ h*d) (four : d ≤ 3*h^2) :
    √(h/3) ≤ a := by
  rw [sqrt_le_iff]
  refine ⟨ha,?_⟩
  have u := pow_le_pow_left₀ (sq_nonneg h) cs₁ 2
  have v := mul_le_mul_of_nonneg_left (cs₂.trans (mul_le_mul_of_nonneg_left four hh.le)) (sq_nonneg a)
  apply le_of_mul_le_mul_left _ (pow_pos hh 3)
  linarith only [u,v]

theorem sign_step (x h : ℝ) :
    ((x+h)^2 + (x-h)^2)/2 = x^2+h^2 ∧
    ((x+h)^4 + (x-h)^4)/2 = x^4+6*x^2*h^2+h^4 := by
  constructor <;> ring

theorem four_lipschitz (x y : ℝ) :
    |(|x+2|+|y-2|) - (|x|+|y|)| ≤ 4 := by
  rw [abs_le]; constructor <;> grind

theorem fair_increment (x y t : ℝ) (gap : |x-y| ≤ 4) :
    (exp (t*(x-(x+y)/2)) + exp (t*(y-(x+y)/2)))/2 ≤ exp (2*t^2) := by
  let a := t*(x-y)/2
  have u : t*(x-(x+y)/2) = a := by unfold a; ring
  have v : t*(y-(x+y)/2) = -a := by unfold a; ring
  rw [u,v,← cosh_eq]
  refine (cosh_le_exp_half_sq a).trans (exp_le_exp.mpr ?_)
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) gap 2) (sq_nonneg t)
  rw [sq_abs] at e
  unfold a
  linarith only [e]

theorem martingale_product (M : ℕ → ℝ) (t : ℝ) (init : M 0 = 1)
    (step : ∀ i, M (i+1) ≤ exp (2*t^2)*M i) (n : ℕ) :
    M n ≤ exp (2*n*t^2) := by
  induction n with
  | zero => simp [init]
  | succ n ih =>
    apply (step n).trans
    apply (mul_le_mul_of_nonneg_left ih (exp_pos _).le).trans
    rw [← exp_add]; push_cast; exact le_of_eq (by congr 1; ring)

theorem optimized_tail {E u P : ℝ} (he : 0 < E)
    (markov : ∀ t : ℝ, P ≤ exp (2*E*t^2-t*u)) :
    P ≤ exp (-(u^2)/(8*E)) := by
  apply (markov (u/(4*E))).trans_eq
  congr 1
  field_simp
  ring

theorem simultaneous_choice (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (bad : I → Ω → Prop) [∀ i, DecidablePred (bad i)] (b : I → ℝ)
    (tails : ∀ i, ∑ x, (if bad i x then w x else 0) ≤ b i)
    (budget : ∑ i, b i < 1) :
    ∃ x, ∀ i, ¬bad i x := by
  by_contra! cover
  have h := (sum_le_sum (s := univ) fun i _ => tails i).trans_lt budget
  rw [sum_comm] at h
  apply (not_lt_of_ge (le_of_eq total.symm)) (lt_of_le_of_lt _ h)
  refine sum_le_sum fun x _ => ?_
  obtain ⟨i,hi⟩ := cover x
  have e := single_le_sum (f := fun j => if bad j x then w x else 0)
    (fun j _ => by split; exact hw x; exact le_rfl) (mem_univ i)
  simpa [hi] using e

theorem partition_budget {N M : ℝ} (hn : 0 < N) (hm : 0 < M)
    (few : (Fintype.card I : ℝ) ≤ exp (N/(600*M))) :
    ∑ _ : I, exp (-N/(288*M)) < 1 := by
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right few (exp_pos _).le).trans_lt
  rw [← exp_add,exp_lt_one_iff]
  field_simp
  linarith

theorem add_rank {K A : Type} [Field K] [Fintype A] (X Y : Matrix A A K) :
    (X+Y).rank ≤ X.rank + Y.rank := by
  have sub : LinearMap.range (X+Y).mulVecLin ≤ X.mulVecLin.range ⊔ Y.mulVecLin.range := by
    rintro _ ⟨v,rfl⟩
    rw [Matrix.mulVecLin_apply,Matrix.add_mulVec]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨v,rfl⟩) (Submodule.mem_sup_right ⟨v,rfl⟩)
  have a := Submodule.finrank_mono sub
  have b := Submodule.finrank_sup_add_finrank_inf_eq X.mulVecLin.range Y.mulVecLin.range
  unfold Matrix.rank
  omega

theorem rank_union {K A : Type} [Field K] [Fintype A] [DecidableEq A]
    (terms : I → Matrix A A K) (identity : ∑ i, terms i = 1) (cost : ℕ)
    (localRank : ∀ i, (terms i).rank ≤ cost) :
    Fintype.card A ≤ Fintype.card I * cost := by
  have h (s : Finset I) : (∑ i ∈ s, terms i).rank ≤ s.card*cost := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi,add_mul,one_mul,add_comm (s.card*cost)]
      exact (add_rank _ _).trans (Nat.add_le_add (localRank i) ih)
  simpa [identity] using h univ

theorem symbolic_cut {E U Z loss : ℕ} (capacity : loss ≤ E)
    (rank : 2^E ≤ 2^(U+Z) * (2:ℕ)^(E-loss)) : loss ≤ U+Z := by
  rw [← pow_add,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at rank
  omega

-- A uniform finite form, with M chosen so that the main term exceeds public cost by 2N.
theorem forest_quadratic {N G B M U Z C d b c q δ : ℝ}
    (n : 0 < N) (m : 0 < M) (hd : 0 < d) (_hb : 0 ≤ B)
    (scale : δ*q^2 ≤ M) (publicCost : U ≤ C*N)
    (skeleton : Z ≤ d*G*N/M) (overlap : 3*B*b ≤ N)
    (choice : C+2 ≤ c*B/√M) (cut : B*(c*N/√M - 3*b) ≤ U+Z) :
    δ*q^2/d ≤ G := by
  have a := mul_le_mul_of_nonneg_right choice n.le
  have h : N ≤ d*G*N/M := by
    linarith only [a,overlap,publicCost,skeleton,cut,
      show c*B/√M*N = B*(c*N/√M) by ring]
  rw [le_div_iff₀ m] at h
  rw [div_le_iff₀ hd]
  apply scale.trans
  apply le_of_mul_le_mul_right _ n
  linarith

-- Cyclic orientation of the nine edges. Each matched pair has opposite imbalances.
def leftEnd (i j : Fin 3) : ℤ := if i = j then -1 else 1

theorem cubic_witness :
    (∀ i, ∑ j, leftEnd i j = 1) ∧ (∀ j, ∑ i, -leftEnd i j = -1) ∧
    (2:ℕ)^9 = 8*2^(9-3) := by
  refine ⟨?_,?_,by decide⟩
  · intro i; fin_cases i <;> norm_num [Fin.sum_univ_three,leftEnd]
  intro j; fin_cases j <;> norm_num [Fin.sum_univ_three,leftEnd]

theorem product_cut {I : Type} [Fintype I] (L R : I → ℕ) (E : ℕ)
    (bits : ∑ i, (L i+R i) = 2*E) :
    2*(∑ i, min (L i) (R i)) + ∑ i, (L i - R i + (R i - L i)) = 2*E := by
  rw [← bits,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by omega

theorem detached_charge {N M C cuts G b U Z B : ℕ} (_large : 0 < M)
    (pieces : cuts*M ≤ C*N) (shared : Z ≤ G*cuts) (move : b ≤ cuts)
    (rank : B*N ≤ U+Z+3*B*b) :
    B*N*M ≤ U*M+(G+3*B)*(C*N) := by
  have h : B*N ≤ U+(G+3*B)*cuts := by nlinarith
  apply (Nat.mul_le_mul_right M h).trans
  rw [add_mul,mul_assoc (G+3*B)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ pieces) _

end RhoFloor.Track106
