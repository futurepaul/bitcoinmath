module
public import RhoFloor.Frontier.Track116Singleton
public import RhoFloor.Frontier.Track112Consequences
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

@[expose] public section
noncomputable section
namespace RhoFloor.Track118
open Finset Track112 Track116
open scoped Classical

open Track105 Module
def tuples (e z : ℕ) := ∏ i ∈ range z, (2^e-2^i)

theorem tuple_count (e z : ℕ) (fit : z ≤ e) :
    2^(z*(e-1)) ≤ tuples e z := by
  rw [mul_comm,pow_mul]
  conv => lhs; arg 2; rw [← card_range z]
  rw [← prod_const]
  apply prod_le_prod
  intro i hi
  have li := mem_range.mp hi
  have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show i ≤ e-1 by omega)
  have q : 2^e = 2^(e-1)*2 := by rw [← pow_succ,show e-1+1=e by omega]
  omega

-- Restrict each column independently. Surjectivity is preserved through
-- the invertible affine change of the original word.
theorem independent_columns {m k z : ℕ} (r : Cube m →ₗ[Bit] Cube z)
    (onto : Function.Surjective r) (change : Cube (m*k) ≃ (Fin k → Cube m))
    (target : Fin k → Cube z) :
    2^(z*k) * #{x | ∀ i, r (change x i) = target i} = 2^(m*k) := by
  let f := fun w : Fin k → Cube m => fun i => r (w i)
  have h : Function.Surjective f := by
    intro y
    choose u hu using onto
    exact ⟨fun i => u (y i),funext fun _ => hu _⟩
  have e := uniform_projection f (by intros; funext; simp [f]) h {target}
  have eq : #{x | ∀ i, r (change x i) = target i} = #{w | f w ∈ ({target} : Finset _)} := by
    apply card_bij' (fun x _ => change x) (fun w _ => change.symm w) <;> simp [f,funext_iff]
  rw [eq]
  simpa only [card_singleton,one_mul,Cube,Fintype.card_fun,Fintype.card_fin,
    show Fintype.card Bit = 2 by decide,← pow_mul] using e

theorem affine_prefix {X Y : Type} [AddCommGroup X] [Module Bit X] [Fintype X]
    [AddCommGroup Y] [Module Bit Y] (R : X →ₗ[Bit] Y) (target offset : Y) :
    #{x | R x + offset = target} =
      if target-offset ∈ LinearMap.range R then
        2^(finrank Bit X-finrank Bit (LinearMap.range R)) else 0 := by
  simp_rw [← eq_sub_iff_add_eq]
  exact affine_solve _ _

-- The counter for a tuple is the number of solutions to its affine
-- equations after the given prefix. Zero includes inconsistent prefixes.
structure Transform (M : ℕ) where
  m : ℕ
  k : ℕ
  z : ℕ
  e : ℕ
  shape : m*k = M
  loss : 1 ≤ z ∧ z ≤ e ∧ e ≤ m ∧ m ≤ k
  rank : List Bool → ℕ
  count : ℕ
  choices : count ≤ 2^(z*m)
  solutions : Fin count → List Bool → ℕ
  root : ∀ i, solutions i [] = 2^(M-z*k)
  splitAt : ∀ i x, x.length < M →
    solutions i (x++[false])+solutions i (x++[true]) = solutions i x
  kernel : ∀ x, x.length = M → rank x ≤ m-e → tuples e z ≤ ∑ i, solutions i x

variable {M : ℕ}

def weight (a : Transform M) (x : List Bool) :=
  2^(M-a.z*(a.e-1)) * ∑ i, a.solutions i x

theorem weight_recurrence (a : Transform M) (x : List Bool) (hx : x.length < M) :
    weight a (x++[false]) + weight a (x++[true]) = weight a x := by
  unfold weight
  rw [← mul_add,← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun i _ => a.splitAt i x hx)

theorem weight_bounds (a : Transform M) (b : ℕ)
    (gap : b ≤ a.z*(a.k-a.m+a.e-1)) :
    weight a [] * 2^b ≤ 2^(M+M) ∧
    ∀ x, x.length = M → a.rank x ≤ a.m-a.e → 2^M ≤ weight a x := by
  obtain ⟨pos,ze,em,mk⟩ := a.loss
  have m := a.shape
  have fit : a.z*a.k ≤ M := (Nat.mul_le_mul_right _ (ze.trans em)).trans m.le
  have dim : a.z*(a.e-1) ≤ M := (Nat.mul_le_mul_left _ (by omega : a.e-1 ≤ a.k)).trans fit
  constructor
  · simp only [weight,a.root,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a.choices))).trans
    simp only [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have diff : a.z*(a.k-a.m+a.e-1) + a.z*a.m = a.z*a.k + a.z*(a.e-1) := by
      rw [← mul_add,← mul_add]; congr 1; omega
    omega
  intro x len low
  apply le_trans _ (Nat.mul_le_mul_left _ ((tuple_count _ _ ze).trans (a.kernel x len low)))
  rw [← pow_add,Nat.sub_add_cancel dim]

def totalWeight (maps : List (Transform M)) (x : List Bool) :=
  ∑ i : Fin maps.length, weight (maps.get i) x

theorem descent_bound (μ : List Bool → ℕ) (n : ℕ)
    (split : ∀ x : List Bool, x.length < n → μ (x++[false])+μ (x++[true]) = μ x) :
    (descend μ n).length = n ∧ μ (descend μ n)*2^n ≤ μ [] := by
  induction n with
  | zero => simp [descend]
  | succ n ih =>
    obtain ⟨len,small⟩ := ih fun x hx => split x (by omega)
    let x := descend μ n
    have h := split x (by unfold x; omega)
    have step : 2*μ (x++[smaller μ x]) ≤ μ x := by
      by_cases l : μ (x++[true]) < μ (x++[false]) <;> simp [smaller,l] <;> omega
    refine ⟨by simp [descend,len],?_⟩
    rw [descend,pow_succ,mul_comm (2^n),← mul_assoc,mul_comm _ 2]
    exact (Nat.mul_le_mul_right _ step).trans small

theorem avoid_ranks (maps : List (Transform M)) (c N : ℕ) (pos : 1 ≤ N)
    (few : maps.length ≤ 2^(c*N))
    (gap : ∀ a ∈ maps, (c+2)*N ≤ a.z*(a.k-a.m+a.e-1)) :
    let out := descend (totalWeight maps) M
    out.length = M ∧ ∀ a ∈ maps, a.m-a.e < a.rank out := by
  let μ := totalWeight maps
  let b := (c+2)*N
  have start : μ [] * 2^b < 2^(M+M) * 2^b := by
    unfold μ totalWeight
    rw [sum_mul]
    apply lt_of_le_of_lt (sum_le_sum (fun i _ => (weight_bounds _ b (gap _ (maps.get_mem i))).1))
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (few.trans_lt (Nat.pow_lt_pow_right (by decide)
      (show c*N < b by unfold b; nlinarith))) (by positivity)
  have start' := Nat.lt_of_mul_lt_mul_right start
  obtain ⟨len,bound⟩ := descent_bound μ M (by
    intro x hx
    unfold μ totalWeight
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => weight_recurrence _ _ hx)
  refine ⟨len,?_⟩
  intro a ha
  by_contra! low
  have paid := (weight_bounds _ b (gap _ ha)).2 _ len low
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
  have under : weight (maps.get i) (descend μ M) ≤ μ (descend μ M) :=
    single_le_sum (f := fun j => weight (maps.get j) (descend μ M))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [pow_add] at start'
  exact start'.not_ge ((Nat.mul_le_mul_right _ (paid.trans under)).trans bound)

theorem fixed_enumerator (M : ℕ → ℕ) (c clock : ℕ) (enumerate : ∀ N, List (Transform (M N)))
    (uniform : ∀ᶠ N in Filter.atTop, (enumerate N).length ≤ 2^(c*N) ∧
      ∀ a ∈ enumerate N, a.z*a.m ≤ clock*N ∧ (c+2)*N ≤ a.z*(a.k-a.m+a.e-1)) :
    ∃ print : ℕ → List Bool, ∀ᶠ N in Filter.atTop, (print N).length = M N ∧
      ∀ a ∈ enumerate N, a.m-a.e < a.rank (print N) := by
  refine ⟨fun N => descend (totalWeight (enumerate N)) (M N),?_⟩
  filter_upwards [uniform,Filter.eventually_ge_atTop 1] with N h hn
  exact avoid_ranks _ c N hn h.1 (fun a ha => (h.2 a ha).2)

-- Apply rank-nullity to the map sending left coefficients to the row sum.
theorem annihilator_count {m k e z : ℕ} (rows : Cube m →ₗ[Bit] Cube k)
    (ze : z ≤ e) (em : e ≤ m) (rank : finrank Bit (LinearMap.range rows) ≤ m-e) :
    tuples e z ≤ Nat.card {s : Fin z → LinearMap.ker rows // LinearIndependent Bit s} := by
  have dim := rows.finrank_range_add_finrank_ker
  rw [show finrank Bit (Cube m) = m by simp [Cube]] at dim
  have large : e ≤ finrank Bit (LinearMap.ker rows) := by omega
  rw [card_linearIndependent (ze.trans large),show Fintype.card Bit = 2 by decide]
  unfold tuples
  rw [← Fin.prod_univ_eq_prod_range]
  exact prod_le_prod fun _ _ => Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) large) _

end RhoFloor.Track118
