module
public import RhoFloor.Frontier.Track103Threshold

@[expose] public section
noncomputable section
namespace RhoFloor.Track103
open Finset Real Filter Topology

def side (n i : ℕ) := n/2^(i+2)

theorem direct_sum_size (n l : ℕ) : 2 * ∑ i ∈ range l, side n i ≤ n := by
  induction l generalizing n with
  | zero => simp
  | succ l ih =>
    have shift (i : ℕ) : side n (i+1) = side (n/2) i := by
      unfold side; rw [Nat.div_div_eq_div_mul,← pow_succ']
    rw [sum_range_succ']
    simp_rw [shift]
    have := ih (n/2)
    change 2*(_+n/4) ≤ n
    omega

theorem tiling_ratio (n i : ℕ) (big : 2^(i+2) ≤ n) :
    1 ≤ side n i ∧ n ≤ 2^(i+3)*side n i := by
  have p : 1 ≤ side n i := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using big)
  have t := Nat.lt_mul_div_succ n (show 0 < (2:ℕ)^(i+2) by positivity)
  change n < 2^(i+2)*(side n i + 1) at t
  rw [show i+3 = i+2+1 by rfl,pow_succ]
  exact ⟨p,t.le.trans (by nlinarith [Nat.mul_le_mul_left (2^(i+2)) p])⟩

-- u n x i is the minimum normalized trivalent cost through n^i.
-- mc n x is single-copy MC divided by n. The constants may depend on i.
def all_windows {X : ℕ → Type} (u : (n : ℕ) → X n → ℕ → ℝ) (f : ℕ → ℝ)
    (x : ∀ n, X n) : Prop :=
  ∀ i : ℕ, 1 ≤ i → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c*f n ≤ u n (x n) i

def obstructionSet (v : MatrixCost) (f : ℕ → ℝ) : Prop :=
  ∃ I : Set ℕ, (∃ᶠ n : ℕ in atTop, n ∈ I) ∧ ∀ i : ℕ, 1 ≤ i →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, n ∈ I → 16 ≤ n ∧ c*f n ≤ worst v n (n^i)

theorem subsequence_criterion {X : ℕ → Type} (mc : (n : ℕ) → X n → ℝ)
    (u : (n : ℕ) → X n → ℕ → ℝ) (v : MatrixCost) (f : ℕ → ℝ)
    (hf : ∀ᶠ n in atTop, 1 ≤ f n)
    (closure : ∀ C : ℝ, ∀ i : ℕ, 1 ≤ i → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n : ℕ in atTop, ∀ x, mc n x ≤ C → u n x i ≤ K*worst v n (n^i))
    (tiling : ∀ i : ℕ, 1 ≤ i → ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      worst v n (n^i) ≤ D*worst v (side n i) (n^i))
    (pack : ∃ (x : ∀ n, X n) (C : ℝ), (∀ᶠ n : ℕ in atTop, mc n (x n) ≤ C) ∧
      ∀ i : ℕ, 1 ≤ i → ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop, 1 ≤ side n i →
        worst v (side n i) (n^i) ≤ L*u n (x n) i)
    (counting : ∃ y, all_windows u f y) :
    (∀ x, all_windows u f x → Tendsto (fun n => mc n (x n)) atTop atTop) ↔
      ¬obstructionSet v f := by
  classical
  constructor
  · rintro force ⟨I,infI,onI⟩
    obtain ⟨x,C,cheap,pin⟩ := pack
    obtain ⟨y,offI⟩ := counting
    let z := fun n => if n ∈ I then x n else y n
    have lower : all_windows u f z := by
      intro i hi
      obtain ⟨a,ha,lb⟩ := onI i hi
      obtain ⟨b,hb,other⟩ := offI i hi
      obtain ⟨D,hd,tile⟩ := tiling i hi
      obtain ⟨L,hl,block⟩ := pin i hi
      refine ⟨min (a/(D*L)) b,lt_min (by positivity) hb,?_⟩
      filter_upwards [hf,lb,other,tile,block,eventually_ge_atTop (2^(i+2))] with n hn s t r h m
      have p : 0 ≤ f n := by linarith
      by_cases e : n ∈ I
      · simp only [z,ite_eq_left e]
        apply (mul_le_mul_of_nonneg_right (min_le_left ..) p).trans
        rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
        exact ((s e).2.trans r).trans ((mul_le_mul_of_nonneg_left
          (h (tiling_ratio n i m).1) hd.le).trans_eq (by ring))
      · simp only [z,ite_eq_right e]
        exact (mul_le_mul_of_nonneg_right (min_le_right ..) p).trans t
    obtain ⟨n,h,a,b⟩ := (infI.and_eventually
      (cheap.and ((force z lower).eventually (eventually_gt_atTop C)))).exists
    exact (show C < mc n (x n) by simpa [z,h] using b).not_ge a
  · intro no x lower
    rw [tendsto_atTop]
    intro C
    by_contra h
    have often : ∃ᶠ n in atTop, mc n (x n) < C := by simpa only [Filter.Frequently,not_lt] using h
    apply no
    refine ⟨{n | mc n (x n) < C},often,fun i hi => ?_⟩
    obtain ⟨K,hk,upper⟩ := closure C i hi
    obtain ⟨a,ha,lb⟩ := lower i hi
    refine ⟨a/K,by positivity,?_⟩
    filter_upwards [upper,lb,eventually_ge_atTop 16] with n h1 h2 big
    intro e
    refine ⟨big,?_⟩
    rw [div_mul_eq_mul_div,div_le_iff₀ hk,mul_comm _ K]
    exact h2.trans (h1 (x n) (le_of_lt e))

theorem triangular_feedback {m : ℕ} (gate : Fin m → (Fin m → Bool) → Bool)
    (past : ∀ i x y, (∀ j, j < i → x j = y j) → gate i x = gate i y) :
    ∃! x, ∀ i, x i = gate i x := by
  classical
  have init (k : ℕ) (hk : k ≤ m) : ∃ x, ∀ i : Fin m, i.val < k → x i = gate i x := by
    induction k with
    | zero => exact ⟨fun _ => false,fun _ h => by omega⟩
    | succ k ih =>
      obtain ⟨x,h⟩ := ih (by omega)
      let j : Fin m := ⟨k,hk⟩
      let y := Function.update x j (gate j x)
      refine ⟨y,fun i hi => ?_⟩
      have a : gate i x = gate i y := past i _ _ fun l hl =>
        (Function.update_of_ne (show l ≠ j by intro e; subst l; change k < i.val at hl; omega) _ _).symm
      rw [← a]
      by_cases e : i = j
      · simp [e,y]
      rw [show y i = x i from Function.update_of_ne e _ _]
      apply h; have : i.val ≠ k := fun r => e (Fin.ext r); omega
  obtain ⟨x,h⟩ := init m le_rfl
  refine ⟨x,fun i => h i i.isLt,fun y hy => funext fun i => ?_⟩
  induction i using WellFoundedLT.induction with
  | ind i ih => exact (hy i).trans ((past _ _ _ ih).trans (h i i.isLt).symm)

theorem constant_matrix_model {q T : ℕ} (hq : 16 ≤ q) (ht : 1 ≤ T) :
    worst (fun n _ t => 2*((t:ℝ)*n)) q T = 2 := by
  have h (t : ℕ) (e : t ∈ Icc 1 T) : 2*((t:ℝ)*q) / (t*q) = 2 := by
    have := (mem_Icc.mp e).1
    field_simp
  unfold worst
  rw [dite_eq_left ht]
  obtain ⟨_,_,e⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin q → Fin q → Bool))
    (fun _ => (Icc 1 T).inf' (nonempty_Icc.mpr ht) fun t => 2*((t:ℝ)*q) / (t*q))
  obtain ⟨t,m,r⟩ := exists_mem_eq_inf' (nonempty_Icc.mpr ht) fun t => 2*((t:ℝ)*q) / (t*q)
  exact e.trans (r.trans (h t m))

end RhoFloor.Track103
