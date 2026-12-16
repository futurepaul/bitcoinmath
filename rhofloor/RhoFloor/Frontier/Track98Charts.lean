module

public import RhoFloor.Frontier.Track98Coverage
public import RhoFloor.Frontier.Track98Entropy
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace RhoFloor.Track98
open Track67 Finset Equiv Real
open scoped Classical

variable {K : Type} [Field K] [CharP K 2]

def quadratic (a b u : K) := a*u+b*u^2

theorem chart_det (u v : K) (hu : u ≠ 0) (hv : v ≠ 0) (diff : u ≠ v) :
    u*v^2-v*u^2 = u*v*(u+v) ∧ u*v*(u+v) ≠ 0 := by
  have neg (x : K) : -x = x := neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero x)
  constructor
  · rw [sub_eq_add_neg,neg]; ring
  apply mul_ne_zero (mul_ne_zero hu hv)
  rw [← neg v,← sub_eq_add_neg]
  exact sub_ne_zero.mpr diff

theorem chart_pair [Fintype K] (u v : K) (hu : u ≠ 0) (hv : v ≠ 0) (diff : u ≠ v) :
    Function.Bijective (fun c : K × K => (quadratic c.1 c.2 u,quadratic c.1 c.2 v)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [Prod.mk.injEq,quadratic] at h
  obtain ⟨x,y⟩ := h
  obtain ⟨e,t⟩ := chart_det u v hu hv diff
  rw [← e] at t
  refine Prod.ext (mul_right_cancel₀ t ?_) (mul_right_cancel₀ t ?_)
  · dsimp
    linear_combination v^2*x - u^2*y
  · dsimp
    linear_combination u*y - v*x

omit [CharP K 2] in
theorem kernel_rank (a b : K) (nonzero : a ≠ 0 ∨ b ≠ 0) (x y : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (px : quadratic a b x = 0) (py : quadratic a b y = 0) :
    x = y := by
  have l : a+b*x = 0 := (mul_eq_zero.mp (show (a+b*x)*x = 0 by
    unfold quadratic at px; linear_combination px)).resolve_right hx
  have r : a+b*y = 0 := (mul_eq_zero.mp (show (a+b*y)*y = 0 by
    unfold quadratic at py; linear_combination py)).resolve_right hy
  have hb : b ≠ 0 := fun e => by simp [e] at l; exact nonzero.elim (· l) (· e)
  exact mul_left_cancel₀ hb (add_left_cancel (l.trans r.symm))

variable {m b t : ℕ}

def repair (L : Cube m →ₗ[B] Cube m) (i j : Fin m) : Cube m →ₗ[B] Cube m :=
  L + (LinearMap.proj i).smulRight (Pi.single j 1)

theorem repair_bijective (L : Cube m →ₗ[B] Cube m) (i j : Fin m)
    (detect : ∀ x, L x = 0 → x i = 0 → x = 0) (out : Pi.single j 1 ∉ LinearMap.range L) :
    Function.Bijective (repair L i j) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr ?_),rfl⟩
  intro x hx
  change L x + x i • Pi.single j 1 = 0 at hx
  rcases bit (x i) with h|h
  · simp [h] at hx
    exact detect x hx h
  simp only [h,one_smul] at hx
  exact (out ⟨-x,by rw [map_neg]; exact neg_eq_of_add_eq_zero_right hx⟩).elim

def wt (u : Cube m) := (univ.filter fun i => u i ≠ 0).card

theorem repair_radius (L : Cube m →ₗ[B] Cube m) (i j : Fin m) (u : Cube m)
    {w : ℕ} (pos : 1 ≤ w) (h : wt (L u) ≤ w-1) :
    wt (repair L i j u) ≤ w := by
  let S := univ.filter fun k => L u k ≠ 0
  have sub : (univ.filter fun k => repair L i j u k ≠ 0) ⊆ insert j S := by
    intro k hk
    by_cases e : k = j
    · exact mem_insert.mpr (.inl e)
    apply mem_insert.mpr
    right
    apply mem_filter.mpr
    exact ⟨mem_univ _,by simpa [repair,Pi.single_apply,e] using (mem_filter.mp hk).2⟩
  exact (card_le_card sub).trans ((card_insert_le j S).trans (show wt (L u)+1 ≤ w by omega))

def retained (G : Set (Cube b)) (A : Cube b → Perm (Cube m)) (f : Cube m → Cube b)
    (w : ℕ) (u : Cube m) (y : Cube b) :=
  y+f u ∈ G ∧ wt (A (y+f u) u) ≤ w

theorem joint_syndrome (G : Set (Cube b)) (A : Cube b → Perm (Cube m)) (f : Cube m → Cube b)
    (w : ℕ) (C : Cube m →ₗ[B] Cube t) (D : Cube b →ₗ[B] Cube t) :
    (∀ s, ∃ u y, retained G A f w u y ∧ C u+D y = s) ↔
    (∀ s, ∃ l ∈ G, ∃ z, wt z ≤ w ∧
      C ((A l).symm z) + D (l+f ((A l).symm z)) = s) := by
  constructor
  · intro h s
    obtain ⟨u,y,⟨g,k⟩,rfl⟩ := h s
    exact ⟨_,g,_,k,by simp [add_assoc]⟩
  intro h s
  obtain ⟨l,g,z,k,rfl⟩ := h s
  exact ⟨(A l).symm z,l+f ((A l).symm z),by simp [retained,add_assoc,g,k],rfl⟩

theorem chart_grade {n r : ℕ} (room : r+2 ≤ n) (P : Perm (Cube n))
    (sep : Separated P (n-r-2) (n-r-2)) :
    3*n-2*r-4 ≤ Tclean P := by
  have := (history _ (by omega : 0 < n) sep).1
  omega

theorem chart_rate :
    ∃ ρ ∈ Set.Icc (0.2270921952:ℝ) 0.2270921953,
      binEntropy ρ = (1-ρ)*log 2 ∧ 3-2*ρ ∈ Set.Icc 2.5458156094 2.5458156096 ∧
      ∀ N T w r b c h : ℝ, w ≤ ρ*N+c*h → b ≤ 8*h → r = w+b*65536 →
        3*N-2*r-4 ≤ T → (3-2*ρ)*N-2*(c+524288)*h-4 ≤ T := by
  obtain ⟨ρ,h,e⟩ := crossing_exists
  refine ⟨ρ,h,e,⟨by linarith [h.2],by linarith [h.1]⟩,?_⟩
  intros
  linarith

variable {I Ω : Type} [Fintype I] [Fintype Ω]

/-- Pairwise uncorrelated chart hits suffice, even with unequal fiber sizes. -/
theorem chart_miss (law : Ω → ℚ) (pos : ∀ x, 0 ≤ law x) (X : Ω → I → ℚ)
    (p : I → ℚ) (miss : Finset Ω) (zero : ∀ x ∈ miss, ∀ i, X x i = 0)
    (pair : ∀ i j, (∑ x, law x * ((X x i-p i)*(X x j-p j))) ≤
      if i = j then p i else 0) (mean : 0 < ∑ i, p i) :
    ∑ x ∈ miss, law x ≤ 1 / (∑ i, p i) := by
  let μ := ∑ i, p i
  let Z (x) := ∑ i, (X x i-p i)
  have var : ∑ x, law x*(Z x)^2 ≤ μ := by
    simp only [Z,sq,sum_mul,mul_sum]
    rw [sum_comm]
    unfold μ
    apply sum_le_sum
    intro i _
    rw [sum_comm]
    simpa using sum_le_sum (s := univ) (fun j _ => pair j i)
  have le := (sum_le_sum_of_subset_of_nonneg (subset_univ miss)
    (f := fun x => law x*(Z x)^2) (fun x _ _ => mul_nonneg (pos x) (sq_nonneg _))).trans var
  have eq (x) (hx : x ∈ miss) : law x * (Z x)^2 = law x * μ^2 := by simp [Z,zero x hx,μ]
  rw [sum_congr rfl eq,← sum_mul,sq,← mul_assoc] at le
  exact (le_div_iff₀ mean).mpr (le_of_mul_le_mul_right (by rw [one_mul]; exact le) mean)

theorem independent_charts {q N : ℕ} {miss good bad : ℚ}
    (inv : 1/4 ≤ good) (fail : miss ≤ 1/20) (hq : 16*N^2 ≤ q)
    (joint : bad ≤ (1-(good-miss))^q) (prob : good-miss ≤ 1) :
    bad ≤ (1/2)^ (5*N^2) := by
  apply joint.trans
  apply (pow_le_pow_left₀ (by linarith) (show 1-(good-miss) ≤ (4/5:ℚ) by linarith) _).trans
  apply (pow_le_pow_of_le_one (by norm_num) (by norm_num) hq).trans
  rw [pow_mul,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

end RhoFloor.Track98
