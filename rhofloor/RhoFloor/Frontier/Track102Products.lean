module
public import RhoFloor.Frontier.Track102Means

@[expose] public section
noncomputable section
namespace RhoFloor.Track102
open Finset Module
open scoped BigOperators

variable {V W : Type} [AddCommGroup V] [Module Bit V] [AddCommGroup W] [Module Bit W]

/-- Even arbitrary functions of the input as product coordinates must
span all output polar values. No depth or independence premise. -/
theorem polar_range {s : ℕ} (F : V → W) (g : V → Cube s)
    (A : V →ₗ[Bit] W) (B : Cube s →ₗ[Bit] W) (c : W)
    (out : ∀ x, F x = A x + B (g x) + c) (u v : V) :
    F (u+v)-F u-F v+F 0 ∈ B.range := by
  refine ⟨g (u+v)-g u-g v+g 0,?_⟩
  simp only [out,map_zero,map_sub,map_add]
  abel

def pairs {n d : ℕ} (l r : Fin d → Fin n) (x : Cube n) : Cube d :=
  fun i => x (l i) * x (r i)

theorem pair_basis {n d : ℕ} (l r : Fin d → Fin n)
    (ordered : ∀ i, l i < r i) (distinct : Function.Injective (fun i => (l i,r i))) (i : Fin d) :
    let x : Cube n := Pi.single (l i) 1
    let y : Cube n := Pi.single (r i) 1
    pairs l r (x+y)-pairs l r x-pairs l r y+pairs l r 0 = Pi.single i 1 := by
  intro x y
  ext j
  by_cases eq : j = i
  · subst j
    simp [pairs,x,y,(ordered i).ne,(ordered i).ne']
  have diff : l j ≠ l i ∨ r j ≠ r i := by
    by_contra! h
    exact eq (distinct (Prod.ext h.1 h.2))
  have opp : l j ≠ r i ∨ r j ≠ l i := by
    have := ordered i
    have := ordered j
    omega
  have f : x (l j) * y (r j) = 0 := by rcases diff with h|h <;> simp [x,y,h]
  have g : y (l j) * x (r j) = 0 := by rcases opp with h|h <;> simp [x,y,h]
  simp only [pairs,Pi.add_apply,Pi.sub_apply,Pi.zero_apply,Pi.single_eq_of_ne eq]
  rw [add_mul,mul_add,mul_add,f,g]
  ring

/-- One representative output per distinct unordered pair. Repeated pairs
reuse its product. L may be any linear part, in particular three input taps. -/
theorem p5_exact {n d : ℕ} (l r : Fin d → Fin n)
    (ordered : ∀ i, l i < r i) (distinct : Function.Injective (fun i => (l i,r i)))
    (L : Cube n →ₗ[Bit] Cube d) :
    let F := fun x => L x + pairs l r x
    (∀ x i, F x i = L x i + x (l i)*x (r i)) ∧
    ∀ (s : ℕ) (g : Cube n → Cube s) (A : Cube n →ₗ[Bit] Cube d)
      (B : Cube s →ₗ[Bit] Cube d) (c : Cube d),
      (∀ x, F x = A x + B (g x) + c) → d ≤ s := by
  intro F
  refine ⟨fun _ _ => rfl,?_⟩
  intro s g A B c out
  have hits (i : Fin d) : (Pi.single i 1 : Cube d) ∈ B.range := by
    rw [← pair_basis l r ordered distinct i]
    let x : Cube n := Pi.single (l i) 1
    let y : Cube n := Pi.single (r i) 1
    convert polar_range F g A B c out x y using 1
    change pairs l r (x+y)-pairs l r x-pairs l r y+pairs l r 0 =
      F (x+y)-F x-F y+F 0
    simp only [F,map_add,map_zero]
    abel
  have full : B.range = ⊤ := by
    apply top_unique
    intro z _
    rw [← Finset.univ_sum_single z]
    apply Submodule.sum_mem
    intro i _
    have e : Pi.single i (z i) = z i • (Pi.single i 1 : Cube d) := by
      ext j
      by_cases h : j = i <;> simp [h]
    rw [e]
    exact B.range.smul_mem _ (hits i)
  have bound := B.finrank_range_le
  rw [full,finrank_top] at bound
  simpa [Cube] using bound

omit [Module Bit V] in
/-- Track 88 / 15B §1A dense MQ bridge. Each character of the P₅
residuals is degree two. Exact character sums plus small bias give
polynomial-time additive CAPP for the simultaneous zero test. -/
theorem dense_mq [Fintype V] {I : Type} [Fintype I] [Nonempty I]
    [DecidableEq W] (Q : V → W) (mask : I → Dual Bit W) (ε : ℝ) (pos : 0 ≤ ε)
    (bias : ∀ v : W, v ≠ 0 → |𝔼 i, χ (mask i v)| ≤ ε) :
    |(𝔼 i, 𝔼 x, χ (mask i (Q x))) - 𝔼 x, if Q x = 0 then (1:ℝ) else 0| ≤ ε := by
  rw [expect_comm]
  apply averaged_error
  intro x
  by_cases z : Q x = 0
  · simp [z,χ,phase,pos]
  simpa [z] using bias (Q x) z

theorem cube_permutation {K : Type} [Field K] [Fintype K] (n : ℕ)
    (card : Fintype.card K = 2^n) (odd : Odd n) :
    Function.Surjective (fun x : K => x^3) := by
  have residue : 2^n % 3 = 2 := by
    clear card
    obtain ⟨k,rfl⟩ := odd
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 2*(k+1)+1 = 2*k+1+2 by omega,pow_add,Nat.mul_mod,ih]
      decide
  let e := (2*2^n-1)/3
  have count : e*3+1 = 2^n+2^n := by unfold e; omega
  intro y
  by_cases z : y = 0
  · exact ⟨0,by simp [z]⟩
  refine ⟨y^e,mul_right_cancel₀ z ?_⟩
  change (y^e)^3*y = y*y
  rw [← pow_mul,← pow_succ,count,pow_add,← card,FiniteField.pow_card]

theorem mimc_layer {K : Type} [Field K] [Fintype K] [Algebra Bit K]
    (n s : ℕ) (odd : Odd n) (live : 1 < n) (card : Fintype.card K = 2^n)
    (g : K → Cube s) (A : K →ₗ[Bit] K) (B : Cube s →ₗ[Bit] K) (c : K)
    (out : ∀ x : K, x^3 = A x + B (g x) + c) : n ≤ s := by
  classical
  have big : 2 < Fintype.card K := by rw [card]; simpa using (Nat.pow_lt_pow_right (by decide : 1 < 2) live)
  obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card
    (show #({0,1}:Finset K) < #(@univ K _) by simpa using big)
  simp only [mem_insert,mem_singleton,not_or] at ht
  have nz : t^2-t ≠ 0 := by rw [sq,← mul_sub_one]; exact mul_ne_zero ht.1 (sub_ne_zero.mpr ht.2)
  have full : Function.Surjective B := by
    intro y
    obtain ⟨u,hu⟩ := cube_permutation n card odd (y/(3*(t+t^2)))
    have two : (2:K) = 0 := by
      rw [← one_add_one_eq_two]; exact ZModModule.add_self (1:K)
    have e3 : (3:K) = 1 := by linear_combination two
    have neg : -t = t := by linear_combination -t*two
    rw [sub_eq_add_neg,neg,add_comm] at nz
    change u^3 = _ at hu
    have e := (eq_div_iff (mul_ne_zero (by rw [e3]; exact one_ne_zero) nz)).mp hu
    rw [← e]
    change u^3 * (3*(t+t^2)) ∈ B.range
    convert polar_range (fun x : K => x^3) g A B c out u (t*u) using 1
    ring
  have h := Fintype.card_le_of_surjective _ full
  rw [card] at h
  simp only [Cube,Fintype.card_fun,Fintype.card_fin,Bit,ZMod.card] at h
  exact le_of_not_gt (fun lt => (Nat.pow_lt_pow_right (by decide) lt).not_ge h)

theorem schedule_checks (b r h : ℕ) (degree : ℕ → ℕ) (start : degree 0 ≤ 1)
    (step : ∀ i, degree (i+1) ≤ 2*degree i) :
    r*(b*3) = 3*b*r ∧ 6*h = 3*(2*h) ∧ degree 6 ≤ 2^6 ∧
    3*10*20 > 3*128 ∧ 3*10*30 > 3*192 ∧ 3*10*38 > 3*256 := by
  have bound (i : ℕ) : degree i ≤ 2^i := by
    induction i with
    | zero => exact start
    | succ i ih => rw [pow_succ]; have := step i; omega
  exact ⟨by ring,by ring,bound 6,by decide,by decide,by decide⟩

end RhoFloor.Track102
