module
public import RhoFloor.Frontier.Track102Bridge
public import RhoFloor.Frontier.Track102Examples

@[expose] public section
noncomputable section
namespace RhoFloor.Track102
open Module Finset Filter
open scoped Classical BigOperators

theorem normalized_edge {X : Type} [Fintype X] (g : X → Bit) :
    let C := fun z : X × Bit => z.2*g z.1
    (∀ x, C (x,0) = 0) ∧ (𝔼 x, bitVal (C (x,0)+C (x,1))) = 𝔼 x, bitVal (g x) ∧
    ((∀ x t, C (x,t) = 0) ↔ ∀ x, g x = 0) := by
  intro C
  refine ⟨by simp [C],by simp [C],fun h x => by simpa [C] using h x 1,fun h x t => by simp [C,h]⟩

theorem padded_clock (K : ℕ) (bill : ℕ → ℕ)
    (clock : ∀ a : ℕ, ∀ᶠ m in atTop, bill m * pad K m ^ a ≤ 2^pad K m) :
    ∀ a : ℕ, ∀ᶠ m in atTop, bill m * m ^ a ≤ 2^m := by
  intro a
  filter_upwards [clock (a+2*K),eventually_ge_atTop 8] with m h hm
  obtain ⟨low,high⟩ := (pad_schedule K).2 m
  have c : 4*(m+1) ≤ m^2 := by nlinarith
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < m^(2*K))
  rw [mul_assoc,← pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _)).trans (h.trans
    (high.trans (Nat.mul_le_mul_left _ (by rw [pow_mul]; exact Nat.pow_le_pow_left c K))))

variable {V : Type} [AddCommGroup V] [Module Bit V]

/-- A path is recorded by all its answers. A basis of the queried quadratic
parts modulo affine maps gives P, recoverable by retaining those answers.
After subtracting their linear combinations the remainder is affine. -/
theorem prefix_cell {q h : ℕ} (answers : V → Cube h) (P : V → Cube q)
    (A : V →ₗ[Bit] Cube h) (M : Cube q →ₗ[Bit] Cube h) (c : Cube h)
    (spanProof : ∀ z, answers z = A z + M (P z) + c)
    (basis : ∀ x y, answers x = answers y → P x = P y) (x y : V) :
    answers y = answers x ↔ y-x ∈ A.ker ∧ P y = P x := by
  constructor
  · intro eq
    have e := basis y x eq
    rw [spanProof,spanProof,e] at eq
    exact ⟨by rw [LinearMap.mem_ker,map_sub,add_right_cancel (add_right_cancel eq),sub_self],e⟩
  rintro ⟨h,e⟩
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero] at h
  rw [spanProof,spanProof,h,e]

variable [Fintype V] [FiniteDimensional Bit V]

theorem adaptive_tables {L : Type} (leaves : Finset L) (S : L → Finset V) (k : L → ℕ)
    (q r : ℕ) (hr : 0 < r) (f : V → Bit) (star : Star r f)
    (cover : ∀ x, ∃ i ∈ leaves, x ∈ S i)
    (paths : ∀ i ∈ leaves, ∃ (h j : ℕ) (answers : V → Cube h) (P : V → Cube j)
      (A : V →ₗ[Bit] Cube h) (M : Cube j →ₗ[Bit] Cube h) (c : Cube h) (x : V)
      (Q : V → Cube (k i)) (g : V → Bit) (T : Cube (k i) → Bit),
      j ≤ q ∧ Quad P ∧ Quad Q ∧ Quad g ∧
      (∀ z, answers z = A z + M (P z) + c) ∧
      (∀ y z, answers y = answers z → P y = P z) ∧
      (∀ y, y ∈ S i ↔ answers y = answers x) ∧
      ∀ y ∈ S i, f y = g y + T (Q y)) :
    (2:ℝ)^finrank Bit V / 2^(q+(q+1)*r) ≤ ∑ i ∈ leaves, (2:ℝ)^k i := by
  apply adaptive_cover leaves k S q r cover
  intro i hi
  obtain ⟨_,_,ans,P,A,M,c,x,Q,g,T,b,hp,hq,hg,sp,bs,cell,out⟩ := paths i hi
  exact terminal_price f star hr P Q g T hp hq hg A.ker x (P x) (S i)
    (fun y => (cell y).trans (prefix_cell ans P A M c sp bs x y)) out b

theorem cubic_circuit : Star 3 cubic ∧ Circuit 2 cubic := by
  let a : Dual Bit Triple := LinearMap.fst ..
  let b : Dual Bit Triple := (LinearMap.fst ..).comp (LinearMap.snd ..)
  let c : Dual Bit Triple := (LinearMap.snd ..).comp (LinearMap.snd ..)
  let L := fun i : ℕ => if i = 0 then a else if i = 1 then b else if i = 3 then c else 0
  let w := fun i j : ℕ => if i = 2 ∧ j = 0 ∨ i = 4 ∧ j = 1 then (1:Bit) else 0
  let g := fun i : ℕ => if i = 0 then (fun x : Triple => x.1*x.2.1) else cubic
  refine ⟨cubic_star,L,0,w,g,?_,?_⟩
  · intro i hi x
    interval_cases i <;> norm_num [operand,L,w,g,cubic,a,b,c]
  funext x
  norm_num [operand,L,w,g,cubic,sum_range_succ]


omit [FiniteDimensional Bit V] in
theorem distinct_support [Fintype (Dual Bit V)] {I : Type} [Fintype I] [Nonempty I]
    (X : I → V) (β : ℝ) (bias : Bias X β) :
    (Fintype.card V : ℝ) ≤ ((univ.image X).card:ℝ) * (1+(Fintype.card V-1:ℝ)*β^2) := by
  let p := bucket X
  let S := univ.image X
  have mass : ∑ v ∈ S, p v = 1 := by
    unfold p bucket
    rw [← expect_sum_comm]
    simp [S]
  have hold (v : V) (h : v ∉ S) : p v = 0 := by
    have diff : ∀ i, X i ≠ v := fun i e => h (mem_image.mpr ⟨i,mem_univ _,e⟩)
    simp [p,bucket,diff]
  have bound : 1 ≤ (S.card:ℝ) * ∑ v, p v^2 := by
    have e : ∑ v ∈ S, p v ^ 2 = ∑ v, p v ^ 2 :=
      sum_subset (subset_univ _) (fun v _ h => by simp [hold v h])
    simpa [mass,e,nsmul_eq_mul] using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) p
  let b := fun a : Dual Bit V => 𝔼 i, χ (a (X i))
  have upper : ∑ a, b a ^ 2 ≤ 1 + (Fintype.card V - 1 : ℝ)*β^2 := by
    rw [← add_sum_erase _ _ (mem_univ (0 : Dual Bit V))]
    have one : b 0 = 1 := by simp [b,χ,phase]
    rw [one,one_pow]
    apply add_le_add le_rfl
    have h := sum_le_card_nsmul (univ.erase 0) (fun a => b a ^ 2) (β^2) (fun a ha =>
      sq_le_sq.mpr ((bias a (mem_erase.mp ha).1).trans (le_abs_self _)))
    simpa [nsmul_eq_mul,card_erase_of_mem,dual_card,Nat.cast_sub (Fintype.card_pos (α := V))] using h
  have co (a : Dual Bit V) : coeff p a = b a / Fintype.card V := by
    unfold coeff p bucket b
    rw [Fintype.expect_eq_sum_div_card]
    simp only [expect_mul,← expect_sum_comm]
    simp
  have energy : (Fintype.card V : ℝ) * ∑ v, p v ^ 2 = ∑ a, b a ^ 2 := by
    have e := parseval p
    simp only [co,div_pow,← sum_div,Fintype.expect_eq_sum_div_card] at e
    field_simp at e
    nlinarith
  calc
    _ ≤ (Fintype.card V : ℝ) * ((S.card:ℝ) * ∑ v, p v ^ 2) := le_mul_of_one_le_right (by positivity) bound
    _ = (S.card:ℝ) * ∑ a, b a ^ 2 := by rw [mul_left_comm,energy]
    _ ≤ _ := mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg _)

theorem bent_failure (m : ℕ) (a : Fin m → Pair) (ne : a ≠ 0) :
    let s := fun x : Fin m → Pair => ∏ i, bentSign (x i)
    let c := fun x : Fin m → Pair => ∏ i, pairChar (a i) (x i)
    let w := fun x => (1+s x)/2
    |(∑ x, w x*c x)/(∑ x, w x)| = 1/(2^m+1) ∧
      (∑ x, w x*s x)/(∑ x, w x) = 1 := by
  intro s c
  obtain ⟨flat,size⟩ := bent_spectrum m a
  apply bent_conditioned s c m _ size _ _ flat
  · intro x
    simp [s,bentSign,← prod_pow,(sign_unit _).2]
  · unfold s
    rw [← Fintype.prod_sum (fun _ : Fin m => bentSign)]
    have two : ∑ x, bentSign x = 2 := by
      simpa [pairChar,show χ 0 = 1 by simp [χ,phase]] using bent_cell 0
    simp [two]
  · obtain ⟨i,diff⟩ := Function.ne_iff.mp ne
    have t : ∀ a : Pair, a ≠ 0 → ∑ x : Pair, phase (a.1*x.1+a.2*x.2) = 0 := by decide
    unfold c
    rw [← Fintype.prod_sum (fun i => pairChar (a i))]
    apply prod_eq_zero (mem_univ i)
    simpa [pairChar,χ,Int.cast_sum] using congrArg (fun z : ℤ => (z:ℝ)) (t (a i) diff)

theorem deficient_image (n s Δ : ℕ) (A : Cube (n+s) →ₗ[Bit] Cube (n+Δ))
    (short : ¬Function.Surjective A) (c : Cube (n+Δ)) :
    ∃ L : Dual Bit (Cube (n+Δ)), L ≠ 0 ∧ ∀ x, L (A x + c) = L c := by
  have small : A.range < ⊤ := lt_top_iff_ne_top.mpr (mt LinearMap.range_eq_top.mp short)
  obtain ⟨L,ne,h⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top small inferInstance
  refine ⟨L,ne,fun x => ?_⟩
  have zero : L (A x) ∈ A.range.map L := ⟨A x,⟨x,rfl⟩,rfl⟩
  rw [h,Submodule.mem_bot] at zero
  rw [map_add,zero,zero_add]

/-- A polynomial sample count suffices even without optimizing logarithms. -/
theorem polynomial_simulation {A S : Type} [Fintype A] [Nonempty A]
    (m q : ℕ) (f : S → A → ℝ) (next : S → ℝ → S)
    (range1 : ∀ s i j, |f s i-f s j| ≤ 1) (ε gap : ℝ) (pos : 0 < ε) (good : 0 < gap)
    (budget : 8*(q:ℝ) < gap*m*ε^2) (s : S) : risk m ε f next q s < gap/2 := by
  apply (adaptive_simulation m q f next range1 ε pos.le s).trans_lt
  rw [neg_mul,neg_div,Real.exp_neg,← div_eq_mul_inv,← mul_div_assoc]
  apply (div_lt_iff₀ (by positivity)).mpr
  have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (m*ε^2/2)) good.le
  linarith

theorem simulation_gap (p p' r r' gap e₀ e₁ : ℝ) (ideal : gap ≤ p-r)
    (first : |p-p'| ≤ e₀) (second : |r-r'| ≤ e₁)
    (left : e₀ < gap/4) (right : e₁ < gap/4) : gap/2 < p'-r' := by
  rw [abs_le] at first second
  linarith

end RhoFloor.Track102
