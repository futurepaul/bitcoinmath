module

public import RhoFloor.Frontier.Track94Rates
public import RhoFloor.Frontier.Track94Masks

@[expose] public section
noncomputable section
namespace RhoFloor.Track94
open Track67 Track72 Track87 Finset Equiv
open scoped Classical

variable {I Ω Y : Type} [Fintype I] [Fintype Ω] [Fintype Y] {n : ℕ}

def completed (b : Word I) (i : Option I) : B := i.elim (∑ j, b j) b

def switched (Q : Option I × Bool ≃ Cube n) (b : Word I) : Perm (Cube n) :=
  Q.permCongr (Equiv.prodCongrRight fun i => slot (completed b i))

def active (Q : Option I × Bool ≃ Cube n) (f h : Word (Cube n)) (i : Option I) :=
  (f (Q (i,true))+f (Q (i,false))) * (h (Q (i,true))+h (Q (i,false)))

theorem switched_moment (Q : Option I × Bool ≃ Cube n) (b : Word I) (f h : Word (Cube n)) :
    moment f (h ∘ switched Q b) = moment f h + ∑ i, active Q f h i * completed b i := by
  change (∑ x, f x * h (switched Q b x)) = (∑ x, f x * h x) + _
  rw [← Equiv.sum_comp Q (fun x => f x*h (switched Q b x)),← Equiv.sum_comp Q (fun x => f x*h x),
    Fintype.sum_prod_type,Fintype.sum_prod_type,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool,switched,permCongr_apply,symm_apply_apply,prodCongrRight_apply,active]
  rcases bit (completed b i) with e|e
  · simp [e,slot]
  simp [e,slot]
  linear_combination (norm := ring) -(twice (f (Q (i,true))*h (Q (i,true)))) -
    (twice (f (Q (i,false))*h (Q (i,false))))

def MaskLaw (q : Y → ℚ) (b : Y → Word I) (δ : ℚ) :=
  ∀ a : Word (Option I), a ≠ 0 → a ≠ 1 →
    |∑ y, q y * paritySign (∑ i, a i * completed (b y) i)| ≤ δ

theorem field_masks {K : Type} [Field K] [Fintype K] [Algebra B K] {t : ℕ}
    (lin : K →ₗ[B] B) (onto : ∃ x, lin x = 1) :
    MaskLaw (fun _ : K × K => 1/(Fintype.card K:ℚ)^2)
      (fun z (i : Fin t) => lin (z.2*z.1^i.val)) (((t+1-2:ℕ):ℚ)/Fintype.card K) := by
  intro a h0 h1
  let s := univ.filter fun i : Fin t => a (some i) + a none = 1
  have nz : s.Nonempty := by
    by_contra empty
    have eq : ∀ i, a i = a none := by
      rintro (_|i)
      · rfl
      have ne : a (some i) + a none ≠ 1 := fun e => empty ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩
      rcases bit (a (some i)) with u|u <;> rcases bit (a none) with v|v <;> simp_all
    rcases bit (a none) with u|u
    · exact h0 (funext fun i => (eq i).trans u)
    exact h1 (funext fun i => (eq i).trans u)
  have reduce (b : Word (Fin t)) :
      (∑ i, a i * completed b i) = ∑ i ∈ s, b i := by
    rw [Fintype.sum_option]
    change a none * (∑ j, b j) + (∑ i, a (some i) * b i) = _
    rw [mul_sum,← sum_add_distrib,sum_filter]
    apply sum_congr rfl
    intro i _
    rw [← add_mul,add_comm (a none)]
    rcases bit (a (some i)+a none) with u|u <;> simp [u]
  have width (j) (hj : j ∈ s.image Fin.val) : j ≤ t+1-2 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    omega
  have h := orientation_bias lin onto _ (nz.image Fin.val) width
  simp only [Fintype.sum_prod_type,reduce,← sum_div,one_div,inv_mul_eq_div]
  simpa only [Polynomial.eval_finsetSum,Polynomial.eval_pow,Polynomial.eval_X,
    sum_image Fin.val_injective.injOn,mul_sum,map_sum] using h

theorem matching_bias (p : Ω → ℚ) (q : Y → ℚ) (Q : Ω → Option I × Bool ≃ Cube n)
    (b : Y → Word I) (f h : Word (Cube n))
    (hp : ∀ x, 0 ≤ p x) (np : ∑ x, p x = 1) (hq : ∀ y, 0 ≤ q y) (nq : ∑ y, q y = 1)
    {δ ε : ℚ} (pos : 0 ≤ δ) (mask : MaskLaw q b δ)
    (lo : chance p (fun x => active (Q x) f h = 0) ≤ ε)
    (hi : chance p (fun x => active (Q x) f h = 1) ≤ ε) :
    |∑ z : Ω × Y, p z.1*q z.2 * paritySign (moment f (h ∘ switched (Q z.1) (b z.2)))| ≤
      ε+ε+δ := by
  rw [Fintype.sum_prod_type]
  simp only [switched_moment,parity_add,mul_assoc,← mul_sum]
  apply conditional_bias p _ hp np _ _ lo hi _ _ pos
  · intro x
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans _ nq.le
    apply sum_le_sum
    intro y _
    simp only [abs_mul,abs_of_nonneg (hq y)]
    unfold paritySign
    split_ifs <;> simp
  intro x l u
  simp only [mul_left_comm (q _) (paritySign (moment f h)),← mul_sum,abs_mul]
  have e : |paritySign (moment f h)| = 1 := by unfold paritySign; split <;> norm_num
  rw [e,one_mul]
  exact mask _ l u

theorem crossing_law (q : Y → ℚ) (Q : Option I × Bool ≃ Cube n)
    (b : Y → Word I) (h g : Word (Cube n))
    (hq : ∀ y, 0 ≤ q y) (nq : ∑ y, q y = 1)
    {δ : ℚ} (pos : 0 ≤ δ) (mask : MaskLaw q b δ)
    (S : Finset (Option I)) (proper : S ≠ univ)
    (cross : ∀ i ∈ S, h (Q (i,false)) ≠ h (Q (i,true))) :
    chance q (fun y => h ∘ switched Q (b y) = g) ≤ 1/2^S.card + δ := by
  let target : Word S := fun i => g (Q (i.val,false)) + h (Q (i.val,false))
  let obs (y : Y) : Word S := fun i => completed (b y) i.val
  have force (y) (eq : h ∘ switched Q (b y) = g) : obs y = target := by
    funext i
    apply crossing_forces _ _ _ _ (cross i i.property)
    rw [← eq]
    simp only [Function.comp_apply,switched,permCongr_apply,symm_apply_apply,prodCongrRight_apply,obs]
    rcases bit (completed (b y) i.val) with e|e <;> simp [e,slot,← add_assoc]
  have bias (a : Word S) (nz : a ≠ 0) :
      |∑ y, q y * paritySign (∑ i, a i * obs y i)| ≤ δ := by
    let c : Word (Option I) := fun i => if t : i ∈ S then a ⟨i,t⟩ else 0
    have ne : c ≠ 0 := by
      intro e
      apply nz
      funext i
      simpa [c,i.property] using congrFun e i.val
    have notall : c ≠ 1 := by
      intro e
      apply proper
      apply eq_univ_of_forall
      intro i
      by_contra bad
      simpa [c,bad] using congrFun e i
    have eq (y) : (∑ i, c i * completed (b y) i) = ∑ i, a i * obs y i := by
      rw [← sum_subset (subset_univ S) (fun i _ hi => by simp [c,hi]),← sum_coe_sort S]
      exact sum_congr rfl fun i _ => by simp [c,i.property,obs]
    simpa only [eq] using mask c ne notall
  have le := prescriptions q hq nq obs target pos bias
  rw [Fintype.card_coe] at le
  apply le_trans _ le
  unfold chance
  apply sum_le_sum
  intro y _
  by_cases eq : h ∘ switched Q (b y) = g
  · simp [eq,force y eq]
  simp only [eq,↓reduceIte]
  split <;> simp [hq]

theorem matching_agreement (p : Ω → ℚ) (q : Y → ℚ) (Q : Ω → Option I × Bool ≃ Cube n)
    (b : Y → Word I) (h g : Word (Cube n))
    (hp : ∀ x, 0 ≤ p x) (np : ∑ x, p x = 1) (hq : ∀ y, 0 ≤ q y) (nq : ∑ y, q y = 1)
    {δ ε : ℚ} (pos : 0 ≤ δ) (mask : MaskLaw q b δ)
    (S : Ω → Finset (Option I)) (proper : ∀ x, S x ≠ univ)
    (cross : ∀ x i, i ∈ S x → h (Q x (i,false)) ≠ h (Q x (i,true)))
    (decay : ∑ x, p x * (1/2^(S x).card) ≤ ε) :
    chance (fun z : Ω × Y => p z.1*q z.2) (fun z => h ∘ switched (Q z.1) (b z.2) = g) ≤ ε+δ := by
  unfold chance
  rw [Fintype.sum_prod_type]
  apply le_trans _ (show ∑ x, p x * (1/2^(S x).card + δ) ≤ ε+δ by
    simp only [mul_add,sum_add_distrib,← sum_mul,np,one_mul]
    exact add_le_add_left decay _)
  apply sum_le_sum
  intro x _
  simpa only [chance,mul_sum,mul_ite,mul_zero] using mul_le_mul_of_nonneg_left
    (crossing_law q (Q x) b h g hq nq pos mask (S x) (proper x) (cross x)) (hp x)

/-- One pairing and one even orientation meet both clean prices. The only
matching statistics needed are the two extreme masks and the crossing moment. -/
theorem involution_prices [DecidableEq I] {A s : ℕ}
    (p : Ω → ℚ) (q : Y → ℚ) (Q : Ω → Option I × Bool ≃ Cube n) (b : Y → Word I)
    (hp : ∀ x, 0 ≤ p x) (np : ∑ x, p x = 1) (hq : ∀ y, 0 ≤ q y) (nq : ∑ y, q y = 1)
    (hn : 10 ≤ n) (dim : 4*n^2 ≤ n.choose 3) (pos : 0 < A) (coins : 4*n^2 ≤ 10*A)
    (room : 2*Nat.clog 2 n+6 ≤ n) (long : 1+Nat.clog 2 (32*A) ≤ n)
    (budget : bits n 1 (n-1-Nat.clog 2 (32*A))+bits n 1 s ≤ A)
    (mask : MaskLaw q b ((1/2)^(10*A)))
    (extreme : ∀ h ∈ pool n (n-(2*Nat.clog 2 n+6)), ∀ a : Coeffs n, a ≠ 0 →
      ∀ t : B, chance p (fun x => active (Q x) (cubicWord a) h = fun _ => t) ≤
        (1/2)^(4*n^2)+(1/2)^(10*A))
    (inspect : ∀ h ∈ pool n (n-1-Nat.clog 2 (32*A)), ∃ S : Ω → Finset (Option I),
      (∀ x, S x ≠ univ) ∧ (∀ x i, i ∈ S x → h (Q x (i,false)) ≠ h (Q x (i,true))) ∧
      ∑ x, p x * (1/2^(S x).card) ≤ (4/5)^(32*A)+(1/2)^(10*A)) :
    ∃ x y, let P := switched (Q x) (b y)
      Perm.sign P = 1 ∧ Function.Involutive P ∧ 3*n-2*Nat.clog 2 n-11 ≤ Tclean P ∧
      s+2*n-1-Nat.clog 2 (32*A) ≤ Tclean P ∧ s < MC P := by
  let law (z : Ω × Y) := p z.1 * q z.2
  let P (z : Ω × Y) := switched (Q z.1) (b z.2)
  have nn (z) : 0 ≤ law z := mul_nonneg (hp _) (hq _)
  have norm : ∑ z, law z = 1 := by simp only [law,Fintype.sum_prod_type,← mul_sum,nq,mul_one,np]
  have h := key_rates (k := n-(2*Nat.clog 2 n+6)) law P nn norm hn (by omega) dim budget coins
  have h' := h (by
    intro f hf a ha
    have u := matching_bias p q Q b (cubicWord a) f hp np hq nq (by positivity) mask
      (extreme f hf a ha 0) (extreme f hf a ha 1)
    apply (le_abs_self _).trans
    unfold law P
    exact u.trans (by linarith)) (by
    intro f hf g _
    obtain ⟨S,pr,cross,decay⟩ := inspect f hf
    exact (matching_agreement p q Q b f g hp np hq nq (by positivity) mask S pr cross decay).trans
      (by linarith))
  obtain ⟨⟨x,y⟩,prices⟩ := key_conclusion law P nn norm room long pos h'.1 h'.2
  have even := even_matching (Q x) (b y)
  exact ⟨x,y,even.1,even.2,prices⟩

end RhoFloor.Track94
