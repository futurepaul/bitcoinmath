module

public import RhoFloor.Frontier.Track58BorderCore

@[expose] public section

namespace RhoFloor.Track58
noncomputable section
open Module Submodule Finset

variable {ι : Type} [Fintype ι]
abbrev Space (ι : Type) := Submodule ℂ (ι → ℂ)

def fermat (d : ℕ) (x : ι → ℂ) := ∑ i, x i ^ d

def weighted (w : ι → ℂ) : (ι → ℂ) →ₗ[ℂ] ℂ where
  toFun x := ∑ i, w i * x i
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_left_comm]

theorem weighted_dimension (w : ι → ℂ) (hw : ∀ i, w i ≠ 0) (U V : Space ι)
    (h : ∀ x ∈ U, ∀ y ∈ V, weighted w (x*y) = 0) :
    finrank ℂ U + finrank ℂ V ≤ Fintype.card ι := by
  classical
  let L : U →ₗ[ℂ] Dual ℂ (ι → ℂ) := {
    toFun := fun x => (weighted w).comp (LinearMap.mul ℂ (ι → ℂ) x.val)
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }
  have hi : Function.Injective L := by
    intro x y hxy
    apply Subtype.ext
    funext i
    have e := DFunLike.congr_fun hxy (Pi.single i 1)
    apply mul_left_cancel₀ (hw i)
    simpa [L,weighted,Pi.single_apply] using e
  have hr : L.range ≤ V.dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    exact (mem_dualAnnihilator _).mpr (h x x.property)
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  rw [Module.finrank_pi] at he
  rw [← LinearMap.finrank_range_of_inj hi, add_comm]
  exact (Nat.add_le_add_left (finrank_mono hr) _).trans he.le

theorem polar_step (V : Space ι) (w : ι → ℂ) (d : ℕ)
    (h : ∀ x ∈ V, weighted w (x^(d+1)) = 0) (y : ι → ℂ) (hy : y ∈ V) :
    ∀ x ∈ V, weighted (w*y) (x^d) = 0 := by
  intro x hx
  have ht (i : ι) : HasDerivAt
      (fun t : ℂ => w i * (x i + t*y i)^(d+1))
      (w i * ((d+1:ℕ) * x i ^ d * y i)) 0 := by
    simpa using (((((hasDerivAt_id' (0:ℂ)).mul_const (y i)).const_add (x i)).pow
      (d+1)).const_mul (w i))
  have hs := HasDerivAt.fun_sum (u := univ) (fun i _ => ht i)
  have hf : (fun t : ℂ => ∑ i, w i * (x i + t*y i)^(d+1)) = fun _ => 0 :=
    funext fun t => h _ (V.add_mem hx (V.smul_mem t hy))
  rw [hf] at hs
  apply mul_left_cancel₀ (show ((d+1:ℕ) : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero d)
  rw [mul_zero, ← hs.unique (hasDerivAt_const (0:ℂ) 0)]
  simp only [weighted, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, Pi.pow_apply, Finset.mul_sum]
  apply sum_congr rfl; intros; ring

theorem weighted_lower (V : Space ι) (h1 : (1 : ι → ℂ) ∈ V) (w : ι → ℂ)
    {a b : ℕ} (hab : a ≤ b) (h : ∀ x ∈ V, weighted w (x^b) = 0) :
    ∀ x ∈ V, weighted w (x^a) = 0 := by
  induction b,hab using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih (by simpa using polar_step V w n h 1 h1)

theorem weighted_products (V : Space ι) (w : ι → ℂ) (d : ℕ)
    (h : ∀ x ∈ V, weighted w (x^d) = 0) : V^d ≤ LinearMap.ker (weighted w) := by
  induction d generalizing w with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span, span_singleton_le_iff_mem, LinearMap.mem_ker]
    simpa using h 0 V.zero_mem
  | succ d ih =>
    rw [pow_succ', Submodule.mul_le]
    intro x hx y hy
    have hh := ih (w*x) (polar_step V w d h x hx) hy
    rw [LinearMap.mem_ker] at hh ⊢
    simpa [weighted,mul_assoc] using hh

/-- A multiplier preserving the space must be constant. This is the
subset-sum-free condition, used after normalizing the marked point to one. -/
def Rigid (V : Space ι) :=
  ∀ x : ι → ℂ, (∀ y ∈ V, x*y ∈ V) → ∃ c : ℂ, x = c • (1 : ι → ℂ)

omit [Fintype ι] in
theorem rigid_grows {V U : Space ι} (hr : Rigid U) (hd : 2 ≤ finrank ℂ V)
    (h1 : (1 : ι → ℂ) ∈ V) : U < V * U := by
  have hs : U ≤ V * U := fun y hy => by simpa using Submodule.mul_mem_mul h1 hy
  refine lt_of_le_not_ge hs fun h => ?_
  have hle : V ≤ ℂ ∙ (1 : ι → ℂ) := fun x hx =>
    mem_span_singleton.mpr (by
      obtain ⟨c,hc⟩ := hr x (fun y hy => h (Submodule.mul_mem_mul hx hy))
      exact ⟨c,hc.symm⟩)
  have hm := hd.trans (finrank_mono hle)
  have hi := finrank_span_le_card (R := ℂ) ({(1 : ι → ℂ)} : Set (ι → ℂ))
  simp at hi
  exact (by omega : ¬ 2 ≤ 1) (hm.trans hi)

theorem one_extra {V U : Space ι} (hle : V ≤ U) (hd : finrank ℂ U ≤ finrank ℂ V + 1)
    {z : ι → ℂ} (hz : z ∈ U) (hn : z ∉ V) : U = V ⊔ ℂ ∙ z := by
  have hs : V < V ⊔ ℂ ∙ z :=
    lt_of_le_not_ge le_sup_left fun h => hn (h (mem_sup_right (mem_span_singleton_self _)))
  exact (eq_of_le_of_finrank_le (sup_le hle ((span_singleton_le_iff_mem _ _).mpr hz))
    (hd.trans (finrank_lt_finrank_of_lt hs))).symm

/-- Rank-one defect rigidity. Associativity forces a nonconstant multiplier
if there is only one new product but the cube is still larger. -/
theorem off_diagonal_rank_one_rigidity (V : Space ι) (h1 : (1 : ι → ℂ) ∈ V)
    (hr : Rigid V) (hr₂ : Rigid (V*V)) (hd : 3 ≤ finrank ℂ V) :
    finrank ℂ V + 2 ≤ finrank ℂ (V*V : Space ι) := by
  by_contra! hdim
  have hv := rigid_grows hr (show 2 ≤ finrank ℂ V by omega) h1
  have ht := rigid_grows hr₂ (show 2 ≤ finrank ℂ V by omega) h1
  have hn := ht.not_ge
  rw [Submodule.mul_le] at hn
  push Not at hn
  obtain ⟨x,hx,z,hz,hxz⟩ := hn
  have hz' : z ∉ V := fun h => hxz (Submodule.mul_mem_mul hx h)
  have hd' : finrank ℂ (V*V : Space ι) ≤ finrank ℂ V + 1 := by omega
  let L := V.mkQ.comp ((LinearMap.mul ℂ (ι → ℂ) x).comp V.subtype)
  have hker : L.ker.map V.subtype ≤ ℂ ∙ (1 : ι → ℂ) := by
    rintro _ ⟨y,hy,rfl⟩
    have hxy : x*y.val ∈ V := (Submodule.Quotient.mk_eq_zero _).mp hy
    obtain ⟨c,hc⟩ := hr y.val (by
      intro b hb
      by_contra h
      have he := one_extra hv.le hd' (Submodule.mul_mem_mul y.property hb) h
      obtain ⟨a,ha,t,ht,rfl⟩ := mem_sup.mp (he ▸ hz : z ∈ V ⊔ ℂ ∙ (y.val*b))
      obtain ⟨k,rfl⟩ := mem_span_singleton.mp ht
      apply hxz
      rw [mul_add, mul_smul_comm, ← mul_assoc]
      exact add_mem (Submodule.mul_mem_mul hx ha) (smul_mem _ _ (Submodule.mul_mem_mul hxy hb)))
    exact mem_span_singleton.mpr ⟨c,hc.symm⟩
  have hran : L.range ≤ ℂ ∙ V.mkQ z := by
    rintro _ ⟨y,rfl⟩
    have h := Submodule.mul_mem_mul hx y.property
    rw [one_extra hv.le hd' hz hz'] at h
    obtain ⟨a,ha,b,hb,he⟩ := mem_sup.mp h
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hb
    change V.mkQ (x*y.val) ∈ _
    rw [← he, map_add, map_smul, show V.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ha,
      zero_add]
    exact smul_mem _ _ (mem_span_singleton_self _)
  have hk := (finrank_mono hker).trans (finrank_span_le_card _)
  have hh := (finrank_mono hran).trans (finrank_span_le_card _)
  rw [finrank_map_subtype_eq] at hk
  simp only [Set.toFinset_singleton, card_singleton] at hk hh
  have := L.finrank_range_add_finrank_ker
  omega


variable {n d : ℕ}
abbrev Ix (n : ℕ) := Option (Fin n)

def binaryWeight (n : ℕ) : Ix n → ℂ
  | none => -(∑ i : Fin n, (2:ℂ)^i.val)
  | some i => (2:ℂ)^i.val

theorem binaryWeight_sum (n : ℕ) : ∑ i, binaryWeight n i = 0 := by
  simp [Ix, Fintype.sum_option, binaryWeight]

theorem positive_binary_sum (s : Finset (Fin n)) (hs : s.Nonempty) :
    ∑ i ∈ s, (2:ℂ)^i.val ≠ 0 := by
  have hp : 0 < ∑ i ∈ s, (2:ℕ)^i.val := sum_pos (by intros; positivity) hs
  exact_mod_cast hp.ne'

theorem binaryWeight_ne (hn : 1 ≤ n) (i : Ix n) : binaryWeight n i ≠ 0 := by
  cases i with
  | none => exact neg_ne_zero.mpr (positive_binary_sum _ ⟨⟨0,hn⟩,mem_univ _⟩)
  | some i => exact pow_ne_zero _ (by norm_num)

theorem subset_sum_free (s : Finset (Ix n)) (hs : s.Nonempty) (ht : s ≠ univ) :
    ∑ i ∈ s, binaryWeight n i ≠ 0 := by
  have aux (t : Finset (Ix n)) (h : t.Nonempty) (hn : none ∉ t) :
      ∑ i ∈ t, binaryWeight n i ≠ 0 := by
    let u := univ.filter fun i : Fin n => some i ∈ t
    have hu : u.Nonempty := by
      obtain ⟨i,hi⟩ := h
      cases i with
      | none => contradiction
      | some i => exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have he : t = u.image some := by
      ext i; cases i <;> simp [u, hn]
    rw [he,sum_image (by exact fun _ _ _ _ h => Option.some.inj h)]
    exact positive_binary_sum _ hu
  by_cases hn : none ∈ s
  · have hc := aux sᶜ (by by_contra h; apply ht; simpa using Finset.not_nonempty_iff_eq_empty.mp h) (by simp [hn])
    intro hz
    apply hc
    simpa only [zero_add,hz,binaryWeight_sum] using sum_add_sum_compl s (binaryWeight n)
  exact aux _ hs hn

theorem weighted_rigid (w : Ix n → ℂ)
    (hs : ∀ s : Finset (Ix n), s.Nonempty → s ≠ univ → ∑ i ∈ s, w i ≠ 0)
    (V : Space (Ix n)) (h1 : (1 : Ix n → ℂ) ∈ V)
    (hV : V ≤ (weighted w).ker) : Rigid V := by
  classical
  intro x hx
  let J := univ.filter fun i => x i ≠ x none
  let y (s : Finset (Ix n)) := ∏ i ∈ s, (x - x i • (1 : Ix n → ℂ))
  have hy (s : Finset (Ix n)) : y s ∈ V := by
    induction s using Finset.induction_on with
    | empty => simpa [y] using h1
    | @insert i s hi ih =>
      simpa only [y,prod_insert hi,sub_mul,smul_mul_assoc,one_mul] using
        V.sub_mem (hx _ ih) (V.smul_mem (x i) ih)
  have hc : y J none ≠ 0 := by
    simp only [y,Finset.prod_apply,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    exact prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (mem_filter.mp hi).2.symm
  have he (i : Ix n) : y J i = if x i = x none then y J none else 0 := by
    simp only [y,Finset.prod_apply,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    split_ifs with hi
    · rw [hi]
    · exact prod_eq_zero (mem_filter.mpr ⟨mem_univ i,hi⟩) (sub_self _)
  have hh : ∑ i, w i * y J i = 0 := hV (hy J)
  conv at hh => lhs; arg 2; ext i; rw [he i, mul_ite, mul_zero]
  rw [← sum_filter, ← Finset.sum_mul] at hh
  have hall : univ.filter (fun i => x i = x none) = univ := by
    by_contra hn
    exact hs _ ⟨none,by simp⟩ hn (eq_zero_of_ne_zero_of_mul_right_eq_zero hc hh)
  refine ⟨x none, funext fun i => ?_⟩
  have hi : i ∈ univ.filter (fun j => x j = x none) := hall.symm ▸ mem_univ i
  simpa using (mem_filter.mp hi).2

theorem binary_rigid (V : Space (Ix n)) (h1 : (1 : Ix n → ℂ) ∈ V)
    (hV : V ≤ (weighted (binaryWeight n)).ker) : Rigid V :=
  weighted_rigid _ subset_sum_free V h1 hV

theorem diagonal_hessian (V : Space (Ix n)) (hn : 1 ≤ n) (hd : 3 ≤ d)
    (h1 : (1 : Ix n → ℂ) ∈ V) (h : ∀ x ∈ V, weighted (binaryWeight n) (x^d) = 0) :
    let m := finrank ℂ V
    let q := finrank ℂ (V*V : Space (Ix n))
    m+q ≤ n+1 ∧ (2 ≤ m → m+1 ≤ q) ∧ (3 ≤ m → m+2 ≤ q) ∧ (4 ≤ d → q+q ≤ n+1) := by
  let w := binaryWeight n
  have hp (k : ℕ) (hk : k ≤ d) := weighted_products V w k (weighted_lower V h1 w hk h)
  have hr := binary_rigid V h1 (by simpa using hp 1 (by omega))
  have hr' := binary_rigid (V*V) (by simpa using Submodule.mul_mem_mul h1 h1)
    (by simpa [sq] using hp 2 (by omega))
  refine ⟨?_, fun h₂ => finrank_lt_finrank_of_lt (rigid_grows hr h₂ h1),
    off_diagonal_rank_one_rigidity V h1 hr hr', fun h₄ => ?_⟩
  · have hc := weighted_dimension w (binaryWeight_ne hn) V (V*V)
      (Submodule.mul_le.mp (by simpa [pow_succ',sq] using hp 3 hd))
    simpa [Ix] using hc
  · have hc := weighted_dimension w (binaryWeight_ne hn) (V*V) (V*V)
      (Submodule.mul_le.mp (show (V*V)*(V*V) ≤ (weighted w).ker by rw [← sq, ← sq, ← pow_mul]; exact hp 4 h₄))
    simpa [Ix] using hc

theorem three_square_vandermonde (a b c x y z : ℂ) :
    Matrix.det !![a^2,a*x,x^2; b^2,b*y,y^2; c^2,c*z,z^2] =
      (a*y-b*x)*(a*z-c*x)*(b*z-c*y) := by
  simp [Matrix.det_fin_three]; ring


/-- In a relation of three squares with nonzero coefficients, the vector
of values of the three linear forms varies on at most a single line. -/
theorem three_square_proportional (V : Space (Fin 3)) (w : Fin 3 → ℂ)
    (hw : ∀ i, w i ≠ 0) (h : ∀ x ∈ V, weighted w (x^2) = 0) :
    ∃ v ∈ V, ∀ x ∈ V, ∃ c : ℂ, x = c • v := by
  have hp := weighted_products V w 2 h
  rw [sq] at hp
  have hd := weighted_dimension w hw V V (Submodule.mul_le.mp hp)
  rw [Fintype.card_fin] at hd
  by_cases hz : V = ⊥
  · subst V
    exact ⟨0,zero_mem _,fun x hx => ⟨0,by simpa using hx⟩⟩
  obtain ⟨v,hv,hv'⟩ := exists_mem_ne_zero_of_ne_bot hz
  have he : ℂ ∙ v = V := eq_of_le_of_finrank_le ((span_singleton_le_iff_mem _ _).mpr hv)
    (by rw [finrank_span_singleton hv']; omega)
  refine ⟨v,hv,fun x hx => ?_⟩
  obtain ⟨c,hc⟩ := mem_span_singleton.mp (he.symm ▸ hx : x ∈ ℂ ∙ v)
  exact ⟨c,hc.symm⟩

/-- With one coordinate per grouped form, q counts the coordinates
remaining after choosing a basis of m forms. -/
theorem grouped_quartic_bounds (V : Space (Ix n)) (w : Ix n → ℂ)
    (hw : ∀ i, w i ≠ 0)
    (hs : ∀ s : Finset (Ix n), s.Nonempty → s ≠ univ → ∑ i ∈ s, w i ≠ 0)
    (hd : 4 ≤ d) (h1 : (1 : Ix n → ℂ) ∈ V) (h : ∀ x ∈ V, weighted w (x^d) = 0) :
    let m := finrank ℂ V
    let q := n+1-m
    (m = 3 → 6 ≤ q) ∧ (m = 4 → 7 ≤ q) := by
  have hp (k : ℕ) (hk : k ≤ d) := weighted_products V w k (weighted_lower V h1 w hk h)
  have hr := weighted_rigid w hs V h1 (by simpa using hp 1 (by omega))
  have hr' := weighted_rigid w hs (V*V) (by simpa using Submodule.mul_mem_mul h1 h1)
    (by simpa [sq] using hp 2 (by omega))
  have hl := off_diagonal_rank_one_rigidity V h1 hr hr'
  have hc := weighted_dimension w hw (V*V) (V*V)
    (Submodule.mul_le.mp (show (V*V)*(V*V) ≤ (weighted w).ker by
      rw [← sq, ← sq, ← pow_mul]; exact hp 4 hd))
  rw [show Fintype.card (Ix n) = n+1 by simp [Ix]] at hc
  dsimp only
  constructor <;> intro hm <;> specialize hl (by omega) <;> omega

theorem fermat_point (hn : 1 ≤ n) (hd : 1 ≤ d) :
    ∃ p : Ix n → ℂ, (∀ i, p i ^ d = binaryWeight n i) ∧ SmoothZero (fermat d) p := by
  classical
  choose p hp using fun i => IsAlgClosed.exists_pow_nat_eq (binaryWeight n i) hd
  have hnz : p none ≠ 0 := fun h => binaryWeight_ne hn none
    ((hp none).symm.trans (by rw [h,zero_pow (by omega)]))
  have hh (i : Ix n) : HasDerivAt (fun t : ℂ =>
      (p i + t * (Pi.single none (1:ℂ) : Ix n → ℂ) i)^d)
      ((d:ℂ) * p i^(d-1) * (Pi.single none (1:ℂ) : Ix n → ℂ) i) 0 := by
    simpa [Pi.pow_def] using ((((hasDerivAt_id' (0:ℂ)).mul_const ((Pi.single none (1:ℂ) : Ix n → ℂ) i)).const_add
      (p i)).pow d)
  refine ⟨p,hp,?_,Pi.single none 1,_,?_,HasDerivAt.fun_sum (u := univ) (fun i _ => hh i)⟩
  · simp only [fermat,hp,binaryWeight_sum]
  · rw [Fintype.sum_eq_single none]
    · simp only [Pi.single_eq_same,mul_one]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hnz)
    intro i hi; simp [hi]

theorem complex_fermat_linearSubspace_cap (hn : 1 ≤ n) (hd : 3 ≤ d)
    (p : Ix n → ℂ) (hp : ∀ i, p i^d = binaryWeight n i)
    (W : Space (Ix n)) (hw : p ∈ W) (hz : ∀ x ∈ W, fermat d x = 0) :
    let m := finrank ℂ W
    (2 ≤ m → 2*m + 1 ≤ n+1) ∧ (3 ≤ m → 2*m+2 ≤ n+1) ∧
    (4 ≤ d → (2 ≤ m → 2*m+2 ≤ n+1) ∧ (3 ≤ m → 2*m+4 ≤ n+1)) := by
  have hp' (i) : p i ≠ 0 := by
    intro h
    exact binaryWeight_ne hn i ((hp i).symm.trans (by rw [h,zero_pow (by omega)]))
  let L : W →ₗ[ℂ] (Ix n → ℂ) := {
    toFun := fun x i => x.val i / p i
    map_add' := by intros; ext; simp [add_div]
    map_smul' := by intros; ext; simp [mul_div_assoc] }
  have h1 : (1 : Ix n → ℂ) ∈ L.range :=
    ⟨⟨p,hw⟩,funext fun i => div_self (hp' i)⟩
  have hi : Function.Injective L := by
    intro x y he
    apply Subtype.ext; funext i
    exact (div_left_inj₀ (hp' i)).mp (congrFun he i)
  have h : ∀ x ∈ L.range, weighted (binaryWeight n) (x^d) = 0 := by
    rintro _ ⟨x,rfl⟩
    rw [← hz _ x.property]
    simp only [weighted,fermat,LinearMap.coe_mk,AddHom.coe_mk]
    apply sum_congr rfl
    intro i _
    change binaryWeight n i * (x.val i / p i)^d = x.val i ^d
    rw [div_pow, hp, mul_div_cancel₀ _ (binaryWeight_ne hn i)]
  have hc := diagonal_hessian L.range hn hd h1 h
  dsimp only at hc ⊢
  rw [LinearMap.finrank_range_of_inj hi] at hc
  omega

theorem complex_fermat_border_dc_lbs (hd : 3 ≤ d)
    (hn : 6 ≤ n+1 ∨ (4 ≤ d ∧ 5 ≤ n+1)) :
    (((n+1+3)/2 : ℕ) : ℕ∞) ≤ borderDC ℂ (fermat (ι := Ix n) d) ∧
    (4 ≤ d → (n+1 = 8 → 6 ≤ borderDC ℂ (fermat (ι := Ix n) d)) ∧
      (n+1 = 10 → 7 ≤ borderDC ℂ (fermat (ι := Ix n) d))) := by
  obtain ⟨p,hp,hs⟩ := fermat_point (n := n) (d := d) (by omega) (by omega)
  have hom (t : ℂ) (x : Ix n → ℂ) : fermat d (t • x) = t^d*fermat d x := by
    simp only [fermat, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  have hb := grassmannian_linearSubspace_border_dc_lb (by unfold fermat; fun_prop) hom hs
  have h (a : ℕ) (ha : a ≤ n+1) (hc : ∀ m : ℕ, (2 ≤ m → 2*m + 1 ≤ n+1) →
      (3 ≤ m → 2*m+2 ≤ n+1) → (4 ≤ d → (2 ≤ m → 2*m+2 ≤ n+1) ∧
        (3 ≤ m → 2*m+4 ≤ n+1)) → a+m ≤ n+1) :
      (a : ℕ∞) ≤ borderDC ℂ (fermat (ι := Ix n) d) := by
    have he : alphaLin ℂ (fermat d) p ≤ n+1-a := by
      apply csSup_le'
      rintro _ ⟨W,hw,hz,rfl⟩
      obtain ⟨h₁,h₂,h₃⟩ := complex_fermat_linearSubspace_cap (by omega) hd p hp W hw hz
      have := hc _ h₁ h₂ h₃
      omega
    refine le_trans ?_ hb
    simp only [Ix,Fintype.card_option,Fintype.card_fin,Nat.cast_le]
    omega
  refine ⟨h _ (by omega) (by intros; omega), fun hd' => ⟨fun h₈ => ?_,fun h₁₀ => ?_⟩⟩
  · exact_mod_cast h 6 (by omega) (by intros; omega)
  · exact_mod_cast h 7 (by omega) (by intros; omega)

end
end RhoFloor.Track58
