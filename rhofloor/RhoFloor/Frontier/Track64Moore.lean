module

public import RhoFloor.Frontier.Track61WireProducts

@[expose] public section

namespace RhoFloor.Track64
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58 RhoFloor.Track61

variable {n : ℕ} {K : Type} [Field K] [Fintype K] [Algebra Bit K]

private theorem unique_pair (i j r s : ℕ) (hrs : r < s)
    (h : (2:ℕ)^i+2^j = 2^r+2^s) : (i = r ∧ j = s) ∨ (i = s ∧ j = r) := by
  have hl : (2:ℕ)^r < 2^s := Nat.pow_lt_pow_right (by decide) hrs
  have high (k : ℕ) (hk : (2:ℕ)^k ≤ 2^r+2^s) : k ≤ s := by
    by_contra! ge
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) ge
    rw [pow_succ] at hh
    omega
  have hi := high i ((Nat.le_add_right _ _).trans h.le)
  have hj := high j ((Nat.le_add_left _ _).trans h.le)
  by_cases he : i = s
  · exact Or.inr ⟨he,Nat.pow_right_injective (by decide : 2 ≤ 2) (by change 2^j = 2^r; rw [he] at h; omega)⟩
  by_cases he' : j = s
  · exact Or.inl ⟨Nat.pow_right_injective (by decide : 2 ≤ 2) (by change 2^i = 2^r; rw [he'] at h; omega),he'⟩
  have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i+1 ≤ s)
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j+1 ≤ s)
  have hp : 0 < 2^r := by positivity
  rw [pow_succ] at h₁ h₂
  omega

private theorem pair_eq (i j r s : ℕ) (hrs : r ≠ s) :
    2^i+2^j = 2^r+2^s ↔ (i = r ∧ j = s) ∨ (i = s ∧ j = r) := by
  constructor
  · intro h
    rcases lt_or_gt_of_ne hrs with ht|ht
    · exact unique_pair _ _ _ _ ht h
    rw [add_comm (2^r)] at h
    exact (unique_pair _ _ _ _ ht h).symm
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> first | rfl | exact add_comm _ _

omit [Algebra Bit K] in
private theorem char_orthogonal [CharP K 2] (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : a < b + (Fintype.card K - 1)) (hba : b < a + (Fintype.card K - 1)) :
    (∑ x : K, x^a * x⁻¹^b) = if a = b then 1 else 0 := by
  classical
  rcases lt_trichotomy a b with h|h|h
  · rw [ite_eq_right h.ne,← FiniteField.sum_pow_lt_card_sub_one K (b-a) (by omega),
      ← Equiv.sum_comp (Equiv.inv K) (fun x : K => x^(b-a))]
    apply sum_congr rfl
    intro x _
    change _ = x⁻¹^(b-a)
    by_cases hx : x = 0
    · simp [hx,ha.ne',show b-a ≠ 0 by omega]
    rw [show b = a+(b-a) by omega,pow_add,← mul_assoc,← mul_pow,
      mul_inv_cancel₀ hx,one_pow,one_mul,Nat.add_sub_cancel_left]
  · subst b
    simp_rw [← mul_pow]
    have he (x : K) : (x*x⁻¹)^a = 1 - (if x = 0 then 1 else 0) := by
      by_cases hx : x = 0
      · simp [hx,ha.ne']
      simp [hx]
    simp [he,sum_sub_distrib,CharTwo.neg_eq]
  rw [ite_eq_right h.ne',← FiniteField.sum_pow_lt_card_sub_one K (a-b) (by omega)]
  apply sum_congr rfl
  intro x _
  by_cases hx : x = 0
  · simp [hx,ha.ne',show a-b ≠ 0 by omega]
  rw [show a = (a-b)+b by omega,pow_add,mul_assoc,← mul_pow,mul_inv_cancel₀ hx,one_pow,mul_one,Nat.add_sub_cancel]

abbrev tr (x : K) := Algebra.trace Bit K x
def invProduct (a b y : K) : Bit := tr (a*y) * tr (b*y) - tr (a*b*y^2)
def invCorrected (n : ℕ) (a b x : K) := invProduct a b (x^(2^n-2))

omit [Fintype K] in
theorem correction_linear (a b : K) :
    ∃ L : Dual Bit K, ∀ y, invProduct a b y = tr (a*y)*tr (b*y) - L y := by
  let : CharP K 2 := charP_of_injective_algebraMap (algebraMap Bit K).injective 2
  let L : Dual Bit K := {
    toFun y := tr (a*b*y^2)
    map_add' x y := by simp [tr,add_sq,CharTwo.two_eq_zero,mul_add]
    map_smul' c x := by rcases bit_cases c with rfl|rfl <;> simp [tr] }
  exact ⟨L,fun _ => rfl⟩

private theorem trace_exp (hd : finrank Bit K = n) (a : K) :
    algebraMap Bit K (tr a) = ∑ i : Fin n, a^(2^i.val) := by
  simpa [hd,Bit,tr,← Fin.sum_univ_eq_sum_range,Nat.card_eq_fintype_card] using
    FiniteField.algebraMap_trace_eq_sum_pow Bit K a

omit [Algebra Bit K] in
private theorem inv_pow (hn : 3 ≤ n) (hc : Fintype.card K = 2^n) (x : K) :
    x^(2^n-2) = x⁻¹ := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  by_cases hx : x = 0
  · simp [hx,show 2^n-2 ≠ 0 by omega]
  apply mul_right_cancel₀ hx
  rw [← pow_succ,show 2^n-2+1 = 2^n-1 by omega,← hc,
    FiniteField.pow_card_sub_one_eq_one _ hx,inv_mul_cancel₀ hx]

private theorem off_diag (n : ℕ) (hd : finrank Bit K = n) (a b y : K) :
    algebraMap Bit K (invProduct a b y) =
    ∑ r : Fin n, ∑ s : Fin n, if r = s then 0 else
      a^(2^r.val)*b^(2^s.val)*y^(2^r.val+2^s.val) := by
  rw [invProduct,map_sub,map_mul,trace_exp hd,trace_exp hd,trace_exp hd,sum_mul,← sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  rw [mul_sum,← add_sum_erase _ _ (mem_univ r),← add_sum_erase _ (fun s : Fin n =>
    if r = s then (0:K) else a^(2^r.val)*b^(2^s.val)*y^(2^r.val+2^s.val)) (mem_univ r)]
  have he : (a*y)^(2^r.val)*(b*y)^(2^r.val) = (a*b*y^2)^(2^r.val) := by
    rw [← mul_pow]; congr 1; ring
  rw [he,add_sub_cancel_left,ite_eq_left rfl,zero_add]
  apply sum_congr rfl
  intro s hs
  rw [ite_eq_right (mem_erase.mp hs).1.symm,pow_add,mul_pow,mul_pow]
  ring

private theorem sum_corrected (hn : 3 ≤ n) (hc : Fintype.card K = 2^n)
    (hd : finrank Bit K = n) (a b : K) (f : K → Bit) :
    algebraMap Bit K (∑ x, f x * invCorrected n a b x) =
      ∑ r : Fin n, ∑ s : Fin n, if r = s then 0 else
        a^(2^r.val)*b^(2^s.val)*(∑ x : K, algebraMap Bit K (f x)*x⁻¹^(2^r.val+2^s.val)) := by
  simp only [map_sum,map_mul,invCorrected,inv_pow hn hc,off_diag n hd,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  split
  · simp
  · apply sum_congr rfl; intros; ring

private theorem power_cap (i : Fin n) : 2^i.val*2 ≤ 2^n := by
  rw [← pow_succ]
  exact Nat.pow_le_pow_right (by decide) i.isLt

private theorem off_cap (r s : Fin n) (h : r ≠ s) : 2^r.val+2^s.val < 2^n := by
  have ha := power_cap r
  have hb := power_cap s
  have hh : 2^r.val ≠ 2^s.val := fun he => h (Fin.ext
    (Nat.pow_right_injective (by decide : 2 ≤ 2) he))
  omega

private theorem pair_integral (hc : Fintype.card K = 2^n)
    (hd : finrank Bit K = n) (u v : K) (r s : Fin n) (hrs : r ≠ s) :
    (∑ x : K, algebraMap Bit K (tr (u*x)*tr (v*x))*x⁻¹^(2^r.val+2^s.val)) =
      u^(2^r.val)*v^(2^s.val)+u^(2^s.val)*v^(2^r.val) := by
  let : CharP K 2 := charP_of_injective_algebraMap (algebraMap Bit K).injective 2
  have hh := off_cap r s hrs
  have hp (i : Fin n) : 0 < 2^i.val := by positivity
  have calcOne (i j : Fin n) :
      (∑ x : K, (u*x)^(2^i.val)*(v*x)^(2^j.val)*x⁻¹^(2^r.val+2^s.val)) =
        (if i = r then if j = s then u^(2^i.val)*v^(2^j.val) else 0 else 0) +
        (if i = s then if j = r then u^(2^i.val)*v^(2^j.val) else 0 else 0) := by
    have he (x : K) : (u*x)^(2^i.val)*(v*x)^(2^j.val)*x⁻¹^(2^r.val+2^s.val) =
        u^(2^i.val)*v^(2^j.val)*(x^(2^i.val+2^j.val)*x⁻¹^(2^r.val+2^s.val)) := by
      rw [mul_pow,mul_pow,pow_add]; ring
    simp_rw [he,← mul_sum]
    rw [char_orthogonal _ _ (by positivity) (by positivity)
      (by rw [hc]; have := power_cap i; have := power_cap j; have := hp r; have := hp s; omega)
      (by rw [hc]; have h₁ := hp i; have h₂ := hp j; omega)]
    simp only [pair_eq _ _ _ _ (show r.val ≠ s.val from fun h => hrs (Fin.ext h)),Fin.val_inj]
    split_ifs <;> simp_all
  simp only [map_mul,trace_exp hd,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  have hh' (j : Fin n) : (∑ x : K, ∑ i : Fin n,
      (u*x)^(2^i.val)*(v*x)^(2^j.val)*x⁻¹^(2^r.val+2^s.val)) =
        ∑ i : Fin n, ∑ x : K, (u*x)^(2^i.val)*(v*x)^(2^j.val)*x⁻¹^(2^r.val+2^s.val) :=
          Finset.sum_comm
  simp_rw [hh',calcOne]
  simp [sum_add_distrib]

private theorem single_integral (hc : Fintype.card K = 2^n)
    (hd : finrank Bit K = n) (u : K) (r s : Fin n) (hrs : r ≠ s) :
    (∑ x : K, algebraMap Bit K (tr (u*x))*x⁻¹^(2^r.val+2^s.val)) = 0 := by
  let : CharP K 2 := charP_of_injective_algebraMap (algebraMap Bit K).injective 2
  have hh := off_cap r s hrs
  simp only [trace_exp hd,Finset.sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  have hne : (2:ℕ)^i.val ≠ 2^r.val+2^s.val := by
    intro h
    cases he : i.val with
    | zero =>
      rw [he,pow_zero] at h
      have h1 : 0 < (2:ℕ)^r.val := by positivity
      have h2 : 0 < (2:ℕ)^s.val := by positivity
      omega
    | succ j =>
      rw [he,pow_succ,mul_two,pair_eq _ _ _ _ (fun h => hrs (Fin.ext h))] at h
      rcases h with ⟨e,f⟩|⟨e,f⟩ <;> exact hrs (Fin.ext (by omega))
  simp_rw [mul_pow,mul_assoc,← mul_sum]
  have hi := power_cap i
  have h1 : 0 < (2:ℕ)^i.val := by positivity
  have h2 : 0 < (2:ℕ)^r.val := by positivity
  rw [char_orthogonal _ _ (by positivity) (by positivity)
    (by rw [hc]; have h3 : 0 < (2:ℕ)^s.val := Nat.pow_pos (by decide); omega) (by rw [hc]; omega),ite_eq_right hne,mul_zero]

theorem inv_first_zero (hn : 3 ≤ n) (hd : finrank Bit K = n) (a b u : K) :
    (∑ x, tr (u*x) * invCorrected n a b x) = 0 := by
  have hc : Fintype.card K = 2^n := by
    rw [Module.card_eq_pow_finrank (K := Bit),hd,ZMod.card]
  apply (algebraMap Bit K).injective
  rw [map_zero,sum_corrected hn hc hd]
  apply sum_eq_zero
  intro r _
  apply sum_eq_zero
  intro s _
  split
  · rfl
  · rename_i h; rw [single_integral hc hd u _ _ h,mul_zero]

theorem inv_second_wedge (hn : 3 ≤ n) (hd : finrank Bit K = n) (a b u v : K) :
    (∑ x, tr (u*x) * tr (v*x) * invCorrected n a b x) =
      tr (a*u)*tr (b*v)+tr (a*v)*tr (b*u) := by
  let : CharP K 2 := charP_of_injective_algebraMap (algebraMap Bit K).injective 2
  have hc : Fintype.card K = 2^n := by
    rw [Module.card_eq_pow_finrank (K := Bit),hd,ZMod.card]
  apply (algebraMap Bit K).injective
  rw [sum_corrected hn hc hd,map_add,map_mul,map_mul]
  simp only [trace_exp hd]
  rw [sum_mul,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  split
  · subst s
    rw [show (a*v)^(2^r.val)*(b*u)^(2^r.val) =
        (a*u)^(2^r.val)*(b*v)^(2^r.val) by simp only [mul_pow]; ring,CharTwo.add_self_eq_zero]
  rename_i h
  rw [pair_integral hc hd u v _ _ h]
  simp only [mul_pow]; ring

/-- The complementary moment form in trace coordinates, with its actual
sum over inputs. Its rank is independent of the chosen binary basis. -/
def momentForm (q : K → Bit) : K →ₗ[Bit] Dual Bit K :=
  ∑ x : K, (Algebra.traceForm Bit K x).smulRight (q x • Algebra.traceForm Bit K x)

theorem momentForm_apply (q : K → Bit) (u v : K) :
    momentForm q u v = ∑ x, tr (u*x)*tr (v*x)*q x := by
  simp only [momentForm,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,
    smul_eq_mul,Algebra.traceForm_apply,tr]
  apply sum_congr rfl
  intro x _
  rw [mul_comm x u,mul_comm x v]; ring

theorem gf2n_inv_oneRevGate_all_rank_two (hn : 3 ≤ n) (hd : finrank Bit K = n)
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    finrank Bit (momentForm (invCorrected n a b)).range = 2 := by
  let A := Algebra.traceForm Bit K a
  let B := Algebra.traceForm Bit K b
  let L := A.prod B
  let M : Bit × Bit →ₗ[Bit] Dual Bit K := (LinearMap.id.smulRight B).coprod
    (LinearMap.id.smulRight A)
  have indep (c d : Bit) (h : ∀ x, c*A x + d*B x = 0) : c = 0 ∧ d = 0 := by
    have hi := (traceForm_nondegenerate Bit K).1
    have he : c • a + d • b = 0 := hi _ (by
      intro x
      rw [map_add,map_smul,map_smul]
      exact h x)
    rcases bit_cases c with rfl|rfl <;> rcases bit_cases d with rfl|rfl <;>
      simp_all [show -b = b by
        have hbb : b+b = 0 := by rw [← two_smul Bit,show (2:Bit) = 0 by decide,zero_smul]
        exact neg_eq_of_add_eq_zero_right hbb, add_eq_zero_iff_eq_neg]
  have hi : Function.Injective M := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    rintro ⟨c,d⟩ h
    have hh := indep d c (fun x => by rw [add_comm]; exact DFunLike.congr_fun (LinearMap.mem_ker.mp h) x)
    exact Prod.ext hh.2 hh.1
  have hs : L.range = ⊤ := by
    by_contra h
    obtain ⟨y,_,hy⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr h)
    obtain ⟨l,hz,he⟩ := LinearMap.exists_extend_of_notMem (0 : L.range →ₗ[Bit] Bit) hy 1
    have eq (z : Bit × Bit) : l z = l (1,0)*z.1 + l (0,1)*z.2 := by
      have he' : z = z.1 • ((1,0) : Bit × Bit) + z.2 • ((0,1) : Bit × Bit) := by ext <;> simp
      exact (congrArg l he').trans (by simp only [map_add,map_smul,smul_eq_mul,mul_comm])
    have he' := indep (l (1,0)) (l (0,1)) (fun x =>
      (eq (L x)).symm.trans (DFunLike.congr_fun hz ⟨_,LinearMap.mem_range_self L x⟩))
    rw [eq,he'.1,he'.2] at he
    simp at he
  have he : momentForm (invCorrected n a b) = M.comp L := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    rw [momentForm_apply,inv_second_wedge hn hd]
    change tr (a*u)*tr (b*v)+tr (a*v)*tr (b*u) = tr (a*u)*tr (b*v)+tr (b*u)*tr (a*v)
    ring
  rw [he,LinearMap.range_comp,hs,Submodule.map_top,LinearMap.finrank_range_of_inj hi,
    Module.finrank_prod,Module.finrank_self]
end
end RhoFloor.Track64
