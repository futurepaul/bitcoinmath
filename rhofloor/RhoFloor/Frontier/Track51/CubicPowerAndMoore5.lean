module

public import RhoFloor.Frontier.Track51.RimWalls
public import RhoFloor.Frontier.Track51.AllSExterior
public import RhoFloor.Frontier.Track43.GaloisHodgeDet3
public import Mathlib.FieldTheory.Finite.Trace

/-! # Binary power maps, Moore forms and exterior obstructions -/

@[expose] public section

namespace RhoFloor.Frontier.Track51

open Module Submodule Classical
open RhoFloor.Frontier.Track38 RhoFloor.Frontier.Track43

noncomputable section

local notation "𝔽" => ZMod 2
local notation "V" n:max => (Fin n → 𝔽)
local notation "Xb" n:max => (Fin n → Bool)

variable {n m d k : ℕ} {K : Type*} [Field K] [Fintype K] [Algebra 𝔽 K]

def sqMap (K : Type*) [Field K] [Fintype K] [Algebra 𝔽 K] : K →ₗ[𝔽] K :=
  (FiniteField.frobeniusAlgEquivOfAlgebraic 𝔽 K).toLinearEquiv.toLinearMap

private lemma sq_apply (a : K) : sqMap K a = a^2 := by
  change a^Fintype.card 𝔽 = _
  rw [ZMod.card]

def shear (a : K) := sqMap K + LinearMap.mulLeft 𝔽 a

private lemma shear_apply (a x : K) : shear a x = x^2 + a*x := by simp [shear,sq_apply]

private lemma rank_loss {M : Type*} [AddCommGroup M] [Module 𝔽 M] (U : Submodule 𝔽 K)
    (f : K →ₗ[𝔽] M) :
    finrank 𝔽 U ≤ finrank 𝔽 (U.map f) + finrank 𝔽 (LinearMap.ker f) := by
  have hr := LinearMap.finrank_range_add_finrank_ker (f.comp U.subtype)
  rw [LinearMap.range_comp,Submodule.range_subtype] at hr
  rw [← hr]
  apply Nat.add_le_add_left
  rw [(Submodule.equivMapOfInjective _ U.injective_subtype _).finrank_eq]
  exact Submodule.finrank_mono (by rintro _ ⟨x,hx,rfl⟩; exact hx)

open Polynomial in
private lemma rank_of_roots (U : Submodule 𝔽 K) (p : K[X]) (h : p.natDegree = 2^k)
    (he : ∀ x ∈ U, p.eval x = 0) : finrank 𝔽 U ≤ k := by
  have hn : p ≠ 0 := by rintro rfl; simp at h; exact (pow_ne_zero _ (by decide : 2 ≠ 0)) h.symm
  have hsub : Finset.univ.filter (fun x => x ∈ U) ⊆ p.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset,mem_roots hn]
    exact he _ (Finset.mem_filter.mp hx).2
  have hc := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans p.card_roots')
  rw [← Fintype.card_subtype,Module.card_eq_pow_finrank (K := 𝔽),ZMod.card,h] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

open Polynomial in
private lemma shear_rank (a : K) : finrank 𝔽 (LinearMap.ker (shear a)) ≤ 1 := by
  refine rank_of_roots _ (X^2 + C a * X) ?_ ?_
  · rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
    · rfl
    rw [natDegree_X_pow]
    exact (natDegree_C_mul_le _ _).trans_lt (by simp)
  · intro x hx
    simpa [shear_apply] using (LinearMap.mem_ker.mp hx)

def moorePair (x y : K) := x*y^2 + x^2*y

def pairing (L : Dual 𝔽 K) : K →ₗ[𝔽] Dual 𝔽 K where
  toFun x := L.comp ((LinearMap.mulLeft 𝔽 x).comp (sqMap K) + LinearMap.mulLeft 𝔽 (sqMap K x))
  map_add' x y := by ext z; simp [add_mul]; abel
  map_smul' a x := by ext z; simp [← smul_add]

private lemma pairing_apply (L : Dual 𝔽 K) (x y : K) :
    pairing L x y = L (moorePair x y) := by simp [pairing,sq_apply,moorePair]

private lemma radical_eq (L : Dual 𝔽 K) {x : K} (hx : x ∈ LinearMap.ker (pairing L)) (z : K) :
    L (x*z^2) = L (x^2*z) := by
  have he := DFunLike.congr_fun (LinearMap.mem_ker.mp hx) z
  rw [pairing_apply,moorePair,map_add,LinearMap.zero_apply] at he
  exact (eq_neg_of_add_eq_zero_left he).trans (neg_eq_of_add_eq_zero_left
    (CharTwo.add_self_eq_zero _))

private lemma radical_rel (L : Dual 𝔽 K) (hl : L ≠ 0) {a : K} (ha : a ≠ 0)
    (h : a ∈ LinearMap.ker (pairing L)) {x : K} (hx : x ∈ LinearMap.ker (pairing L)) :
    x^4 = a^3*x := by
  obtain ⟨r,hr⟩ := (FiniteField.frobeniusAlgEquivOfAlgebraic 𝔽 K).surjective (x/a)
  change sqMap K r = _ at hr
  rw [sq_apply,eq_div_iff ha] at hr
  have e : a^2*r = x^2 := by
    by_contra he
    apply hl
    ext y
    let z := y / (a^2*r-x^2)
    have he' : (a^2*r-x^2)*z = y := mul_div_cancel₀ _ (sub_ne_zero.mpr he)
    change L y = 0
    rw [← he',sub_mul,map_sub,sub_eq_zero,mul_assoc,← radical_eq L h (r*z),
      ← radical_eq L hx z,mul_pow,← mul_assoc,mul_comm a,hr]
  rw [show x^4 = (x^2)^2 by ring]
  rw [← e,← hr]; ring

open Polynomial in
theorem moorePair_kernel_le_two (L : Dual 𝔽 K) (hl : L ≠ 0) :
    finrank 𝔽 (LinearMap.ker (pairing L)) ≤ 2 := by
  by_cases h : LinearMap.ker (pairing L) = ⊥
  · rw [h,finrank_bot]; decide
  obtain ⟨a,h,ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine rank_of_roots _ (X^4 - C (a^3)*X) ?_ ?_
  · rw [natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
    · rfl
    rw [natDegree_X_pow]
    exact (natDegree_C_mul_le _ _).trans_lt (by simp)
  · intro x hx
    simp [radical_rel L hl ha h hx]

lemma moorePair_dimension (L : Dual 𝔽 K) (hl : L ≠ 0) (U : Submodule 𝔽 K)
    (hz : ∀ x ∈ U, ∀ y ∈ U, L (moorePair x y) = 0) :
    2 * finrank 𝔽 U ≤ finrank 𝔽 K + 2 := by
  have hs : U.map (pairing L) ≤ U.dualAnnihilator := by
    rintro _ ⟨x,hx,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro y hy
    rw [pairing_apply,hz _ hx _ hy]
  have := Submodule.finrank_mono hs
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have := rank_loss U (pairing L)
  have := moorePair_kernel_le_two L hl
  omega


omit [Fintype K] in
private lemma field_mul_degree (b : Basis (Fin n) 𝔽 K) (E : V m →ₗ[𝔽] K) (F : Xb m → K)
    (h : ∀ L : Dual 𝔽 K, (fun x => L (F x)) ∈ PolyLe m d) (L : Dual 𝔽 K) :
    (fun x => L (E (bits x) * F x)) ∈ PolyLe m (1+d) := by
  let a (i : Fin n) : Dual 𝔽 (V m) := (LinearMap.proj i).comp (b.equivFun.toLinearMap.comp E)
  have he : (fun x => L (E (bits x) * F x)) =
      ∑ i, evalLin ((dotProductEquiv 𝔽 _).symm (a i)) * fun x => L (b i * F x) := by
    funext x
    simp only [Finset.sum_apply,Pi.mul_apply,dual_eval]
    rw [← b.sum_repr (E (bits x))]
    simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
    rfl
  rw [he]
  exact Submodule.sum_mem _ fun i _ =>
    polyLe_mul (evalLin_mem_polyLe _) (h (L.comp (LinearMap.mulLeft 𝔽 (b i))))

def cubic (E : V m →ₗ[𝔽] K) (L : Dual 𝔽 K) : F2Fun m := fun x => L (E (bits x)^7)

lemma cubic_degree (b : Basis (Fin n) 𝔽 K) (E : V m →ₗ[𝔽] K) (L : Dual 𝔽 K) :
    cubic E L ∈ PolyLe m 3 := by
  let F := (sqMap K).comp E
  let G := (sqMap K).comp F
  have he : cubic E L = fun x => L (E (bits x) * (F (bits x) * G (bits x))) := by
    funext x
    simp only [cubic,G,F,LinearMap.comp_apply,sq_apply]
    congr 1; ring
  rw [he]
  refine field_mul_degree (d := 2) b E _ (fun M => ?_) L
  refine field_mul_degree (d := 1) b F (fun x => G (bits x)) (fun A => ?_) M
  simpa only [funext (dual_eval (A.comp G)),LinearMap.comp_apply] using
    (evalLin_mem_polyLe ((dotProductEquiv 𝔽 _).symm (A.comp G)))

private lemma polar_id (u v w : K) :
    (((w+v+u)^7+(w+v)^7)+((w+u)^7+w^7))+(((v+u)^7+v^7)+(u^7+0^7)) =
      u * moorePair (shear u v) (shear u w) := by
  have : CharP K 2 := charP_of_injective_algebraMap' 𝔽 2
  rw [moorePair,shear_apply,shear_apply]
  grind

lemma cubic_polar (E : V m →ₗ[𝔽] K) (L : Dual 𝔽 K) (u v w : V m) :
    boolDiff (asBool w) (boolDiff (asBool v) (boolDiff (asBool u) (cubic E L))) (asBool 0) =
      L (E u * moorePair (shear (E u) (E v)) (shear (E u) (E w))) := by
  simp only [boolDiff,cubic,bits_xor,bits_asBool,zero_add,map_add E,map_zero E,← map_add L]
  exact congrArg L (polar_id _ _ _)

omit [Fintype K] in
private lemma scale_ne (L : Dual 𝔽 K) (hl : L ≠ 0) {u : K} (hu : u ≠ 0) :
    L.comp (LinearMap.mulLeft 𝔽 u) ≠ 0 := by
  intro he
  apply hl
  ext x
  simpa [mul_div_cancel₀ _ hu] using DFunLike.congr_fun he (x/u)

lemma cubic_contraction_bound (E : V m →ₗ[𝔽] K) (he : Function.Injective E)
    (L : Dual 𝔽 K) (hl : L ≠ 0) (u : V m) (hu : u ≠ 0)
    (hd : boolDiff (asBool u) (cubic E L) ∈ PolyLe m 1) :
    2*m ≤ finrank 𝔽 K + 4 := by
  let U := LinearMap.range E
  have hdim : finrank 𝔽 U = m := (LinearMap.finrank_range_of_inj he).trans (finrank_fin_fun ..)
  have hp := moorePair_dimension _ (scale_ne L hl ((map_ne_zero_iff E he).mpr hu))
    (U.map (shear (E u))) (by
      rintro _ ⟨_,⟨v,rfl⟩,rfl⟩ _ ⟨_,⟨w,rfl⟩,rfl⟩
      have h := mem_polyLt_zero_iff.mp (boolDiff_mem_polyLt (asBool w)
        (boolDiff_mem_polyLe (asBool v) hd))
      exact (cubic_polar E L u v w).symm.trans (congrFun h (asBool 0)))
  have := rank_loss U (shear (E u))
  have := shear_rank (E u)
  omega

lemma drop_on_chart {f : F2Fun m} (hf : f ∈ PolyLe m (d+1)) (l : V m) (hl : l ≠ 0)
    (h : evalLin l * f ∈ PolyLe m (d+1))
    (E : V k →ₗ[𝔽] V m) (hk : ∀ v, dotProduct l (E v) = 0) :
    f ∘ pull E ∈ PolyLe k d := by
  obtain ⟨u,hu⟩ := LinearMap.surjective_of_ne_zero
    ((map_ne_zero_iff _ (dotProductEquiv 𝔽 _).injective).mpr hl) 1
  have he : f ∘ pull E =
      (boolDiff (asBool u) (evalLin l * f) + boolDiff (asBool u) f) ∘ pull E := by
    funext x
    have h0 : evalLin l (pull E x) = 0 := by
      change dotProduct l (bits (pull E x)) = _
      rw [bits_pull,hk]
    have h1 : evalLin l (fun i => xor (pull E x i) (asBool u i)) = 1 := by
      change dotProduct l (bits (fun i => xor (pull E x i) (asBool u i))) = _
      rw [bits_xor,bits_asBool,bits_pull,dotProduct_add,hk,zero_add]
      exact hu
    simp only [Function.comp_apply,Pi.add_apply,boolDiff,Pi.mul_apply,h0,h1,one_mul,zero_mul,
      add_zero,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  rw [he]
  exact poly_pull E (Submodule.add_mem _ (boolDiff_mem_polyLe _ h) (boolDiff_mem_polyLe _ hf))


omit [Fintype K] in
private lemma cubic_pull (E : V m →ₗ[𝔽] K) (L : Dual 𝔽 K) (F : V k →ₗ[𝔽] V m) :
    cubic E L ∘ pull F = cubic (E.comp F) L := by
  funext x; simp [cubic]

private lemma cubic_no_three (b : Basis (Fin n) 𝔽 K) (L : Dual 𝔽 K) (hl : L ≠ 0)
    (hk : 5 ≤ k) (hd : n+4 < 2*k)
    (E : V (k+1) →ₗ[𝔽] K) (he : Function.Injective E) (R : MCCircuit (k+1) 1)
    (hr : R.mcSize ≤ 3) (h : (fun x => boolToZ2 (R.eval x 0)) = cubic E L) : False := by
  have hn : finrank 𝔽 K = n := (finrank_eq_card_basis b).trans (Fintype.card_fin _)
  have hdeg := cubic_degree b E L
  have hres := mcCircuit_s1_exterior_dichotomy (by omega) (by decide : 2 ≤ 3) R hr
    (by rwa [h])
  dsimp only at hres
  rw [h] at hres
  rcases hres with ⟨l,hl',hp⟩ | ⟨W,hw,hf⟩
  · obtain ⟨F,hF,hker⟩ := ker_chart l hl'
    have hdrop := drop_on_chart (d := 2) hdeg l hl' hp F hker
    rw [cubic_pull] at hdrop
    let i : Fin k := ⟨0,by omega⟩
    have hu : (fun _ : Fin k => (1 : 𝔽)) ≠ 0 := fun h => one_ne_zero (congrFun h i)
    have := cubic_contraction_bound (E.comp F) (he.comp hF) L hl _ hu
      (boolDiff_mem_polyLe _ hdrop)
    omega
  · have hne : W ≠ ⊥ := by rintro rfl; rw [finrank_bot] at hw; omega
    obtain ⟨u,hu,hu'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have := cubic_contraction_bound E he L hl u hu' (hf (asBool u)
      (by change bits (asBool u) ∈ W; rwa [bits_asBool]))
    omega

theorem cubic_mc_lower (hn : 7 ≤ n) (b : Basis (Fin n) 𝔽 K) (L : Dual 𝔽 K)
    (hl : L ≠ 0) (C : MCCircuit n 1) (h : (fun x => boolToZ2 (C.eval x 0)) =
      cubic b.equivFun.symm.toLinearMap L) : (n+1)/2 ≤ C.mcSize := by
  by_contra! hc
  let t := (n-7)/2
  let k := n-t-1
  obtain ⟨E,R,he,hr,hx⟩ := restrict_spare_gates (D := 3) (t := t) C
    (by unfold t; omega) (show k+1+t=n by unfold k t; omega)
  apply cubic_no_three b L hl (show 5 ≤ k by unfold k t; omega)
    (by unfold k t; omega) (b.equivFun.symm.toLinearMap.comp E)
    (b.equivFun.symm.injective.comp he) R hr
  rw [← cubic_pull,← h]
  funext x; simp [hx]

def basisFunctional (b : Basis (Fin n) 𝔽 K) (c : V n) : Dual 𝔽 K :=
  (dotProductEquiv 𝔽 _ c).comp b.equivFun.toLinearMap

omit [Fintype K] in
lemma basisFunctional_ne (b : Basis (Fin n) 𝔽 K) {c : V n} (hc : c ≠ 0) :
    basisFunctional b c ≠ 0 := by
  intro h
  apply hc
  apply (dotProductEquiv 𝔽 _).injective
  rw [map_zero]
  apply LinearMap.ext
  intro v
  have := DFunLike.congr_fun h (b.equivFun.symm v)
  change dotProductEquiv 𝔽 _ c (b.equivFun (b.equivFun.symm v)) = 0 at this
  rw [LinearEquiv.apply_symm_apply] at this
  exact this

theorem gf2_x7_mc_and_b2_nl_ge {n : ℕ} (hn : 7 ≤ n)
    (K : Type*) [Field K] [Fintype K] [Algebra (ZMod 2) K]
    (_hcard : Fintype.card K = 2 ^ n) (b : Basis (Fin n) 𝔽 K) :
    let func : Xb n → Xb n := fun x j => z2ToBool (b.repr ((∑ i, boolToZ2 (x i) • b i) ^ 7) j)
    (∀ C : MCCircuit n n, C.computes func → (3 * n - 1) / 2 ≤ C.mcSize) ∧
    (∀ B : B2Circuit n n, B.computes func → (3 * n - 1) / 2 ≤ B.nonlinearGateCount) := by
  intro func
  rw [show (3*n-1)/2 = (n-1)/2+n by omega]
  apply prefix_lower_bound (by omega)
  intro c hc R hr he
  have h := cubic_mc_lower hn b _ (basisFunctional_ne b hc) R (by
    rw [he]
    funext x
    simp only [func,boolToZ2_z2ToBool,cubic,LinearEquiv.coe_coe,Basis.equivFun_symm_apply]
    rfl)
  omega

def tracePower (b : Basis (Fin n) 𝔽 K) (x : Xb n) (_j : Fin 1) :=
  z2ToBool (Algebra.trace 𝔽 K (b.equivFun.symm (bits x)^7))

theorem gf2_tr_x7_mc_and_b2_nl_ge (hn : 7 ≤ n) (b : Basis (Fin n) 𝔽 K) :
    (∀ C : MCCircuit n 1, C.computes (tracePower b) → (n+1)/2 ≤ C.mcSize) ∧
    (∀ B : B2Circuit n 1, B.computes (tracePower b) → (n+1)/2 ≤ B.nonlinearGateCount) := by
  have hl : Algebra.trace 𝔽 K ≠ 0 := by
    intro h
    apply (one_ne_zero : (1 : K) ≠ 0)
    apply (traceForm_nondegenerate 𝔽 K).1
    intro y
    rw [Algebra.traceForm_apply,h]; rfl
  have hm (C : MCCircuit n 1) (h : C.computes (tracePower b)) : (n+1)/2 ≤ C.mcSize := by
    refine cubic_mc_lower hn b _ hl C ?_
    funext x
    rw [h x,tracePower,boolToZ2_z2ToBool]; rfl
  refine ⟨hm,fun B hB => ?_⟩
  rw [← b2Circuit_to_mcCircuit_mcSize B]
  exact hm _ fun x => by rw [b2Circuit_to_mcCircuit_eval,hB x]

theorem gf2_x7_subfield_wall (hd : 3 ≤ d) (hK : finrank 𝔽 K = 2*d) :
    ∃ (e : GaloisField 2 d →ₐ[𝔽] K) (γ : K), γ ≠ 0 ∧
      finrank 𝔽 (LinearMap.range e.toLinearMap) = d ∧
      ∀ x, Algebra.trace 𝔽 K (γ * (e x)^7) = 0 := by
  have he := GaloisField.finrank 2 (show d ≠ 0 by omega)
  obtain ⟨e⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (show finrank 𝔽 (GaloisField 2 d) ∣ finrank 𝔽 K by rw [he,hK]; exact dvd_mul_left ..)
  let U := LinearMap.range e.toLinearMap
  have hu : finrank 𝔽 U = d := (LinearMap.finrank_range_of_inj e.injective).trans he
  have hdim := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have hn : U.dualAnnihilator ≠ ⊥ := by
    intro hh
    rw [hh,finrank_bot] at hdim
    omega
  obtain ⟨L,hL,hl⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let f := (Algebra.traceForm 𝔽 K).toDual (traceForm_nondegenerate 𝔽 K)
  obtain ⟨γ,rfl⟩ := f.surjective L
  refine ⟨e,γ,fun h => hl (by rw [h,map_zero]),hu,fun x => ?_⟩
  exact (Submodule.mem_dualAnnihilator _).mp hL _ ⟨x^7,map_pow e _ _⟩


/-! ## Recursive Moore minors and the complementary ANF -/

/-- Elimination of the first row and column of a Moore determinant. -/
def moore : List K → K
  | [] => 1
  | a :: xs => a * moore (xs.map (shear a))
termination_by xs => xs.length
decreasing_by simp

private lemma shear_swap (a b x : K) :
    shear (shear a b) (shear a x) = shear (shear b a) (shear b x) := by
  have : CharP K 2 := charP_of_injective_algebraMap' 𝔽 2
  simp only [shear_apply]
  grind

private lemma moore_perm {α : Type*} {x y : List α} (h : x.Perm y) (f : α → K) :
    moore (x.map f) = moore (y.map f) := by
  induction h generalizing f with
  | nil => rfl
  | cons a h ih =>
    simp only [List.map_cons,moore,List.map_map]
    rw [ih]
  | swap a b xs =>
    simp only [List.map_cons]
    have h (a b : K) (l : List K) :
        moore (a :: b :: l) = a * shear a b * moore (l.map (⇑(shear (shear a b)) ∘ ⇑(shear a))) := by
      rw [moore,List.map_cons,moore,List.map_map,mul_assoc]
    rw [h,h]
    have he : (⇑(shear (shear (f b) (f a))) ∘ ⇑(shear (f b))) =
        (⇑(shear (shear (f a) (f b))) ∘ ⇑(shear (f a))) := funext (shear_swap _ _)
    rw [he]
    congr 1; simp only [shear_apply]; ring
  | trans _ _ ih ih' => exact (ih f).trans (ih' f)

private lemma moore_move {x y : List K} (h : x.Perm y) : moore x = moore y := by
  simpa using moore_perm h id

private lemma moore_zero {xs : List K} (h : 0 ∈ xs) : moore xs = 0 := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp h
  rw [moore_move (List.perm_append_comm),List.cons_append,moore,zero_mul]

private lemma moore_repeat {α : Type*} {l : List α} (h : ¬ l.Nodup) (f : α → K) :
    moore (l.map f) = 0 := by
  induction l generalizing f with
  | nil => simp at h
  | cons i l ih =>
    rw [List.map_cons,moore,List.map_map]
    by_cases hi : i ∈ l
    · have hz : (0 : K) ∈ l.map (⇑(shear (f i)) ∘ f) := by
        refine List.mem_map.mpr ⟨i,hi,?_⟩
        have : CharP K 2 := charP_of_injective_algebraMap' 𝔽 2
        simp [shear_apply,pow_two,CharTwo.add_self_eq_zero]
      rw [moore_zero hz,mul_zero]
    rw [ih (fun he => h (List.nodup_cons.mpr ⟨hi,he⟩)),mul_zero]

private lemma moore_last (a : List K) : ∃ L : K →ₗ[𝔽] K, ∀ x, moore (a ++ [x]) = L x := by
  cases a with
  | nil => exact ⟨LinearMap.id,fun x => by simp [moore]⟩
  | cons y t =>
    obtain ⟨L,hL⟩ := moore_last (t.map (shear y))
    exact ⟨(LinearMap.mulLeft 𝔽 y).comp (L.comp (shear y)),fun x => by
      rw [List.cons_append,moore,List.map_append,List.map_singleton,hL]; rfl⟩
termination_by a.length
decreasing_by simp

private lemma moore_linear (l : List K) : ∃ L : K →ₗ[𝔽] K, ∀ x, moore (x::l) = L x := by
  obtain ⟨L,hL⟩ := moore_last l
  exact ⟨L,fun x => (moore_move (List.perm_append_comm (l₁ := [x]) (l₂ := l))).trans (hL x)⟩

def basisVec (i : Fin n) : V n := Pi.single i 1

private def hprod (l : List (V n)) : F2Fun n := (l.map evalLin).prod

private lemma hprod_degree (l : List (V n)) : hprod l ∈ PolyLe n l.length := by
  induction l with
  | nil => exact const_mem_polyLe 1
  | cons a l ih =>
    change evalLin a * hprod l ∈ PolyLe n (l.length+1)
    rw [mul_comm]; exact polyLe_mul ih (evalLin_mem_polyLe _)

private def integrate (H : F2Fun n) (l : List (V n)) :=
  faceSum (zeroFace Finset.univ) (H * hprod l)

private lemma hprod_basis (l : List (Fin n)) : hprod (l.map basisVec) = monom l.toFinset := by
  induction l with
  | nil => funext x; simp [hprod,monom]
  | cons i l ih =>
    have he : evalLin (basisVec i) = monom {i} := by
      funext x; simp [evalLin,basisVec,Pi.single_apply,monom]
    change evalLin (basisVec i) * hprod (l.map basisVec) = _
    rw [he,ih,monom_mul_monom]; simp

def dualANF (k : ℕ) (a : Finset (Fin n) → 𝔽) : F2Fun n :=
  ∑ s ∈ Finset.univ.powersetCard k, a s • monom sᶜ

lemma dualANF_degree (a : Finset (Fin n) → 𝔽) : dualANF k a ∈ PolyLe n (n-k) := by
  refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (monom_mem_polyLe _ ?_)
  rw [Finset.card_compl,Fintype.card_fin,(Finset.mem_powersetCard.mp hs).2]

private lemma integrate_basis (a : Finset (Fin n) → 𝔽) (l : List (Fin n)) :
    integrate (dualANF l.length a) (l.map basisVec) = if l.Nodup then a l.toFinset else 0 := by
  rw [integrate,hprod_basis,dualANF,Finset.sum_mul,faceSum_sum]
  have hsingle (s : Finset (Fin n)) (hs : s ∈ Finset.univ.powersetCard l.length)
      (h : sᶜ ∪ l.toFinset = Finset.univ) : l.Nodup ∧ l.toFinset = s := by
    have hsub : s ⊆ l.toFinset := by
      intro i hi
      have : i ∈ sᶜ ∪ l.toFinset := h.symm ▸ Finset.mem_univ _
      simpa [hi] using this
    have hcard := (Finset.mem_powersetCard.mp hs).2
    have hc := Finset.card_le_card hsub
    have hl := List.toFinset_card_le (l := l)
    exact ⟨(show l.toFinset.card = l.length → l.Nodup from Multiset.toFinset_card_eq_card_iff_nodup (m := ⟦l⟧) |>.mp) (by omega), (Finset.eq_of_subset_of_card_le hsub
      (by omega)).symm⟩
  split
  · next h =>
      rw [Finset.sum_eq_single_of_mem l.toFinset (Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _,List.toFinset_card_of_nodup h⟩)]
      · simp [monom_mul_monom,faceSum_smul,faceSum_zeroFace_monom_eq_ite]
      intro s hs hne
      have hn : sᶜ ∪ l.toFinset ≠ Finset.univ := fun h => hne (hsingle s hs h).2.symm
      simp [monom_mul_monom,faceSum_smul,faceSum_zeroFace_monom_eq_ite,hn]
  · next h =>
      refine Finset.sum_eq_zero fun s hs => ?_
      have hn : sᶜ ∪ l.toFinset ≠ Finset.univ := fun ht => h (hsingle s hs ht).1
      simp [monom_mul_monom,faceSum_smul,faceSum_zeroFace_monom_eq_ite,hn]


private lemma integrate_expand (H : F2Fun n) (x : V n) (l : List (V n)) :
    integrate H (x::l) = ∑ i, x i * integrate H (basisVec i::l) := by
  have he : x = ∑ i, x i • basisVec i := by
    funext j; simp [Finset.sum_apply,basisVec,Pi.single_apply]
  have hprod' (y : V n) : hprod (y::l) = evalLin y * hprod l := rfl
  simp only [integrate,hprod']
  conv_lhs => rw [he,evalLin_sum_eq]
  simp only [evalLin_smul_eq,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    faceSum_sum,faceSum_smul]

def mooreANF (b : Basis (Fin n) 𝔽 K) (L : Dual 𝔽 K) (k : ℕ) :=
  dualANF k (fun s => L (moore (s.toList.map b)))

private lemma integrate_moore (b : Basis (Fin n) 𝔽 K) (L : Dual 𝔽 K) (xs : List (V n)) :
    integrate (mooreANF b L xs.length) xs = L (moore (xs.map b.equivFun.symm)) := by
  let e := b.equivFun.symm
  have he (i : Fin n) : e (basisVec i) = b i := by simp [e,basisVec,Basis.equivFun_symm_apply]
  suffices h : ∀ l : List (Fin n), integrate (mooreANF b L (xs.length+l.length)) (xs ++ l.map basisVec) =
      L (moore ((xs ++ l.map basisVec).map e)) by simpa using h []
  induction xs with
  | nil =>
    intro l
    simp only [List.length_nil,zero_add,List.nil_append,mooreANF,integrate_basis,List.map_map,
      show ⇑e ∘ basisVec = ⇑b from funext he]
    split
    · next hl =>
        exact congrArg L (moore_perm ((List.perm_ext_iff_of_nodup
          (Finset.nodup_toList _) hl).mpr (by simp)) b)
    · next hl => rw [moore_repeat hl,map_zero]
  | cons x xs ih =>
    intro l
    let y := xs ++ l.map basisVec
    let H := mooreANF b L ((x::xs).length+l.length)
    have h (i : Fin n) : integrate H (basisVec i::y) = L (moore (b i :: y.map e)) := by
      have hp : (basisVec i::y).Perm (xs ++ (i::l).map basisVec) := by
        unfold y
        rw [List.map_cons]
        exact List.perm_cons_append_cons _ (.refl _)
      have hi : integrate H (xs ++ (i::l).map basisVec) = L (moore ((xs ++ (i::l).map basisVec).map e)) := by
        unfold H
        rw [show (x::xs).length+l.length = xs.length+(i::l).length by simp; omega]
        exact ih _
      rw [← moore_perm hp e,List.map_cons (f := ⇑e),he] at hi
      unfold integrate hprod at hi ⊢
      rwa [(hp.map evalLin).prod_eq]
    change integrate H (x::y) = L (moore (e x::y.map e))
    rw [integrate_expand]
    simp_rw [h]
    obtain ⟨M,hM⟩ := moore_linear (y.map e)
    simp_rw [hM]
    rw [show e x = ∑ i, x i • b i from b.equivFun_symm_apply x,map_sum,map_sum]
    simp only [map_smul,smul_eq_mul]

private lemma integrate_blade (hn : 5 ≤ n) {H : F2Fun n} {a b : V n}
    (h : evalLin a * evalLin b * H ∈ PolyLe n (n-5+1)) (x y z : V n) :
    integrate H [a,b,x,y,z] = 0 := by
  have hf := polyLe_mul h (hprod_degree [x,y,z])
  have he : H * hprod [a,b,x,y,z] = evalLin a * evalLin b * H * hprod [x,y,z] := by
    simp only [hprod,List.map_cons,List.prod_cons]; ring
  rw [integrate,he]
  exact faceSum_eq_zero_of_mem_polyLe _ hf (by simp [zeroFace,CoordFace.dim]; omega)

private lemma integrate_radical (hn : 7 ≤ n) {H : F2Fun n} {u : V n} (hu : u ≠ 0)
    (h : boolDiff (asBool u) H ∈ PolyLe n (n-5-2)) (l : List (V n)) (hl : l.length = 5)
    (ho : ∀ a ∈ l, dotProduct u a = 0) : integrate H l = 0 := by
  have hh : boolDiff (asBool u) (hprod l) = 0 := by
    clear hl
    induction l with
    | nil => exact boolDiff_const _ 1
    | cons a l ih =>
      have he : evalLin a (asBool u) = 0 := by
        change dotProduct a (bits (asBool u)) = _
        rw [bits_asBool,dotProduct_comm,ho a List.mem_cons_self]
      change boolDiff _ (evalLin a * hprod l) = _
      rw [boolDiff_mul,boolDiff_evalLin,he,ih (fun x hx => ho x (List.mem_cons_of_mem _ hx))]
      simp [show (fun _ : Xb n => (0:𝔽)) = 0 from rfl]
  obtain ⟨a,ha⟩ := LinearMap.surjective_of_ne_zero
    ((map_ne_zero_iff _ (dotProductEquiv 𝔽 _).injective).mpr hu) 1
  have he : evalLin a (asBool u) = 1 := by
    change dotProduct a (bits (asBool u)) = _
    rw [bits_asBool,dotProduct_comm]; exact ha
  have hd : boolDiff (asBool u) (H*hprod l) ∈ PolyLe n (n-2) := by
    rw [boolDiff_mul,hh,mul_zero,mul_zero,add_zero,add_zero]
    exact polyLe_mono (by omega) (polyLe_mul h (hprod_degree l))
  have htot : evalLin a * (H*hprod l) ∈ PolyLe n n := by
    rw [f2_anf_expansion (evalLin a * (H*hprod l))]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (monom_mem_polyLe s
      (by simpa using s.card_le_univ))
  have hd' := boolDiff_mem_polyLt (asBool u) htot
  rw [boolDiff_mul,boolDiff_evalLin,he,show (fun _ : Xb n => (1:𝔽)) = 1 from rfl,one_mul,one_mul] at hd'
  have hm : H*hprod l ∈ PolyLt n n :=
    (Submodule.add_mem_iff_left _ (polyLt_mono (by omega : 1+(n-2)+1 ≤ n)
      (polyLe_le_polyLt_succ (polyLe_mul (evalLin_mem_polyLe a) hd)))).mp
      ((Submodule.add_mem_iff_left _ (polyLt_mono (by omega : n-2+1 ≤ n)
        (polyLe_le_polyLt_succ hd))).mp hd')
  exact faceSum_eq_zero_of_mem_polyLe _ (show H*hprod l ∈ PolyLe n (n-1) from
    polyLt_mono (by omega : n ≤ n-1+1) hm) (by simp [CoordFace.dim,zeroFace]; omega)


private def vanishesOn (L : Dual 𝔽 K) (U : Submodule 𝔽 K) (d : ℕ) :=
  ∀ l : List K, l.length = d → (∀ x ∈ l, x ∈ U) → L (moore l) = 0

private lemma list_lift {α β : Type*} (f : α → β) (P : α → Prop) (l : List β)
    (h : ∀ x ∈ l, ∃ y, P y ∧ f y = x) :
    ∃ a, List.map f a = l ∧ (∀ x ∈ a, P x) := by
  induction l with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons y l ih =>
    obtain ⟨z,hz,rfl⟩ := h y List.mem_cons_self
    obtain ⟨a,rfl,ha⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨z::a,rfl,by simp [hz]; exact ha⟩

private lemma remove_first (L : Dual 𝔽 K) (U : Submodule 𝔽 K) (a : K) (d : ℕ)
    (h : ∀ l : List K, l.length = d → (∀ x ∈ l, x ∈ U) → L (moore (a::l)) = 0) :
    vanishesOn (L.comp (LinearMap.mulLeft 𝔽 a)) (U.map (shear a)) d := by
  intro l hl hu
  obtain ⟨l,rfl,hh⟩ := list_lift (shear a) (· ∈ U) l hu
  simpa only [moore,LinearMap.comp_apply,LinearMap.mulLeft_apply] using
    h l (by simpa using hl) hh

private lemma moore_dim (L : Dual 𝔽 K) (hl : L ≠ 0) (U : Submodule 𝔽 K)
    (h : vanishesOn L U (k+2)) : 2 * finrank 𝔽 U ≤ finrank 𝔽 K + 2 + 2*k := by
  induction k generalizing L U with
  | zero =>
    rw [mul_zero,add_zero]
    apply moorePair_dimension _ hl
    intro x hx y hy
    have he : moore [x,y] = moorePair x y := by
      simp only [moore,List.map_cons,List.map_nil,mul_one,shear_apply,moorePair]
      ring
    rw [← he]
    exact h _ rfl (by simp [hx,hy])
  | succ k ih =>
    by_cases h0 : U = ⊥
    · subst U; rw [finrank_bot]; omega
    obtain ⟨a,ha,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    have hh := ih _ (scale_ne L hl hn) _ (remove_first L U a (k+2)
      fun l hlen hm => h _ (by simp [hlen]) (by simp [ha]; exact hm))
    have := rank_loss U (shear a)
    have := shear_rank a
    omega

private lemma moore_no_blade (hn : 9 ≤ n) (b : Basis (Fin n) 𝔽 K)
    (L : Dual 𝔽 K) (hl : L ≠ 0) : ¬ blade2 (mooreANF b L 5) (n-5) := by
  rintro ⟨a,c,hac,h⟩
  let e := b.equivFun.symm
  have ha : e a ≠ 0 := (map_ne_zero_iff _ e.injective).mpr (hac.ne_zero 0)
  have hc : e c ≠ 0 := (map_ne_zero_iff _ e.injective).mpr (hac.ne_zero 1)
  have hn' : e a ≠ e c := e.injective.ne (hac.injective.ne (by decide : (0 : Fin 2) ≠ 1))
  have hz : shear (e a) (e c) ≠ 0 := by
    rw [shear_apply,pow_two,← add_mul]
    apply mul_ne_zero _ hc
    intro h
    exact hn' ((eq_neg_of_add_eq_zero_left h).trans (neg_eq_of_add_eq_zero_left
      (show e a + e a = 0 by
        have : CharP K 2 := charP_of_injective_algebraMap' 𝔽 2
        exact CharTwo.add_self_eq_zero _))).symm
  have hzero : ∀ x y z : K, L (moore [e a,e c,x,y,z]) = 0 := by
    intro x y z
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    obtain ⟨z,rfl⟩ := e.surjective z
    exact (integrate_moore b L [a,c,x,y,z]).symm.trans (integrate_blade (by omega) h x y z)
  let U : Submodule 𝔽 K := (⊤ : Submodule 𝔽 K).map (shear (e a))
  have hv := remove_first (L.comp (LinearMap.mulLeft 𝔽 (e a))) U (shear (e a) (e c)) 3
    (by
      intro l hh hu
      obtain ⟨l,rfl,_⟩ := list_lift (shear (e a)) (· ∈ (⊤ : Submodule 𝔽 K)) l hu
      simp only [List.length_map] at hh
      obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp hh
      simpa only [moore, List.map_cons,LinearMap.comp_apply,
        LinearMap.mulLeft_apply] using hzero x y z)
  have hd := moore_dim _ (scale_ne _ (scale_ne L hl ha) hz) _ (k := 1) hv
  have h1 : finrank 𝔽 K ≤ finrank 𝔽 U+1 := by
    have hh := rank_loss (⊤ : Submodule 𝔽 K) (shear (e a))
    rw [finrank_top] at hh
    exact hh.trans (Nat.add_le_add_left (shear_rank _) _)
  have := rank_loss U (shear (shear (e a) (e c)))
  have := shear_rank (shear (e a) (e c))
  have : finrank 𝔽 K = n := (finrank_eq_card_basis b).trans (Fintype.card_fin _)
  omega

private lemma moore_full (hn : 11 ≤ n) (b : Basis (Fin n) 𝔽 K) (L : Dual 𝔽 K)
    (hl : L ≠ 0) : ¬ smallEss (mooreANF b L 5) (n-5) := by
  rintro ⟨W,hw,h⟩
  obtain ⟨u,hu,hu'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show W ≠ ⊥ by rintro rfl; rw [finrank_bot] at hw; omega)
  have hh := h (asBool u) (by rwa [bits_asBool])
  let e := b.equivFun.symm
  let A := dotProductEquiv 𝔽 _ u
  let U := (LinearMap.ker A).map e.toLinearMap
  have hzero : vanishesOn L U 5 := by
    intro l hl hu
    obtain ⟨l,rfl,hm⟩ := list_lift e (· ∈ LinearMap.ker A) l hu
    simp only [List.length_map] at hl
    have he := integrate_moore b L l
    rw [hl] at he
    exact he.symm.trans (integrate_radical (by omega) hu' hh l hl hm)
  have hd := moore_dim L hl U (k := 3) hzero
  have hdim := Dual.finrank_ker_add_one_of_ne_zero
    ((map_ne_zero_iff _ (dotProductEquiv 𝔽 _).injective).mpr hu')
  change finrank 𝔽 (LinearMap.ker A)+1 = _ at hdim
  rw [finrank_fin_fun, (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq] at hdim
  have : finrank 𝔽 K = n := (finrank_eq_card_basis b).trans (Fintype.card_fin _)
  unfold U at hd
  omega


def moore5HodgeFunc (b : Basis (Fin n) 𝔽 K) (x : Xb n) (j : Fin n) :=
  z2ToBool (mooreANF b ((LinearMap.proj j).comp b.equivFun.toLinearMap) 5 x)

private lemma moore_comb (b : Basis (Fin n) 𝔽 K) (c : V n) :
    (fun x => ∑ j, c j * boolToZ2 (moore5HodgeFunc b x j)) =
      mooreANF b (basisFunctional b c) 5 := by
  funext x
  simp only [moore5HodgeFunc,boolToZ2_z2ToBool,mooreANF,dualANF,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [← mul_assoc,← Finset.sum_mul]
  rfl

theorem gf2_moore5_hodge_mc_and_b2_nl_ge {n : ℕ} (hn : 11 ≤ n)
    (K : Type*) [Field K] [Fintype K] [Algebra 𝔽 K]
    (_hcard : Fintype.card K = 2 ^ n) (b : Basis (Fin n) 𝔽 K) :
    (∀ C : MCCircuit n n, C.computes (moore5HodgeFunc b) → 2 * n - 4 ≤ C.mcSize) ∧
    (∀ B : B2Circuit n n, B.computes (moore5HodgeFunc b) → 2 * n - 4 ≤ B.nonlinearGateCount) := by
  rw [show 2*n-4=n-5+n+1 by omega]
  apply mc_and_b2_nl_ge_add_one_of_s2_obstruction (by omega) (by omega) (by omega)
  · intro j
    simp only [moore5HodgeFunc,boolToZ2_z2ToBool]
    exact dualANF_degree _
  intro c hc
  dsimp only
  rw [moore_comb]
  exact ⟨moore_no_blade (by omega) b _ (basisFunctional_ne b hc),
    moore_full hn b _ (basisFunctional_ne b hc)⟩

def single (H : F2Fun n) (x : Xb n) (_j : Fin 1) := z2ToBool (H x)

lemma single_bound {H : F2Fun n} (hn : 2 ≤ n) (hd : 2 ≤ d) (h : H ∈ PolyLe n d)
    (hb : ¬ blade2 H d) (he : ¬ smallEss H d) :
    (∀ C : MCCircuit n 1, C.computes (single H) → d+2 ≤ C.mcSize) ∧
    (∀ B : B2Circuit n 1, B.computes (single H) → d+2 ≤ B.nonlinearGateCount) := by
  have hm (C : MCCircuit n 1) (hc : C.computes (single H)) : d+2 ≤ C.mcSize := by
    by_contra! hs
    have hx : (fun x => boolToZ2 (C.eval x 0)) = H := by
      funext x; rw [hc x,single,boolToZ2_z2ToBool]
    have hh := mcCircuit_s2_exterior_dichotomy hn hd C (by omega) (by rwa [hx])
    dsimp only at hh
    rw [hx] at hh
    exact hh.elim hb he
  refine ⟨hm,fun B hB => ?_⟩
  rw [← b2Circuit_to_mcCircuit_mcSize B]
  exact hm _ fun x => by rw [b2Circuit_to_mcCircuit_eval,hB x]

theorem gf2_moore5_single_mc_and_b2_nl_ge (hn : 11 ≤ n) (b : Basis (Fin n) 𝔽 K)
    (L : Dual 𝔽 K) (hl : L ≠ 0) :
    (∀ C : MCCircuit n 1, C.computes (single (mooreANF b L 5)) → n-3 ≤ C.mcSize) ∧
    (∀ B : B2Circuit n 1, B.computes (single (mooreANF b L 5)) → n-3 ≤ B.nonlinearGateCount) := by
  rw [show n-3=n-5+2 by omega]
  exact single_bound (by omega) (by omega) (dualANF_degree _) (moore_no_blade (by omega) b L hl)
    (moore_full hn b L hl)

/-- Any five-partite coefficient table uses at most one index in the first part. -/
theorem five_partite_blade (hm : 2 ≤ m) (a : Finset (Fin (5*m)) → 𝔽)
    (hs : ∀ s, a s ≠ 0 → ∀ i ∈ s, ∀ j ∈ s, i.val < m → j.val < m → i = j) :
    blade2 (dualANF 5 a) (5*m-5) := by
  let i : Fin (5*m) := ⟨0,by omega⟩
  let j : Fin (5*m) := ⟨1,by omega⟩
  have hne : i ≠ j := by simp [i,j]
  have hb (k : Fin (5*m)) : basisVec k ≠ 0 := fun h =>
    one_ne_zero (by simpa [basisVec] using congrFun h k : (1:𝔽) = 0)
  have he : basisVec i ≠ basisVec j := fun h =>
    one_ne_zero (by simpa [basisVec,Pi.single_apply,hne] using congrFun h i : (1:𝔽) = 0)
  have hf (k : Fin (5*m)) : evalLin (basisVec k) = monom {k} := by
    funext x; simp [evalLin,basisVec,Pi.single_apply,monom]
  refine ⟨_,_,pair_li (hb i) (hb j) he,?_⟩
  rw [hf,hf,monom_mul_monom,dualANF,Finset.mul_sum]
  refine Submodule.sum_mem _ fun s h => ?_
  by_cases ha : a s = 0
  · simp [ha]
  rw [mul_smul_comm,monom_mul_monom]
  refine Submodule.smul_mem _ _ (monom_mem_polyLe _ ?_)
  have hcard : sᶜ.card = 5*m-5 := by
    rw [Finset.card_compl,Fintype.card_fin,(Finset.mem_powersetCard.mp h).2]
  by_cases hi : i ∈ s
  · have hj : j ∈ sᶜ := Finset.mem_compl.mpr (fun hj =>
      hne (hs s ha _ hi _ hj (by simp [i]; omega) (by simp [j]; omega)))
    rw [Finset.union_assoc,Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr hj),
      Finset.singleton_union]
    exact (Finset.card_insert_le ..).trans_eq (by rw [hcard])
  have hi' := Finset.mem_compl.mpr hi
  rw [Finset.union_comm ({i} : Finset _),Finset.union_assoc,
    Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr hi'),Finset.singleton_union]
  exact (Finset.card_insert_le ..).trans_eq (by rw [hcard])


/-! ## Sparse five-forms -/

structure Five (n : ℕ) where
  f : V n → V n → V n → V n → V n → 𝔽
  add : ∀ a b c d e x, f (a+x) b c d e = f a b c d e + f x b c d e
  flip : ∀ a b c d e, f a b c d e = f b a c d e
  cycle : ∀ a b c d e, f a b c d e = f b c d e a
  rep : ∀ a b c d, f a a b c d = 0

namespace Five

variable (P : Five n)

def plus (Q : Five n) : Five n where
  f a b c d e := P.f a b c d e + Q.f a b c d e
  add _ _ _ _ _ _ := by rw [P.add,Q.add,add_add_add_comm]
  flip _ _ _ _ _ := by rw [P.flip,Q.flip]
  cycle _ _ _ _ _ := by rw [P.cycle,Q.cycle]
  rep _ _ _ _ := by rw [P.rep,Q.rep,add_zero]

def val : List (V n) → 𝔽
  | [a,b,c,d,e] => P.f a b c d e
  | _ => 0

private lemma rearrange {x y : List (V n)} (h : x.Perm y) (l : List (V n)) :
    P.val (l++x) = P.val (l++y) := by
  induction h generalizing l with
  | nil => rfl
  | cons a h ih => simpa using ih (l++[a])
  | trans _ _ ih ih' => exact (ih l).trans (ih' l)
  | swap a b t =>
    have h (x : List (V n)) (hx : x.length ≠ 5) : P.val x = 0 := by
      unfold val
      split
      · simp_all
      rfl
    by_cases hs : l.length+t.length = 3
    · have hc (l t : List (V n)) (h : l.length+t.length = 5) :
          P.val (l++t) = P.val (t++l) := by
        have step (a) (l : List (V n)) (hl : l.length = 4) : P.val (a::l) = P.val (l++[a]) := by
          obtain ⟨x,y,z,w,rfl⟩ := List.length_eq_four.mp hl
          exact P.cycle ..
        induction l generalizing t with
        | nil => simp
        | cons a l ih =>
          rw [List.cons_append,step _ _ (by simp at h ⊢; omega),List.append_assoc,
            ih (t++[a]) (by simp at h ⊢; omega)]
          simp
      rw [hc l _ (by simp;omega),hc l _ (by simp;omega)]
      suffices h : P.val (b::a::(t++l)) = P.val (a::b::(t++l)) from h
      generalize hh : t++l = z
      have hz : z.length = 3 := by rw [← hh,List.length_append]; omega
      obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp hz
      exact P.flip ..
    rw [h _ (by simp; omega),h _ (by simp; omega)]

private lemma perm {x y : List (V n)} (h : x.Perm y) : P.val x = P.val y :=
  P.rearrange h []

private lemma repeat_zero {α : Type*} (l : List α) (f : α → V n) (hn : ¬ l.Nodup) :
    P.val (l.map f) = 0 := by
  suffices h : ∃ a t, l.Perm (a::a::t) by
    obtain ⟨a,t,h⟩ := h
    rw [P.perm (h.map f),List.map_cons,List.map_cons]
    generalize t.map f = y
    unfold val; split
    · rename_i h
      simp at h
      grind [Five.rep]
    rfl
  induction l with
  | nil => simp at hn
  | cons i l ih =>
    by_cases hi : i ∈ l
    · obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hi
      exact ⟨i,a++b,(List.perm_cons_append_cons i (.refl _)).symm.cons _⟩
    obtain ⟨j,t,h⟩ := ih fun h => hn (List.nodup_cons.mpr ⟨hi,h⟩)
    exact ⟨j,i::t,(h.cons i).trans ((List.Perm.swap j i _).trans ((List.Perm.swap j i _).cons j))⟩

def table (s : Finset (Fin n)) := P.val (s.toList.map basisVec)
def poly := dualANF 5 P.table

lemma poly_degree : P.poly ∈ PolyLe n (n-5) := dualANF_degree _

private lemma expand (x : V n) (l : List (V n)) (hl : l.length = 4) :
    P.val (x::l) = ∑ i, x i * P.val (basisVec i::l) := by
  obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp hl
  have h0 : P.f 0 a b c d = 0 := by
    have hh := P.add 0 a b c d 0
    rw [zero_add,z2_add_self] at hh; exact hh
  have he : ∀ s : Finset (Fin n), P.f (∑ i ∈ s, x i • basisVec i) a b c d =
      ∑ i ∈ s, x i * P.f (basisVec i) a b c d := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,P.add,ih]
      rcases z2_eq_zero_or_one (x i) with h|h <;> simp [h,h0]
  have hx : ∑ i, x i • basisVec i = x := by
    funext j; simp [Finset.sum_apply,basisVec,Pi.single_apply]
  have hh := he Finset.univ
  rw [hx] at hh; exact hh

private lemma realize (l : List (V n)) (hl : l.length = 5) : integrate P.poly l = P.val l := by
  suffices h : ∀ xs : List (V n), ∀ t : List (Fin n), xs.length + t.length = 5 →
      integrate P.poly (xs++t.map basisVec) = P.val (xs++t.map basisVec) by simpa using h l [] hl
  intro xs
  induction xs with
  | nil =>
    intro t ht
    simp only [List.length_nil,zero_add] at ht
    simp only [List.nil_append,poly,← ht,integrate_basis]
    split
    · next h =>
        exact P.perm (((List.perm_ext_iff_of_nodup (Finset.nodup_toList t.toFinset) h).mpr
          (by simp)).map basisVec)
    next h => exact (P.repeat_zero _ _ h).symm
  | cons x xs ih =>
    intro t ht
    simp only [List.cons_append]
    rw [integrate_expand,P.expand x _ (by simp at ht ⊢; omega)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp : (basisVec i::(xs++t.map basisVec)).Perm (xs++(i::t).map basisVec) := by
      rw [List.map_cons]; exact List.perm_cons_append_cons _ (.refl _)
    rw [P.perm hp,← ih (i::t) (by simp at ht ⊢;omega)]
    unfold integrate hprod; rw [(hp.map evalLin).prod_eq]

lemma no_blade (hn : 5 ≤ n)
    (h : ∀ a b, LinearIndependent 𝔽 ![a,b] → (∀ x y z, P.f a b x y z = 0) → False) :
    ¬ blade2 P.poly (n-5) := by
  rintro ⟨a,b,hi,hb⟩
  apply h a b hi
  intro x y z
  exact (P.realize [a,b,x,y,z] rfl).symm.trans (integrate_blade hn hb x y z)

lemma full (hn : 7 ≤ n)
    (h : ∀ u : V n, (∀ a b c d e, dotProduct u a = 0 → dotProduct u b = 0 →
      dotProduct u c = 0 → dotProduct u d = 0 → dotProduct u e = 0 → P.f a b c d e = 0) → u = 0) :
    ¬ smallEss P.poly (n-5) := by
  rintro ⟨W,hw,he⟩
  obtain ⟨u,hu,hnz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show W ≠ ⊥ by rintro rfl; rw [finrank_bot] at hw; omega)
  apply hnz
  refine h u (fun a b c d e ha hb hc hd he' => ?_)
  exact (P.realize [a,b,c,d,e] rfl).symm.trans
    (integrate_radical hn hnz (he (asBool u) (by rwa [bits_asBool])) _ rfl (by simp [ha,hb,hc,hd,he']))

end Five

structure Skew (n : ℕ) where
  s : V n → V n → 𝔽
  add : ∀ x y z, s (x+y) z = s x z + s y z
  sym : ∀ x y, s x y = s y x
  alt : ∀ x, s x x = 0

namespace Skew

variable (S : Skew n)

def pf (a b c d : V n) := S.s a b*S.s c d + S.s a c*S.s b d + S.s a d*S.s b c

def pole (t : Fin n) : Five n where
  f a b c d e := a t*S.pf b c d e + b t*S.pf a c d e + c t*S.pf a b d e +
    d t*S.pf a b c e + e t*S.pf a b c d
  add a b c d e x := by simp only [pf,Pi.add_apply,S.add]; ring
  flip a b c d e := by simp only [pf]; rw [S.sym b a]; ring
  cycle a b c d e := by simp only [pf]; rw [S.sym b a,S.sym c a,S.sym d a,S.sym e a]; ring
  rep a b c d := by simp only [pf,S.alt]; grind

lemma add_right (a b c : V n) : S.s a (b+c) = S.s a b + S.s a c := by
  rw [S.sym,S.add,S.sym b,S.sym c]

lemma zero_left (x : V n) : S.s 0 x = 0 := by
  have h := S.add 0 0 x
  rwa [zero_add,z2_add_self] at h

lemma pole_at (t : Fin n) (ht : ∀ x, S.s x (basisVec t) = 0) (x y z w : V n) :
    (S.pole t).f x y (basisVec t) z w = S.pf x y z w := by
  have hz (a) : S.s (basisVec t) a = 0 := (S.sym ..).trans (ht a)
  have he : basisVec t t = 1 := Pi.single_eq_same ..
  simp [pole,pf,hz,ht,he]

lemma away (t : Fin n) (i : Fin n) (hit : i ≠ t) (h : ∀ x, S.s x (basisVec i) = 0)
    (x y z w : V n) : (S.pole t).f x y (basisVec i) z w = 0 := by
  have hz (a) : S.s (basisVec i) a = 0 := (S.sym ..).trans (h a)
  have he : basisVec i t = 0 := Pi.single_eq_of_ne (Ne.symm hit) _
  simp [pole,pf,hz,h,he]

end Skew

def minor2 (x y : V n) (a b : Fin n) := x a*y b + x b*y a

def pureSkew (a b c d : Fin n) : Skew n where
  s x y := minor2 x y a b + minor2 x y c d
  add x y z := by simp only [minor2,Pi.add_apply]; ring
  sym x y := by unfold minor2; ring
  alt x := by unfold minor2; grind

structure Blocks (n k : ℕ) where
  o : Fin k → Fin n
  e : Fin k → Fin n
  oi : Function.Injective o
  ei : Function.Injective e
  ne : ∀ i j, o i ≠ e j

namespace Blocks

variable (B : Blocks n k)

def form : Skew n where
  s x y := ∑ i, minor2 x y (B.o i) (B.e i)
  add x y z := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp only [minor2,Pi.add_apply]; ring
  sym x y := Finset.sum_congr rfl fun _ _ => by unfold minor2; ring
  alt x := Finset.sum_eq_zero fun _ _ => by unfold minor2; grind

def outside (t : Fin n) := (∀ i, B.o i ≠ t) ∧ (∀ i, B.e i ≠ t)

def within (i : Fin n) := (∃ j, i = B.o j) ∨ (∃ j, i = B.e j)

@[simp] lemma oo (i j : Fin k) : basisVec (B.o i) (B.o j) = if j=i then 1 else 0 := by
  simp [basisVec,Pi.single_apply,B.oi.eq_iff]

@[simp] lemma ee (i j : Fin k) : basisVec (B.e i) (B.e j) = if j=i then 1 else 0 := by
  simp [basisVec,Pi.single_apply,B.ei.eq_iff]

@[simp] lemma oe (i j : Fin k) : basisVec (B.o i) (B.e j) = 0 :=
  Pi.single_eq_of_ne (B.ne i j).symm _

@[simp] lemma eo (i j : Fin k) : basisVec (B.e i) (B.o j) = 0 :=
  Pi.single_eq_of_ne (B.ne j i) _

@[simp] lemma left (x : V n) (i : Fin k) : B.form.s x (basisVec (B.o i)) = x (B.e i) := by
  change ∑ j, minor2 x (basisVec (B.o i)) (B.o j) (B.e j) = _
  simp [minor2]

@[simp] lemma right (x : V n) (i : Fin k) : B.form.s x (basisVec (B.e i)) = x (B.o i) := by
  change ∑ j, minor2 x (basisVec (B.e i)) (B.o j) (B.e j) = _
  simp [minor2]

lemma radical {t : Fin n} (ht : B.outside t) (x : V n) : B.form.s x (basisVec t) = 0 := by
  change ∑ j, minor2 x (basisVec t) (B.o j) (B.e j) = _
  simp [minor2,basisVec,ht.1,ht.2]

lemma mate {z : Fin n} (hz : B.within z) :
    ∃ w, B.within w ∧ ∀ x, B.form.s x (basisVec w) = x z := by
  rcases hz with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact ⟨_,Or.inr ⟨i,rfl⟩,fun x => B.right x i⟩
  exact ⟨_,Or.inl ⟨i,rfl⟩,fun x => B.left x i⟩

lemma pf_pair (x y : V n) (i : Fin k) :
    B.form.pf x y (basisVec (B.o i)) (basisVec (B.e i)) =
      B.form.s x y + minor2 x y (B.o i) (B.e i) := by
  simp only [Skew.pf,left,right,oo,↓reduceIte,minor2]; ring

lemma pf_mixed (x y : V n) (i j : Fin k) (h : i ≠ j) :
    B.form.pf x y (basisVec (B.o i)) (basisVec (B.e j)) = minor2 x y (B.e i) (B.o j) := by
  simp [Skew.pf,minor2,h.symm]

lemma pf_left (x y : V n) (i j : Fin k) :
    B.form.pf x y (basisVec (B.o i)) (basisVec (B.o j)) = minor2 x y (B.e i) (B.e j) := by
  simp [Skew.pf,minor2]

lemma pf_right (x y : V n) (i j : Fin k) :
    B.form.pf x y (basisVec (B.e i)) (basisVec (B.e j)) = minor2 x y (B.o i) (B.o j) := by
  simp [Skew.pf,minor2]


lemma col_reduce (hk : 2 ≤ k) (x y : V n)
    (hl : ∀ i z, B.within z → B.form.pf x y (basisVec (B.o i)) (basisVec z) = 0)
    (hr : (∀ i, x (B.e i) = 0 ∧ y (B.e i) = 0) →
      ∀ i j, B.form.pf x y (basisVec (B.e i)) (basisVec (B.e j)) = 0) :
    (∀ i, B.within i → x i = 0) ∨ (∀ i, B.within i → y i = 0) ∨
      (∀ i, B.within i → x i = y i) := by
  have hee (i j) : minor2 x y (B.e i) (B.e j) = 0 := by
    rw [← B.pf_left]; exact hl _ _ (.inl ⟨j,rfl⟩)
  have hoe (i j) : minor2 x y (B.e i) (B.o j) = 0 := by
    by_cases he : i = j
    · subst j
      have hpair (j) := hl j _ (.inr ⟨j,rfl⟩)
      simp only [pf_pair] at hpair
      let t : Fin k := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
      have ht : t ≠ i := by unfold t; split <;> simp [Fin.ext_iff] <;> omega
      have ht' := hl t _ (.inr ⟨i,rfl⟩)
      rw [pf_mixed _ _ _ _ _ ht] at ht'
      have h1 := hee i t
      have h2 := hpair i
      have h3 := hpair t
      have pl : minor2 x y (B.e i) (B.o i) * minor2 x y (B.o t) (B.e t) =
          minor2 x y (B.e i) (B.o t) * minor2 x y (B.o i) (B.e t) +
          minor2 x y (B.e i) (B.e t) * minor2 x y (B.o i) (B.o t) := by
        unfold minor2; grind
      have comm (a b : Fin n) : minor2 x y a b = minor2 x y b a := add_comm ..
      rw [comm (B.o i) (B.e t),ht',h1,mul_zero,zero_mul,add_zero] at pl
      rw [comm] at h2
      grind
    rw [← B.pf_mixed x y i j he]; exact hl _ _ (.inr ⟨j,rfl⟩)
  have hoo (i j) : minor2 x y (B.o i) (B.o j) = 0 := by
    by_contra h
    have hes (t) : x (B.e t) = 0 ∧ y (B.e t) = 0 := by
      have h1 := hoe t i
      have h2 := hoe t j
      unfold minor2 at h h1 h2
      constructor
      · apply (mul_eq_zero.mp (show x (B.e t) * (x (B.o i)*y (B.o j)+x (B.o j)*y (B.o i)) = 0
          by grind)).resolve_right h
      exact (mul_eq_zero.mp (show y (B.e t) * (x (B.o i)*y (B.o j)+x (B.o j)*y (B.o i)) = 0
        by grind)).resolve_right h
    exact h ((B.pf_right x y i j).symm.trans (hr hes i j))
  have hall (a) (ha : B.within a) (b) (hb : B.within b) : minor2 x y a b = 0 := by
    rcases ha with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases hb with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact hoo i j
    · exact (add_comm ..).trans (hoe j i)
    · exact hoe i j
    exact hee i j
  by_cases hx : ∀ i, B.within i → x i = 0
  · exact .inl hx
  push Not at hx
  obtain ⟨i,hi,hx⟩ := hx
  have hx1 := (z2_eq_zero_or_one _).resolve_left hx
  have hy (j) (hj : B.within j) : y j = x j*y i := by
    have he := hall i hi j hj
    rw [minor2,hx1,one_mul] at he
    grind
  rcases z2_eq_zero_or_one (y i) with h|h
  · exact .inr (.inl fun j hj => by rw [hy j hj,h,mul_zero])
  exact .inr (.inr fun j hj => by rw [hy j hj,h,mul_one])

lemma pf_three (x : V n) (i j : Fin k) (hne : i ≠ j) :
    B.form.pf x (basisVec (B.o i)) (basisVec (B.o j)) (basisVec (B.e j)) = x (B.e i) ∧
    B.form.pf x (basisVec (B.e i)) (basisVec (B.o j)) (basisVec (B.e j)) = x (B.o i) := by
  simp [Skew.pf,hne.symm]

lemma pf_contract (hk : 2 ≤ k) (x : V n)
    (h : ∀ a b c, B.within a → B.within b → B.within c →
      B.form.pf x (basisVec a) (basisVec b) (basisVec c) = 0) :
    ∀ i, B.within i → x i = 0 := by
  have hh (i : Fin k) : x (B.o i) = 0 ∧ x (B.e i) = 0 := by
    let j : Fin k := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have hj : i ≠ j := by unfold j; split <;> simp [Fin.ext_iff] <;> omega
    obtain ⟨h₁,h₂⟩ := B.pf_three x i j hj
    exact ⟨h₂.symm.trans (h _ _ _ (.inr ⟨i,rfl⟩) (.inl ⟨j,rfl⟩) (.inr ⟨j,rfl⟩)),
      h₁.symm.trans (h _ _ _ (.inl ⟨i,rfl⟩) (.inl ⟨j,rfl⟩) (.inr ⟨j,rfl⟩))⟩
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · exact (hh i).1
  exact (hh i).2

end Blocks

private def kills (P : Five n) (x y : V n) := ∀ a b c, P.f x y a b c = 0

private lemma kill_normalize {P : Five n} {x y : V n} (hi : LinearIndependent 𝔽 ![x,y])
    (hk : kills P x y) (U : Submodule 𝔽 (V n)) (hx : x ∈ U) (hy : y ∈ U)
    (B : Blocks n k) (hr : (∀ i, B.within i → x i = 0) ∨ (∀ i, B.within i → y i = 0) ∨
      (∀ i, B.within i → x i = y i)) :
    ∃ a b, LinearIndependent 𝔽 ![a,b] ∧ kills P a b ∧ a ∈ U ∧ b ∈ U ∧
      ∀ i, B.within i → a i = 0 := by
  have hx0 : x ≠ 0 := hi.ne_zero 0
  have hy0 : y ≠ 0 := hi.ne_zero 1
  have he : x ≠ y := hi.injective.ne (by decide : (0 : Fin 2) ≠ 1)
  rcases hr with h|h|h
  · exact ⟨x,y,hi,hk,hx,hy,h⟩
  · exact ⟨y,x,pair_li hy0 hx0 he.symm,fun a b c => (P.flip ..).trans (hk a b c),hy,hx,h⟩
  have hne : x+y ≠ 0 := by
    intro h
    have hz : y+y = 0 := funext fun _ => z2_add_self _
    exact he (add_right_cancel (h.trans hz.symm))
  exact ⟨x+y,y,pair_li hne hy0 (by simpa),fun a b c => by rw [P.add,hk,P.rep,add_zero],
    U.add_mem hx hy,hy,fun i hi => by rw [Pi.add_apply,h i hi,z2_add_self]⟩

private lemma pole_kill (P : Five n) (B : Blocks n k) (hk : 2 ≤ k) (t : Fin n)
    (U : Submodule 𝔽 (V n)) (_ht : B.outside t)
    (hu : ∀ x ∈ U, (∀ i, B.within i → x i = 0) → x = x t • basisVec t)
    (h1 : ∀ x ∈ U, ∀ y ∈ U, ∀ i j, B.within i → B.within j →
      P.f x y (basisVec t) (basisVec i) (basisVec j) = B.form.pf x y (basisVec i) (basisVec j))
    (h2 : ∀ y ∈ U, ∀ i j l, B.within i → B.within j → B.within l →
      P.f (basisVec t) y (basisVec i) (basisVec j) (basisVec l) =
        B.form.pf y (basisVec i) (basisVec j) (basisVec l))
    (x y : V n) (hx : x ∈ U) (hy : y ∈ U)
    (hi : LinearIndependent 𝔽 ![x,y]) (h : kills P x y) : False := by
  have hh (i j) (hi : B.within i) (hj : B.within j) :
      B.form.pf x y (basisVec i) (basisVec j) = 0 :=
    (h1 x hx y hy i j hi hj).symm.trans (h ..)
  have hr := B.col_reduce hk x y (fun i z hz => hh _ z (.inl ⟨i,rfl⟩) hz)
    (fun _ i j => hh _ _ (.inr ⟨i,rfl⟩) (.inr ⟨j,rfl⟩))
  obtain ⟨a,b,hab,hh,ha,hb,he⟩ := kill_normalize hi h U hx hy B hr
  have ha0 : a ≠ 0 := hab.ne_zero 0
  have hb0 : b ≠ 0 := hab.ne_zero 1
  have ha1 : a = basisVec t := by
    have hm := hu a ha he
    rcases z2_eq_zero_or_one (a t) with h|h
    · rw [h,zero_smul] at hm; contradiction
    rwa [h,one_smul] at hm
  subst a
  have h' := B.pf_contract hk b (fun i j l hi hj hl =>
    (h2 b hb i j l hi hj hl).symm.trans (hh ..))
  have hm := hu b hb h'
  rcases z2_eq_zero_or_one (b t) with h|h
  · rw [h,zero_smul] at hm; contradiction
  rw [h,one_smul] at hm
  exact hab.injective.ne (by decide : (1 : Fin 2) ≠ 0) hm


private def flat (P : Five n) (u : V n) : Prop :=
  ∀ a b c d e, dotProduct u a = 0 → dotProduct u b = 0 → dotProduct u c = 0 →
    dotProduct u d = 0 → dotProduct u e = 0 → P.f a b c d e = 0

private lemma Five.rotate (P : Five n) (x a b c d : V n) :
    P.f x a b c d = P.f x b c d a := (P.flip ..).trans (P.cycle ..)

private lemma Five.third (P : Five n) (a b x c d : V n) :
    P.f a b x c d = P.f x a b c d := by
  rw [P.cycle,P.cycle b,P.rotate x,P.rotate x d]

private lemma flat_test {P : Five n} {u : V n} (hu : flat P u)
    (i : Fin n) (a b c d e : V n) (hv : P.f a b c d e = 1)
    (h1 : P.f (basisVec i) b c d e = 0)
    (h2 : P.f (basisVec i) c d e a = 0)
    (h3 : P.f (basisVec i) d e a b = 0)
    (h4 : P.f (basisVec i) e a b c = 0)
    (h5 : P.f (basisVec i) a b c d = 0) : u i = 0 := by
  by_contra h
  let x := basisVec i
  have hi : dotProduct u x = 1 := by
    simpa [x,basisVec,dotProduct,Pi.single_apply] using (z2_eq_zero_or_one _).resolve_left h
  let g (a : V n) := if dotProduct u a = 0 then a else a+x
  have hg (a) : dotProduct u (g a) = 0 := by
    unfold g; split
    · assumption
    next h => rw [dotProduct_add,hi,(z2_eq_zero_or_one _).resolve_left h,z2_add_self]
  have rot (a b c d) : P.f x (g a) b c d = P.f x b c d a := by
    unfold g; split
    · exact P.rotate ..
    rw [P.flip,P.add,P.rep,add_zero,P.cycle]
  have step (a b c d e) (ht : P.f x b c d e = 0) :
      P.f (g a) b c d e = P.f b c d e a := by
    unfold g; split
    · exact P.cycle ..
    rw [P.add,ht,add_zero,P.cycle]
  have hh := hu _ _ _ _ _ (hg a) (hg b) (hg c) (hg d) (hg e)
  rw [step _ _ _ _ _ (by rw [rot,rot,rot,rot]; exact h1),
      step _ _ _ _ _ (by rw [rot,rot,rot,P.rotate x a]; exact h2),
      step _ _ _ _ _ (by rw [rot,rot,P.rotate x a,P.rotate x b]; exact h3),
      step _ _ _ _ _ (by rw [rot,← P.rotate x e]; exact h4),
      step _ _ _ _ _ h5,hv] at hh
  exact one_ne_zero hh

private lemma block_test (B : Blocks n k) (P : Five n) (t : Fin n)
    (good : ∀ a b c d, B.within a → B.within b → B.within c → B.within d →
      P.f (basisVec t) (basisVec a) (basisVec b) (basisVec c) (basisVec d) =
        B.form.pf (basisVec a) (basisVec b) (basisVec c) (basisVec d))
    {u : V n} (hu : flat P u) (i j l : Fin k) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (z : Fin n) (hz : z = B.o i ∨ z = B.e i)
    (h : P.f (basisVec z) (basisVec (B.o j)) (basisVec (B.e j)) (basisVec (B.o l))
      (basisVec (B.e l)) = 0) : u z = 0 := by
  have ho (i) : B.within (B.o i) := .inl ⟨i,rfl⟩
  have he (i) : B.within (B.e i) := .inr ⟨i,rfl⟩
  have bz : B.within z := hz.elim (fun e => e.symm ▸ ho i) (fun e => e.symm ▸ he i)
  refine flat_test hu z (basisVec t) _ _ _ _ ?_ h ?_ ?_ ?_ ?_
  · rw [good _ _ _ _ (ho j) (he j) (ho l) (he l)]
    simp [Skew.pf,hjl.symm]
  · rw [← P.cycle (basisVec t),good _ _ _ _ bz (he j) (ho l) (he l)]
    rcases hz with rfl|rfl <;> simp [Skew.pf,hij.symm,hil.symm]
  · rw [← P.cycle,← P.cycle (basisVec t),good _ _ _ _ (ho j) bz (ho l) (he l)]
    rcases hz with rfl|rfl <;> simp [Skew.pf,hij,hil.symm,hjl.symm]
  · rw [P.cycle,P.cycle,good _ _ _ _ (ho j) (he j) bz (he l)]
    rcases hz with rfl|rfl <;> simp [Skew.pf,hij,hil.symm,hjl.symm]
  rw [P.cycle,good _ _ _ _ (ho j) (he j) (ho l) bz]
  rcases hz with rfl|rfl <;> simp [Skew.pf,hij,hil,hjl.symm]


private lemma pole_chart (P : Five n) (B : Blocks n k) (hk : 2 ≤ k) (t : Fin n)
    (U : Submodule 𝔽 (V n)) (ht : B.outside t)
    (hub : ∀ i, B.within i → basisVec i ∈ U)
    (hu : ∀ x ∈ U, (∀ i, B.within i → x i = 0) → x = x t • basisVec t)
    (hf : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
      P.f a b (basisVec t) c d = B.form.pf a b c d)
    (x y : V n) (hx : x ∈ U) (hy : y ∈ U)
    (hi : LinearIndependent 𝔽 ![x,y]) (h : kills P x y) : False := by
  refine pole_kill P B hk t U ht hu
    (fun x hx y hy i j hi hj => hf x hx y hy _ (hub i hi) _ (hub j hj)) ?_ x y hx hy hi h
  intro a ha i j l hi hj hl
  rw [← P.third,hf _ ha _ (hub i hi) _ (hub j hj) _ (hub l hl)]

lemma Blocks.basis_out (B : Blocks n k) {t : Fin n} (ht : B.outside t) (i : Fin n)
    (hi : B.within i) : basisVec i t = 0 := by
  rcases hi with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact Pi.single_eq_of_ne (ht.1 i).symm _
  exact Pi.single_eq_of_ne (ht.2 i).symm _

private lemma pure_away {p q r s i : Fin n} (hp : p ≠ i) (hq : q ≠ i)
    (hr : r ≠ i) (hs : s ≠ i) (x : V n) : (pureSkew p q r s).s x (basisVec i) = 0 := by
  simp [pureSkew,minor2,basisVec,hp,hq,hr,hs]

def oddFive (B : Blocks n k) (t : Fin n) (a b c : Fin k) : Five n :=
  (B.form.pole t).plus ((pureSkew (B.o a) (B.e a) (B.o b) (B.e b)).pole (B.o c))

private lemma odd_ok (hn : 7 ≤ n) (B : Blocks n k) (t : Fin n) (ht : B.outside t)
    (hc : ∀ i, i ≠ t → B.within i)
    (a b c d : Fin k) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ¬ blade2 (oddFive B t a b c).poly (n-5) ∧ ¬ smallEss (oddFive B t a b c).poly (n-5) := by
  have hk : 2 ≤ k := by simp only [ne_eq,Fin.ext_iff] at hab; omega
  let P := oddFive B t a b c
  have hf (x y z w) : P.f x y (basisVec t) z w = B.form.pf x y z w := by
    unfold P oddFive
    simp only [Five.plus]
    rw [B.form.pole_at t (B.radical ht),
      Skew.away _ _ _ (ht.1 c).symm (pure_away (ht.1 a) (ht.2 a) (ht.1 b) (ht.2 b)),add_zero]
  constructor
  · apply P.no_blade (by omega)
    intro x y h h'
    refine pole_chart P B hk t ⊤ ht (by simp) ?_ (fun x _ y _ z _ w _ => hf x y z w)
      x y trivial trivial h h'
    intro x _ hx
    funext i
    by_cases he : i = t
    · subst i; simp [basisVec]
    simp [basisVec,he,hx i (hc i he)]
  apply P.full hn
  intro u hu
  have hw (i) (hi : B.within i) : u i = 0 := by
    obtain ⟨r,hr⟩ : ∃ r, i = B.o r ∨ i = B.e r := by
      rcases hi with ⟨r,h⟩|⟨r,h⟩
      · exact ⟨r,.inl h⟩
      exact ⟨r,.inr h⟩
    obtain ⟨j,hj,hja,hjb⟩ : ∃ j, r ≠ j ∧ a ≠ j ∧ b ≠ j := by
      by_cases he : r = c
      · exact ⟨d,he.symm ▸ hcd,had,hbd⟩
      exact ⟨c,he,hac,hbc⟩
    obtain ⟨l,hl,hjl⟩ : ∃ l, r ≠ l ∧ j ≠ l := by
      by_cases he : r = a
      · exact ⟨b,he.symm ▸ hab,hjb.symm⟩
      exact ⟨a,he,hja.symm⟩
    refine block_test B P t (fun x y z w _ _ _ _ => by rw [← P.third,hf]) hu r j l hj hl hjl i hr ?_
    have he := B.basis_out ht i hi
    have he' (i) := B.basis_out ht _ (.inl ⟨i,rfl⟩)
    have he'' (i) := B.basis_out ht _ (.inr ⟨i,rfl⟩)
    have h₁ := pure_away (B.ne a j) (B.ei.ne hja) (B.ne b j) (B.ei.ne hjb)
    unfold P oddFive
    simp only [Five.plus]
    rw [Skew.away _ _ _ (B.ne c j).symm h₁]
    simp [Skew.pole,he,he',he'']
  have ho (i) : dotProduct u (basisVec (B.o i)) = 0 := by
    simp [dotProduct,basisVec,Pi.single_apply,hw _ (.inl ⟨i,rfl⟩)]
  have he (i) : dotProduct u (basisVec (B.e i)) = 0 := by
    simp [dotProduct,basisVec,Pi.single_apply,hw _ (.inr ⟨i,rfl⟩)]
  have hh := hu _ _ _ _ _ (ho a) (he a) (ho c) (ho b) (he b)
  have ho' (i) := B.basis_out ht _ (.inl ⟨i,rfl⟩)
  have he' (i) := B.basis_out ht _ (.inr ⟨i,rfl⟩)
  simp only [P,oddFive,Five.plus] at hh
  rw [Skew.pole_at _ _ (pure_away (B.oi.ne hac) (B.ne c a).symm
    (B.oi.ne hbc) (B.ne c b).symm)] at hh
  simp [Skew.pole,ho',he',Skew.pf,pureSkew,minor2,hab,hab.symm] at hh


structure Lace (n k : ℕ) where
  B : Blocks n k
  C : Blocks n k
  a : Fin k
  b : Fin k
  c : Fin k
  l : Fin k
  q : Fin n
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  al : a ≠ l
  bl : b ≠ l
  oa : C.o a = B.e a
  ea : C.e a = B.o b
  ob : C.o b = B.e b
  eb : C.e b = B.o c
  Bt : B.outside (C.e l)
  Bq : B.outside q
  Cp : C.outside (B.o a)
  Cq : C.outside q
  coverB : ∀ i, i ≠ C.e l → i ≠ q → B.within i
  coverC : ∀ i, i ≠ B.o a → i ≠ q → C.within i

namespace Lace

variable (L : Lace n k)

def extra := pureSkew (L.B.o L.a) (L.C.e L.a) (L.C.e L.b) (L.C.e L.l)
def target := (L.B.form.pole (L.C.e L.l)).plus
  ((L.C.form.pole L.q).plus (L.extra.pole L.q))

include L in
private lemma hk : 2 ≤ k := by
  have h := L.ab
  simp only [ne_eq,Fin.ext_iff] at h; omega

private lemma hpq : L.B.o L.a ≠ L.q := L.Bq.1 _
private lemma htq : L.C.e L.l ≠ L.q := L.Cq.2 _

private lemma first (x y z w : V n) (hx : x L.q = 0) (hy : y L.q = 0)
    (hz : z L.q = 0) (hw : w L.q = 0) :
    L.target.f x y (basisVec (L.C.e L.l)) z w = L.B.form.pf x y z w := by
  have he : basisVec (L.C.e L.l) L.q = 0 := Pi.single_eq_of_ne L.htq.symm _
  unfold target
  simp only [Five.plus]
  rw [L.B.form.pole_at _ (L.B.radical L.Bt)]
  simp [Skew.pole,hx,hy,hz,hw,he]

private lemma second (x y z w : V n) :
    L.target.f x y (basisVec L.q) z w = L.C.form.pf x y z w + L.extra.pf x y z w := by
  unfold target
  simp only [Five.plus]
  rw [Skew.away _ _ _ L.htq.symm (L.B.radical L.Bq),zero_add,
    L.C.form.pole_at _ (L.C.radical L.Cq),
    L.extra.pole_at _ (pure_away L.hpq (L.Cq.2 _) (L.Cq.2 _) L.htq)]

private lemma q_zero (x y : V n) (hx : x L.q = 0) (hy : y L.q = 0)
    (hi : LinearIndependent 𝔽 ![x,y]) (h : kills L.target x y) : False := by
  refine pole_chart L.target L.B L.hk _ (LinearMap.ker (LinearMap.proj L.q)) L.Bt
    (L.B.basis_out L.Bq) ?_ (fun x hx y hy z hz w hw => L.first x y z w hx hy hz hw) x y hx hy hi h
  intro v hv h
  change v L.q = 0 at hv
  funext i
  by_cases hi : i = L.C.e L.l
  · subst i; simp [basisVec]
  by_cases he : i = L.q
  · subst i; simp [basisVec,hv,hi]
  simp [basisVec,hi,h i (L.coverB i hi he)]


private lemma extra_left (i : Fin k) (x : V n) :
    L.extra.s x (basisVec (L.C.o i)) = 0 :=
  pure_away (L.Cp.1 i).symm (L.C.ne i L.a).symm (L.C.ne i L.b).symm (L.C.ne i L.l).symm x

private lemma reduction (x y : V n) (hi : LinearIndependent 𝔽 ![x,y]) (hh : kills L.target x y) :
    ∃ v w, LinearIndependent 𝔽 ![v,w] ∧ kills L.target v w ∧
      ∀ i, L.C.within i → v i = 0 := by
  have h (z w) : L.C.form.pf x y z w + L.extra.pf x y z w = 0 :=
    (L.second x y z w).symm.trans (hh ..)
  have hr : (∀ i, L.C.within i → x i = 0) ∨ (∀ i, L.C.within i → y i = 0) ∨
      (∀ i, L.C.within i → x i = y i) := by
    apply L.C.col_reduce L.hk
    · intro i z _
      have e := h (basisVec (L.C.o i)) (basisVec z)
      have he : L.extra.s (basisVec (L.C.o i)) (basisVec z) = 0 :=
        (L.extra.sym ..).trans (L.extra_left i _)
      simpa only [Skew.pf,L.extra_left,he,mul_zero,zero_mul,add_zero] using e
    intro he i j
    have hz : L.extra.pf x y (basisVec (L.C.e i)) (basisVec (L.C.e j)) = 0 := by
      simp only [Skew.pf,extra,pureSkew,minor2,fun i => (he i).1,fun i => (he i).2,
        mul_zero,zero_mul,zero_add,add_zero]
      grind
    simpa only [hz,add_zero] using h (basisVec (L.C.e i)) (basisVec (L.C.e j))
  obtain ⟨v,w,hi,hh,_,_,he⟩ := kill_normalize hi hh ⊤ trivial trivial L.C hr
  exact ⟨v,w,hi,hh,he⟩

private lemma pq_minor (x y : V n) (hh : kills L.target x y)
    (hx : ∀ i, L.C.within i → x i = 0) :
    x L.q * y (L.B.o L.a) + y L.q * x (L.B.o L.a) = 0 := by
  let A := L.B.form.pole (L.C.e L.l)
  let z := basisVec (L.C.e L.a)
  let w := basisVec (L.C.e L.b)
  let t := basisVec (L.C.e L.l)
  have ho (i) := hx _ (.inl ⟨i,rfl⟩)
  have hb : A.f x y z w t = 0 := by
    rw [← A.cycle,← A.third]
    unfold A t
    rw [L.B.form.pole_at _ (L.B.radical L.Bt)]
    unfold z w
    rw [L.ea,L.eb,L.B.pf_left,minor2,← L.ob,ho L.b,zero_mul,zero_add]
    apply mul_eq_zero_of_left
    apply hx
    apply L.coverC
    · exact (L.B.ne _ _).symm
    exact L.Bq.2 _
  have hp (i) := L.C.basis_out L.Cp _ (.inr ⟨i,rfl⟩)
  have hq (i) := L.C.basis_out L.Cq _ (.inr ⟨i,rfl⟩)
  have h₁ (u) : L.extra.pf u z w t = u (L.B.o L.a) := by
    simp [Skew.pf,extra,pureSkew,minor2,z,w,t,hp,L.al,L.al.symm,L.ab,L.ab.symm,L.bl,L.bl.symm]
  have h₂ (u) : L.C.form.pf u z w t = 0 := by simp [z,w,t,Skew.pf]
  have h := hh z w t
  simp only [target,Five.plus] at h
  change A.f x y z w t + _ = 0 at h
  rw [hb,zero_add] at h
  simp only [Skew.pole,h₁,h₂,show z L.q = 0 from hq _,show w L.q = 0 from hq _,
    show t L.q = 0 from hq _,zero_mul,mul_zero,add_zero,zero_add] at h
  exact h


private lemma hit (x y : V n) (hh : kills L.target x y)
    (hx : ∀ i, L.C.within i → x i = 0) (hxq : x L.q = 1)
    (i j : Fin k) (hij : i ≠ j)
    (ha : ∀ z, (z = L.C.o i ∨ z = L.C.e i) → (L.B.form.pole (L.C.e L.l)).f x y (basisVec z)
      (basisVec (L.C.o j)) (basisVec (L.C.e j)) = 0) :
    y (L.C.o i) = 0 ∧ y (L.C.e i) = 0 := by
  have hs (w) : L.C.form.s x w = 0 := by
    change ∑ r, minor2 x w (L.C.o r) (L.C.e r) = _
    exact Finset.sum_eq_zero fun r _ => by
      rw [minor2,hx _ (.inl ⟨r,rfl⟩),hx _ (.inr ⟨r,rfl⟩),zero_mul,zero_mul,add_zero]
  have hf (z) (hz : z = L.C.o i ∨ z = L.C.e i) :
      L.C.form.pf y (basisVec z) (basisVec (L.C.o j)) (basisVec (L.C.e j)) = 0 := by
    have hz' : L.C.within z := hz.elim (fun e => .inl ⟨i,e⟩) (fun e => .inr ⟨i,e⟩)
    have h := hh (basisVec z) (basisVec (L.C.o j)) (basisVec (L.C.e j))
    have hr (w) : L.extra.s (basisVec (L.C.o j)) w = 0 :=
      (L.extra.sym ..).trans (L.extra_left j _)
    simp only [target,Five.plus,ha z hz,zero_add] at h
    simp only [Skew.pole,hxq,one_mul,
      L.C.basis_out L.Cq z hz',L.C.basis_out L.Cq _ (.inl ⟨j,rfl⟩),
      L.C.basis_out L.Cq _ (.inr ⟨j,rfl⟩),zero_mul,add_zero,
      Skew.pf,hs,L.extra_left,hr,mul_zero] at h
    exact h
  obtain ⟨ho,he⟩ := L.C.pf_three y i j hij
  exact ⟨he.symm.trans (hf _ (.inr rfl)),ho.symm.trans (hf _ (.inl rfl))⟩

private lemma no_pair (a b : V n) (hi : LinearIndependent 𝔽 ![a,b]) (hh : kills L.target a b) :
    False := by
  obtain ⟨x,y,hxy,h,hx⟩ := L.reduction a b hi hh
  have hm := L.pq_minor x y h hx
  have hx0 : x ≠ 0 := hxy.ne_zero 0
  have hq : x L.q = 1 := by
    apply (z2_eq_zero_or_one _).resolve_left
    intro h0
    have hp : x (L.B.o L.a) ≠ 0 := by
      intro hp
      apply hx0
      funext i
      by_cases h₁ : i = L.B.o L.a
      · subst i; exact hp
      by_cases h₂ : i = L.q
      · subst i; exact h0
      exact hx _ (L.coverC _ h₁ h₂)
    rw [h0,zero_mul,zero_add] at hm
    exact L.q_zero x y h0 ((mul_eq_zero.mp hm).resolve_right hp) hxy h
  have ht := hx _ (.inr ⟨L.l,rfl⟩)
  have hz (i) (hi : i ≠ L.b) : y (L.C.o i) = 0 ∧ y (L.C.e i) = 0 := by
    apply L.hit x y h hx hq i L.b hi
    intro z _
    have hb := hx _ (.inr ⟨L.a,rfl⟩)
    rw [L.ea] at hb
    have hc := hx _ (L.coverC (L.B.e L.c) (L.B.ne _ _).symm (L.Bq.2 _))
    have h1 (w) : L.B.form.pf x w (basisVec (L.C.o L.b)) (basisVec (L.C.e L.b)) = 0 := by
      rw [L.ob,L.eb]
      simp [Skew.pf,L.bc.symm,hb,hc]
    simp [Skew.pole,ht,h1,L.bl.symm]
  have hyt := (hz L.l L.bl.symm).2
  have hb : y (L.C.o L.b) = 0 ∧ y (L.C.e L.b) = 0 := by
    apply L.hit x y h hx hq L.b L.a L.ab.symm
    rintro _ (rfl|rfl) <;> simp [Skew.pole,ht,hyt,L.al.symm,L.bl.symm]
  have hy (i) (hi : L.C.within i) : y i = 0 := by
    have h (j) := if he : j = L.b then he.symm ▸ hb else hz j he
    rcases hi with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact (h i).1
    exact (h i).2
  rw [hq,one_mul] at hm
  have he : y = y L.q • x := by
    funext i
    by_cases hp : i = L.B.o L.a
    · subst i; rw [Pi.smul_apply,smul_eq_mul]; grind
    by_cases hi : i = L.q
    · subst i; simp [hq]
    have hv := L.coverC i hp hi
    simp [hy i hv,hx i hv]
  rcases z2_eq_zero_or_one (y L.q) with hh|hh
  · rw [hh,zero_smul] at he; exact hxy.ne_zero 1 he
  rw [hh,one_smul] at he
  exact hxy.injective.ne (by decide : (1 : Fin 2) ≠ 0) he


private lemma full (hn : 7 ≤ n) : ¬ smallEss L.target.poly (n-5) := by
  apply L.target.full hn
  intro u hu
  have hw (i) (hi : L.B.within i) : u i = 0 := by
    obtain ⟨r,hr⟩ : ∃ r, i = L.B.o r ∨ i = L.B.e r := by
      rcases hi with ⟨r,h⟩|⟨r,h⟩
      · exact ⟨r,.inl h⟩
      exact ⟨r,.inr h⟩
    obtain ⟨j,l,hj,hl,hjl⟩ : ∃ j l, r ≠ j ∧ r ≠ l ∧ j ≠ l := by
      by_cases ha : r = L.a
      · exact ⟨L.b,L.c,ha.symm ▸ L.ab,ha.symm ▸ L.ac,L.bc⟩
      by_cases hb : r = L.b
      · exact ⟨L.a,L.c,ha,hb.symm ▸ L.bc,L.ac⟩
      exact ⟨L.a,L.b,ha,hb,L.ab⟩
    refine block_test L.B L.target (L.C.e L.l) ?_ hu r j l hj hl hjl i hr ?_
    · intro a b c d ha hb hc hd
      rw [← L.target.third]
      exact L.first _ _ _ _ (L.B.basis_out L.Bq a ha) (L.B.basis_out L.Bq b hb)
        (L.B.basis_out L.Bq c hc) (L.B.basis_out L.Bq d hd)
    have ho (m) (ht : L.B.outside m) (i) := L.B.basis_out ht _ (.inl ⟨i,rfl⟩)
    have he (m) (ht : L.B.outside m) (i) := L.B.basis_out ht _ (.inr ⟨i,rfl⟩)
    simp [target,Five.plus,Skew.pole,L.B.basis_out L.Bt i hi,L.B.basis_out L.Bq i hi,
      ho _ L.Bt,he _ L.Bt,ho _ L.Bq,he _ L.Bq]
  have ho (i) : dotProduct u (basisVec (L.B.o i)) = 0 := by
    simp [dotProduct,basisVec,Pi.single_apply,hw _ (.inl ⟨i,rfl⟩)]
  have he (i) : dotProduct u (basisVec (L.B.e i)) = 0 := by
    simp [dotProduct,basisVec,Pi.single_apply,hw _ (.inr ⟨i,rfl⟩)]
  have hq : u L.q = 0 := by
    apply (z2_eq_zero_or_one _).resolve_right
    intro hq
    let g (z) := L.target.f z (basisVec (L.B.o L.a)) (basisVec (L.B.e L.a))
      (basisVec (L.B.o L.b)) (basisVec (L.B.e L.b))
    have hgq : g (basisVec L.q) = 0 := by
      unfold g
      rw [← L.target.third,L.second,← L.oa]
      have hr (w) := (L.C.form.sym _ w).trans (L.C.radical L.Cp w)
      have hx (w) := (L.extra.sym _ w).trans (L.extra_left L.a w)
      simp only [Skew.pf,hr,hx,L.extra_left,mul_zero,zero_mul,add_zero]
    have hgt : g (basisVec (L.C.e L.l)) = 1 := by
      unfold g
      have ho (i) := L.B.basis_out L.Bq _ (.inl ⟨i,rfl⟩)
      have he (i) := L.B.basis_out L.Bq _ (.inr ⟨i,rfl⟩)
      rw [← L.target.third,L.first _ _ _ _ (ho _) (he _) (ho _) (he _)]
      simp [Skew.pf,L.ab.symm]
    have h₀ (z) (hz : dotProduct u z = 0) : g z = 0 :=
      hu _ _ _ _ _ hz (ho _) (he _) (ho _) (he _)
    rcases z2_eq_zero_or_one (u (L.C.e L.l)) with ht|ht
    · exact one_ne_zero (hgt.symm.trans (h₀ _ (by simp [dotProduct,basisVec,Pi.single_apply,ht])))
    have hh := h₀ (basisVec (L.C.e L.l)+basisVec L.q)
      (by rw [dotProduct_add]; simp [dotProduct,basisVec,Pi.single_apply,ht,hq,z2_add_self])
    unfold g at hh hgt hgq
    rw [L.target.add,hgt,hgq,add_zero] at hh
    exact one_ne_zero hh
  have ha : dotProduct u (basisVec L.q) = 0 := by simp [dotProduct,basisVec,Pi.single_apply,hq]
  have hh := hu _ _ _ _ _ (he L.a) (ho L.b) ha (he L.b) (ho L.c)
  rw [L.second,← L.oa,← L.ea,← L.ob,← L.eb] at hh
  have hx (w) := (L.extra.sym _ w).trans (L.extra_left L.a w)
  simp [Skew.pf,L.ab.symm,hx] at hh

end Lace


def consecutive (hn : 2*k ≤ n) : Blocks n k where
  o i := ⟨2*i.val,by omega⟩
  e i := ⟨2*i.val+1,by omega⟩
  oi := by intro i j h; simp [Fin.ext_iff] at h ⊢; omega
  ei := by intro i j h; simp [Fin.ext_iff] at h ⊢; omega
  ne := by intro i j; simp [Fin.ext_iff]; omega

lemma consecutive_within (hn : 2*k ≤ n) (i : Fin n) (hi : i.val < 2*k) :
    (consecutive hn).within i := by
  let j : Fin k := ⟨i.val/2,by omega⟩
  by_cases he : i.val%2 = 0
  · exact .inl ⟨j,by simp [j,consecutive,Fin.ext_iff]; omega⟩
  exact .inr ⟨j,by simp [j,consecutive,Fin.ext_iff]; omega⟩

def stagger (hn : n = 2*k+2) : Blocks n k where
  o i := ⟨2*i.val+1,by omega⟩
  e i := ⟨if i.val+1 = k then 2*k+1 else 2*i.val+2,by split <;> omega⟩
  oi := by intro i j h; simp [Fin.ext_iff] at h ⊢; omega
  ei := by intro i j h; simp [Fin.ext_iff] at h ⊢; split_ifs at h <;> omega
  ne := by intro i j; simp [Fin.ext_iff]; split <;> omega

def weave (hn : n = 2*k+2) (hk : 3 ≤ k) : Lace n k where
  B := consecutive (by omega)
  C := stagger hn
  a := ⟨0,by omega⟩
  b := ⟨1,by omega⟩
  c := ⟨2,by omega⟩
  l := ⟨k-1,by omega⟩
  q := ⟨2*k,by omega⟩
  ab := by simp [Fin.ext_iff]
  ac := by simp [Fin.ext_iff]
  bc := by simp [Fin.ext_iff]
  al := by simp [Fin.ext_iff]; omega
  bl := by simp [Fin.ext_iff]; omega
  oa := rfl
  ea := by simp [stagger,consecutive,show 1 ≠ k by omega]
  ob := rfl
  eb := by simp [stagger,consecutive,show 2 ≠ k by omega]
  Bt := by
    simp [Blocks.outside,stagger,consecutive,Fin.ext_iff,show k-1+1 = k by omega]
    constructor <;> intro i <;> omega
  Bq := by
    simp [Blocks.outside,consecutive,Fin.ext_iff]
    constructor <;> intro i <;> omega
  Cp := by
    simp [Blocks.outside,stagger,consecutive,Fin.ext_iff]
    intro i; split <;> omega
  Cq := by
    simp [Blocks.outside,stagger,Fin.ext_iff]
    constructor
    · intro i; omega
    intro i; split <;> omega
  coverB := by
    intro i ht hq
    simp [stagger,Fin.ext_iff,show k-1+1 = k by omega] at ht hq
    apply consecutive_within; omega
  coverC := by
    intro i hp hq
    simp [consecutive,Fin.ext_iff] at hp hq
    by_cases ht : i.val = 2*k+1
    · exact .inr ⟨⟨k-1,by omega⟩,by simp [stagger,Fin.ext_iff,ht,show k-1+1 = k by omega]⟩
    let j : Fin k := ⟨(i.val-1)/2,by omega⟩
    by_cases he : i.val%2 = 0
    · exact .inr ⟨j,by simp [j,stagger,Fin.ext_iff]; split <;> omega⟩
    exact .inl ⟨j,by simp [j,stagger,Fin.ext_iff]; omega⟩

def sparseFive (n : ℕ) (hn : 8 ≤ n) : Five n :=
  if h : n%2 = 0 then (weave (k := (n-2)/2) (n := n) (by omega) (by omega)).target
  else oddFive (consecutive (k := n/2) (by omega)) ⟨n-1,by omega⟩
    ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩

theorem sparse_exterior (hn : 8 ≤ n) :
    ¬ blade2 (sparseFive n hn).poly (n-5) ∧ ¬ smallEss (sparseFive n hn).poly (n-5) := by
  unfold sparseFive
  split
  · rename_i h
    let L := weave (k := (n-2)/2) (n := n) (by omega) (by omega)
    exact ⟨L.target.no_blade (by omega) L.no_pair,L.full (by omega)⟩
  refine odd_ok (by omega) _ _ ?_ ?_ _ _ _ (⟨3,by omega⟩ : Fin (n/2))
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · simp [Blocks.outside,consecutive,Fin.ext_iff]
    constructor <;> intro i <;> omega
  intro i hi; apply consecutive_within
  simp [Fin.ext_iff] at hi; omega


def s2SingleTarget (D : ℕ) : F2Fun (D+5) :=
  if hd : 3 ≤ D then (sparseFive (D+5) (by omega)).poly else 0

theorem s2SingleTarget_mc_and_b2_nl_ge (D : ℕ) (hd : 3 ≤ D) :
    (∀ C : MCCircuit (D+5) 1, C.computes (single (s2SingleTarget D)) → D+2 ≤ C.mcSize) ∧
    (∀ B : B2Circuit (D+5) 1, B.computes (single (s2SingleTarget D)) →
      D+2 ≤ B.nonlinearGateCount) := by
  unfold s2SingleTarget
  rw [dite_eq_left hd]
  have h := sparse_exterior (n := D+5) (by omega)
  have hh := (sparseFive (D+5) (by omega)).poly_degree
  rw [Nat.add_sub_cancel] at h hh
  exact single_bound (by omega) (by omega) hh h.1 h.2

def s2MultiDisjointTarget (D r : ℕ) (x : Xb (r*(D+5))) (j : Fin r) :=
  z2ToBool (s2SingleTarget D (fun i => x (finProdFinEquiv (j,i))))

private lemma sparse_zero (D : ℕ) (hd : 3 ≤ D) : s2SingleTarget D (fun _ => false) = 0 := by
  simp only [s2SingleTarget,dite_eq_left hd,Five.poly,dualANF,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro s hs
  have hp : 0 < sᶜ.card := by
    rw [Finset.card_compl,Fintype.card_fin,(Finset.mem_powersetCard.mp hs).2]; omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hp
  rw [Pi.smul_apply,monom,Finset.prod_eq_zero hi (by simp),smul_zero]

theorem s2MultiDisjointTarget_mc_and_b2_nl_ge (D r : ℕ) (hd : 3 ≤ D) (hr : 1 ≤ r) :
    (∀ C : MCCircuit (r*(D+5)) r, C.computes (s2MultiDisjointTarget D r) → D+r+1 ≤ C.mcSize) ∧
    (∀ B : B2Circuit (r*(D+5)) r, B.computes (s2MultiDisjointTarget D r) →
      D+r+1 ≤ B.nonlinearGateCount) := by
  rw [show D+r+1 = D+1+r by omega]
  apply prefix_lower_bound hr
  intro c hc R hr' he
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hc
  have hj1 : c j = 1 := (z2_eq_zero_or_one _).resolve_left hj
  let A (i : Fin (r*(D+5))) : MCAffine (D+5) :=
    let z : Fin r × Fin (D+5) := finProdFinEquiv.symm i
    if z.1 = j then mcAffVar z.2 else mcAffConst false
  obtain ⟨C,hC,h⟩ := compile_affine R A
  suffices hs : C.computes (single (s2SingleTarget D)) by
    have := (s2SingleTarget_mc_and_b2_nl_ge D hd).1 C hs
    omega
  intro x
  funext l; fin_cases l
  have ha (k : Fin r) (i : Fin (D+5)) :
      (A (finProdFinEquiv (k,i))).eval x = if k = j then x i else false := by
    simp only [A,Equiv.symm_apply_apply]
    split
    · apply boolToZ2_injective
      rw [mcAffine_eval_z2, Finset.sum_eq_single i]
      · simp [mcAffVar,boolToZ2]
      · intro j _ hj; simp [mcAffVar,beq_false_of_ne hj]
      · simp
    apply boolToZ2_injective; simp [mcAffConst,mcAffine_eval_z2]
  apply boolToZ2_injective
  change boolToZ2 (C.eval x 0) = boolToZ2 (z2ToBool (s2SingleTarget D x))
  rw [h,congrFun he,Finset.sum_eq_single j]
  · simp [s2MultiDisjointTarget,ha,hj1]
  · intro k _ hk; simp [s2MultiDisjointTarget,ha,hk,sparse_zero D hd]
  simp

end

end RhoFloor.Frontier.Track51
