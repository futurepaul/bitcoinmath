module

public import RhoFloor.Frontier.Track44MultiFormSliceRank

/-! # Track 44. Mixed relations and chronological elimination of arbitrary cubic products -/

@[expose] public section

namespace RhoFloor.Frontier.Track44

open scoped BigOperators Matrix
open Module Submodule
open RhoFloor.Frontier.Track23 RhoFloor.Frontier.Track30 RhoFloor.Frontier.Track35
open RhoFloor.Frontier.Track36 RhoFloor.Frontier.Track39 RhoFloor.Frontier.Track42

noncomputable section

local notation "F" => ZMod 2
local notation "dim" => Module.finrank F
variable {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- In a mixed degree-five relation each extra quadratic lies in the span
of the designated high-rank quadratics. -/
theorem hybrid_quad_cubic_sliceRank_decoupling {r s : ℕ}
    (ω : Fin r → Alt2FormOn E) (δ : Fin r → AltFormOn E 3)
    (η : Fin s → Alt2FormOn E) (τ : Fin s → AltFormOn E 3)
    (hr : ∀ a : Fin r → F, a ≠ 0 → 2*r+2 ≤ dim (LinearMap.range (∑ i, a i • (ω i).bilin)))
    (hs : ∀ c : Fin s → F, c ≠ 0 → 3*(r+s)+1 ≤ sliceRank (∑ j, c j • τ j))
    (h : ∑ i, wedgeAlt (alt2ToAltForm (ω i)) (δ i) +
      ∑ j, wedgeAlt (alt2ToAltForm (η j)) (τ j) = 0) :
    ∀ j, ∃ a : Fin r → F, (η j).bilin = ∑ i, a i • (ω i).bilin := by
  let A := Fin.append (fun i => alt2ToAltForm (ω i)) (fun j => alt2ToAltForm (η j))
  let B := Fin.append δ τ
  have hz : ∑ i, wedgeAlt (A i) (B i) = 0 := by
    rw [Fin.sum_univ_add]; simpa [A,B] using h
  intro j
  apply local_span_implies_global_span (fun i => (ω i).bilin) hr
  intro x
  apply exists_linComb_of_iInf_ker_le_ker
  intro y hy
  have hxy : ∀ i, (ω i).bilin x y = 0 := fun i => (Submodule.mem_iInf _).mp hy i
  have he : (fun i => (η i).bilin x y) = 0 := by
    by_contra hn
    have hh := pair_cut_bound A B hz x y
    rw [Fin.sum_univ_add] at hh
    simp only [A,B,Fin.append_left,Fin.append_right] at hh
    change sliceRank ((∑ i, (ω i).bilin x y • δ i) + ∑ i, (η i).bilin x y • τ i) ≤ _ at hh
    simp only [hxy,zero_smul,Finset.sum_const_zero,zero_add] at hh
    exact Nat.not_succ_le_self _ ((hs _ hn).trans hh)
  exact congrFun he j

private lemma mixed_restrict {r s : ℕ} (hr : 1 ≤ r)
    (ω : Fin r → Alt2FormOn E) (β : Fin r → AltFormOn E 2)
    (L : Fin s → E →ₗ[F] F) (τ : Fin s → AltFormOn E 3)
    (hrk : ∀ a : Fin r → F, a ≠ 0 → 4*r+2*s+2 ≤ dim (LinearMap.range (∑ i, a i • (ω i).bilin)))
    (h : ∑ i, wedgeAlt (alt2ToAltForm (ω i)) (β i) +
      ∑ j, wedgeAlt (linToAlt1 (L j)) (τ j) = 0) :
    let K := ⨅ i, LinearMap.ker (L i)
    ∃ c : Fin r → Fin r → F, ∀ i, (β i).compLinearMap K.subtype =
      ∑ j, c i j • (alt2ToAltForm (ω j)).compLinearMap K.subtype := by
  let K := ⨅ i, LinearMap.ker (L i)
  have hk := Track42.codim_iInf_ker_le L
  have hr' : ∀ c : Fin r → F, c ≠ 0 →
      2*2*r+2 ≤ dim (LinearMap.range (∑ i, c i • ((ω i).restrict K).bilin)) := by
    intro c hc
    rw [show (∑ i, c i • ((ω i).restrict K).bilin) =
      restrictBilin (∑ i, c i • (ω i).bilin) K by ext; simp [Alt2FormOn.restrict,restrictBilin]]
    have := finrank_range_restrict_ge (∑ i, c i • (ω i).bilin) K
    have := hrk c hc
    change dim E - dim K ≤ s at hk
    omega
  have he : ∑ i, wedgeAlt (alt2ToAltForm ((ω i).restrict K)) ((β i).compLinearMap K.subtype) = 0 := by
    ext v
    have hv := congrArg (fun f : AltFormOn E 4 => f (K.subtype ∘ v)) h
    simp only [add_apply,altFormOn_sum_apply,zero_apply] at hv ⊢
    have hz : ∑ j, wedgeAlt (linToAlt1 (L j)) (τ j) (K.subtype ∘ v) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [wedgeAlt_linToAlt1_apply]
      exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left ((Submodule.mem_iInf _).mp (v i).2 j) _
    rw [hz,add_zero] at hv
    rw [← hv]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun f : AltFormOn K 4 => f v) (wedgeAlt_compLinearMap K.subtype
        (alt2ToAltForm (ω i)) (β i)).symm
  obtain ⟨C,_,hC⟩ := (exterior_kform_koszul_rigidity_all_s_k (k:=2) hr (by decide)
    (fun i => (ω i).restrict K) hr' (fun i => (β i).compLinearMap K.subtype) he).2 le_rfl
  refine ⟨fun i j => C i j Fin.elim0,fun i => ?_⟩
  change (β i).compLinearMap K.subtype = _
  rw [hC]
  ext v
  simp only [AlternatingMap.domDomCongr_apply,altFormOn_sum_apply]
  exact Finset.sum_congr rfl fun j _ => wedge_const (C i j) (alt2ToAltForm ((ω j).restrict K)) v

theorem hybrid_lin_cubic_plus_quad_quad_sliceRank_decoupling {r s : ℕ}
    (ω : Fin r → Alt2FormOn E) (β : Fin r → AltFormOn E 2)
    (L : Fin s → E →ₗ[F] F) (τ : Fin s → AltFormOn E 3)
    (hrk : ∀ a : Fin r → F, a ≠ 0 → 4*r+2*s+2 ≤ dim (LinearMap.range (∑ i, a i • (ω i).bilin)))
    (hs : ∀ c : Fin s → F, c ≠ 0 → r+s+1 ≤ sliceRank (∑ i, c i • τ i))
    (h : ∑ i, wedgeAlt (alt2ToAltForm (ω i)) (β i) +
      ∑ j, wedgeAlt (linToAlt1 (L j)) (τ j) = 0) : ∀ j, L j = 0 := by
  rcases Nat.eq_zero_or_pos r with rfl|hr
  · simp only [Finset.univ_eq_empty,Finset.sum_empty,zero_add] at h
    exact multiform_lin_wedge_cubic_sliceRank_rigidity τ (by simpa using hs) L h
  let K := ⨅ i, LinearMap.ker (L i)
  obtain ⟨c,hc⟩ := mixed_restrict hr ω β L τ hrk h
  let A := fun i => alt2ToAltForm (ω i)
  change ∀ i, (β i).compLinearMap K.subtype = ∑ j, c i j • (A j).compLinearMap K.subtype at hc
  intro j
  ext x
  suffices (fun i => L i x) = 0 from congrFun this j
  by_contra hn
  let a : Fin r → K →ₗ[F] F := fun i => ((ω i).bilin x).comp K.subtype
  let b : Fin r → K →ₗ[F] F := fun i => ((altFormToAlt2 (β i)).bilin x).comp K.subtype
  let T := ∑ i, L i x • τ i
  let f := fun i => (A i).compLinearMap K.subtype
  have he : T.compLinearMap K.subtype =
      ∑ i, (wedgeAlt (linToAlt1 (a i)) ((β i).compLinearMap K.subtype) +
        wedgeAlt (linToAlt1 (b i)) (f i)) := by
    ext v
    let w := K.subtype ∘ v
    have hv := congrArg (fun g : AltFormOn E 4 => g (Matrix.vecCons x w)) h
    simp only [add_apply,altFormOn_sum_apply,zero_apply] at hv
    have hL : ∑ i, wedgeAlt (linToAlt1 (L i)) (τ i) (Matrix.vecCons x w) = T w := by
      unfold T
      rw [altFormOn_sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [wedge_deriv,wedge_const]
      have hl : wedgeAlt (linToAlt1 (L i)) ((τ i).curryLeft x) w = 0 := by
        rw [wedgeAlt_linToAlt1_apply]
        exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_left ((Submodule.mem_iInf _).mp (v k).2 i) _
      rw [hl,add_zero]; rfl
    rw [hL] at hv
    have hsym : T w = ∑ i, wedgeAlt (A i) (β i) (Matrix.vecCons x w) := by
      rw [← zero_add (T w),← hv,add_assoc,zmod2_add_self,add_zero]
    change T w = _
    rw [hsym,altFormOn_sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wedge_deriv,wedgeAlt_comm_eq (A i) ((β i).curryLeft x),add_apply]
    have hb : ((β i).curryLeft x).compLinearMap K.subtype = linToAlt1 (b i) := by
      ext t
      change β i (Matrix.vecCons x (K.subtype ∘ t)) = β i ![x,(t 0).val]
      congr 1; funext k; fin_cases k <;> rfl
    have ha : ((A i).curryLeft x).compLinearMap K.subtype = linToAlt1 (a i) := rfl
    rw [← ha,← hb,← wedgeAlt_compLinearMap,show f i = (A i).compLinearMap K.subtype from rfl,← wedgeAlt_compLinearMap]
    rfl
  have hl : HasSliceRankLe (m:=2) (T.compLinearMap K.subtype) r := by
    refine ⟨fun j => (∑ i, c i j • a i) + b j,f,?_⟩
    rw [he,Finset.sum_add_distrib]
    simp_rw [hc,wedgeAlt_sum_right,wedgeAlt_smul_right]
    rw [Finset.sum_comm,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd : linToAlt1 ((∑ j, c j i • a j) + b i) =
        (∑ j, c j i • linToAlt1 (a j)) + linToAlt1 (b i) := by
      ext v; simp [linToAlt1]
    rw [hd,wedgeAlt_add_left,wedgeAlt_sum_left]
    simp_rw [wedgeAlt_smul_left]; rfl
  have ht := (sliceRank_le_codim_add_restrict (by decide) T K).trans
    (Nat.add_le_add (Track42.codim_iInf_ker_le L)
      (sliceRank_le ((hasSliceRankLe_iff_hasKillCodimLe _).mp hl)))
  exact (by omega : ¬ r+s+1 ≤ s+r) ((hs _ hn).trans ht)

/- Work in the space R of allowed earlier wire combinations throughout.
Each pivot changes only the operands in a single relation. -/

def unstructuredDeg6CutBudget (t : ℕ) := 18*t^3 + t^2

theorem cutBudget_le_stage1 (t : ℕ) :
    unstructuredDeg6CutBudget t ≤ 8*t^4 + 17*t^3 + 12*t^2 + 5*t := by
  unfold unstructuredDeg6CutBudget
  cases t with
  | zero => decide
  | succ t => nlinarith [Nat.zero_le (t^4),Nat.zero_le (t^3)]

private def onSpace (W : Submodule F E) (p : ℕ) (f : E → F) :=
  IsDegLe p (fun w : W => f w.val)

private def prodSum {n : ℕ} (A B : Fin n → E → F) : E → F :=
  fun x => ∑ i, A i x * B i x

omit [FiniteDimensional F E] in
private lemma on_mono {W V : Submodule F E} {p : ℕ} {f : E → F}
    (h : V ≤ W) (hf : onSpace W p f) : onSpace V p f :=
  isDegLe_comp_add (Submodule.inclusion h) (fun _ _ => rfl) hf

omit [FiniteDimensional F E] in
private lemma syzygy {n p q : ℕ} (A B : Fin n → E → F)
    (hA : ∀ i, IsDegLe p (A i)) (hB : ∀ i, IsDegLe q (B i))
    (h : IsDegLe (p+q-1) (prodSum A B)) (hp : 0 < p) :
    ∑ i, wedgeAlt (topFormOn p _ (hA i)) (topFormOn q _ (hB i)) = 0 := by
  ext v
  have hh := f2DerivIter_eq_zero_of_isDegLe_lt h (show p+q-1 < p+q by omega) v 0
  unfold prodSum at hh
  rw [f2DerivIter_sum] at hh
  rw [altFormOn_sum_apply]
  change _ = (0 : F)
  rw [← hh]
  exact Finset.sum_congr rfl fun i _ => (f2DerivIter_mul_eq_wedgeAlt (hA i) (hB i) v 0).symm

omit [FiniteDimensional F E] in
private lemma lower {p : ℕ} {f : E → F} (h : IsDegLe (p+1) f)
    (hz : topFormOn _ _ h = 0) : IsDegLe p f := by
  intro v x
  rw [f2DerivIter_base_indep h]
  exact congrArg (fun A : AltFormOn E (p+1) => A v) hz

omit [FiniteDimensional F E] in
private lemma lift_cut {p : ℕ} {f : E → F} {W : Submodule F E} (h : onSpace W (p+1) f)
    {r : ℕ} (hr : sliceRank (topFormOn (p+1) _ h) ≤ r) :
    ∃ K : Submodule F E, K ≤ W ∧ dim W - dim K ≤ r ∧ onSpace K p f := by
  obtain ⟨U,hU,hu⟩ := sliceRank_spec (by omega) (topFormOn (p+1) _ h)
  let K := U.map W.subtype
  let e := Submodule.equivMapOfInjective W.subtype W.subtype_injective U
  have hk : K ≤ W := by rintro _ ⟨x,_,rfl⟩; exact x.property
  refine ⟨K,hk,by rw [← e.finrank_eq]; omega,lower (on_mono hk h) ?_⟩
  ext v
  have hv := congrArg (fun a : AltFormOn U (p+1) => a (e.symm ∘ v)) hu
  change f2DerivIter v (fun w : K => f (K.subtype w)) 0 = 0
  rw [f2DerivIter_comp_linear,map_zero]
  change f2DerivIter (fun i => (e.symm (v i)).val) (fun w : W => f (W.subtype w)) 0 = 0 at hv
  rw [f2DerivIter_comp_linear,map_zero] at hv
  have hh : ∀ i, W.subtype (e.symm (v i)).val = K.subtype (v i) := fun i =>
    congrArg Subtype.val (e.apply_symm_apply (v i))
  simp_rw [hh] at hv
  exact hv

private lemma cut22_eval (A B : AltFormOn E 2) (x y : E) (w : Fin 2 → E)
    (ha : ∀ i, A ![x,w i] = 0)
    (hc : ∀ i, B ![x,w i] = 0) :
    wedgeAlt A B (Matrix.vecCons x (Matrix.vecCons y w)) =
      A ![x,y] * B w + B ![x,y] * A w := by
  have one : ∀ (P Q : AltFormOn E 2), (∀ i, P ![x,w i] = 0) →
      wedgeAlt (P.curryLeft x) Q (Matrix.vecCons y w) = P ![x,y] * Q w := by
    intro P Q hp
    rw [wedge_deriv,wedge_const]
    have hz : wedgeAlt (P.curryLeft x) (Q.curryLeft y) w = 0 := by
      rw [wedgeAlt_apply]
      refine Finset.sum_eq_zero fun S _ => mul_eq_zero_of_left ?_ _
      let j := S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2
      change P (Matrix.vecCons x (fun i => w (j i))) = 0
      rw [show (fun i => w (j i)) = ![w (j 0)] by funext k; fin_cases k; rfl]
      exact hp _
    rw [hz,add_zero]; rfl
  rw [wedge_deriv,wedgeAlt_comm_eq A (B.curryLeft x)]
  exact congrArg₂ (· + ·) (one A B ha) (one B A hc)

private lemma double_bound {s : ℕ} (A B : Fin s → AltFormOn E 2)
    (h : ∑ i, wedgeAlt (A i) (B i) = 0) (v : Fin 2 → E) :
    sliceRank (combine B (fun i => A i v) + combine A (fun i => B i v)) ≤ 2*s := by
  obtain ⟨W,hW,hw⟩ := common_cuts (fun p : Fin s × Fin 2 =>
    ![(altFormToAlt2 (A p.1)).bilin (v 0),(altFormToAlt2 (B p.1)).bilin (v 0)] p.2)
  refine sliceRank_le ⟨W, by simpa [mul_comm] using hW, ?_⟩
  ext t
  let w := W.subtype ∘ t
  let z := Matrix.vecCons (v 0) (Matrix.vecCons (v 1) w)
  have hz : (∑ i, wedgeAlt (A i) (B i)) z = 0 :=
    congrArg (fun f : AltFormOn E 4 => f z) h
  change combine B (fun i => A i v) w + combine A (fun i => B i v) w = 0
  rw [combine_apply,combine_apply,← Finset.sum_add_distrib,← hz,altFormOn_sum_apply]
  have hv : ![v 0,v 1] = v := by funext j; fin_cases j <;> rfl
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := cut22_eval (A i) (B i) (v 0) (v 1) w
    (fun j => hw (i,0) (t j)) (fun j => hw (i,1) (t j))
  rw [hv] at hi
  exact hi.symm

private def mix {n : ℕ} (a b : Fin n → F) (A B : Fin n → E → F) : E → F :=
  fun x => (∑ i, a i * B i x) + ∑ i, b i * A i x

omit [FiniteDimensional F E] in
private lemma mix_rank {n q : ℕ} (A B : Fin n → E → F)
    (hA : ∀ i, IsDegLe q (A i)) (hB : ∀ i, IsDegLe q (B i))
    (a b : Fin n → F) :
    ∃ h : IsDegLe q (mix a b A B), topFormOn q _ h =
      combine (fun i => topFormOn q _ (hB i)) a + combine (fun i => topFormOn q _ (hA i)) b := by
  refine ⟨isDegLe_add (isDegLe_sum Finset.univ _ (fun i _ => isDegLe_smul (a i) (hB i)))
    (isDegLe_sum Finset.univ _ (fun i _ => isDegLe_smul (b i) (hA i))), ?_⟩
  ext v
  rw [add_apply,combine_apply,combine_apply]
  change f2DerivIter v ((fun x => ∑ i, a i * B i x) + (fun x => ∑ i, b i * A i x)) 0 = _
  rw [f2DerivIter_add,Pi.add_apply,f2DerivIter_sum,f2DerivIter_sum]
  simp only [f2DerivIter_const_mul,topFormOn_apply]

private lemma pivot_coeff {n p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (hq : q ≤ 3)
    (A B : Fin (n+1) → E → F) (hA : ∀ i, IsDegLe p (A i)) (hB : ∀ i, IsDegLe q (B i))
    (h : IsDegLe (p+q-1) (prodSum A B)) (hn : topFormOn p _ (hA 0) ≠ 0) :
    ∃ (a b : Fin (n+1) → F) (hm : IsDegLe q (mix a b A B)),
      a 0 = 1 ∧ sliceRank (topFormOn q _ hm) ≤ 6*(n+1) := by
  have hs := syzygy A B hA hB h (by omega)
  let T := fun i => topFormOn p _ (hA i)
  let U := fun i => topFormOn q _ (hB i)
  obtain ⟨v,hv⟩ : ∃ v, T 0 v ≠ 0 := by
    by_contra! hh; exact hn (AlternatingMap.ext hh)
  let a := fun i => T i v
  have ha := (zmod2_eq_zero_or_one (a 0)).resolve_left hv
  by_cases he : p = q
  · subst p
    let b := fun i => U i v
    obtain ⟨hm,he⟩ := mix_rank A B hA hB a b
    refine ⟨a,b,hm,ha,?_⟩
    rw [he]
    clear he hm
    rcases (by omega : q = 2 ∨ q = 3) with rfl|rfl
    · exact (double_bound T U hs v).trans (by omega)
    · exact triple_cut_bound T U hs v
  · have hp' : p = 2 := by omega
    have hq' : q = 3 := by omega
    subst p; subst q
    obtain ⟨hm,he⟩ := mix_rank A B (fun i => isDegLe_mono hpq (hA i)) hB a 0
    refine ⟨a,0,hm,ha,?_⟩
    rw [he,map_zero,add_zero]
    have hh := pair_cut_bound T U hs (v 0) (v 1)
    rw [show ![v 0,v 1] = v by funext i; fin_cases i <;> rfl] at hh
    exact hh.trans (by omega)

private def twist {n : ℕ} (a : Fin (n+1) → F) (f : E → F)
    (A : Fin (n+1) → E → F) : Fin n → E → F := fun i => A i.succ + a i.succ • f

omit [AddCommGroup E] [Module F E] [FiniteDimensional F E] in
private lemma pivot_identity {n : ℕ} (a b : Fin (n+1) → F) (ha : a 0 = 1)
    (A B : Fin (n+1) → E → F) (x : E) :
    prodSum A B x = mix a b A B x * A 0 x + (∑ i, a i * b i) * A 0 x +
      prodSum (twist a (A 0) A) (twist b (A 0) B) x := by
  have hs : ∀ z : F, z*z=z := by decide
  have hh : ∀ c d f g z : F, (f+c*z)*(g+d*z) =
      f*g + ((c*g + d*f)*z + c*d*z) := by
    intro c d f g z
    calc _ = f*g + ((c*g + d*f)*z + c*d*(z*z)) := by ring
         _ = _ := by rw [hs]
  unfold prodSum mix
  simp only [twist, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hh, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (fun i => a i * B i x),
    Fin.sum_univ_succ (fun i => b i * A i x), Fin.sum_univ_succ (fun i => a i * b i),ha]
  generalize A 0 x = z
  have hz := hs z
  have htwo : (2 : F) = 0 := by decide
  linear_combination -b 0 * hz - ((∑ i : Fin n, a i.succ * B i.succ x) * z +
    (∑ i : Fin n, b i.succ * A i.succ x) * z + (∑ i : Fin n, a i.succ * b i.succ) * z + b 0 * z) * htwo

omit [AddCommGroup E] [Module F E] [FiniteDimensional F E] in
private lemma mix_mem {n : ℕ} (R : Submodule F (E → F)) (a b : Fin n → F)
    {A B : Fin n → E → F} (ha : ∀ i, A i ∈ R) (hb : ∀ i, B i ∈ R) :
    mix a b A B ∈ R := by
  rw [show mix a b A B = (∑ i, a i • B i) + ∑ i, b i • A i by
    ext x; simp [mix,Finset.sum_apply]]
  exact R.add_mem (R.sum_mem fun i _ => R.smul_mem _ (hb i))
    (R.sum_mem fun i _ => R.smul_mem _ (ha i))

private lemma const_on_cut (W : Submodule F E) {f : E → F} (hf : onSpace W 1 f) :
    ∃ (K : Submodule F E) (c : F), K ≤ W ∧ dim W - dim K ≤ 1 ∧ ∀ x : K, f x.val = c := by
  obtain ⟨L,c,he⟩ := (isDegLe_one_iff_affine _).mp hf
  let K := (LinearMap.ker L).map W.subtype
  refine ⟨K,c,?_,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩; exact x.property
  · have := LinearMap.finrank_range_add_finrank_ker L
    have hh := Submodule.finrank_le (LinearMap.range L)
    rw [Module.finrank_self] at hh
    dsimp [K]; rw [Submodule.finrank_map_subtype_eq]; omega
  · rintro ⟨_,x,hx,rfl⟩
    exact (he x).trans (by rw [show L x = 0 from hx,zero_add])

/-- One elimination. The sum is unchanged up to a member of R. The first
product moves down a degree and the remaining products keep their bidegrees. -/
private lemma pivot {n p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (hq : q ≤ 3)
    (R : Submodule F (E → F)) (W : Submodule F E)
    (A B : Fin (n+1) → E → F) (ha : ∀ i, A i ∈ R) (hb : ∀ i, B i ∈ R)
    (hA : ∀ i, onSpace W p (A i)) (hB : ∀ i, onSpace W q (B i))
    (h : onSpace W (p+q-1) (prodSum A B)) :
    ∃ (K : Submodule F E) (f g r : E → F) (C D : Fin n → E → F),
      K ≤ W ∧ dim W - dim K ≤ 6*(n+1) ∧ f ∈ R ∧ g ∈ R ∧ r ∈ R ∧
      (∀ i, C i ∈ R) ∧ (∀ i, D i ∈ R) ∧ onSpace K (q-1) f ∧ onSpace K p g ∧
      (∀ i, onSpace K p (C i)) ∧ (∀ i, onSpace K q (D i)) ∧
      ∀ x : K, prodSum A B x.val = f x.val * g x.val + r x.val + prodSum C D x.val := by
  let a := fun i (x : W) => A i x.val
  let b := fun i (x : W) => B i x.val
  by_cases hz : topFormOn p _ (hA 0) = 0
  · rcases (by omega : p = 2 ∨ p = 3) with rfl|rfl
    · obtain ⟨K,c,hK,hc,he⟩ := const_on_cut W (lower (hA 0) hz)
      refine ⟨K,0,0,c • B 0,fun i => A i.succ,fun i => B i.succ,hK,by omega,
        R.zero_mem,R.zero_mem,R.smul_mem _ (hb _),fun i => ha _,fun i => hb _,
        isDegLe_const _ _,isDegLe_const _ _,fun i => on_mono hK (hA _),
        fun i => on_mono hK (hB _),fun x => ?_⟩
      simp [prodSum,Fin.sum_univ_succ,he x]
    · have he : q = 3 := by omega
      subst q
      refine ⟨W,A 0,B 0,0,fun i => A i.succ,fun i => B i.succ,le_rfl,by omega,ha _,hb _,
        R.zero_mem,fun i => ha _,fun i => hb _,lower (hA 0) hz,hB _,fun i => hA _,
        fun i => hB _,fun x => ?_⟩
      simp [prodSum,Fin.sum_univ_succ]
  obtain ⟨l,d,hm,hl,hr⟩ := pivot_coeff hp hpq hq a b hA hB h hz
  have hm' : onSpace W q (mix l d A B) := hm
  obtain ⟨K,hK,hd,hf⟩ : ∃ K : Submodule F E, K ≤ W ∧ dim W - dim K ≤ 6*(n+1) ∧
      onSpace K (q-1) (mix l d A B) := by
    cases q with
    | zero => omega
    | succ q => exact lift_cut (p:=q) (f:=mix l d A B) (W:=W) hm' hr
  refine ⟨K,mix l d A B,A 0,(∑ i, l i * d i) • A 0,twist l (A 0) A,twist d (A 0) B,
    hK,hd,mix_mem R _ _ ha hb,ha _,R.smul_mem _ (ha _),
    fun i => R.add_mem (ha _) (R.smul_mem _ (ha _)),
    fun i => R.add_mem (hb _) (R.smul_mem _ (ha _)),hf,on_mono hK (hA _),
    fun i => on_mono hK (isDegLe_add (hA i.succ) (isDegLe_smul (l i.succ) (hA 0))),
    fun i => on_mono hK (isDegLe_add (hB i.succ)
      (isDegLe_smul (d i.succ) (isDegLe_mono hpq (hA 0)))),
    fun x => pivot_identity l d hl A B x.val⟩

omit [Module F E] [FiniteDimensional F E] in
private lemma deg_cancel {k : ℕ} {f g r : E → F} (hf : IsDegLe k f) (hg : IsDegLe k g)
    (he : ∀ x, f x = g x + r x) : IsDegLe k r := by
  have hh : r = g + f := by
    funext x; rw [Pi.add_apply, he,← add_assoc,zmod2_add_self,zero_add]
  rw [hh]; exact isDegLe_add hg hf

private lemma cascade_step {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (hq : q ≤ 3)
    (R : Submodule F (E → F)) (hR : ∀ f ∈ R, IsDegLe 3 f)
    (n : ℕ) (W : Submodule F E) (A B : Fin n → E → F)
    (ha : ∀ i, A i ∈ R) (hb : ∀ i, B i ∈ R)
    (hA : ∀ i, onSpace W p (A i)) (hB : ∀ i, onSpace W q (B i))
    (h : onSpace W (p+q-1) (prodSum A B)) :
    ∃ (K : Submodule F E) (r : E → F) (C D : Fin n → E → F),
      K ≤ W ∧ dim W - dim K ≤ 6*n^2 ∧ r ∈ R ∧
      (∀ i, C i ∈ R) ∧ (∀ i, D i ∈ R) ∧
      (∀ i, onSpace K (q-1) (C i)) ∧ (∀ i, onSpace K p (D i)) ∧
      ∀ x : K, prodSum A B x.val = r x.val + prodSum C D x.val := by
  induction n generalizing W with
  | zero =>
    exact ⟨W,0,Fin.elim0,Fin.elim0,le_rfl,by simp,R.zero_mem,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun _ => by simp [prodSum]⟩
  | succ n ih =>
    obtain ⟨K,f,g,r,C,D,hK,hd,hf,hg,hr,hc,he,hf',hg',hC,hD,heq⟩ :=
      pivot hp hpq hq R W A B ha hb hA hB h
    have ht : onSpace K (p+q-1) (prodSum C D) := by
      have hu : onSpace K (p+q-1) (fun x => f x * g x + r x) :=
        isDegLe_add (isDegLe_mono (show q-1+p ≤ p+q-1 by omega) (isDegLe_mul hf' hg'))
          (isDegLe_mono (by omega) (isDegLe_comp_add K.subtype (fun _ _ => rfl) (hR _ hr)))
      exact deg_cancel (on_mono hK h) hu heq
    obtain ⟨V,r',X,Y,hV,hvd,hr',hx,hy,hX,hY,hxy⟩ := ih K C D hc he hC hD ht
    refine ⟨V,r+r',Fin.cons f X,Fin.cons g Y,hV.trans hK,(by
        have hh : 6*(n+1)+6*n^2 ≤ 6*(n+1)^2 := by nlinarith
        omega),
      R.add_mem hr hr',Fin.cases hf hx,Fin.cases hg hy,Fin.cases (on_mono hV hf') hX,
      Fin.cases (on_mono hV hg') hY,fun x => ?_⟩
    have hh : prodSum A B x.val = _ := heq ⟨x.val,hV x.property⟩
    change prodSum A B x.val = f x.val * g x.val + r x.val + prodSum C D x.val at hh
    rw [hh,hxy x,Pi.add_apply]
    simp only [prodSum,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    ring

private lemma cascade_deg3 {n p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (hq : q ≤ 3)
    (R : Submodule F (E → F)) (hR : ∀ f ∈ R, IsDegLe 3 f)
    (W : Submodule F E) (A B : Fin n → E → F)
    (ha : ∀ i, A i ∈ R) (hb : ∀ i, B i ∈ R)
    (hA : ∀ i, onSpace W p (A i)) (hB : ∀ i, onSpace W q (B i))
    (h : onSpace W 3 (prodSum A B)) :
    ∃ (K : Submodule F E) (r : E → F) (C D : Fin n → E → F),
      K ≤ W ∧ dim W - dim K ≤ 6*n^2 ∧ r ∈ R ∧
      (∀ i, C i ∈ R) ∧ (∀ i, D i ∈ R) ∧
      (∀ i, onSpace K (q-1) (C i)) ∧ (∀ i, onSpace K p (D i)) ∧
      onSpace K 3 (prodSum C D) ∧
      ∀ x : K, prodSum A B x.val = r x.val + prodSum C D x.val := by
  obtain ⟨K,r,C,D,hK,hd,hr,hc,he,hC,hD,heq⟩ :=
    cascade_step hp hpq hq R hR n W A B ha hb hA hB
      (isDegLe_mono (by omega : 3 ≤ p+q-1) h)
  exact ⟨K,r,C,D,hK,hd,hr,hc,he,hC,hD,deg_cancel (on_mono hK h)
    (isDegLe_comp_add K.subtype (fun _ _ => rfl) (hR _ hr)) heq,heq⟩

/-- Eliminate one degree-three relation between arbitrary cubic products.
The earlier-wire space R is fixed before taking any cuts. -/
theorem chronological_cubic_sliceRank_peeling {n : ℕ}
    (R : Submodule F (E → F)) (hR : ∀ f ∈ R, IsDegLe 3 f)
    (A B : Fin n → E → F) (ha : ∀ i, A i ∈ R) (hb : ∀ i, B i ∈ R)
    (h : IsDegLe 3 (fun x => ∑ i, A i x * B i x)) :
    ∃ (K : Submodule F E) (r : E → F), dim E - dim K ≤ 18*n^2+n ∧ r ∈ R ∧
      ∀ x : K, ∑ i, A i x.val * B i x.val = r x.val := by
  let W : Submodule F E := ⊤
  have rest : ∀ f, IsDegLe 3 f → onSpace W 3 f :=
    fun f hf => isDegLe_comp_add W.subtype (fun _ _ => rfl) hf
  obtain ⟨U,r₁,A₁,B₁,_,d₁,hr₁,a₁,b₁,p₁,q₁,h₁,e₁⟩ :=
    cascade_deg3 (p:=3) (q:=3) (by decide) le_rfl le_rfl R hR W A B ha hb
      (fun i => rest _ (hR _ (ha i))) (fun i => rest _ (hR _ (hb i))) (rest _ h)
  obtain ⟨V,r₂,A₂,B₂,hV,d₂,hr₂,a₂,b₂,p₂,q₂,h₂,e₂⟩ :=
    cascade_deg3 (p:=2) (q:=3) le_rfl (by decide) le_rfl R hR U A₁ B₁ a₁ b₁ p₁ q₁ h₁
  obtain ⟨Z,r₃,A₃,B₃,hZ,d₃,hr₃,_,b₃,p₃,_,_,e₃⟩ :=
    cascade_deg3 (p:=2) (q:=2) le_rfl le_rfl (by decide) R hR V A₂ B₂ a₂ b₂ p₂ q₂ h₂
  choose L c hc using fun i => (isDegLe_one_iff_affine _).mp (p₃ i)
  let Y := ⨅ i, LinearMap.ker (L i)
  have d₄ := Track42.codim_iInf_ker_le L
  let K := Y.map Z.subtype
  have hd : dim K = dim Y := Submodule.finrank_map_subtype_eq Z Y
  have hw : dim W = dim E := finrank_top _ _
  refine ⟨K,r₁+(r₂+(r₃+∑ i, c i • B₃ i)),?_,
    R.add_mem hr₁ (R.add_mem hr₂ (R.add_mem hr₃ (R.sum_mem fun i _ => R.smul_mem _ (b₃ i)))),?_⟩
  · change dim Z - dim Y ≤ n at d₄; omega
  · rintro ⟨_,x,hx,rfl⟩
    let v : V := ⟨x.val,hZ x.property⟩
    let u : U := ⟨x.val,hV v.property⟩
    change prodSum A B u.val = r₁ u.val + (r₂ v.val + (r₃ x.val + (∑ i, c i • B₃ i) x.val))
    rw [e₁ u]
    change _ + prodSum A₁ B₁ v.val = _
    rw [e₂ v]
    change _ + (_ + prodSum A₂ B₂ x.val) = _
    rw [e₃ x,Finset.sum_apply]
    congr 3
    refine Finset.sum_congr rfl fun i _ => ?_
    have hx' : L i x = 0 := (Submodule.mem_iInf _).mp hx i
    have hh : A₃ i x.val = L i x + c i := hc i x
    rw [hh,hx',zero_add]; rfl

private def IsGoodWire44 {N m : ℕ} (P : MCProgram N m) (j : Fin (N + m)) : Prop :=
  if _ : j.1 < N then True else IsGoodDeg3Gate P ⟨j.1 - N, by omega⟩

private lemma isGoodWire44_deg3 {N m : ℕ} (P : MCProgram N m) (j : Fin (N + m))
    (hj : IsGoodWire44 P j) : IsDegLe 3 (P.wireZ2 j) := by
  dsimp only [IsGoodWire44] at hj; split_ifs at hj with h
  · rw [show P.wireZ2 j = coordLin ⟨j.1, h⟩ from funext fun x => mcProgram_input_wire_eq P ⟨j.1, h⟩ x]
    exact isDegLe_linear 3 (by omega) _
  · obtain ⟨_, _, _, h3, _, _⟩ := hj
    have hj_eq : j = ⟨N + (j.1 - N), by omega⟩ := Fin.ext (by dsimp only; omega)
    rwa [hj_eq]

def IsDeg3OrArbitraryCubicCubicProgram {N m : ℕ} (t : ℕ) (P : MCProgram N m) : Prop :=
  nonDeg3GateCount P ≤ t ∧
  ∃ (Lc Ld : ∀ g : Fin m, MCAffine (N + g.1)),
    (∀ g : Fin m, ¬ IsGoodDeg3Gate P g →
      (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + g.1, by omega⟩ x =
        (boolToZ2 (Lc g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Lc g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
        (boolToZ2 (Ld g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Ld g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      IsDegLe 3 (fun x => boolToZ2 (Lc g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Lc g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
      IsDegLe 3 (fun x => boolToZ2 (Ld g).const + ∑ j : Fin (N + g.1), boolToZ2 ((Ld g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x))

section Circuits

variable {N m t : ℕ}

private def wires (P : MCProgram N m) (c : F) (a : Fin (N+m) → F) :
    (Fin N → F) → F := fun x => c + ∑ i, a i * P.wireZ2 i x

private lemma wires_add (P : MCProgram N m) (c d : F) (a b : Fin (N+m) → F) :
    wires P (c+d) (a+b) = wires P c a + wires P d b := by
  ext x
  simp only [wires,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  ring

private def earlier (P : MCProgram N m) (k : ℕ) : Submodule F ((Fin N → F) → F) where
  carrier := {f | IsDegLe 3 f ∧ ∃ c a, (∀ i, a i ≠ 0 → i.val < k) ∧ f = wires P c a}
  zero_mem' := ⟨isDegLe_const _ _,0,0,by simp,by ext; simp [wires]⟩
  add_mem' := by
    rintro f g ⟨hf,c,a,ha,rfl⟩ ⟨hg,d,b,hb,rfl⟩
    refine ⟨isDegLe_add hf hg,c+d,a+b,fun i hi => ?_,(wires_add _ _ _ _ _).symm⟩
    by_cases h : a i = 0
    · exact hb i (by simpa [h] using hi)
    exact ha i h
  smul_mem' := by
    rintro l f ⟨hf,c,a,ha,rfl⟩
    rcases zmod2_eq_zero_or_one l with rfl|rfl
    · rw [zero_smul]
      exact ⟨isDegLe_const _ _,0,0,by simp,by ext; simp [wires]⟩
    rw [one_smul]; exact ⟨hf,c,a,ha,rfl⟩

private lemma affine_earlier (P : MCProgram N m) (g : Fin m) (L : MCAffine (N+g.val))
    {k : ℕ} (hk : N+g.val ≤ k)
    (hf : IsDegLe 3 (fun x => boolToZ2 L.const +
      ∑ j : Fin (N+g.val), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.val,by omega⟩ x)) :
    (fun x => boolToZ2 L.const +
      ∑ j : Fin (N+g.val), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.val,by omega⟩ x) ∈ earlier P k := by
  let a : Fin (N+m) → F := fun i =>
    if h : i.val < N+g.val then boolToZ2 (L.mask ⟨i.val,h⟩) else 0
  refine ⟨hf,boolToZ2 L.const,a,fun i hi => ?_,?_⟩
  · by_contra hh
    exact hi (by simp [a,show ¬ i.val < N+g.val by omega])
  · ext x
    unfold wires
    congr 1
    symm
    rw [← Finset.sum_subset (Finset.filter_subset
      (fun i : Fin (N+m) => i.val < N+g.val) Finset.univ) (fun i _ hi => by
        simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi; simp [a,hi])]
    exact Finset.sum_bij (fun i hi => ⟨i.val,(Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (fun j : Fin (N+g.val) => j.val) h))
      (fun j _ => ⟨⟨j.val,by omega⟩,by simp [j.isLt],Fin.ext rfl⟩)
      (fun i hi => by simp [a,(Finset.mem_filter.mp hi).2])

open Classical in
private def badWires (P : MCProgram N m) : Finset (Fin (N+m)) :=
  Finset.univ.filter fun i => ¬ IsGoodWire44 P i

private lemma bad_mem (P : MCProgram N m) (j : Fin (N+m)) :
    j ∈ badWires P ↔ ¬ IsGoodWire44 P j := by classical simp [badWires]

private lemma bad_count (P : MCProgram N m) : (badWires P).card = nonDeg3GateCount P := by
  classical
  symm
  unfold nonDeg3GateCount
  refine Finset.card_bij (fun g _ => (⟨N+g.val,by omega⟩ : Fin (N+m)))
    (fun g hg => ?_) (fun g _ h _ he => ?_) (fun i hi => ?_)
  · simpa [bad_mem,IsGoodWire44] using (Finset.mem_filter.mp hg).2
  · exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  · have hn := (bad_mem P i).mp hi
    have hge : ¬ i.val < N := fun h => hn (by simp [IsGoodWire44,h])
    refine ⟨⟨i.val-N,by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,Fin.ext (by dsimp; omega)⟩
    simpa [IsGoodWire44,hge] using hn

private lemma factor_bad (P : MCProgram N m) (h : IsDeg3OrArbitraryCubicCubicProgram t P)
    (k : ℕ) (i : Fin (N+m)) (hi : i ∈ badWires P) (hik : i.val ≤ k) :
    ∃ f ∈ earlier P k, ∃ g ∈ earlier P k, ∀ x, P.wireZ2 i x = f x * g x := by
  obtain ⟨_,L,D,hh⟩ := h
  have hn := (bad_mem P i).mp hi
  have hge : ¬ i.val < N := fun he => hn (by simp [IsGoodWire44,he])
  let j : Fin m := ⟨i.val-N,by omega⟩
  have hj : ¬ IsGoodDeg3Gate P j := by simpa [IsGoodWire44,hge,j] using hn
  have he : i = ⟨N+j.val,by omega⟩ := Fin.ext (by dsimp [j]; omega)
  obtain ⟨heq,hL,hD⟩ := hh j hj
  have hk : N+j.val ≤ k := by dsimp [j]; omega
  exact ⟨_,affine_earlier P j (L j) hk hL,_,affine_earlier P j (D j) hk hD,
    fun x => by rw [he]; exact heq x⟩

private def Relation (P : MCProgram N m) (j : Fin (N+m)) (a : Fin (N+m) → F) : Prop :=
  a j = 1 ∧ (∀ i, a i ≠ 0 → i ∈ badWires P ∧ i.val ≤ j.val) ∧ IsDegLe 3 (wires P 0 a)

private lemma one_relation (P : MCProgram N m) (h : IsDeg3OrArbitraryCubicCubicProgram t P)
    (j : Fin (N+m)) (a : Fin (N+m) → F) (ha : Relation P j a) :
    ∃ (K : Submodule F (Fin N → F)) (r : (Fin N → F) → F),
      dim (Fin N → F) - dim K ≤ 18*t^2+t ∧ r ∈ earlier P j.val ∧
      ∀ x : K, wires P 0 a x.val = r x.val := by
  classical
  let S := Finset.univ.filter fun i => a i ≠ 0
  have hS : S.card ≤ t := (Finset.card_le_card (show S ⊆ badWires P from
    fun i hi => (ha.2.1 i (Finset.mem_filter.mp hi).2).1)).trans ((bad_count P).le.trans h.1)
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
  choose A hA B hB he using fun i : Fin S.card =>
    let hh := ha.2.1 (e i).val (Finset.mem_filter.mp (e i).property).2
    factor_bad P h j.val (e i).val hh.1 hh.2
  have heq : wires P 0 a = (fun x => ∑ i, A i x * B i x) := by
    funext x
    unfold wires
    rw [zero_add, ← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by
      simp [S] at hi; rw [hi,zero_mul])]
    symm
    refine Finset.sum_bij (fun i _ => (e i).val) (fun i _ => (e i).property)
      (fun i _ k _ he => e.injective (Subtype.ext he))
      (fun i hi => ⟨e.symm ⟨i,hi⟩,Finset.mem_univ _,by simp⟩) (fun i _ => ?_)
    have hone := (zmod2_eq_zero_or_one (a (e i).val)).resolve_left
      (Finset.mem_filter.mp (e i).property).2
    rw [hone,one_mul,he i]
  obtain ⟨K,r,hK,hr,hh⟩ := chronological_cubic_sliceRank_peeling (earlier P j.val)
    (fun _ hx => hx.1) A B hA hB (heq ▸ ha.2.2)
  exact ⟨K,r,hK.trans (by nlinarith),hr,fun x => by rw [heq]; exact hh x⟩

private def Replace (P : MCProgram N m) (K : Submodule F (Fin N → F))
    (j : Fin (N+m)) : Prop :=
  (∃ a, Relation P j a) →
  ∃ (a : Fin (N+m) → F) (r : (Fin N → F) → F),
    Relation P j a ∧ r ∈ earlier P j.val ∧ ∀ x : K, wires P 0 a x.val = r x.val

private lemma uniform_relations (P : MCProgram N m) (h : IsDeg3OrArbitraryCubicCubicProgram t P)
    (S : Finset (Fin (N+m))) :
    ∃ K : Submodule F (Fin N → F), dim (Fin N → F) - dim K ≤ S.card*(18*t^2+t) ∧
      ∀ j ∈ S, Replace P K j := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨⊤,by simp,by simp⟩
  | insert j S hj ih =>
    obtain ⟨U,hU,hu⟩ := ih
    rw [Finset.card_insert_of_notMem hj,add_mul,one_mul]
    by_cases hex : ∃ a, Relation P j a
    · obtain ⟨a,ha⟩ := hex
      obtain ⟨V,r,hV,hr,he⟩ := one_relation P h j a ha
      refine ⟨U ⊓ V,(codim_inf U V).trans (Nat.add_le_add hU hV),fun k hk hk' => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact ⟨a,r,ha,hr,fun x => he ⟨x.val,x.property.2⟩⟩
      · obtain ⟨b,f,hb,hf,hg⟩ := hu k hk hk'
        exact ⟨b,f,hb,hf,fun x => hg ⟨x.val,x.property.1⟩⟩
    · refine ⟨U,by omega,fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact fun he => (hex he).elim
      exact hu _ hk

private lemma bad_relation (P : MCProgram N m) (c : F) (a : Fin (N+m) → F)
    (hd : IsDegLe 3 (wires P c a)) (j : Fin (N+m)) (hj : j ∈ badWires P) (hne : a j ≠ 0)
    (hmax : ∀ i ∈ badWires P, a i ≠ 0 → i.val ≤ j.val) : ∃ b, Relation P j b := by
  classical
  let b := fun i => if i ∈ badWires P then a i else 0
  have hh : IsDegLe 3 (wires P c (a+b)) := by
    refine isDegLe_add (isDegLe_const 3 c) (isDegLe_sum Finset.univ _ fun i _ => ?_)
    by_cases hi : i ∈ badWires P
    · simp only [Pi.add_apply,b,hi,↓reduceIte,zmod2_add_self,zero_mul]
      exact isDegLe_const _ _
    · exact isDegLe_smul _ (isGoodWire44_deg3 P i (of_not_not ((bad_mem _ _).not.mp hi)))
  refine ⟨b,by simp [b,hj,(zmod2_eq_zero_or_one _).resolve_left hne],fun i hi => ?_,?_⟩
  · simp [b] at hi
    exact ⟨hi.1,hmax i hi.1 hi.2⟩
  · have he := isDegLe_add hd hh
    rw [← wires_add,← add_assoc a,mod2_add_self a,zero_add,zmod2_add_self] at he
    exact he

private lemma eliminate (P : MCProgram N m) (K : Submodule F (Fin N → F))
    (hh : ∀ j ∈ badWires P, Replace P K j)
    (idx : ℕ) (_hi : idx ≤ N+m) (c : F) (a : Fin (N+m) → F)
    (hs : ∀ i, a i ≠ 0 → i.val < idx) (hd : IsDegLe 3 (wires P c a)) :
    ∃ d b, (∀ i, b i ≠ 0 → i.val < idx ∧ IsGoodWire44 P i) ∧
      ∀ x : K, wires P c a x.val = wires P d b x.val := by
  classical
  suffices ∀ k : ℕ, ∀ c a, (∀ i, a i ≠ 0 → i.val < idx) →
      IsDegLe 3 (wires P c a) → (∀ i ∈ badWires P, a i ≠ 0 → i.val < k) →
      ∃ d b, (∀ i, b i ≠ 0 → i.val < idx ∧ IsGoodWire44 P i) ∧
        ∀ x : K, wires P c a x.val = wires P d b x.val from this idx c a hs hd (fun i _ => hs i)
  intro k
  induction k with
  | zero =>
    intro c a hs _ hm
    exact ⟨c,a,fun i hi => ⟨hs _ hi,by
      by_contra h; exact Nat.not_lt_zero _ (hm i ((bad_mem _ _).mpr h) hi)⟩,fun _ => rfl⟩
  | succ k ih =>
    intro c a hs hd hm
    by_cases hx : ∃ j ∈ badWires P, a j ≠ 0 ∧ j.val = k
    · obtain ⟨j,hj,hne,rfl⟩ := hx
      obtain ⟨b,r,hb,⟨hr,d,l,hl,rfl⟩,he⟩ := hh j hj
        (bad_relation P c a hd j hj hne (fun i hi hn => Nat.le_of_lt_succ (hm i hi hn)))
      have hj' := hs j hne
      have hbound : ∀ i, (a+b+l) i ≠ 0 → a i ≠ 0 ∨ b i ≠ 0 ∨ l i ≠ 0 := by
        intro i hi; by_contra! h; exact hi (by simp [h.1,h.2.1,h.2.2])
      refine ih (c+0+d) (a+b+l) (fun i hi => ?_) ?_ (fun i hi hn => ?_) |>.imp
        (fun d' hd' => ?_)
      · rcases hbound i hi with ho|ho|ho
        · exact hs i ho
        · exact lt_of_le_of_lt (hb.2.1 i ho).2 hj'
        · exact lt_trans (hl _ ho) hj'
      · rw [wires_add,wires_add]; exact isDegLe_add (isDegLe_add hd hb.2.2) hr
      · have hij : i ≠ j := by
          rintro rfl
          have h0 : l i = 0 := by by_contra h; exact lt_irrefl _ (hl i h)
          exact hn (by simp [h0,hb.1,(zmod2_eq_zero_or_one _).resolve_left hne,zmod2_add_self])
        rcases hbound i hn with ho|ho|ho
        · exact lt_of_le_of_ne (Nat.le_of_lt_succ (hm i hi ho)) (fun h => hij (Fin.ext h))
        · exact lt_of_le_of_ne (hb.2.1 i ho).2 (fun h => hij (Fin.ext h))
        · exact hl i ho
      · obtain ⟨l',hl',he'⟩ := hd'
        refine ⟨l',hl',fun x => ?_⟩
        rw [← he' x,wires_add,wires_add,Pi.add_apply,Pi.add_apply,he x,add_assoc,zmod2_add_self,add_zero]
    · exact ih c a hs hd (fun i hi hn =>
        lt_of_le_of_ne (Nat.le_of_lt_succ (hm i hi hn)) (fun he => hx ⟨i,hi,hn,he⟩))

theorem unstructured_deg6_cubic_cubic_collapse_to_deg3 {N m t₆ : ℕ}
    (P : MCProgram N m) (hhyb : IsDeg3OrArbitraryCubicCubicProgram t₆ P) :
    ∃ (W₂ : Submodule (ZMod 2) (Fin N → ZMod 2)) (P' : MCProgram N m),
      N - finrank (ZMod 2) W₂ ≤ unstructuredDeg6CutBudget t₆ ∧
      (∀ i : Fin (N + m), IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1)) ∧
      (∀ i : Fin (N + m), (∀ x : W₂, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W₂, P'.wireZ2 i x.1 = 0)) ∧
      degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2 ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun x : Fin N → ZMod 2 => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : W₂, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 = c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) := by
  classical
  obtain ⟨W₂,hW₂,hrep⟩ := uniform_relations P hhyb (badWires P)
  have hW₂_tot : N - dim W₂ ≤ unstructuredDeg6CutBudget t₆ := by
    rw [Module.finrank_fin_fun,bad_count] at hW₂
    exact hW₂.trans ((Nat.mul_le_mul_right _ hhyb.1).trans (by
      unfold unstructuredDeg6CutBudget; exact le_of_eq (by ring)))
  have hchron_elim := eliminate P W₂ hrep
  unfold wires at hchron_elim
  -- Rebuild the good gates and compare quotient dimensions as in Track 42.
  have hgate_rebuild : ∀ (g : ℕ) (hg : g < m), ∃ gate' : MCGate N g,
      (IsGoodDeg3Gate P ⟨g, hg⟩ →
        (∀ j : Fin (N + g), gate'.lhs.mask j = true → IsGoodWire44 P ⟨j.1, by omega⟩) ∧
        (∀ j : Fin (N + g), gate'.rhs.mask j = true → IsGoodWire44 P ⟨j.1, by omega⟩) ∧
        ∀ x : W₂, P.wireZ2 ⟨N + g, by omega⟩ x.1 =
          (boolToZ2 gate'.lhs.const + ∑ j : Fin (N + g), boolToZ2 (gate'.lhs.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
          (boolToZ2 gate'.rhs.const + ∑ j : Fin (N + g), boolToZ2 (gate'.rhs.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
      (¬ IsGoodDeg3Gate P ⟨g, hg⟩ → gate' = ⟨⟨false, fun _ => false⟩, ⟨false, fun _ => false⟩⟩) := fun g hg => by
    by_cases hgd : IsGoodDeg3Gate P ⟨g, hg⟩
    · have ⟨L₁, L₂, hgt, _, hu3, hv3⟩ := hgd
      have elimAff : ∀ (L : MCAffine (N + g)),
          IsDegLe 3 (fun x : Fin N → ZMod 2 => boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) →
          ∃ L' : MCAffine (N + g), (∀ j : Fin (N + g), L'.mask j = true → IsGoodWire44 P ⟨j.1, by omega⟩) ∧
            ∀ x : W₂, boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 =
              boolToZ2 L'.const + ∑ j : Fin (N + g), boolToZ2 (L'.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 := fun L hL3 => by
        let αL : Fin (N + m) → ZMod 2 := fun j => if h : j.1 < N + g then boolToZ2 (L.mask ⟨j.1, h⟩) else 0
        have hL_eq : ∀ x : Fin N → ZMod 2, boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x =
            boolToZ2 L.const + ∑ j, αL j * P.wireZ2 j x := fun x => by
          congr 1; symm
          calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + g), αL j * P.wireZ2 j x := by
                symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [αL, hj]
            _ = _ := Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)
                (fun j hj => by simp [αL, (Finset.mem_filter.mp hj).2])
        obtain ⟨c', β', hβs, hβeq⟩ := hchron_elim (N + g) (by omega) (boolToZ2 L.const) αL
          (fun j hj => by by_contra hge; exact hj (by simp [αL, hge]))
          (by rw [show (fun x => boolToZ2 L.const + ∑ j, αL j * P.wireZ2 j x) =
              (fun x => boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1,by omega⟩ x)
              from funext fun x => (hL_eq x).symm]; exact hL3)
        refine ⟨⟨z2ToBool c', fun j => z2ToBool (β' ⟨j.1, by omega⟩)⟩,
          fun j hj => (hβs ⟨j.1, by omega⟩ (fun h0 => by simp [h0, z2ToBool] at hj)).2, fun x => ?_⟩
        rw [hL_eq x.1, hβeq x, boolToZ2_z2ToBool]; congr 1
        calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + g), β' j * P.wireZ2 j x.1 := by
              symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                rw [show β' j = 0 by by_contra hne; exact hj (hβs j hne).1, zero_mul]
          _ = _ := Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)
              (fun _ _ => by simp [boolToZ2_z2ToBool])
      obtain ⟨L₁', h1m, h1e⟩ := elimAff L₁ hu3; obtain ⟨L₂', h2m, h2e⟩ := elimAff L₂ hv3
      exact ⟨⟨L₁', L₂'⟩, fun _ => ⟨h1m, h2m, fun x => by rw [hgt x.1, h1e x, h2e x]⟩, fun h => absurd hgd h⟩
    · exact ⟨⟨⟨false, fun _ => false⟩, ⟨false, fun _ => false⟩⟩, fun h => absurd h hgd, fun _ => rfl⟩
  choose gates' hg_good hg_bad using hgate_rebuild
  let P' : MCProgram N m := mkMCProgram m gates'
  have hP'_wires : ∀ (idx : ℕ) (hidx : idx < N + m) (x : W₂),
      (IsGoodWire44 P ⟨idx, hidx⟩ → P'.wireZ2 ⟨idx, hidx⟩ x.1 = P.wireZ2 ⟨idx, hidx⟩ x.1) ∧
      (¬ IsGoodWire44 P ⟨idx, hidx⟩ → P'.wireZ2 ⟨idx, hidx⟩ x.1 = 0) := by
    intro idx; induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hidx x; by_cases hin : idx < N
      · exact ⟨fun _ => by rw [mcProgram_input_wire_eq P' ⟨idx, hin⟩ x.1, mcProgram_input_wire_eq P ⟨idx, hin⟩ x.1],
          fun h => absurd (by simp [IsGoodWire44, hin]) h⟩
      · let g : ℕ := idx - N; have hg : g < m := by omega
        have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g, by omega⟩ := Fin.ext (by dsimp only [g]; omega)
        rw [hidx_eq, show IsGoodWire44 P ⟨N + g, by omega⟩ ↔ IsGoodDeg3Gate P ⟨g, hg⟩ by simp [IsGoodWire44]]
        constructor
        · intro hgd; obtain ⟨h1m, h2m, hgt⟩ := hg_good g hg hgd
          rw [mkMCProgram_gate_wire_eq m gates' g hg x.1, hgt x]
          congr 1 <;> (congr 1; refine Finset.sum_congr rfl fun j _ => ?_)
          · cases hm : (gates' g hg).lhs.mask j; · simp [boolToZ2]
            · rw [(ih j.1 (by omega) (by omega) x).1 (h1m j hm)]
          · cases hm : (gates' g hg).rhs.mask j; · simp [boolToZ2]
            · rw [(ih j.1 (by omega) (by omega) x).1 (h2m j hm)]
        · intro hbad; rw [mkMCProgram_gate_wire_eq m gates' g hg x.1, hg_bad g hg hbad]; simp [boolToZ2]
  have hP'_eq0 : ∀ i, (∀ x : W₂, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W₂, P'.wireZ2 i x.1 = 0) := fun i =>
    if h : IsGoodWire44 P i then Or.inl fun x => (hP'_wires i.1 i.isLt x).1 h
    else Or.inr fun x => (hP'_wires i.1 i.isLt x).2 h
  have hP'_deg3 : ∀ i, IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1) := fun i => by
    by_cases h : IsGoodWire44 P i
    · rw [show (fun x : W₂ => P'.wireZ2 i x.1) = fun x => P.wireZ2 i x.1 from funext fun x => (hP'_wires i.1 i.isLt x).1 h]
      exact isDegLe_comp_add (fun x : W₂ => x.1) (fun _ _ => rfl) (isGoodWire44_deg3 P i h)
    · rw [show (fun x : W₂ => P'.wireZ2 i x.1) = fun _ => 0 from funext fun x => (hP'_wires i.1 i.isLt x).2 h]
      exact isDegLe_const 3 0
  have hdim_le : degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2 := by
    let res : ((⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) → ZMod 2) →ₗ[ZMod 2] (W₂ → ZMod 2) :=
      { toFun := fun f x => f ⟨x.1, trivial⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let qMap := Submodule.mapQ (degLeSubmodule (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) 2) (degLeSubmodule W₂ 2) res
      (fun f hf => isDegLe_comp_add (fun x : W₂ => (⟨x.1, trivial⟩ : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)))) (fun _ _ => rfl) hf)
    have hle : Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) => (degLeSubmodule W₂ 2).mkQ (fun x : W₂ => P'.wireZ2 i x.1)) ≤
        Submodule.map qMap (Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) =>
          (degLeSubmodule (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) 2).mkQ (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => P.wireZ2 i x.1))) := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨i, rfl⟩
      dsimp only
      rcases hP'_eq0 i with heq | hzero
      · exact ⟨_, Submodule.subset_span ⟨i, rfl⟩, congrArg (degLeSubmodule W₂ 2).mkQ (funext fun x => (heq x).symm)⟩
      · rw [show (fun x : W₂ => P'.wireZ2 i x.1) = 0 from funext hzero, map_zero]; exact Submodule.zero_mem _
    exact le_trans (Submodule.finrank_mono hle) (Submodule.finrank_map_le qMap _)
  refine ⟨W₂, P', hW₂_tot, hP'_deg3, hP'_eq0, hdim_le, fun c₀ α h3 => ?_⟩
  obtain ⟨c', β, hβs, hβeq⟩ := hchron_elim (N + m) (le_refl _) c₀ α (fun j _ => j.isLt)
    h3
  exact ⟨c', β, fun x => by
    rw [hβeq x]; congr 1; exact Finset.sum_congr rfl fun j _ => by
      by_cases hβj : β j = 0; · simp [hβj]
      · rw [(hP'_wires j.1 j.isLt x).1 (hβs j hβj).2]⟩

theorem track44_unstructured_deg6_mm {n t₆ : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (hhyb : IsDeg3OrArbitraryCubicCubicProgram t₆ C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + (unstructuredDeg6CutBudget t₆))) ≤
      3150 * C.mcSize := by
  obtain ⟨W₁, P', hW₁_codim, hP'_deg3, _, hP'_dim, helim⟩ :=
    unstructured_deg6_cubic_cubic_collapse_to_deg3 C.program hhyb
  obtain ⟨W₂, hW₂_le, hW₂_codim, G, H, hspan⟩ :=
    deg3_non_erasure_one_cut_peeling P' (degQuotDimOn P' 2 W₁) W₁ rfl hP'_deg3
  have hW₂_tot : n * n + n * n - finrank (ZMod 2) W₂ ≤
      degQuotDim C.program 2 + (unstructuredDeg6CutBudget t₆) := by
    have h1 : finrank (ZMod 2) W₁ ≤ n * n + n * n := by have := Submodule.finrank_le W₁; rwa [Module.finrank_fin_fun] at this
    have h2 : finrank (ZMod 2) W₂ ≤ finrank (ZMod 2) W₁ := Submodule.finrank_mono hW₂_le; omega
  refine separable_polarForm_outputs_on_subspace_tensor_rank_le W₂ hW₂_tot G H fun i j => ?_
  have hout_eq : ∀ x : Fin (n * n + n * n) → ZMod 2,
      (((packMatPair n).symm x).1 * ((packMatPair n).symm x).2) i j =
        boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + n * n + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x := fun x => by
    have h1 := boolToZ2_f2MM_packMatPair ((packMatPair n).symm x).1 ((packMatPair n).symm x).2 i j
    rw [LinearEquiv.apply_symm_apply] at h1
    rw [← h1, ← congrFun (hcomp (fun k => z2ToBool (x k))) (matIdx i j)]
    change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (x k)))) = _
    simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]
  obtain ⟨c', β, hβ_W₁⟩ := helim _ _ (f2MM_output_isDegLe3 C hcomp i j); choose wcoeff hwcoeff using hspan
  refine ⟨fun r => ∑ w, β w * wcoeff w r, fun x y => ?_⟩
  rw [show (fun z : W₂ => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) i j) =
        (fun _ : W₂ => c') + (fun z : W₂ => ∑ w, β w * P'.wireZ2 w z.1) from
        funext fun z => by rw [hout_eq z.1]; exact hβ_W₁ ⟨z.1, hW₂_le z.2⟩,
      polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
  calc ∑ w, polarForm (fun z : W₂ => β w * P'.wireZ2 w z.1) x y
      = ∑ w, β w * ∑ r : Fin (3150 * C.mcSize), wcoeff w r * (G r x * H r y) :=
          Finset.sum_congr rfl fun w _ => by rw [polarForm_smul_fn, hwcoeff w x y]
    _ = _ := by simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

theorem track44_unstructured_deg6_matsq_quarter_nsq {n t₆ : ℕ}
    (C : MCCircuit (n * n) (n * n)) (hcomp : C.computes (f2MatSq n))
    (hhyb : IsDeg3OrArbitraryCubicCubicProgram t₆ C.program) :
    f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2 + (unstructuredDeg6CutBudget t₆))) ≤
      3150 * C.mcSize := by
  obtain ⟨W₁, P', hW₁_codim, hP'_deg3, _, hP'_dim, helim⟩ :=
    unstructured_deg6_cubic_cubic_collapse_to_deg3 C.program hhyb
  obtain ⟨W₂, hW₂_le, hW₂_codim, G, H, hspan⟩ :=
    deg3_non_erasure_one_cut_peeling P' (degQuotDimOn P' 2 W₁) W₁ rfl hP'_deg3
  have hW₂_tot : n * n - finrank (ZMod 2) W₂ ≤
      degQuotDim C.program 2 + (unstructuredDeg6CutBudget t₆) := by
    have h1 : finrank (ZMod 2) W₁ ≤ n * n := by have := Submodule.finrank_le W₁; rwa [Module.finrank_fin_fun] at this
    have h2 : finrank (ZMod 2) W₂ ≤ finrank (ZMod 2) W₁ := Submodule.finrank_mono hW₂_le; omega
  refine separable_polarForm_matsq_outputs_tensor_rank_le W₂ hW₂_tot G H (fun i j => ?_)
    (fun U hU => offdiag_diagonal_extraction_beyond_nsq U hU)
  have hout_eq : ∀ x : Fin (n * n) → ZMod 2,
      boolToZ2 (f2MatSq n (fun k => z2ToBool (x k)) (matIdx i j)) =
        boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x := fun x => by
    rw [← congrFun (hcomp (fun k => z2ToBool (x k))) (matIdx i j)]
    change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (x k)))) = _
    simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]
  obtain ⟨c', β, hβ_W₁⟩ := helim _ _ (f2MatSq_output_isDegLe3 C hcomp i j); choose wcoeff hwcoeff using hspan
  refine ⟨fun r => ∑ w, β w * wcoeff w r, fun x y => ?_⟩
  rw [show (fun z : W₂ => boolToZ2 (f2MatSq n (fun k => z2ToBool (z.1 k)) (matIdx i j))) =
        (fun _ : W₂ => c') + (fun z : W₂ => ∑ w, β w * P'.wireZ2 w z.1) from
        funext fun z => by rw [hout_eq z.1]; exact hβ_W₁ ⟨z.1, hW₂_le z.2⟩,
      polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
  calc ∑ w, polarForm (fun z : W₂ => β w * P'.wireZ2 w z.1) x y
      = ∑ w, β w * ∑ r : Fin (3150 * C.mcSize), wcoeff w r * (G r x * H r y) :=
          Finset.sum_congr rfl fun w _ => by rw [polarForm_smul_fn, hwcoeff w x y]
    _ = _ := by simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

end Circuits
end
end RhoFloor.Frontier.Track44
