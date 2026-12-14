module

public import RhoFloor.Frontier.Track42
public import Mathlib.LinearAlgebra.Alternating.Curry

/-! # Track 44. Exterior slices, contractions and the seven-dimensional sharp example -/

@[expose] public section

namespace RhoFloor.Frontier.Track44

open scoped BigOperators Matrix
open Module Submodule AlternatingMap
open RhoFloor.Frontier.Track23 RhoFloor.Frontier.Track30 RhoFloor.Frontier.Track35
open RhoFloor.Frontier.Track36 RhoFloor.Frontier.Track39 RhoFloor.Frontier.Track42

noncomputable section

local notation "F" => ZMod 2
local notation "dim" => Module.finrank F
variable {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- A decomposition with exactly r slots. Zero summands are allowed. -/
def HasSliceRankLe {m : ℕ} (τ : AltFormOn E (1 + m)) (r : ℕ) : Prop :=
  ∃ (q : Fin r → E →ₗ[F] F) (ω : Fin r → AltFormOn E m),
    τ = ∑ j, wedgeAlt (linToAlt1 (q j)) (ω j)

def HasKillCodimLe {k : ℕ} (τ : AltFormOn E k) (r : ℕ) : Prop :=
  ∃ W : Submodule F E, dim E - dim W ≤ r ∧ τ.compLinearMap W.subtype = 0

def minKillCodim {k : ℕ} (τ : AltFormOn E k) : ℕ :=
  sInf {r | HasKillCodimLe τ r}

def sliceRank {k : ℕ} (τ : AltFormOn E k) : ℕ := minKillCodim τ

lemma cut_basis (W : Submodule F E) {r : ℕ} (hr : dim E - dim W ≤ r) :
    ∃ q : Fin r → E →ₗ[F] F, (⨅ i, LinearMap.ker (q i)) = W := by
  classical
  let n := dim (E ⧸ W)
  have hn : n ≤ r := by
    have := W.finrank_quotient_add_finrank
    dsimp [n]; omega
  let b := Module.finBasis F (E ⧸ W)
  let q : Fin r → E →ₗ[F] F := fun i =>
    if h : i.val < n then (b.coord ⟨i.val,h⟩).comp W.mkQ else 0
  refine ⟨q, ?_⟩
  ext x
  rw [Submodule.mem_iInf]
  constructor
  · intro hx
    have he : W.mkQ x = 0 := by
      apply b.repr.injective
      ext i
      have hi : q ⟨i.val, lt_of_lt_of_le i.isLt hn⟩ x = 0 := hx _
      simpa [q, show i.val < n from i.isLt] using hi
    exact (Submodule.Quotient.mk_eq_zero W).mp he
  · intro hx i
    have he : W.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hx
    rw [LinearMap.mem_ker]
    dsimp [q]; split <;> simp [he]

theorem hasSliceRankLe_iff_hasKillCodimLe {m r : ℕ} (τ : AltFormOn E (1 + m)) :
    HasSliceRankLe τ r ↔ HasKillCodimLe τ r := by
  constructor
  · rintro ⟨q, ω, rfl⟩
    let W := ⨅ j, LinearMap.ker (q j)
    refine ⟨W, Track42.codim_iInf_ker_le q, ?_⟩
    ext v
    change (∑ j, wedgeAlt (linToAlt1 (q j)) (ω j)) (W.subtype ∘ v) = 0
    rw [altFormOn_sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [wedgeAlt_linToAlt1_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [show q j ((W.subtype ∘ v) i) = 0 from (Submodule.mem_iInf _).mp (v i).2 j, zero_mul]
  · rintro ⟨W,hW,h⟩
    obtain ⟨q,rfl⟩ := cut_basis W hW
    exact ⟨q, exists_sum_wedge1_of_restrict_iInf_ker_zero r q τ h⟩

theorem sliceRank_eq_minKillCodim {m : ℕ} (τ : AltFormOn E (1 + m)) :
    sInf {r | HasSliceRankLe τ r} = minKillCodim τ := by
  simp only [minKillCodim, hasSliceRankLe_iff_hasKillCodimLe]

omit [FiniteDimensional F E] in
lemma zero_cut {k : ℕ} (hk : 0 < k) (τ : AltFormOn E k) :
    τ.compLinearMap (⊥ : Submodule F E).subtype = 0 := by
  ext v
  exact τ.map_coord_zero ⟨0,hk⟩ (show ((⊥ : Submodule F E).subtype ∘ v) ⟨0,hk⟩ = 0 from
    (v ⟨0,hk⟩).property)

omit [FiniteDimensional F E] in
theorem sliceRank_spec {k : ℕ} (hk : 0 < k) (τ : AltFormOn E k) :
    HasKillCodimLe τ (sliceRank τ) :=
  Nat.sInf_mem (s := {r | HasKillCodimLe τ r})
    ⟨dim E, ⊥, Nat.sub_le _ _, zero_cut hk τ⟩

omit [FiniteDimensional F E] in
lemma sliceRank_le {k r : ℕ} {τ : AltFormOn E k} (h : HasKillCodimLe τ r) :
    sliceRank τ ≤ r := Nat.sInf_le (s := {r | HasKillCodimLe τ r}) h

omit [FiniteDimensional F E] in
lemma sliceRank_zero (k : ℕ) : sliceRank (0 : AltFormOn E k) = 0 :=
  Nat.eq_zero_of_le_zero (sliceRank_le ⟨⊤, by simp, rfl⟩)

lemma codim_inf (U V : Submodule F E) :
    dim E - dim ↥(U ⊓ V) ≤ (dim E - dim U) + (dim E - dim V) := by
  have := Submodule.finrank_sup_add_finrank_inf_eq U V
  have := Submodule.finrank_le (U ⊔ V)
  omega

omit [FiniteDimensional F E] in
lemma vanish_mono {k : ℕ} {U V : Submodule F E} (h : U ≤ V) {τ : AltFormOn E k}
    (hz : τ.compLinearMap V.subtype = 0) : τ.compLinearMap U.subtype = 0 := by
  ext x
  exact congrArg (fun f : AltFormOn V k => f (Submodule.inclusion h ∘ x)) hz

lemma sliceRank_add {k : ℕ} (hk : 0 < k) (u v : AltFormOn E k) :
    sliceRank (u + v) ≤ sliceRank u + sliceRank v := by
  obtain ⟨U,hU,hu⟩ := sliceRank_spec hk u
  obtain ⟨V,hV,hv⟩ := sliceRank_spec hk v
  refine sliceRank_le ⟨U ⊓ V, (codim_inf U V).trans (Nat.add_le_add hU hV), ?_⟩
  change u.compLinearMap (U ⊓ V).subtype + v.compLinearMap (U ⊓ V).subtype = 0
  rw [vanish_mono inf_le_left hu, vanish_mono inf_le_right hv, add_zero]

omit [FiniteDimensional F E] in
lemma sliceRank_smul {k : ℕ} (a : F) (τ : AltFormOn E k) :
    sliceRank (a • τ) ≤ sliceRank τ := by
  rcases zmod2_eq_zero_or_one a with rfl|rfl <;> simp [sliceRank_zero]

omit [FiniteDimensional F E] in
theorem sliceRank_le_codim_add_restrict {k : ℕ} (hk : 0 < k) (τ : AltFormOn E k)
    (U : Submodule F E) :
    sliceRank τ ≤ dim E - dim U + sliceRank (τ.compLinearMap U.subtype) := by
  obtain ⟨V,hV,h⟩ := sliceRank_spec hk (τ.compLinearMap U.subtype)
  refine sliceRank_le ⟨V.map U.subtype, ?_, ?_⟩
  · rw [Submodule.finrank_map_subtype_eq]
    omega
  · ext v
    choose f hf he using fun i => (Submodule.mem_map.mp (v i).property)
    have hv := congrArg (fun a : AltFormOn V k => a fun i => ⟨f i,hf i⟩) h
    change τ (fun i => U.subtype (f i)) = 0 at hv
    simp_rw [he] at hv
    exact hv

lemma sliceRank_pull {k : ℕ} (hk : 0 < k) {D : Type*} [AddCommGroup D] [Module F D]
    [FiniteDimensional F D] (τ : AltFormOn E k) (f : D →ₗ[F] E) :
    sliceRank (τ.compLinearMap f) ≤ sliceRank τ := by
  obtain ⟨U,hU,h⟩ := sliceRank_spec hk τ
  let g := U.mkQ.comp f
  have hg : ∀ x : LinearMap.ker g, f x.val ∈ U := fun x =>
    (Submodule.Quotient.mk_eq_zero U).mp x.property
  refine sliceRank_le ⟨LinearMap.ker g, ?_, ?_⟩
  · have := U.finrank_quotient_add_finrank
    have := LinearMap.finrank_range_add_finrank_ker g
    have := Submodule.finrank_le (LinearMap.range g)
    omega
  · ext v
    exact congrArg (fun a : AltFormOn U k => a fun i => ⟨f (v i).val,hg _⟩) h

omit [FiniteDimensional F E] in
theorem sliceRank_le_codim_radical {k : ℕ} (τ : AltFormOn E (k+1)) :
    sliceRank τ ≤ dim E - dim (LinearMap.ker τ.curryLeft) := by
  let K := LinearMap.ker τ.curryLeft
  refine sliceRank_le ⟨K, le_rfl, ?_⟩
  ext v
  have h : τ.curryLeft (K.subtype (v 0)) = 0 := (v 0).property
  have hv := congrArg (fun a : AltFormOn E k => a fun i => K.subtype (v i.succ)) h
  rw [AlternatingMap.curryLeft_apply_apply] at hv
  change τ (K.subtype ∘ v) = 0
  convert hv using 2
  exact (Fin.cons_self_tail (K.subtype ∘ v)).symm

/- Exterior differentiation via the top homogeneous part of a Boolean derivative.
   The last product in the finite-difference rule has degree two lower. -/

omit [Module F E] [FiniteDimensional F E] in
private lemma iter_front {k : ℕ} (x : E) (w : Fin k → E) (f : E → F) :
    f2DerivIter (Matrix.vecCons x w) f = f2DerivIter w (f2Deriv x f) := by
  have hm : ∀ {n : ℕ} (v : Fin n → E), f2Deriv x (f2DerivIter v f) =
      f2DerivIter v (f2Deriv x f) := by
    intro n v
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [f2DerivIter]
      rw [f2Deriv_comm, ih]
  exact hm w

omit [FiniteDimensional F E] in
private lemma deriv_top {k : ℕ} {f : E → F} (hf : IsDegLe (k+1) f) (x : E) :
    topFormOn k _ (isDegLe_deriv hf x) = (topFormOn _ _ hf).curryLeft x := by
  ext v
  simp only [curryLeft_apply_apply, topFormOn_apply, iter_front]

lemma wedge_deriv {p q : ℕ} (A : AltFormOn E (p+1)) (B : AltFormOn E (q+1))
    (x : E) (w : Fin (p+1+q) → E) :
    wedgeAlt A B (Matrix.vecCons x w) =
      wedgeAlt (A.curryLeft x) B (w ∘ finCongr (by omega)) +
      wedgeAlt A (B.curryLeft x) w := by
  obtain ⟨f,hf,rfl⟩ := exists_isDegLe_with_topFormOn _ A
  obtain ⟨g,hg,rfl⟩ := exists_isDegLe_with_topFormOn _ B
  have h₁ := isDegLe_deriv hf x
  have h₂ := isDegLe_deriv hg x
  have hp : f2Deriv x (fun z => f z * g z) =
      ((fun z => f2Deriv x f z * g z) + (fun z => f z * f2Deriv x g z)) +
      (fun z => f2Deriv x f z * f2Deriv x g z) := funext (f2Deriv_mul_symm x f g)
  rw [← f2DerivIter_mul_eq_wedgeAlt hf hg _ 0, iter_front, hp, f2DerivIter_add,
    f2DerivIter_add, Pi.add_apply, Pi.add_apply,
    f2DerivIter_eq_zero_of_isDegLe_lt (isDegLe_mul h₁ h₂) (show p+q < p+1+q by omega), add_zero,
    ← deriv_top, ← deriv_top, ← f2DerivIter_mul_eq_wedgeAlt h₁ hg _ 0,
    ← f2DerivIter_mul_eq_wedgeAlt hf h₂ _ 0, f2DerivIter_comp_equiv]

lemma wedge_const {q : ℕ} (A : AltFormOn E 0) (B : AltFormOn E q) (w : Fin q → E) :
    wedgeAlt A B (w ∘ finCongr (Nat.zero_add q)) = A Fin.elim0 * B w := by
  obtain ⟨g,hg,rfl⟩ := exists_isDegLe_with_topFormOn _ B
  have hc := isDegLe_const (E := E) 0 (A Fin.elim0)
  have h : A = topFormOn 0 _ hc := by
    ext v; rw [Subsingleton.elim v Fin.elim0]; rfl
  conv_lhs => rw [h]
  rw [← f2DerivIter_mul_eq_wedgeAlt hc hg _ 0, f2DerivIter_comp_equiv,
    f2DerivIter_const_mul]
  rfl

omit [FiniteDimensional F E] in
lemma form2_ext (A : AltFormOn E 2) : alt2ToAltForm (altFormToAlt2 A) = A := by
  ext v
  exact congrArg A (show ![v 0,v 1] = v by funext i; fin_cases i <;> rfl)

omit [FiniteDimensional F E] in
lemma form3_ext {A B : AltFormOn E 3}
    (h : ∀ x y z, A ![x,y,z] = B ![x,y,z]) : A = B := by
  ext v
  rw [show v = ![v 0,v 1,v 2] by funext i; fin_cases i <;> rfl]
  exact h _ _ _

omit [FiniteDimensional F E] in
private lemma wedge_kill_left {p q : ℕ} (A : AltFormOn E p) (B : AltFormOn E q)
    (w : Fin (p+q) → E) (h : ∀ f : Fin p → Fin (p+q), A (w ∘ f) = 0) :
    wedgeAlt A B w = 0 := by
  rw [wedgeAlt_apply]
  exact Finset.sum_eq_zero fun S _ => mul_eq_zero_of_left (h _) _

lemma cut23_eval (A : AltFormOn E 2) (B : AltFormOn E 3) (x y : E) (w : Fin 3 → E)
    (ha : ∀ i, A ![x,w i] = 0) (hb : ∀ i, A ![y,w i] = 0)
    (hc : ∀ i, B ![x,y,w i] = 0) :
    wedgeAlt A B (Matrix.vecCons x (Matrix.vecCons y w)) = A ![x,y] * B w := by
  have h₁ := wedge_deriv A B x (Matrix.vecCons y w)
  change _ = wedgeAlt (A.curryLeft x) B (Matrix.vecCons y w) + _ at h₁
  rw [h₁, wedge_deriv (A.curryLeft x) B, wedge_deriv A (B.curryLeft x)]
  have hz₁ : wedgeAlt (A.curryLeft x) (B.curryLeft y) w = 0 :=
    wedge_kill_left _ _ _ fun f => by
      change A (Matrix.vecCons x (w ∘ f)) = 0
      rw [show w ∘ f = ![w (f 0)] by ext i; fin_cases i; rfl]
      exact ha _
  have hz₂ : wedgeAlt (A.curryLeft y) (B.curryLeft x) w = 0 :=
    wedge_kill_left _ _ _ fun f => by
      change A (Matrix.vecCons y (w ∘ f)) = 0
      rw [show w ∘ f = ![w (f 0)] by ext i; fin_cases i; rfl]
      exact hb _
  have hz₃ : wedgeAlt A ((B.curryLeft x).curryLeft y) w = 0 := by
    rw [wedgeAlt_apply]
    refine Finset.sum_eq_zero fun S _ => mul_eq_zero_of_right _ ?_
    let v : Fin 1 → E := fun b => w (S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 1) (Finset.mem_powersetCard.mp S.2).2) b)
    change B (Matrix.vecCons x (Matrix.vecCons y v)) = 0
    rw [show v = ![v 0] by ext i; fin_cases i; rfl]
    exact hc (S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 1) (Finset.mem_powersetCard.mp S.2).2) 0)
  change wedgeAlt ((A.curryLeft x).curryLeft y) B (w ∘ finCongr (Nat.zero_add 3)) +
    wedgeAlt (A.curryLeft x) (B.curryLeft y) w +
    (wedgeAlt (A.curryLeft y) (B.curryLeft x) w + wedgeAlt A ((B.curryLeft x).curryLeft y) w) = _
  rw [hz₁,hz₂,hz₃,add_zero,add_zero,add_zero,wedge_const]
  rfl

def pairCuts (A : AltFormOn E 2) (B : AltFormOn E 3) (x y : E) :
    Fin 3 → E →ₗ[F] F :=
  ![(altFormToAlt2 A).bilin x, (altFormToAlt2 A).bilin y, (contractAlt3 B x).bilin y]

def tripleCuts (A B : AltFormOn E 3) (x y z : E) : Fin 6 → E →ₗ[F] F :=
  Fin.append (pairCuts (A.curryLeft x) B y z) (pairCuts (B.curryLeft x) A y z)

lemma cut33_eval (A B : AltFormOn E 3) (x y z : E) (w : Fin 3 → E)
    (h : ∀ i j, tripleCuts A B x y z i (w j) = 0) :
    wedgeAlt A B (Matrix.vecCons x (Matrix.vecCons y (Matrix.vecCons z w))) =
      A ![x,y,z] * B w + B ![x,y,z] * A w := by
  let t := Matrix.vecCons y (Matrix.vecCons z w)
  have hd : wedgeAlt A B (Matrix.vecCons x t) =
      wedgeAlt (A.curryLeft x) B t + wedgeAlt (B.curryLeft x) A t := by
    rw [wedge_deriv, wedgeAlt_comm_eq A (B.curryLeft x)]
    rfl
  rw [hd]
  exact congrArg₂ (· + ·)
    (cut23_eval (A.curryLeft x) B y z w (h 0) (h 1) (h 2))
    (cut23_eval (B.curryLeft x) A y z w (h 3) (h 4) (h 5))

lemma common_cuts {ι : Type*} [Fintype ι] (q : ι → E →ₗ[F] F) :
    ∃ W : Submodule F E, dim E - dim W ≤ Fintype.card ι ∧
      ∀ i (w : W), q i w.val = 0 := by
  let e := Fintype.equivFin ι
  refine ⟨_, Track42.codim_iInf_ker_le (fun i => q (e.symm i)), fun i w => ?_⟩
  have h := (Submodule.mem_iInf _).mp w.property (e i)
  simpa using h

lemma pair_cut_bound {s : ℕ} (A : Fin s → AltFormOn E 2) (B : Fin s → AltFormOn E 3)
    (h : ∑ i, wedgeAlt (A i) (B i) = 0) (x y : E) :
    sliceRank (∑ i, (A i ![x,y]) • B i) ≤ 3*s := by
  obtain ⟨W,hW,hw⟩ := common_cuts (fun p : Fin s × Fin 3 => pairCuts (A p.1) (B p.1) x y p.2)
  refine sliceRank_le ⟨W, by simpa [mul_comm] using hW, ?_⟩
  ext v
  let w := W.subtype ∘ v
  change (∑ i, A i ![x,y] • B i) w = 0
  have ht := congrArg (fun f : AltFormOn E 5 => f (Matrix.vecCons x (Matrix.vecCons y w))) h
  rw [altFormOn_sum_apply] at ht ⊢
  rw [← show ∑ i, wedgeAlt (A i) (B i) (Matrix.vecCons x (Matrix.vecCons y w)) = 0 from ht]
  exact Finset.sum_congr rfl fun i _ => (cut23_eval (A i) (B i) x y w
    (fun j => hw (i,0) (v j)) (fun j => hw (i,1) (v j)) (fun j => hw (i,2) (v j))).symm

theorem single_quad_wedge_cubic_sliceRank_rigidity_4 (τ : AltFormOn E 3)
    (hsr : 4 ≤ sliceRank τ) (ω : Alt2FormOn E)
    (h : wedgeAlt (alt2ToAltForm ω) τ = 0) : ω.bilin = 0 := by
  ext x y
  have hb := pair_cut_bound (s := 1) (fun _ => alt2ToAltForm ω) (fun _ => τ)
    (by rw [Fin.sum_univ_one]; exact h) x y
  rw [Fin.sum_univ_one] at hb
  change ω.bilin x y = 0
  rcases zmod2_eq_zero_or_one (ω.bilin x y) with h0|h1
  · exact h0
  · change sliceRank (ω.bilin x y • τ) ≤ 3*1 at hb
    rw [h1,one_smul] at hb; omega

theorem multiform_lin_wedge_cubic_sliceRank_rigidity {s : ℕ}
    (τ : Fin s → AltFormOn E 3)
    (hsr : ∀ c : Fin s → F, c ≠ 0 → s + 1 ≤ sliceRank (∑ i, c i • τ i))
    (ℓ : Fin s → E →ₗ[F] F) (h : ∑ i, wedgeAlt (linToAlt1 (ℓ i)) (τ i) = 0) :
    ∀ i, ℓ i = 0 := by
  intro i
  ext x
  have hz : (fun j => ℓ j x) = 0 := by
    by_contra hn
    apply Nat.not_succ_le_self s
    refine (hsr _ hn).trans (sliceRank_le ⟨_,Track42.codim_iInf_ker_le ℓ,?_⟩)
    let K := ⨅ j, LinearMap.ker (ℓ j)
    ext v
    let w := K.subtype ∘ v
    have ht : (∑ j, wedgeAlt (linToAlt1 (ℓ j)) (τ j)) (Matrix.vecCons x w) = 0 :=
      congrArg (fun f : AltFormOn E 4 => f (Matrix.vecCons x w)) h
    change (∑ j, ℓ j x • τ j) w = 0
    rw [altFormOn_sum_apply] at ht ⊢
    rw [← ht]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [wedge_deriv, wedge_const]
    have hh : wedgeAlt (linToAlt1 (ℓ j)) ((τ j).curryLeft x) w = 0 :=
      wedge_kill_left _ _ _ fun f => (Submodule.mem_iInf _).mp (v (f 0)).2 j
    rw [hh,add_zero]; rfl
  exact congrFun hz i

/-- The kernels of B and A+B have sum inside the B-orthogonal of ker A.
Their intersection lies inside the radical of B restricted to ker A. -/
lemma schur_rank (A B : Alt2FormOn E) :
    dim (LinearMap.range A.bilin) +
      2 * dim (LinearMap.range (restrictBilin B.bilin (LinearMap.ker A.bilin))) ≤
    dim (LinearMap.range B.bilin) + dim (LinearMap.range (A.bilin + B.bilin)) := by
  let K := LinearMap.ker A.bilin
  let X := LinearMap.ker B.bilin
  let Y := LinearMap.ker (A.bilin + B.bilin)
  let T : E →ₗ[F] K →ₗ[F] F :=
    { toFun := fun v => (B.bilin v).comp K.subtype
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  let R := restrictBilin B.bilin K
  have hs : X ⊔ Y ≤ LinearMap.ker T := by
    refine sup_le ?_ ?_
    · intro x hx
      rw [LinearMap.mem_ker]; ext z
      change B.bilin x z.val = 0
      rw [show B.bilin x = 0 from hx]; rfl
    · intro y hy
      rw [LinearMap.mem_ker]; ext z
      have hh : A.bilin y z.val + B.bilin y z.val = 0 :=
        LinearMap.congr_fun (LinearMap.mem_ker.mp hy) z.val
      rw [A.symm, show A.bilin z.val = 0 from z.property, LinearMap.zero_apply, zero_add] at hh
      exact hh
  have hi : X ⊓ Y ≤ (LinearMap.ker R).map K.subtype := by
    intro x hx
    have hx₁ : B.bilin x = 0 := hx.1
    have hx₂ : A.bilin x + B.bilin x = 0 := hx.2
    rw [hx₁,add_zero] at hx₂
    refine ⟨⟨x, show x ∈ K from hx₂⟩,?_,rfl⟩
    apply LinearMap.mem_ker.mpr; ext z
    change B.bilin x z.val = 0
    rw [hx₁]; rfl
  have hl : LinearMap.range R ≤ LinearMap.range T := by
    rintro _ ⟨v,rfl⟩
    exact ⟨v.val,rfl⟩
  have h₁ := Submodule.finrank_mono hs
  have h₂ := Submodule.finrank_mono hi
  rw [Submodule.finrank_map_subtype_eq] at h₂
  have h₃ := Submodule.finrank_mono hl
  have h₄ := Submodule.finrank_sup_add_finrank_inf_eq X Y
  have h₅ := LinearMap.finrank_range_add_finrank_ker T
  have h₆ := LinearMap.finrank_range_add_finrank_ker R
  have h₇ := LinearMap.finrank_range_add_finrank_ker A.bilin
  have h₈ := LinearMap.finrank_range_add_finrank_ker B.bilin
  have h₉ := LinearMap.finrank_range_add_finrank_ker (A.bilin + B.bilin)
  change _ + 2 * dim (LinearMap.range R) ≤ _
  change _ + dim K = _ at h₇
  change _ + dim X = _ at h₈
  change _ + dim Y = _ at h₉
  omega

/-- No choice of a specific maximizing vector is required of the caller. -/
theorem schur_complement_halving (r : ℕ) :
    ∀ {D : Type*} [AddCommGroup D] [Module F D] [FiniteDimensional F D]
      (τ : AltFormOn D 3), (∀ v, dim (LinearMap.range (contractAlt3 τ v).bilin) ≤ 2*r) →
      sliceRank τ ≤ 4*r - 2 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro D _ _ _ τ h
    by_cases h₀ : r = 0
    · have ht : τ = 0 := by
        apply form3_ext
        intro x y z
        have hdim := h x
        rw [h₀,mul_zero,Nat.le_zero] at hdim
        have hb := Submodule.finrank_eq_zero.mp hdim
        have hz : (contractAlt3 τ x).bilin y ∈ (⊥ : Submodule F (D →ₗ[F] F)) :=
          hb ▸ LinearMap.mem_range_self _ y
        exact LinearMap.congr_fun (show (contractAlt3 τ x).bilin y = 0 from hz) z
      rw [ht,sliceRank_zero]; omega
    by_cases hm : ∃ v, dim (LinearMap.range (contractAlt3 τ v).bilin) = 2*r
    · obtain ⟨v,hv⟩ := hm
      let K := LinearMap.ker (contractAlt3 τ v).bilin
      have hK : dim D - dim K = 2*r := by
        have := LinearMap.finrank_range_add_finrank_ker (contractAlt3 τ v).bilin
        dsimp [K]; omega
      have hr : ∀ x : K, dim (LinearMap.range
          (contractAlt3 (τ.compLinearMap K.subtype) x).bilin) ≤ 2*(r/2) := by
        intro x
        have he := schur_rank (contractAlt3 τ v) (contractAlt3 τ x.val)
        rw [← contractAlt3_add_vec, hv] at he
        have hx := h x.val
        have hu := h (v+x.val)
        let B := (contractAlt3 τ x.val).restrict K
        obtain ⟨d,hd⟩ := alternating_finrank_range_even _ rfl B.bilin B.alt
        change 2*r + 2 * dim (LinearMap.range B.bilin) ≤ _ at he
        rw [show (contractAlt3 (τ.compLinearMap K.subtype) x).bilin = B.bilin by
          ext a b
          exact congrArg τ (show K.subtype ∘ ![x,a,b] = ![x.val,a.val,b.val] by
            funext j; fin_cases j <;> rfl)]
        omega
      have hsub := ih (r/2) (by omega) _ hr
      have := sliceRank_le_codim_add_restrict (by decide) τ K
      omega
    · push Not at hm
      have hlow : ∀ v, dim (LinearMap.range (contractAlt3 τ v).bilin) ≤ 2*(r-1) := by
        intro v
        obtain ⟨d,hd⟩ := alternating_finrank_range_even _ rfl _ (contractAlt3 τ v).alt
        have := h v
        have := hm v
        omega
      exact (ih (r-1) (by omega) _ hlow).trans (by omega)

/-- There are fewer than half as many low contractions as vectors.
The exceptional case of two complementary translates forces a hyperplane. -/
theorem contraction_density [Fintype E] (τ : AltFormOn E 3)
    (R : ℕ) (hr : 1 ≤ R) (ht : 12*R-1 ≤ sliceRank τ) :
    2 * Fintype.card {v : E // dim (LinearMap.range (contractAlt3 τ v).bilin) ≤ 2*R} <
      Fintype.card E ∧
    ∃ x y : E, 2*R+2 ≤ dim (LinearMap.range (contractAlt3 τ x).bilin) ∧
      2*R+2 ≤ dim (LinearMap.range (contractAlt3 τ y).bilin) ∧
      2*R+2 ≤ dim (LinearMap.range (contractAlt3 τ (x+y)).bilin) := by
  classical
  let r := fun v => dim (LinearMap.range (contractAlt3 τ v).bilin)
  obtain ⟨x,hx⟩ : ∃ x, 6*R < r x := by
    by_contra! h
    have := schur_complement_halving (3*R) τ (fun v => (h v).trans (by omega)); omega
  have hsub : ∀ a b, r (a+b) ≤ r a + r b := by
    intro a b; unfold r; rw [contractAlt3_add_vec]; exact Track42.finrank_range_add_le _ _
  have hz0 : r 0 = 0 := by unfold r; rw [contractAlt3_zero_vec,LinearMap.range_zero,finrank_bot]
  let B := Finset.univ.filter (fun v => r v ≤ 2*R)
  have mem : ∀ v, v ∈ B ↔ r v ≤ 2*R := by simp [B]
  let C := B.image (x + ·)
  have hc : C.card = B.card := Finset.card_image_of_injective B (add_right_injective x)
  have high : ∀ v ∈ C, 4*R < r v := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    have := (mem u).mp hu
    have h := hsub (x+u) u
    rw [add_assoc,mod2_add_self,add_zero] at h; omega
  have hd : Disjoint B C := Finset.disjoint_left.mpr fun v hv hw => by
    have := (mem v).mp hv; have := high v hw; omega
  have he : (B ∪ C).card = 2*B.card := by rw [Finset.card_union_of_disjoint hd,hc,two_mul]
  have hn : B ∪ C ≠ Finset.univ := by
    intro hall
    have hv : ∀ v, v ∈ B ∨ v ∈ C := fun v => Finset.mem_union.mp (hall.symm ▸ Finset.mem_univ v)
    let H : Submodule F E :=
      { carrier := ↑B
        zero_mem' := (mem _).mpr (by rw [hz0]; omega)
        smul_mem' := fun c y hy => by
          rcases zmod2_eq_zero_or_one c with rfl|rfl
          · rw [zero_smul]; exact (mem _).mpr (by rw [hz0]; omega)
          rw [one_smul]; exact hy
        add_mem' := fun {a b} ha hb => (hv (a+b)).resolve_right fun h => by
          have := high _ h; have := hsub a b; have := (mem a).mp ha; have := (mem b).mp hb
          omega }
    have heq : H ⊔ span F {x} = ⊤ := by
      refine top_unique fun v _ => ?_
      rcases hv v with h|h
      · exact mem_sup_left h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact Submodule.add_mem _ (mem_sup_right (subset_span (by simp))) (mem_sup_left ha)
    have hx0 : x ≠ 0 := by
      intro hz; rw [hz,hz0] at hx; omega
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq H (span F {x})
    rw [heq,finrank_top,finrank_span_singleton hx0] at hdim
    have hh : ∀ v : H,
        dim (LinearMap.range (contractAlt3 (τ.compLinearMap H.subtype) v).bilin) ≤ 2*R := by
      intro v
      let p : (E →ₗ[F] F) →ₗ[F] (H →ₗ[F] F) :=
        { toFun := fun f => f.comp H.subtype
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hl : LinearMap.range (contractAlt3 (τ.compLinearMap H.subtype) v).bilin ≤
          (LinearMap.range (contractAlt3 τ v.val).bilin).map p := by
        rintro _ ⟨a,rfl⟩
        refine ⟨_,LinearMap.mem_range_self _ a.val,?_⟩
        ext b
        exact congrArg τ (show ![v.val,a.val,b.val] = H.subtype ∘ ![v,a,b] by
          funext i; fin_cases i <;> rfl)
      exact (Submodule.finrank_mono hl).trans ((Submodule.finrank_map_le _ _).trans
        ((mem _).mp v.property))
    have := schur_complement_halving R _ hh
    have := sliceRank_le_codim_add_restrict (by decide) τ H
    omega
  have hcard := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hn)
  rw [he,Finset.card_univ] at hcard
  obtain ⟨y,hy'⟩ : ∃ y, y ∉ B ∪ C := by
    by_contra! h; exact hn (Finset.eq_univ_of_forall h)
  have out : ∀ v, v ∉ B → 2*R+2 ≤ r v := by
    intro v hv
    obtain ⟨a,ha⟩ := alternating_finrank_range_even _ rfl _ (contractAlt3 τ v).alt
    rw [mem] at hv
    unfold r at hv ⊢; omega
  refine ⟨?_,x,y,by change 2*R+2 ≤ r x; omega,out y (fun h => hy' (Finset.mem_union_left _ h)),
    out (x+y) (fun h => hy' (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨x+y,h,by rw [← add_assoc,mod2_add_self,zero_add]⟩)))⟩
  simpa [Fintype.card_subtype,B,r] using hcard

omit [FiniteDimensional F E] in
lemma uniform_alternative {D : Type*} [AddCommGroup D] [Module F D]
    (a b : E →ₗ[F] D) (h : ∀ x, b x = 0 ∨ b x = a x) : b = 0 ∨ b = a := by
  by_cases hb : b = 0
  · exact Or.inl hb
  obtain ⟨x,hx⟩ : ∃ x, b x ≠ 0 := by by_contra! h'; exact hb (LinearMap.ext h')
  have he := (h x).resolve_left hx
  right; ext y
  rcases h y with hy|hy
  · have ht := h (x+y)
    rw [map_add,hy,add_zero,map_add,← he] at ht
    have hz := add_left_cancel ((add_zero (b x)).trans (ht.resolve_left hx))
    exact hy.trans hz
  exact hy

omit [FiniteDimensional F E] in
lemma orthogonal_collinear (A B : Alt2FormOn E)
    (h : ∀ x y, A.bilin x y = 0 → B.bilin x y = 0) :
    B.bilin = 0 ∨ B.bilin = A.bilin := by
  apply uniform_alternative
  intro x
  apply uniform_alternative
  intro y
  rcases zmod2_eq_zero_or_one (A.bilin x y) with ha|ha
  · exact Or.inl (h x y ha)
  rw [ha]; exact zmod2_eq_zero_or_one _

def Isotropic (A : Alt2FormOn E) (U : Submodule F E) :=
  ∀ x ∈ U, ∀ y ∈ U, A.bilin x y = 0

theorem max_isotropic_vanish_collinear (A B : Alt2FormOn E)
    (h : ∀ U, Maximal (Isotropic A) U → Isotropic B U) :
    B.bilin = 0 ∨ B.bilin = A.bilin := by
  apply orthogonal_collinear
  intro x y hxy
  let U := span F ({x,y} : Set E)
  have hi : Isotropic A U := by
    intro u hu v hv
    obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hu
    obtain ⟨c,d,rfl⟩ := Submodule.mem_span_pair.mp hv
    simp [map_add,map_smul,A.alt,hxy,A.symm y x]
  let S := {V : Submodule F E | U ≤ V ∧ Isotropic A V}
  have hf : ((fun V : Submodule F E => dim V) '' S).Finite := (Set.finite_Iic (dim E)).subset (by
    rintro _ ⟨V,_,rfl⟩; exact Submodule.finrank_le V)
  obtain ⟨V,⟨hl,hv⟩,hm⟩ := Set.Finite.exists_maximalFor' (fun V : Submodule F E => dim V)
    S hf ⟨U,le_rfl,hi⟩
  have hmax : Maximal (Isotropic A) V := by
    refine ⟨hv,fun W hw hle => ?_⟩
    by_contra hn
    have hh := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hle hn)
    exact hh.not_ge (hm ⟨hl.trans hle,hw⟩ hh.le)
  exact h V hmax x (hl (subset_span (by simp))) y (hl (subset_span (by simp)))

omit [FiniteDimensional F E] in
lemma alt3_swap (τ : AltFormOn E 3) (x y z : E) :
    τ ![x,y,z] = τ ![y,x,z] := by
  have h := alternatingMap_perm_zmod2 τ ![x,y,z] (Equiv.swap 0 1)
  rw [show ![x,y,z] ∘ Equiv.swap (0 : Fin 3) 1 = ![y,x,z] by funext j; fin_cases j <;> rfl] at h
  exact h.symm

omit [FiniteDimensional F E] in
private lemma graph_eval (τ : AltFormOn E 3) (v x y z : E) (a b c : F) :
    τ ![x+a • v,y+b • v,z+c • v] =
      τ ![x,y,z] + (a*τ ![v,y,z] + b*τ ![v,x,z] + c*τ ![v,x,y]) := by
  have add : ∀ x y z (a : F), τ ![x+a • v,y,z] = τ ![x,y,z] + a * τ ![v,y,z] := by
    intro u t w d
    change τ.curryLeft (u+d • v) ![t,w] = _
    rw [map_add,map_smul,add_apply,smul_apply]; rfl
  have vv : ∀ t, τ ![v,v,t] = 0 :=
    fun t => τ.map_eq_zero_of_eq _ (i:=0) (j:=1) rfl (by decide)
  have tail : ∀ u t (d : F), τ ![v,u,t+d • v] = τ ![v,u,t] := by
    intro u t d
    change (contractAlt3 τ v).bilin u _ = (contractAlt3 τ v).bilin u t
    rw [map_add,map_smul,(contractAlt3 τ v).symm u v,show (contractAlt3 τ v).bilin v u = 0 from vv u,
      smul_zero,add_zero]
  have ha : ∀ u t w (d : F), τ ![u,t+d • v,w] = τ ![u,t,w] + d * τ ![v,u,w] := by
    intro u t w d; rw [alt3_swap,add,alt3_swap τ t]
  have hlast : τ ![x,y,z+c • v] = τ ![x,y,z] + c * τ ![v,x,y] := by
    rw [show τ ![x,y,z+c • v] = τ ![x,z+c • v,y] from (contractAlt3 τ x).symm _ _,ha,
      show τ ![x,z,y] = τ ![x,y,z] from (contractAlt3 τ x).symm _ _]
  rw [add,ha,ha,tail,tail,vv,hlast]
  ring

private lemma dim_four_factor (B : Alt2FormOn E) (hd : dim E = 4)
    (hr : dim (LinearMap.range B.bilin) = 4) (τ : AltFormOn E 3) :
    ∃ l : E →ₗ[F] F, ∀ x y z, τ ![x,y,z] =
      l x * B.bilin y z + l y * B.bilin x z + l z * B.bilin x y := by
  let L := wedgeLeftAlt2 B 1
  have : FiniteDimensional F (AltFormOn E 1) := finiteDimensional_altFormOn 1
  have : FiniteDimensional F (AltFormOn E (2+1)) := finiteDimensional_altFormOn _
  have hk := finrank_ker_wedgeLeftAlt2_eq_alt_sum B 1 (by omega)
  have hz : dim (LinearMap.ker L) = 0 := by simpa [L] using hk
  have htop : LinearMap.range L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hs := LinearMap.finrank_range_add_finrank_ker L
    rw [hz,add_zero,finrank_altFormOn,hd] at hs
    rw [hs,finrank_altFormOn,hd]; rfl
  obtain ⟨A,ha⟩ := LinearMap.range_eq_top.mp htop τ
  obtain ⟨f,hf,he⟩ := exists_isDegLe_with_topFormOn _ A
  obtain ⟨l,c,hc⟩ := (isDegLe_one_iff_affine f).mp hf
  have heq : f = fun x => l x + c := funext hc
  subst f
  rw [topFormOn_one_eq_linear] at he
  refine ⟨l,fun x y z => ?_⟩
  rw [← ha,← he]
  change wedgeAlt (alt2ToAltForm B) (linToAlt1 l) _ = _
  rw [wedgeAlt_comm_eq,domDomCongr_apply,wedgeAlt_linToAlt1_apply,Fin.sum_univ_three]
  rfl

theorem alt3_fin6_sliceRank_le_2 (τ : AltFormOn E 3) (hd : dim E = 6) :
    sliceRank τ ≤ 2 := by
  by_cases h : ∀ v, dim (LinearMap.range (contractAlt3 τ v).bilin) ≤ 2
  · exact schur_complement_halving 1 τ h
  push Not at h
  obtain ⟨v,hv⟩ := h
  let B := contractAlt3 τ v
  let K := LinearMap.ker B.bilin
  have hmem : v ∈ K := by
    apply LinearMap.mem_ker.mpr; ext x
    exact τ.map_eq_zero_of_eq ![v,v,x] (i:=0) (j:=1) rfl (by decide)
  have hn : v ≠ 0 := by
    intro he; rw [he,contractAlt3_zero_vec,LinearMap.range_zero,finrank_bot] at hv; omega
  have hk : 0 < dim K := Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨v,hmem⟩,fun he => hn (congrArg Subtype.val he)⟩
  obtain ⟨d,hb⟩ := alternating_finrank_range_even _ rfl _ B.alt
  have hr := LinearMap.finrank_range_add_finrank_ker B.bilin
  change 2 < dim (LinearMap.range B.bilin) at hv
  change _ + dim K = _ at hr
  obtain ⟨U,hU⟩ := Submodule.exists_isCompl K
  have hu : dim U = 4 := by
    have hh := Submodule.finrank_sup_add_finrank_inf_eq K U
    rw [hU.sup_eq_top,hU.inf_eq_bot,finrank_top,finrank_bot] at hh; omega
  have hinj : Function.Injective (B.restrict U).bilin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hxk : x.val ∈ K := by
      apply LinearMap.mem_ker.mpr; ext y
      obtain ⟨z,hz,t,ht,rfl⟩ := Submodule.mem_sup.mp (show y ∈ K ⊔ U by rw [hU.sup_eq_top]; trivial)
      rw [map_add,B.symm _ z,show B.bilin z = 0 from hz,LinearMap.zero_apply,zero_add]
      exact LinearMap.congr_fun hx ⟨t,ht⟩
    exact Subtype.ext (show x.val ∈ (⊥ : Submodule F E) from
      hU.inf_eq_bot ▸ (show x.val ∈ K ⊓ U from ⟨hxk,x.property⟩))
  obtain ⟨l,hl⟩ := dim_four_factor (B.restrict U) hu
    (by rw [LinearMap.finrank_range_of_inj hinj,hu]) (τ.compLinearMap U.subtype)
  let f : U →ₗ[F] E := U.subtype + l.smulRight v
  have fi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change x.val + l x • v = 0 at hx
    have hm : x.val ∈ K := by
      rw [eq_neg_of_add_eq_zero_left hx]; exact K.neg_mem (K.smul_mem _ hmem)
    exact Subtype.ext (show x.val ∈ (⊥ : Submodule F E) from
      hU.inf_eq_bot ▸ (show x.val ∈ K ⊓ U from ⟨hm,x.property⟩))
  refine sliceRank_le ⟨LinearMap.range f,by rw [LinearMap.finrank_range_of_inj fi,hd,hu],?_⟩
  apply form3_ext
  rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ ⟨_,z,rfl⟩
  change τ ((LinearMap.range f).subtype ∘ _) = 0
  rw [show (LinearMap.range f).subtype ∘ ![⟨f x,x,rfl⟩,⟨f y,y,rfl⟩,⟨f z,z,rfl⟩] =
      ![f x,f y,f z] by funext i; fin_cases i <;> rfl]
  have hh := hl x y z
  change τ (U.subtype ∘ ![x,y,z]) = _ at hh
  rw [show U.subtype ∘ ![x,y,z] = ![x.val,y.val,z.val] by
    funext i; fin_cases i <;> rfl] at hh
  change τ ![x.val+l x • v,y.val+l y • v,z.val+l z • v] = 0
  rw [graph_eval,hh]
  exact zmod2_add_self _

/- The seven-dimensional sharp example. Pairs occupy consecutive coordinates,
and coordinate six multiplies their sum. -/
local notation "V₇" => (Fin 7 → F)

private def e7 (i : Fin 7) : AltFormOn V₇ 1 := linToAlt1 (LinearMap.proj i)

private def w7 : AltFormOn V₇ 2 :=
  wedgeAlt (e7 0) (e7 1) + wedgeAlt (e7 2) (e7 3) + wedgeAlt (e7 4) (e7 5)

private def t7 : AltFormOn V₇ 3 :=
  wedgeAlt (e7 6) w7 + wedgeAlt (e7 0) (wedgeAlt (e7 2) (e7 4)) +
    wedgeAlt (e7 1) (wedgeAlt (e7 3) (e7 5))

private lemma seven_wedge : wedgeAlt w7 t7 = 0 := by
  have comm : ∀ x y : AltFormOn V₇ 1, wedgeAlt x y = wedgeAlt y x := by
    intro x y; rw [wedgeAlt_comm_eq]; ext; rfl
  have rot : ∀ x y z : AltFormOn V₇ 1,
      wedgeAlt x (wedgeAlt y z) = wedgeAlt y (wedgeAlt z x) := by
    intro x y z
    rw [wedgeAlt_comm_eq x,wedgeAlt_assoc_eq]
    ext; rfl
  have zero : ∀ (x y : AltFormOn V₇ 1) (z : AltFormOn V₇ 2),
      wedgeAlt (wedgeAlt x y) (wedgeAlt x z) = 0 := by
    intro x y z
    have he : wedgeAlt (wedgeAlt x y) x = 0 := by
      rw [comm,wedgeAlt_assoc_eq,wedgeAlt_self_eq_zero (by decide) x]
      ext v
      change wedgeAlt _ (0 : AltFormOn V₇ 2) _ = 0
      rw [wedgeAlt_apply]; simp
    have hh : wedgeAlt (wedgeAlt (wedgeAlt x y) x) z = wedgeAlt (wedgeAlt x y) (wedgeAlt x z) := by
      rw [wedgeAlt_assoc_eq]; ext; rfl
    rw [← hh,he]; ext; rw [wedgeAlt_apply]; simp
  have kill : ∀ a b c d e f : AltFormOn V₇ 1,
      wedgeAlt (wedgeAlt a b + wedgeAlt c d + wedgeAlt e f) (wedgeAlt a (wedgeAlt c e)) = 0 := by
    intro a b c d e f
    rw [wedgeAlt_add_left,wedgeAlt_add_left,zero,rot a c e,zero,rot c e a,zero,add_zero,add_zero]
  have first : wedgeAlt w7 (wedgeAlt (e7 6) w7) = 0 := by
    rw [wedgeAlt_comm_eq w7,wedgeAlt_assoc_eq,wedgeAlt_self_eq_zero (by decide) w7]
    ext v; change wedgeAlt _ (0 : AltFormOn V₇ 4) _ = 0; rw [wedgeAlt_apply]; simp
  rw [t7,wedgeAlt_add_right,wedgeAlt_add_right,first,w7,kill,comm (e7 0),comm (e7 2),
    comm (e7 4),kill,add_zero,add_zero]

private lemma seven_two (a b : Fin 7) (x y : V₇) :
    wedgeAlt (e7 a) (e7 b) ![x,y] = x a * y b + y a * x b := by
  unfold e7
  rw [wedgeAlt_linToAlt1_apply,Fin.sum_univ_two]
  rfl

private lemma seven_three (a : Fin 7) (B : AltFormOn V₇ 2) (x y z : V₇) :
    wedgeAlt (e7 a) B ![x,y,z] = x a * B ![y,z] + y a * B ![x,z] + z a * B ![x,y] := by
  unfold e7
  rw [wedgeAlt_linToAlt1_apply,Fin.sum_univ_three]
  have he : ∀ (i : Fin 3), (![x,y,z] ∘ finSuccAbove1 i) = ![![y,z],![x,z],![x,y]] i := by
    intro i; funext j; fin_cases i <;> fin_cases j <;> rfl
  rw [he,he,he]; rfl

private def q7 (x : V₇) := x 6 * x 6 + x 0 * x 1 + x 2 * x 3 + x 4 * x 5

private lemma seven_radical (x y : V₇) (h : (contractAlt3 t7 x).bilin y = 0) :
    q7 x • y = (x 6*y 6 + x 1*y 0 + x 3*y 2 + x 5*y 4) • x := by
  have he : ∀ i : Fin 7, t7 ![x,y,Pi.single i 1] = 0 := fun i => LinearMap.congr_fun h _
  have h2 : (2 : F) = 0 := by decide
  have e0 : x 2*y 4 + x 4*y 2 + x 6*y 1 + y 6*x 1 = 0 := by
    have t := he 0
    simp only [t7,add_apply,seven_three,w7,seven_two] at t
    simp at t
    linear_combination t
  have e1 : x 3*y 5 + x 5*y 3 + x 6*y 0 + y 6*x 0 = 0 := by
    have t := he 1
    simp only [t7,add_apply,seven_three,w7,seven_two] at t
    simp at t
    linear_combination t
  have e2 : x 4*y 0 + x 0*y 4 + x 6*y 3 + y 6*x 3 = 0 := by
    have t := he 2
    simp only [t7,add_apply,seven_three,w7,seven_two] at t
    simp at t
    linear_combination t
  have e3 : x 5*y 1 + x 1*y 5 + x 6*y 2 + y 6*x 2 = 0 := by
    have t := he 3
    simp only [t7,add_apply,seven_three,w7,seven_two] at t
    simp at t
    linear_combination t
  have e4 : x 0*y 2 + x 2*y 0 + x 6*y 5 + y 6*x 5 = 0 := by
    have t := he 4
    simp only [t7,add_apply,seven_three,w7,seven_two] at t
    simp at t
    linear_combination t
  have e5 : x 1*y 3 + x 3*y 1 + x 6*y 4 + y 6*x 4 = 0 := by
    have t := he 5
    simp only [t7,add_apply,seven_three,w7,seven_two] at t
    simp at t
    linear_combination t
  have e6 : x 0*y 1 + y 0*x 1 + (x 2*y 3 + y 2*x 3) + (x 4*y 5 + y 4*x 5) = 0 := by
    have t := he 6
    simp only [t7,add_apply,seven_three,w7,seven_two] at t
    simp at t
    linear_combination t
  funext i
  simp only [Pi.smul_apply,smul_eq_mul]
  fin_cases i
  · change q7 x * y 0 = (x 6*y 6 + x 1*y 0 + x 3*y 2 + x 5*y 4) * x 0
    unfold q7
    linear_combination x 6*e1 + x 3*e4 + x 5*e2 - (x 6*y 6*x 0 + x 6*(x 3*y 5+x 5*y 3) + x 0*(x 3*y 2+x 5*y 4) + x 3*x 5*y 6)*h2
  · change q7 x * y 1 = (x 6*y 6 + x 1*y 0 + x 3*y 2 + x 5*y 4) * x 1
    unfold q7
    linear_combination x 6*e0 + x 2*e5 + x 4*e3 - x 1*e6 - (x 6*y 6*x 1 + x 6*(x 2*y 4+x 4*y 2) - x 1*x 0*y 1 + x 2*x 4*y 6)*h2
  · change q7 x * y 2 = (x 6*y 6 + x 1*y 0 + x 3*y 2 + x 5*y 4) * x 2
    unfold q7
    linear_combination x 6*e3 + x 5*e0 + x 1*e4 - (x 6*y 6*x 2 + x 6*(x 5*y 1+x 1*y 5) + x 2*(x 5*y 4+x 1*y 0) + x 5*x 1*y 6)*h2
  · change q7 x * y 3 = (x 6*y 6 + x 1*y 0 + x 3*y 2 + x 5*y 4) * x 3
    unfold q7
    linear_combination x 6*e2 + x 4*e1 + x 0*e5 - x 3*e6 - (x 6*y 6*x 3 + x 6*(x 4*y 0+x 0*y 4) - x 3*x 2*y 3 + x 4*x 0*y 6)*h2
  · change q7 x * y 4 = (x 6*y 6 + x 1*y 0 + x 3*y 2 + x 5*y 4) * x 4
    unfold q7
    linear_combination x 6*e5 + x 1*e2 + x 3*e0 - (x 6*y 6*x 4 + x 6*(x 1*y 3+x 3*y 1) + x 4*(x 1*y 0+x 3*y 2) + x 1*x 3*y 6)*h2
  · change q7 x * y 5 = (x 6*y 6 + x 1*y 0 + x 3*y 2 + x 5*y 4) * x 5
    unfold q7
    linear_combination x 6*e4 + x 0*e3 + x 2*e1 - x 5*e6 - (x 6*y 6*x 5 + x 6*(x 0*y 2+x 2*y 0) - x 5*x 4*y 5 + x 0*x 2*y 6)*h2
  · change q7 x * y 6 = (x 6*y 6 + x 1*y 0 + x 3*y 2 + x 5*y 4) * x 6
    unfold q7
    linear_combination x 1*e1 + x 3*e3 + x 5*e5 -
      (x 6*(x 1*y 0 + x 3*y 2 + x 5*y 4) + x 1*x 3*y 5 + x 3*x 5*y 1 + x 5*x 1*y 3)*h2

private lemma seven_rank {x : V₇} (hx : q7 x = 1) :
    dim (LinearMap.range (contractAlt3 t7 x).bilin) = 6 := by
  have hn : x ≠ 0 := fun he => by simp [he,q7] at hx
  have hk : LinearMap.ker (contractAlt3 t7 x).bilin = span F {x} := by
    refine le_antisymm (fun y hy => ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · have e := seven_radical x y hy
      rw [hx,one_smul] at e
      exact Submodule.mem_span_singleton.mpr ⟨_,e.symm⟩
    · apply LinearMap.mem_ker.mpr
      apply LinearMap.ext; intro z
      exact t7.map_eq_zero_of_eq ![x,x,z] (i:=0) (j:=1) rfl (by decide)
  have h := LinearMap.finrank_range_add_finrank_ker (contractAlt3 t7 x).bilin
  rw [hk,finrank_span_singleton hn,Module.finrank_fin_fun] at h
  omega

theorem sharp_quad_wedge_cubic_witness_7 :
    ∃ (A : Alt2FormOn V₇) (τ : AltFormOn V₇ 3), dim (LinearMap.range A.bilin) = 6 ∧
      wedgeAlt (alt2ToAltForm A) τ = 0 ∧ sliceRank τ = 3 := by
  let A := altFormToAlt2 w7
  have hr : dim (LinearMap.range A.bilin) = 6 := by
    have he : A.bilin = (contractAlt3 t7 (Pi.single 6 1)).bilin := by
      apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
      change w7 ![x,y] = t7 ![Pi.single 6 1,x,y]
      simp only [t7,add_apply,seven_three,w7,seven_two]
      simp
    rw [he]; exact seven_rank (by simp [q7])
  have hz : wedgeAlt (alt2ToAltForm A) t7 = 0 := by unfold A; rw [form2_ext,seven_wedge]
  refine ⟨A,t7,hr,hz,le_antisymm ?_ ?_⟩
  · by_contra! h
    rw [single_quad_wedge_cubic_sliceRank_rigidity_4 t7 h A hz,LinearMap.range_zero,finrank_bot] at hr
    omega
  · by_contra! hl
    obtain ⟨W,hw,he⟩ := sliceRank_spec (by decide) t7
    have hq : ∀ x : W, q7 x.val = 0 := by
      intro x
      by_contra hn
      have h := seven_rank ((zmod2_eq_zero_or_one _).resolve_left hn)
      have hv : restrictBilin (contractAlt3 t7 x.val).bilin W = 0 := by
        ext y z
        change t7 ![x.val,y.val,z.val] = 0
        rw [← show W.subtype ∘ ![x,y,z] = ![x.val,y.val,z.val] by funext i; fin_cases i <;> rfl]
        exact congrArg (fun f : AltFormOn W 3 => f ![x,y,z]) he
      have := finrank_range_le_two_mul_codim_of_restrict_zero _ _ hv
      omega
    have hv : restrictBilin A.bilin W = 0 := by
      apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
      change w7 ![x.val,y.val] = 0
      have heq : q7 (x+y).val = q7 x.val + q7 y.val + w7 ![x.val,y.val] := by
        simp only [q7,Submodule.coe_add,Pi.add_apply,w7,add_apply,seven_two]
        have h2 : (2 : F) = 0 := by decide
        linear_combination x.val 6 * y.val 6 * h2
      rw [hq,hq,hq,zero_add,zero_add] at heq
      exact heq.symm
    have := finrank_range_le_two_mul_codim_of_restrict_zero _ _ hv
    omega

end
end RhoFloor.Frontier.Track44
