module

public import RhoFloor.Frontier.Track44SliceRankCore

/-! # Track 44. Partition rank, the quadratic endpoint and quartic wedge kernels -/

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

/-- Both exterior degrees must be positive. -/
def ProductForm {k : ℕ} (w : AltFormOn E k) : Prop :=
  ∃ (a b : ℕ) (h : a+b=k) (u : AltFormOn E a) (v : AltFormOn E b),
    0 < a ∧ 0 < b ∧ w = (wedgeAlt u v).domDomCongr (finCongr h)

def HasPartRankLe {k : ℕ} (w : AltFormOn E k) (r : ℕ) : Prop :=
  ∃ f : Fin r → AltFormOn E k, (∀ j, ProductForm (f j)) ∧ w = ∑ j, f j

def partRank {k : ℕ} (w : AltFormOn E k) := sInf {r | HasPartRankLe w r}

omit [FiniteDimensional F E] in
lemma partRank_le {k r : ℕ} {w : AltFormOn E k} (h : HasPartRankLe w r) : partRank w ≤ r :=
  Nat.sInf_le (s := {n | HasPartRankLe w n}) h

omit [FiniteDimensional F E] in
lemma product_wedge {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (A : AltFormOn E p)
    (B : AltFormOn E q) : ProductForm (wedgeAlt A B) :=
  ⟨p,q,rfl,A,B,hp,hq,by ext v; rfl⟩

omit [FiniteDimensional F E] in
lemma product_one {k : ℕ} {A : AltFormOn E k} (h : ProductForm A) : HasPartRankLe A 1 :=
  ⟨fun _ => A,fun _ => h,by rw [Fin.sum_univ_one]⟩

omit [FiniteDimensional F E] in
lemma part_add {k m n : ℕ} {A B : AltFormOn E k} (ha : HasPartRankLe A m)
    (hb : HasPartRankLe B n) : HasPartRankLe (A+B) (m+n) := by
  obtain ⟨a,ha,rfl⟩ := ha
  obtain ⟨b,hb,rfl⟩ := hb
  refine ⟨Fin.append a b,?_,?_⟩
  · intro i
    cases i using Fin.addCases with
    | left j => simpa using ha j
    | right j => simpa using hb j
  · rw [Fin.sum_univ_add]; simp

omit [FiniteDimensional F E] in
private lemma part_sum {k r : ℕ} {ι : Type*} (f : ι → AltFormOn E k) (S : Finset ι)
    (h : ∀ i, HasPartRankLe (f i) r) : HasPartRankLe (∑ i ∈ S, f i) (S.card*r) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp; exact ⟨Fin.elim0,fun i => Fin.elim0 i,by simp⟩
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi,add_mul,one_mul,add_comm (_*r)]
    exact part_add (h i) ih

lemma partRank_le_sliceRank {k : ℕ} (hk : 2 ≤ k) (w : AltFormOn E k) :
    HasPartRankLe w (sliceRank w) := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
  subst k
  obtain ⟨q,u,he⟩ := (hasSliceRankLe_iff_hasKillCodimLe w).mpr (sliceRank_spec (by omega) w)
  exact ⟨_,fun i => product_wedge (by decide : 0 < 1) (by omega : 0 < m) (linToAlt1 (q i)) (u i),he⟩

lemma partRank_spec {k : ℕ} (hk : 2 ≤ k) (w : AltFormOn E k) :
    HasPartRankLe w (partRank w) :=
  Nat.sInf_mem (s:={r | HasPartRankLe w r}) ⟨_,partRank_le_sliceRank hk w⟩

lemma partRank_pos {k : ℕ} (hk : 2 ≤ k) {w : AltFormOn E k} (hw : w ≠ 0) :
    0 < partRank w := by
  by_contra! h
  have hh := partRank_spec hk w
  rw [Nat.eq_zero_of_le_zero h] at hh
  obtain ⟨f,_,he⟩ := hh
  exact hw (by simpa using he)

lemma wedge_const_right {k : ℕ} (A : AltFormOn E k) (B : AltFormOn E 0) (w : Fin k → E) :
    wedgeAlt A B w = B Fin.elim0 * A w := by
  rw [wedgeAlt_comm_eq]
  exact wedge_const B A w

/-- After two contractions of a quadratic times a k-form, there are
three products of positive degree, provided k is at least three. -/
private lemma double_product {n : ℕ} (B : AltFormOn E (n+3)) (A : AltFormOn E 2)
    (x y : E) :
    HasPartRankLe (((wedgeAlt B A).curryLeft x).curryLeft y + A ![x,y] • B) 3 := by
  let D := wedgeAlt ((B.curryLeft x).curryLeft y) A
  let G := wedgeAlt (B.curryLeft x) (A.curryLeft y)
  let H := wedgeAlt (B.curryLeft y) (A.curryLeft x)
  have he : ((wedgeAlt B A).curryLeft x).curryLeft y + A ![x,y] • B = D + G + H := by
    ext w
    change wedgeAlt B A (Matrix.vecCons x (Matrix.vecCons y w)) + A ![x,y] * B w =
      D w + G w + H w
    rw [wedge_deriv]
    change wedgeAlt (B.curryLeft x) A (Matrix.vecCons y w) +
      wedgeAlt B (A.curryLeft x) (Matrix.vecCons y w) + _ = _
    rw [wedge_deriv,wedge_deriv,wedge_const_right]
    change D w + G w + (H w + A ![x,y]*B w) + A ![x,y]*B w = _
    rw [add_assoc (D w + G w),add_assoc (H w),zmod2_add_self,add_zero]
  rw [he]
  have hd : HasPartRankLe D 1 := product_one
    (product_wedge (by omega : 0 < n+1) (by decide : 0 < 2) ((B.curryLeft x).curryLeft y) A)
  have hg : HasPartRankLe G 1 := product_one
    (product_wedge (by omega : 0 < n+2) (by decide : 0 < 1) (B.curryLeft x) (A.curryLeft y))
  have hh : HasPartRankLe H 1 := product_one
    (product_wedge (by omega : 0 < n+2) (by decide : 0 < 1) (B.curryLeft y) (A.curryLeft x))
  exact part_add (part_add hd hg) hh

theorem quad_wedge_partRank_linear {s k : ℕ} (hk : 3 ≤ k) (B : Fin s → AltFormOn E k)
    (hr : ∀ c : Fin s → F, c ≠ 0 → 3*s+1 ≤ partRank (∑ i, c i • B i))
    (A : Fin s → Alt2FormOn E)
    (h : ∑ i, wedgeAlt (alt2ToAltForm (A i)) (B i) = 0) :
    ∀ i, (A i).bilin = 0 := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm] at hn; subst k
  let W := fun i => wedgeAlt (B i) (alt2ToAltForm (A i))
  have hz : ∑ i, W i = 0 := by
    ext v
    have hh := congrArg (fun a : AltFormOn E (2+(n+3)) => a (v ∘ finCongr (by omega))) h
    rw [altFormOn_sum_apply] at hh ⊢
    change _ = (0 : F) at hh ⊢
    rw [← hh]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun g : AltFormOn E (n+3+2) => g v) (wedgeAlt_comm_eq _ _)
  intro i
  ext x y
  let c := fun j => (A j).bilin x y
  suffices c = 0 from congrFun this i
  by_contra hc
  let d := fun j => ((W j).curryLeft x).curryLeft y
  have hd : ∑ j, d j = 0 := by
    ext v
    rw [altFormOn_sum_apply]
    have hh := congrArg (fun a : AltFormOn E (n+3+2) =>
      a (Matrix.vecCons x (Matrix.vecCons y v))) hz
    rw [altFormOn_sum_apply] at hh
    exact hh
  have hb := part_sum (fun j => d j + c j • B j) Finset.univ
    (fun j => double_product (B j) (alt2ToAltForm (A j)) x y)
  rw [Finset.sum_add_distrib,hd,zero_add,Finset.card_univ,Fintype.card_fin] at hb
  have := (hr c hc).trans (partRank_le hb); omega

theorem all_s_k_quad_wedge_kform_partRank_rigidity {s k : ℕ} (hk : 3 ≤ k)
    (B : Fin s → AltFormOn E k)
    (hr : ∀ c : Fin s → F, c ≠ 0 → k*s*(s+1)/2+k+1 ≤ partRank (∑ i, c i • B i))
    (A : Fin s → Alt2FormOn E)
    (h : ∑ i, wedgeAlt (alt2ToAltForm (A i)) (B i) = 0) :
    ∀ i, (A i).bilin = 0 := by
  apply quad_wedge_partRank_linear hk B _ A h
  intro c hc
  refine le_trans ?_ (hr c hc)
  have h₁ : 3*s*(s+1) ≤ k*s*(s+1) := by gcongr
  have h₂ : 2*(3*s) ≤ 3*s*(s+1) := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) s]
  omega

private lemma factor_two {w : AltFormOn E 2} (h : ProductForm w) :
    ∃ (l : E →ₗ[F] F) (v : AltFormOn E 1), w = wedgeAlt (linToAlt1 l) v := by
  obtain ⟨a,b,he,u,v,ha,hb,rfl⟩ := h
  have ha' : a = 1 := by omega
  have hb' : b = 1 := by omega
  subst a; subst b
  obtain ⟨f,hf,rfl⟩ := exists_isDegLe_with_topFormOn _ u
  obtain ⟨l,c,hc⟩ := (isDegLe_one_iff_affine _).mp hf
  have heq : f = fun x => l x + c := funext hc
  subst f
  exact ⟨l,v,by rw [topFormOn_one_eq_linear]; ext; rfl⟩

lemma rank_le_twice_partRank (A : Alt2FormOn E) :
    dim (LinearMap.range A.bilin) ≤ 2*partRank (alt2ToAltForm A) := by
  obtain ⟨f,hf,he⟩ := partRank_spec (by decide) (alt2ToAltForm A)
  choose l v hv using fun i => factor_two (hf i)
  have hs : HasSliceRankLe (m:=1) (alt2ToAltForm A) (partRank (alt2ToAltForm A)) :=
    ⟨l,v,he.trans (Finset.sum_congr rfl (fun i _ => hv i))⟩
  obtain ⟨W,hW,hw⟩ := (hasSliceRankLe_iff_hasKillCodimLe _).mp hs
  apply le_trans _ (Nat.mul_le_mul_left 2 hW)
  apply finrank_range_le_two_mul_codim_of_restrict_zero
  ext x y
  exact congrArg (fun g : AltFormOn W 2 => g ![x,y]) hw

/-- The k = 2 endpoint of the proposed injectivity statement fails
at every threshold, already for a single nonzero quadratic. -/
theorem quad_endpoint_counterexample (r : ℕ) (hr : 1 ≤ r) :
    ∃ A : Alt2FormOn (Fin (2*r*1) → F), A.bilin ≠ 0 ∧
      r ≤ partRank (alt2ToAltForm A) ∧ wedgeAlt (alt2ToAltForm A) (alt2ToAltForm A) = 0 := by
  obtain ⟨ω,_,h,_,_,_⟩ := galois_kform_obstruction_family_all_s_k 1 r le_rfl hr
  have he := h (fun _ => 1) (fun h0 => by have := congrFun h0 0; simp at this)
  rw [Fin.sum_univ_one,one_smul] at he
  refine ⟨ω 0,fun hz => ?_,?_,wedgeAlt_self_eq_zero (by decide) _⟩
  · rw [hz,LinearMap.range_zero,finrank_bot] at he; omega
  · have := rank_le_twice_partRank (ω 0); omega

/-- The proposed bound for one quadratic at degree two is exactly five. -/
theorem quad_endpoint_rank10 :
    ∃ A : Alt2FormOn (Fin 10 → F), dim (LinearMap.range A.bilin) = 10 ∧
      A.bilin ≠ 0 ∧ partRank (alt2ToAltForm A) = 5 ∧
      wedgeAlt (alt2ToAltForm A) (alt2ToAltForm A) = 0 := by
  obtain ⟨ω,_,h,_,_,_⟩ := galois_kform_obstruction_family_all_s_k 1 5 le_rfl (by decide)
  have he := h (fun _ => 1) (fun h0 => by have := congrFun h0 0; simp at this)
  rw [Fin.sum_univ_one,one_smul] at he
  let A : Alt2FormOn (Fin 10 → F) := ω 0
  change dim (LinearMap.range A.bilin) = 10 at he
  refine ⟨A,he,fun hz => ?_,le_antisymm ?_ ?_,wedgeAlt_self_eq_zero (by decide) _⟩
  · rw [hz,LinearMap.range_zero,finrank_bot] at he; omega
  · obtain ⟨I,hi,hI⟩ := alternating_exists_isotropic_codim_le 5 A.bilin A.alt he.le
    apply le_trans (partRank_le (partRank_le_sliceRank (by decide) _))
    refine sliceRank_le ⟨I,hi,?_⟩
    ext v
    exact hI _ (v 0).property _ (v 1).property
  · have := rank_le_twice_partRank A; omega

def wedgeBy {k : ℕ} (w : AltFormOn E k) (p : ℕ) : AltFormOn E p →ₗ[F] AltFormOn E (k+p) where
  toFun := wedgeAlt w
  map_add' a b := wedgeAlt_add_right w a b
  map_smul' c a := wedgeAlt_smul_right c w a

private lemma rank6_kernel (A : Alt2FormOn E) (ha : 6 ≤ dim (LinearMap.range A.bilin)) :
    dim (LinearMap.ker (wedgeLeftAlt2 A 2)) = 1 := by
  have h := finrank_ker_wedgeLeftAlt2_eq_alt_sum A 2 ha
  norm_num at h
  exact_mod_cast h

private lemma pair_nonzero (A B : Alt2FormOn E) (ha : 6 ≤ dim (LinearMap.range A.bilin))
    (hb : 6 ≤ dim (LinearMap.range B.bilin))
    (hc : 6 ≤ dim (LinearMap.range (A.bilin+B.bilin))) :
    wedgeAlt (alt2ToAltForm A) (alt2ToAltForm B) ≠ 0 := by
  have : FiniteDimensional F (AltFormOn E 2) := finiteDimensional_altFormOn _
  have hn : alt2ToAltForm A ≠ 0 := by
    intro he
    have hz : A.bilin = 0 := by
      ext x y; exact congrArg (fun g : AltFormOn E 2 => g ![x,y]) he
    rw [hz,LinearMap.range_zero,finrank_bot] at ha; omega
  have he : span F {alt2ToAltForm A} = LinearMap.ker (wedgeLeftAlt2 A 2) :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (show alt2ToAltForm A ∈ LinearMap.ker (wedgeLeftAlt2 A 2) from wedgeAlt_self_eq_zero (by decide) (alt2ToAltForm A))))
      (by rw [finrank_span_singleton hn,rank6_kernel A ha])
  intro h0
  have hm : alt2ToAltForm B ∈ span F {alt2ToAltForm A} := he.symm ▸
    (show alt2ToAltForm B ∈ LinearMap.ker (wedgeLeftAlt2 A 2) from h0)
  obtain ⟨c,hc'⟩ := Submodule.mem_span_singleton.mp hm
  have hh : B.bilin = c • A.bilin := by
    ext x y; exact congrArg (fun g : AltFormOn E 2 => g ![x,y]) hc'.symm
  rcases zmod2_eq_zero_or_one c with rfl|rfl
  · rw [hh,zero_smul,LinearMap.range_zero,finrank_bot] at hb; omega
  · rw [hh,one_smul,mod2_add_self A.bilin,LinearMap.range_zero,finrank_bot] at hc; omega

private lemma large_pair_kernel (A B : Alt2FormOn E) (ha : 6 ≤ dim (LinearMap.range A.bilin)) :
    Nat.choose (dim E) 2 - 1 ≤
      dim (LinearMap.ker (wedgeBy (wedgeAlt (alt2ToAltForm A) (alt2ToAltForm B)) 4)) := by
  have : FiniteDimensional F (AltFormOn E 2) := finiteDimensional_altFormOn _
  have : FiniteDimensional F (AltFormOn E 4) := finiteDimensional_altFormOn _
  let a := alt2ToAltForm A
  let b := alt2ToAltForm B
  have hs : LinearMap.range (wedgeLeftAlt2 A 2) ≤ LinearMap.ker (wedgeBy (wedgeAlt a b) 4) := by
    rintro _ ⟨v,rfl⟩
    change wedgeAlt (wedgeAlt a b) (wedgeAlt a v) = 0
    have ass : ∀ u v w : AltFormOn E 2,
        wedgeAlt (wedgeAlt u v) w = wedgeAlt u (wedgeAlt v w) := by
      intro u v w; rw [wedgeAlt_assoc_eq]; ext; rfl
    have h₁ : wedgeAlt (wedgeAlt a b) a = 0 := by
      rw [wedgeAlt_alt2_comm A B,ass,wedgeAlt_self_eq_zero (by decide) a]
      ext w; rw [wedgeAlt_apply]; simp
    have h₂ := wedgeAlt_assoc_eq (wedgeAlt a b) a v
    have he : wedgeAlt (wedgeAlt (wedgeAlt a b) a) v =
        wedgeAlt (wedgeAlt a b) (wedgeAlt a v) := by rw [h₂]; ext; rfl
    rw [← he,h₁]; ext w; rw [wedgeAlt_apply]; simp
  have hr := LinearMap.finrank_range_add_finrank_ker (wedgeLeftAlt2 A 2)
  rw [rank6_kernel A ha,finrank_altFormOn] at hr
  rw [← hr,Nat.add_sub_cancel]
  exact Submodule.finrank_mono hs

/-- Use the two-coordinate field family from Track 39 with extension degree two.
The lower bound on the kernel is the entire image of multiplication by the first factor. -/
theorem rim_wall_44B_quartic_sliceRank_unbounded_nonrigid (R : ℕ) (hr : 2 ≤ R) :
    ∃ (A B : Alt2FormOn (Fin (4*R) → F)),
      let w := wedgeAlt (alt2ToAltForm A) (alt2ToAltForm B)
      2*R-2 ≤ sliceRank w ∧ partRank w = 1 ∧
      Nat.choose (4*R) 2 - 1 ≤ dim (LinearMap.ker (wedgeBy w 4)) := by
  have hw := galois_kform_obstruction_family_all_s_k 2 R (by decide) (by omega)
  rw [show 2*R*2 = 4*R by omega] at hw
  obtain ⟨ω,_,h,_,_,_⟩ := hw
  have h2 : ∀ c : Fin 2 → F, c ≠ 0 →
      dim (LinearMap.range (c 0 • (ω 0).bilin + c 1 • (ω 1).bilin)) = 4*R := by
    intro c hn
    have hh := h c hn
    rw [Fin.sum_univ_two] at hh
    exact hh
  let A := ω 0
  let B := ω 1
  have ha : dim (LinearMap.range A.bilin) = 4*R := by
    have e := h2 ![1,0] (fun h0 => by have := congrFun h0 0; simp at this)
    change dim (LinearMap.range ((1 : F) • A.bilin + (0 : F) • B.bilin)) = 4*R at e
    rw [one_smul,zero_smul,add_zero] at e
    exact e
  have hb : dim (LinearMap.range B.bilin) = 4*R := by
    have e := h2 ![0,1] (fun h0 => by have := congrFun h0 1; simp at this)
    change dim (LinearMap.range ((0 : F) • A.bilin + (1 : F) • B.bilin)) = 4*R at e
    rw [zero_smul,one_smul,zero_add] at e
    exact e
  have hc : dim (LinearMap.range (A.bilin+B.bilin)) = 4*R := by
    have e := h2 ![1,1] (fun h0 => by have := congrFun h0 0; simp at this)
    change dim (LinearMap.range ((1 : F) • A.bilin + (1 : F) • B.bilin)) = 4*R at e
    rw [one_smul,one_smul] at e
    exact e
  have hn := pair_nonzero A B (by omega) (by omega) (by omega)
  refine ⟨A,B,?_,le_antisymm (partRank_le (product_one (product_wedge (by decide)
    (by decide) _ _))) (partRank_pos (by decide) hn),?_⟩
  · by_contra! he
    obtain ⟨W,hW,hw⟩ := sliceRank_spec (by decide) (wedgeAlt (alt2ToAltForm A) (alt2ToAltForm B))
    have h₁ := finrank_range_restrict_ge A.bilin W
    have h₂ := finrank_range_restrict_ge B.bilin W
    have h₃ := finrank_range_restrict_ge (A.bilin+B.bilin) W
    have hh : restrictBilin (A.bilin+B.bilin) W =
        (A.restrict W).bilin + (B.restrict W).bilin := by ext; rfl
    rw [hh] at h₃
    rw [wedgeAlt_compLinearMap] at hw
    exact pair_nonzero (A.restrict W) (B.restrict W)
      (by change 6 ≤ dim (LinearMap.range (restrictBilin A.bilin W)); omega)
      (by change 6 ≤ dim (LinearMap.range (restrictBilin B.bilin W)); omega) (by omega) hw
  · have hh := large_pair_kernel A B (by omega)
    rw [Module.finrank_fin_fun] at hh; exact hh

/- The divided square is the four-variable Pfaffian. This definition
commutes with restriction without choosing a new symplectic basis. -/
def gammaTwo (A : Alt2FormOn E) : AltFormOn E 4 where
  toFun v := A.bilin (v 0) (v 1) * A.bilin (v 2) (v 3) +
    A.bilin (v 0) (v 2) * A.bilin (v 1) (v 3) +
    A.bilin (v 0) (v 3) * A.bilin (v 1) (v 2)
  map_update_add' v i x y := by
    have hdec : ‹DecidableEq (Fin 4)› = instDecidableEqFin 4 := Subsingleton.elim _ _
    subst hdec
    fin_cases i <;> simp [map_add] <;> ring
  map_update_smul' v i c x := by
    have hdec : ‹DecidableEq (Fin 4)› = instDecidableEqFin 4 := Subsingleton.elim _ _
    subst hdec
    fin_cases i <;> simp [map_smul] <;> ring
  map_eq_zero_of_eq' v i j he hn := by
    have hh : ∀ x y z, A.bilin x y * A.bilin x z + A.bilin x z * A.bilin x y = 0 :=
      fun x y z => by rw [mul_comm,zmod2_add_self]
    fin_cases i <;> fin_cases j <;> try exact (hn rfl).elim
    all_goals
      norm_num at he
      rw [he]
      simp only [A.alt,zero_mul,mul_zero,zero_add,add_zero]
      try first | exact zmod2_add_self _ | exact hh _ _ _
    all_goals
      simp only [A.symm,mul_comm,zmod2_add_self]
    all_goals first | exact hh _ _ _ | rw [A.symm (v 0) (v 1),mul_comm,zmod2_add_self]

private lemma gamma_step {k : ℕ} (A : Alt2FormOn E) (u : AltFormOn E (k+1))
    (h : wedgeAlt u (gammaTwo A) = 0) (x : E) :
    let K := LinearMap.ker (A.bilin x)
    wedgeAlt ((u.curryLeft x).compLinearMap K.subtype) (gammaTwo (A.restrict K)) = 0 := by
  let K := LinearMap.ker (A.bilin x)
  have hz : ((gammaTwo A).curryLeft x).compLinearMap K.subtype = 0 := by
    apply form3_ext
    intro a b c
    change A.bilin x a.val * _ + A.bilin x b.val * _ + A.bilin x c.val * _ = 0
    rw [show A.bilin x a.val = 0 from a.property,show A.bilin x b.val = 0 from b.property,
        show A.bilin x c.val = 0 from c.property]; simp
  change wedgeAlt ((u.curryLeft x).compLinearMap K.subtype) ((gammaTwo A).compLinearMap K.subtype) = 0
  rw [← wedgeAlt_compLinearMap]
  ext w
  have hh : wedgeAlt u (gammaTwo A) (Matrix.vecCons x (K.subtype ∘ w)) = 0 :=
    congrArg (fun f : AltFormOn E (k+1+4) => f (Matrix.vecCons x (K.subtype ∘ w))) h
  rw [wedge_deriv] at hh
  have he : wedgeAlt u ((gammaTwo A).curryLeft x) (K.subtype ∘ w) = 0 := by
    change (wedgeAlt u ((gammaTwo A).curryLeft x)).compLinearMap K.subtype w = 0
    rw [wedgeAlt_compLinearMap,hz,wedgeAlt_apply]; simp
  rw [he,add_zero] at hh
  exact hh

private lemma ker_drop (A : Alt2FormOn E) (x : E) :
    dim (LinearMap.range A.bilin) ≤
      dim (LinearMap.range (A.restrict (LinearMap.ker (A.bilin x))).bilin) + 2 := by
  have hr := LinearMap.finrank_range_add_finrank_ker (A.bilin x)
  have h := Submodule.finrank_le (LinearMap.range (A.bilin x))
  rw [Module.finrank_self] at h
  exact (finrank_range_restrict_ge _ _).trans (Nat.add_le_add_left (by omega) _)

private lemma gamma_ne (A : Alt2FormOn E) (hr : 4 ≤ dim (LinearMap.range A.bilin)) :
    gammaTwo A ≠ 0 := by
  have hex : ∃ x y, A.bilin x y = 1 := by
    by_contra! hh
    have he : A.bilin = 0 := by
      ext x y; exact (zmod2_eq_zero_or_one _).resolve_right (hh x y)
    rw [he,LinearMap.range_zero,finrank_bot] at hr; omega
  obtain ⟨x,y,he⟩ := hex
  intro h
  let K := LinearMap.ker (A.bilin x)
  have hz : (A.restrict K).bilin = 0 := by
    ext z w
    have ht : gammaTwo A ![x,y,z.val,w.val] = 0 :=
      congrArg (fun a : AltFormOn E 4 => a ![x,y,z.val,w.val]) h
    change A.bilin x y * A.bilin z.val w.val + A.bilin x z.val * _ + A.bilin x w.val * _ = 0 at ht
    rw [he,show A.bilin x z.val = 0 from z.property,show A.bilin x w.val = 0 from w.property,
      zero_mul,zero_mul,add_zero,add_zero,one_mul] at ht
    exact ht
  have hh := ker_drop A x
  rw [hz,LinearMap.range_zero,finrank_bot] at hh; omega

private lemma gamma_one (A : Alt2FormOn E) (hr : 6 ≤ dim (LinearMap.range A.bilin))
    (u : AltFormOn E 1) (h : wedgeAlt u (gammaTwo A) = 0) : u = 0 := by
  ext v
  let x := v 0
  let K := LinearMap.ker (A.bilin x)
  have hh := gamma_step A u h x
  change u v = 0
  rcases zmod2_eq_zero_or_one (u v) with hv|hv
  · exact hv
  exfalso
  apply gamma_ne (A.restrict K) (by have := ker_drop A x; dsimp [K]; omega)
  ext w
  let g := (u.curryLeft x).compLinearMap K.subtype
  have ht := wedge_const g (gammaTwo (A.restrict K)) w
  have hg : g Fin.elim0 = 1 := by
    change u (Matrix.vecCons x _) = 1
    exact (congrArg u (by funext i; fin_cases i; rfl : Matrix.vecCons x _ = v)).trans hv
  rw [hg,one_mul,show wedgeAlt g (gammaTwo (A.restrict K)) = 0 from hh] at ht
  exact ht.symm

omit [FiniteDimensional F E] in
/-- Over the binary field, pointwise containment of zero sets forces proportionality. -/
lemma form_collinear {k : ℕ} (A B : AltFormOn E k) (h : ∀ v, A v = 0 → B v = 0) :
    B = 0 ∨ B = A := by
  induction k with
  | zero =>
    rcases zmod2_eq_zero_or_one (B Fin.elim0) with hb|hb
    · left; ext v; rw [Subsingleton.elim v Fin.elim0]; exact hb
    right; ext v; rw [Subsingleton.elim v Fin.elim0,hb]
    exact ((zmod2_eq_zero_or_one _).resolve_left fun ha => one_ne_zero (hb.symm.trans
      (h Fin.elim0 ha))).symm
  | succ k ih =>
    have he : B.curryLeft = 0 ∨ B.curryLeft = A.curryLeft :=
      uniform_alternative _ _ fun x => ih _ _ fun v => h (Matrix.vecCons x v)
    have inj : ∀ U V : AltFormOn E (k+1), U.curryLeft = V.curryLeft → U = V := by
      intro U V huv
      ext v
      have e := congrArg (fun L : E →ₗ[F] AltFormOn E k => L (v 0) (Fin.tail v)) huv
      rw [AlternatingMap.curryLeft_apply_apply,AlternatingMap.curryLeft_apply_apply] at e
      exact (congrArg U (Fin.cons_self_tail v).symm).trans
        (e.trans (congrArg V (Fin.cons_self_tail v)))
    exact he.imp (inj _ _) (inj _ _)

private lemma double33 (A B : AltFormOn E 3) (x y : E) :
    HasPartRankLe (((wedgeAlt A B).curryLeft x).curryLeft y) 4 := by
  let a := (A.curryLeft x).curryLeft y
  let b := (B.curryLeft x).curryLeft y
  have he : ((wedgeAlt A B).curryLeft x).curryLeft y =
      (wedgeAlt a B + wedgeAlt (A.curryLeft x) (B.curryLeft y)) +
      (wedgeAlt (A.curryLeft y) (B.curryLeft x) + wedgeAlt A b) := by
    ext v
    change wedgeAlt A B (Matrix.vecCons x (Matrix.vecCons y v)) = _
    rw [wedge_deriv]
    change wedgeAlt (A.curryLeft x) B (Matrix.vecCons y v) +
      wedgeAlt A (B.curryLeft x) (Matrix.vecCons y v) = _
    rw [wedge_deriv,wedge_deriv]; rfl
  rw [he]
  exact part_add (part_add (product_one (product_wedge (by decide : 0 < 1) (by decide : 0 < 3) a B))
    (product_one (product_wedge (by decide : 0 < 2) (by decide : 0 < 2) (A.curryLeft x) (B.curryLeft y))))
    (part_add (product_one (product_wedge (by decide : 0 < 2) (by decide : 0 < 2) (A.curryLeft y) (B.curryLeft x)))
      (product_one (product_wedge (by decide : 0 < 3) (by decide : 0 < 1) A b)))

/-- Three contractions. Only the branch differentiating the cubic three times
has a scalar factor. All seven other branches are products of positive degrees. -/
private lemma triple34 (A : AltFormOn E 3) (B : AltFormOn E 4) (x y z : E) :
    HasPartRankLe ((((wedgeAlt A B).curryLeft x).curryLeft y).curryLeft z +
      A ![x,y,z] • B) 7 := by
  have he : (wedgeAlt A B).curryLeft x =
      wedgeAlt B (A.curryLeft x) + wedgeAlt A (B.curryLeft x) := by
    ext v
    rw [AlternatingMap.curryLeft_apply_apply,wedge_deriv,wedgeAlt_comm_eq B (A.curryLeft x)]
    rfl
  rw [he,AlternatingMap.curryLeft_add,LinearMap.add_apply,AlternatingMap.curryLeft_add,
    LinearMap.add_apply,add_right_comm]
  exact part_add (double_product (n:=1) B (A.curryLeft x) y z) (double33 A (B.curryLeft x) y z)

theorem cubic_quartic_partRank_bound (A : AltFormOn E 3) (B : AltFormOn E 4)
    (ha : A ≠ 0) (h : wedgeAlt A B = 0) : partRank B ≤ 7 := by
  obtain ⟨x,y,z,hv⟩ : ∃ x y z, A ![x,y,z] ≠ 0 := by
    by_contra! hh; exact ha (form3_ext hh)
  have e := triple34 A B x y z
  rw [h,(zmod2_eq_zero_or_one _).resolve_left hv,one_smul] at e
  change HasPartRankLe (0 + B) 7 at e
  rw [zero_add] at e
  exact partRank_le e

theorem cubic_wedge_quartic_partRank_rigidity (B : AltFormOn E 4)
    (hb : 8 ≤ partRank B) (A : AltFormOn E 3) (h : wedgeAlt A B = 0) : A = 0 := by
  by_contra ha
  have := cubic_quartic_partRank_bound A B ha h
  omega

/-- The two-cubic relation in WL2A.1, in evaluation form. -/
theorem two_cubic_quartic_eval (A C : AltFormOn E 3) (B D : AltFormOn E 4)
    (h : wedgeAlt A B + wedgeAlt C D = 0) (x y z : E) :
    partRank (A ![x,y,z] • B + C ![x,y,z] • D) ≤ 14 := by
  have hd := congrArg (fun f : AltFormOn E 7 =>
    ((f.curryLeft x).curryLeft y).curryLeft z) h
  simp only [AlternatingMap.curryLeft_add,LinearMap.add_apply,AlternatingMap.curryLeft_zero,
    LinearMap.zero_apply] at hd
  have ht := part_add (triple34 A B x y z) (triple34 C D x y z)
  rw [add_add_add_comm,hd,zero_add] at ht
  exact partRank_le ht

theorem wl2a1 (A C : AltFormOn E 3) (B D : AltFormOn E 4)
    (ha : A ≠ 0) (h : wedgeAlt A B + wedgeAlt C D = 0) :
    ∃ a b : F, (a ≠ 0 ∨ b ≠ 0) ∧ partRank (a • B + b • D) ≤ 14 := by
  obtain ⟨x,y,z,hv⟩ : ∃ x y z, A ![x,y,z] ≠ 0 := by
    by_contra! hh; exact ha (form3_ext hh)
  exact ⟨_,_,Or.inl hv,two_cubic_quartic_eval A C B D h x y z⟩

/-- One more contraction and binary multilinearity give single-quartic rigidity. -/
theorem quartic_partition_rigidity (B : AltFormOn E 4) (hb : 15 ≤ partRank B)
    (D : AltFormOn E 4) (h : wedgeAlt B D = 0) : D = 0 ∨ D = B := by
  apply form_collinear
  intro v hv
  let x := v 0
  let y := v 1
  let z := v 2
  let w := v 3
  have he : wedgeAlt (D.curryLeft x) B + wedgeAlt (B.curryLeft x) D = 0 := by
    ext u
    have e := congrArg (fun f : AltFormOn E 8 => f (Matrix.vecCons x u)) h
    rw [wedge_deriv,wedgeAlt_comm_eq B (D.curryLeft x)] at e
    rw [add_apply,add_comm]
    exact e
  have ht := two_cubic_quartic_eval _ _ _ _ he y z w
  change partRank (D ![x,y,z,w] • B + B ![x,y,z,w] • D) ≤ 14 at ht
  rw [show ![x,y,z,w] = v by funext i; fin_cases i <;> rfl,hv,zero_smul,add_zero] at ht
  by_contra hn
  rw [(zmod2_eq_zero_or_one _).resolve_left hn,one_smul] at ht
  omega

theorem quartic_wedge_kill_bound (B D : AltFormOn E 4) (hd : D ≠ 0)
    (h : wedgeAlt B D = 0) : partRank B ≤ max 14 (partRank D) := by
  by_cases hb : partRank B ≤ 14
  · exact hb.trans (le_max_left _ _)
  rw [(quartic_partition_rigidity B (by omega) D h).resolve_left hd]
  exact le_max_right _ _

private lemma gamma_two (A : Alt2FormOn E) (hr : 8 ≤ dim (LinearMap.range A.bilin))
    (u : AltFormOn E 2) (h : wedgeAlt u (gammaTwo A) = 0) : u = 0 := by
  let a := alt2ToAltForm A
  have he : u = 0 ∨ u = a := by
    apply form_collinear
    intro v hv
    let x := v 0
    let K := LinearMap.ker (A.bilin x)
    let y : K := ⟨v 1,hv⟩
    have hh := gamma_one (A.restrict K) (by have := ker_drop A x; dsimp [K]; omega)
      _ (gamma_step A u h x)
    rw [show v = Matrix.vecCons x (K.subtype ∘ ![y]) by funext i; fin_cases i <;> rfl]
    exact congrArg (fun f : AltFormOn K 1 => f ![y]) hh
  rcases he with he|he
  · exact he
  rw [he] at h
  have hz : A.bilin = 0 := by
    ext x y
    have hd : (gammaTwo A).curryLeft x = wedgeAlt (a.curryLeft x) a := by
      apply form3_ext
      intro b c d
      change _ = wedgeAlt (linToAlt1 (A.bilin x)) a ![b,c,d]
      rw [wedgeAlt_linToAlt1_apply,Fin.sum_univ_three]
      rfl
    have h0 : wedgeAlt a ((gammaTwo A).curryLeft x) = 0 := by
      rw [hd,wedgeAlt_comm_eq a (wedgeAlt (a.curryLeft x) a),
        wedgeAlt_assoc_eq,wedgeAlt_self_eq_zero (by decide) a]
      ext w
      change wedgeAlt _ (0 : AltFormOn E 4) _ = 0
      rw [wedgeAlt_apply]; simp
    have ht : wedgeAlt (a.curryLeft x) (gammaTwo A) = 0 := by
      ext w
      have e := congrArg (fun f : AltFormOn E 6 => f (Matrix.vecCons x w)) h
      rw [wedge_deriv,h0,zero_apply,add_zero] at e
      exact e
    exact congrArg (fun f : AltFormOn E 1 => f ![y]) (gamma_one A (by omega) _ ht)
  rw [hz,LinearMap.range_zero,finrank_bot] at hr; omega

omit [FiniteDimensional F E] in
private lemma shear {k : ℕ} (u : AltFormOn E (k+2)) (x z : E) (t : Fin k → E)
    (c : F) :
    u (Matrix.vecCons (z+c • x) (Matrix.vecCons x t)) =
    u (Matrix.vecCons z (Matrix.vecCons x t)) := by
  have hh : u (Matrix.vecCons x (Matrix.vecCons x t)) = 0 :=
    u.map_eq_zero_of_eq _ (i:=0) (j:=1) rfl Fin.zero_ne_one
  rw [AlternatingMap.map_vecCons_add,AlternatingMap.map_vecCons_smul,hh,smul_zero,add_zero]

omit [FiniteDimensional F E] in
private lemma swap_head {k : ℕ} (u : AltFormOn E (k+2)) (x y : E) (t : Fin k → E) :
    u (Matrix.vecCons x (Matrix.vecCons y t)) = u (Matrix.vecCons y (Matrix.vecCons x t)) := by
  have e := alternatingMap_perm_zmod2 u (Matrix.vecCons x (Matrix.vecCons y t)) (Equiv.swap 0 1)
  refine e.symm.trans (congrArg u ?_)
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      have h₁ : i.succ.succ ≠ (0 : Fin (k+2)) := Fin.succ_ne_zero _
      have h₂ : i.succ.succ ≠ (1 : Fin (k+2)) := Fin.succ_injective _ |>.ne (Fin.succ_ne_zero _)
      simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

omit [FiniteDimensional F E] in
private lemma shear_pair {k : ℕ} (A : Alt2FormOn E) (u : AltFormOn E (k+3))
    (x y z : E) (t : Fin k → E) (hxy : A.bilin x y = 1) :
    ∃ v, A.bilin v x = 0 ∧ A.bilin v y = 0 ∧
      u (Matrix.vecCons z (Matrix.vecCons x (Matrix.vecCons y t))) =
        u (Matrix.vecCons v (Matrix.vecCons x (Matrix.vecCons y t))) ∧
      ∀ w, A.bilin v w = A.bilin z w + A.bilin z x * A.bilin y w + A.bilin z y * A.bilin x w := by
  let r := z + A.bilin z x • y
  let v := r + A.bilin z y • x
  have he : ∀ w, A.bilin v w = A.bilin z w + A.bilin z x * A.bilin y w + A.bilin z y * A.bilin x w :=
    fun w => by simp [v,r,map_add,map_smul]
  refine ⟨v,?_,?_,?_,he⟩
  · rw [he,A.alt,A.symm y x,hxy,mul_one,mul_zero,zmod2_add_self,zero_add]
  · rw [he,A.alt,hxy,mul_zero,add_zero,mul_one,zmod2_add_self]
  have sw : ∀ a, u (Matrix.vecCons a (Matrix.vecCons x (Matrix.vecCons y t))) =
      u (Matrix.vecCons a (Matrix.vecCons y (Matrix.vecCons x t))) :=
    fun a => swap_head (u.curryLeft a) x y t
  dsimp only [v,r]
  rw [shear,sw,sw (z+_),shear]

private lemma gamma_three (A : Alt2FormOn E) (hr : 10 ≤ dim (LinearMap.range A.bilin))
    (u : AltFormOn E 3) (h : wedgeAlt u (gammaTwo A) = 0) : u = 0 := by
  have van : ∀ x y z, A.bilin x y = 0 → A.bilin x z = 0 → u ![x,y,z] = 0 := by
    intro x y z hy hz
    let K := LinearMap.ker (A.bilin x)
    let v : Fin 2 → K := ![⟨y,hy⟩,⟨z,hz⟩]
    have hh := gamma_two (A.restrict K) (by have := ker_drop A x; dsimp [K]; omega)
      _ (gamma_step A u h x)
    rw [show ![x,y,z] = Matrix.vecCons x (K.subtype ∘ v) by funext i; fin_cases i <;> rfl]
    exact congrArg (fun f : AltFormOn K 2 => f v) hh
  have nz : ∀ x y z, A.bilin x y = 1 → u ![z,x,y] = 0 := by
    intro x y z he
    obtain ⟨v,hx,hy,hh,_⟩ := shear_pair A u x y z ![] he
    exact hh.trans (van v x y hx hy)
  apply form3_ext
  intro x y z
  rcases zmod2_eq_zero_or_one (A.bilin x y) with hxy|hxy
  · rcases zmod2_eq_zero_or_one (A.bilin x z) with hxz|hxz
    · exact van x y z hxy hxz
    rw [alt3_swap]; exact nz x z y hxz
  rw [show u ![x,y,z] = u ![x,z,y] from (contractAlt3 u x).symm y z,alt3_swap]
  exact nz x y z hxy

private lemma gamma_four (A : Alt2FormOn E) (hr : 12 ≤ dim (LinearMap.range A.bilin))
    (u : AltFormOn E 4) (h : wedgeAlt u (gammaTwo A) = 0) :
    u = 0 ∨ u = gammaTwo A := by
  have van : ∀ x y z w, A.bilin x y = 0 → A.bilin x z = 0 → A.bilin x w = 0 →
      u ![x,y,z,w] = 0 := by
    intro x y z w hy hz hw
    let K := LinearMap.ker (A.bilin x)
    let v : Fin 3 → K := ![⟨y,hy⟩,⟨z,hz⟩,⟨w,hw⟩]
    have hh := gamma_three (A.restrict K) (by have := ker_drop A x; dsimp [K]; omega)
      _ (gamma_step A u h x)
    rw [show ![x,y,z,w] = Matrix.vecCons x (K.subtype ∘ v) by funext i; fin_cases i <;> rfl]
    exact congrArg (fun f : AltFormOn K 3 => f v) hh
  have nz : ∀ x y z w, A.bilin x y = 1 → gammaTwo A ![x,y,z,w] = 0 → u ![x,y,z,w] = 0 := by
    intro x y z w he hg
    obtain ⟨v,hx,hy,hh,hw⟩ := shear_pair A u x y z ![w] he
    have hw' : A.bilin v w = 0 := by
      change A.bilin x y * A.bilin z w + A.bilin x z * A.bilin y w +
        A.bilin x w * A.bilin y z = 0 at hg
      rw [he,one_mul,mul_comm (A.bilin x w)] at hg
      rw [hw,A.symm z x,A.symm z y,hg]
    have h1 : u ![x,y,z,w] = u ![x,z,y,w] := alt3_swap (u.curryLeft x) y z w
    exact h1.trans ((swap_head u x z ![y,w]).trans (hh.trans (van v x y w hx hy hw')))
  apply form_collinear
  intro v hv
  rw [show v = ![v 0,v 1,v 2,v 3] by funext i; fin_cases i <;> rfl] at hv ⊢
  generalize v 0 = x, v 1 = y, v 2 = z, v 3 = w at hv ⊢
  rcases zmod2_eq_zero_or_one (A.bilin x y) with hxy|hxy
  · rcases zmod2_eq_zero_or_one (A.bilin x z) with hxz|hxz
    · rcases zmod2_eq_zero_or_one (A.bilin x w) with hxw|hxw
      · exact van x y z w hxy hxz hxw
      have e : ∀ f : AltFormOn E 4, f ![x,y,z,w] = f ![x,w,y,z] := fun f =>
        ((contractAlt3 (f.curryLeft x) y).symm z w).trans (alt3_swap (f.curryLeft x) y w z)
      rw [e] at hv ⊢
      exact nz x w y z hxw hv
    have e : ∀ f : AltFormOn E 4, f ![x,y,z,w] = f ![x,z,y,w] := fun f =>
      alt3_swap (f.curryLeft x) y z w
    rw [e] at hv ⊢
    exact nz x z y w hxz hv
  exact nz x y z w hxy hv

private lemma reverse_zero {k : ℕ} (w : AltFormOn E 4) (u : AltFormOn E k)
    (h : u ∈ LinearMap.ker (wedgeBy w k)) : wedgeAlt u w = 0 := by
  change wedgeAlt w u = 0 at h
  rw [wedgeAlt_comm_eq,h]; rfl

theorem gammaTwo_rigidity (A : Alt2FormOn E) (hr : 12 ≤ dim (LinearMap.range A.bilin)) :
    gammaTwo A ≠ 0 ∧ LinearMap.ker (wedgeBy (gammaTwo A) 2) = ⊥ ∧
    LinearMap.ker (wedgeBy (gammaTwo A) 3) = ⊥ ∧
    dim (LinearMap.ker (wedgeBy (gammaTwo A) 4)) = 1 := by
  have hn := gamma_ne A (by omega)
  refine ⟨hn,eq_bot_iff.mpr (fun u hu => gamma_two A (by omega) u (reverse_zero _ _ hu)),
    eq_bot_iff.mpr (fun u hu => gamma_three A (by omega) u (reverse_zero _ _ hu)),?_⟩
  have he : LinearMap.ker (wedgeBy (gammaTwo A) 4) = span F {gammaTwo A} := by
    refine le_antisymm (fun u hu => ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (show gammaTwo A ∈ LinearMap.ker (wedgeBy (gammaTwo A) 4) from
        wedgeAlt_self_eq_zero (by decide) (gammaTwo A))))
    rcases gamma_four A hr u (reverse_zero _ _ hu) with rfl'|rfl'
    · rw [rfl']; exact Submodule.zero_mem _
    · rw [rfl']; exact subset_span (by simp)
  rw [he,finrank_span_singleton hn]

/-- Nontrivial source dimensions below twelve, and full-rank examples in
every even dimension starting at twelve. In dimension four the source is a line. -/
theorem quartic_wedge_quartic_exact_min_dim_12 :
    (∀ N : ℕ, 5 ≤ N → N ≤ 11 → ∀ w : AltFormOn (Fin N → F) 4,
      (if N < 8 then 5 else 69) ≤ dim (LinearMap.ker (wedgeBy w 4))) ∧
    (∀ m : ℕ, 6 ≤ m → ∃ A : Alt2FormOn (Fin (2*m) → F),
      dim (LinearMap.range A.bilin) = 2*m ∧ gammaTwo A ≠ 0 ∧
      LinearMap.ker (wedgeBy (gammaTwo A) 2) = ⊥ ∧ LinearMap.ker (wedgeBy (gammaTwo A) 3) = ⊥ ∧
      dim (LinearMap.ker (wedgeBy (gammaTwo A) 4)) = 1) := by
  constructor
  · intro N hN hN' w
    have : FiniteDimensional F (AltFormOn (Fin N → F) 4) := finiteDimensional_altFormOn _
    have : FiniteDimensional F (AltFormOn (Fin N → F) (4+4)) := finiteDimensional_altFormOn _
    have h := LinearMap.finrank_range_add_finrank_ker (wedgeBy w 4)
    have hl := Submodule.finrank_le (LinearMap.range (wedgeBy w 4))
    rw [finrank_altFormOn,Module.finrank_fin_fun] at h hl
    have hb : (if N < 8 then 5 else 69) + N.choose (4+4) ≤ N.choose 4 := by
      interval_cases N <;> decide
    omega
  · intro m hm
    have hw := galois_kform_obstruction_family_all_s_k 1 m le_rfl (by omega)
    rw [mul_one] at hw
    obtain ⟨ω,_,h,_,_,_⟩ := hw
    have he := h (fun _ => 1) (fun h0 => by have := congrFun h0 0; simp at this)
    rw [Fin.sum_univ_one,one_smul] at he
    exact ⟨ω 0,he,gammaTwo_rigidity _ (by omega)⟩

end
end RhoFloor.Frontier.Track44
