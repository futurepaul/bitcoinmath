module

public import RhoFloor.Frontier.Track44SliceRankCore

/-! # Track 44. Slice-rank thresholds, interpolation and Galois witnesses -/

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

def sliceRankQuadBound (s : ℕ) := 3*s*(s+1)/2+1
def sliceRankCubicBound (s : ℕ) := 2*s^3+(9*s^2+5*s)/2+4

/-- Two fixed vectors suffice. Each mixed term contains one of three linear factors. -/
theorem quad_wedge_cubic_linear_bound {s : ℕ} (τ : Fin s → AltFormOn E 3)
    (hsr : ∀ c : Fin s → F, c ≠ 0 → 3*s+1 ≤ sliceRank (∑ i, c i • τ i))
    (ω : Fin s → Alt2FormOn E)
    (h : ∑ i, wedgeAlt (alt2ToAltForm (ω i)) (τ i) = 0) :
    ∀ i, (ω i).bilin = 0 := by
  intro i
  ext x y
  have hz : (fun j => (ω j).bilin x y) = 0 := by
    by_contra hn
    exact Nat.not_succ_le_self _ ((hsr _ hn).trans (pair_cut_bound _ _ h x y))
  exact congrFun hz i

theorem multiform_quad_wedge_cubic_sliceRank_rigidity {s : ℕ} (τ : Fin s → AltFormOn E 3)
    (hsr : ∀ c : Fin s → F, c ≠ 0 → sliceRankQuadBound s ≤ sliceRank (∑ i, c i • τ i))
    (ω : Fin s → Alt2FormOn E)
    (h : ∑ i, wedgeAlt (alt2ToAltForm (ω i)) (τ i) = 0) :
    ∀ i, (ω i).bilin = 0 := by
  apply quad_wedge_cubic_linear_bound τ _ ω h
  intro c hc
  refine le_trans ?_ (hsr c hc)
  unfold sliceRankQuadBound
  have : 2*(3*s) ≤ 3*s*(s+1) := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) s]
  omega

def jointSliceRank {s k : ℕ} (u : Fin s → AltFormOn E k) : ℕ :=
  sInf {r | ∃ W : Submodule F E, dim E - dim W ≤ r ∧ ∀ i, (u i).compLinearMap W.subtype = 0}

omit [FiniteDimensional F E] in
private lemma swap3 (τ : AltFormOn E 3) (x y z : E) :
    τ ![x,y,z] = τ ![y,x,z] := by
  have h := alternatingMap_perm_zmod2 τ ![x,y,z] (Equiv.swap 0 1)
  rw [show ![x,y,z] ∘ Equiv.swap (0 : Fin 3) 1 = ![y,x,z] by funext j; fin_cases j <;> rfl] at h
  exact h.symm

omit [FiniteDimensional F E] in
private lemma extend_vanish (τ : AltFormOn E 3) (W : Submodule F E)
    (h : ∀ (x : E) (y z : W), τ ![x,y.val,z.val] = 0) (v : E) :
    τ.compLinearMap (W ⊔ span F {v}).subtype = 0 := by
  apply form3_ext
  intro x y z
  have dec : ∀ a : ↥(W ⊔ span F {v}), ∃ w : W, ∃ c : F, a.val = w.val + c • v := by
    intro a
    obtain ⟨w,hw,t,ht,ha⟩ := Submodule.mem_sup.mp a.property
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ht
    exact ⟨⟨w,hw⟩,c,ha.symm⟩
  have vv : ∀ t, τ ![v,v,t] = 0 :=
    fun t => τ.map_eq_zero_of_eq _ (i:=0) (j:=1) rfl (by decide)
  have left : ∀ a b c, τ ![a,b,c] = τ ![a,c,b] :=
    fun a b c => (contractAlt3 τ a).symm b c
  have add : ∀ a b c d (l : F), τ ![a+l • b,c,d] = τ ![a,c,d] + l * τ ![b,c,d] := by
    intro a b c d l
    change τ.curryLeft (a+l • b) ![c,d] = _
    rw [map_add,map_smul,add_apply,smul_apply]; rfl
  have hv : ∀ a b : ↥(W ⊔ span F {v}), τ ![v,a.val,b.val] = 0 := by
    intro a b
    obtain ⟨w,c,ha⟩ := dec a
    obtain ⟨u,d,hb⟩ := dec b
    rw [ha,hb,swap3,add,vv,swap3 τ w.val,left v,swap3 τ v,add,vv,swap3 τ u.val,h]
    simp
  have he : τ ((W ⊔ span F {v}).subtype ∘ ![x,y,z]) = τ ![x.val,y.val,z.val] :=
    congrArg τ (by funext j; fin_cases j <;> rfl)
  change τ ((W ⊔ span F {v}).subtype ∘ ![x,y,z]) = 0
  rw [he]
  obtain ⟨w,c,hx⟩ := dec x
  obtain ⟨u,d,hy⟩ := dec y
  rw [hx,add,hv,hy,swap3,add,swap3 τ u.val,left w.val,swap3 τ w.val,h]
  have hv' := hv ⟨w.val,mem_sup_left w.property⟩ z
  change τ ![v,w.val,z.val] = 0 at hv'
  rw [hv']; simp

theorem multiform_wedge33_kill_bound {s : ℕ} (τ u : Fin s → AltFormOn E 3)
    (h : ∑ i, wedgeAlt (τ i) (u i) = 0) (hu : u ≠ 0) :
    ∃ c : Fin s → F, c ≠ 0 ∧ sliceRank (∑ i, c i • τ i) ≤ jointSliceRank u + 3*s := by
  classical
  let P := fun r => ∃ W : Submodule F E, dim E - dim W ≤ r ∧ ∀ i, (u i).compLinearMap W.subtype = 0
  have hn : {r | P r}.Nonempty := ⟨dim E,⊥,Nat.sub_le _ _,fun i => zero_cut (by decide) _⟩
  obtain ⟨W,hW,hw⟩ : P (jointSliceRank u) := Nat.sInf_mem hn
  have hex : ∃ (v : E) (i : Fin s) (x y : W), u i ![v,x.val,y.val] ≠ 0 := by
    by_contra! hall
    have ht : W = ⊤ := by
      by_contra hne
      obtain ⟨v,hv⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hne)
      have hlt : W < W ⊔ span F {v} :=
        lt_of_le_not_ge le_sup_left (fun hh => hv.2 (hh (mem_sup_right (subset_span (by simp)))))
      have hd := Submodule.finrank_lt_finrank_of_lt hlt
      have hb := Submodule.finrank_le (W ⊔ span F {v})
      have hmin : jointSliceRank u ≤ dim E - dim ↥(W ⊔ span F {v}) :=
        Nat.sInf_le (s := {r | P r}) ⟨_,le_rfl,fun i => extend_vanish _ _ (fun a => hall a i) v⟩
      omega
    subst W
    apply hu; funext i; ext w
    exact congrArg (fun f : AltFormOn (⊤ : Submodule F E) 3 =>
      f fun j => ⟨w j,trivial⟩) (hw i)
  obtain ⟨v,i,x,y,hxy⟩ := hex
  let A := fun j => ((u j).curryLeft v).compLinearMap W.subtype
  let B := fun j => (τ j).compLinearMap W.subtype
  have hs : ∑ j, wedgeAlt (A j) (B j) = 0 := by
    ext w
    let t := W.subtype ∘ w
    have ht : (∑ i, wedgeAlt (τ i) (u i)) (Matrix.vecCons v t) = 0 :=
      congrArg (fun f : AltFormOn E 6 => f (Matrix.vecCons v t)) h
    rw [altFormOn_sum_apply] at ht ⊢
    change _ = (0 : F)
    rw [← ht]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hz : wedgeAlt ((τ j).curryLeft v) (u j) t = 0 := by
      rw [wedgeAlt_apply]
      exact Finset.sum_eq_zero fun S _ => mul_eq_zero_of_right _
        (congrArg (fun f : AltFormOn W 3 => f (fun b => w (S.valᶜ.orderEmbOfFin
          (card_compl_of_card_eq (Finset.mem_powersetCard.mp S.property).2) b))) (hw j))
    rw [wedge_deriv,wedgeAlt_comm_eq (τ j) ((u j).curryLeft v)]
    change _ = wedgeAlt ((τ j).curryLeft v) (u j) t + wedgeAlt ((u j).curryLeft v) (τ j) t
    rw [hz,zero_add]; rfl
  let c := fun j => A j ![x,y]
  refine ⟨c,fun hc => hxy ?_,(sliceRank_le_codim_add_restrict (by decide) _ W).trans
    (Nat.add_le_add hW ?_)⟩
  · have he : A i ![x,y] = 0 := congrFun hc i
    rw [← show Matrix.vecCons v (W.subtype ∘ ![x,y]) = ![v,x.val,y.val] by
      funext j; fin_cases j <;> rfl]
    exact he
  · rw [show (∑ i, c i • τ i).compLinearMap W.subtype = ∑ i, c i • B i by
      ext w; simp [B]]
    exact pair_cut_bound A B hs x y

def combine {s k : ℕ} (τ : Fin s → AltFormOn E k) :
    (Fin s → F) →ₗ[F] AltFormOn E k where
  toFun a := ∑ i, a i • τ i
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum,mul_smul]

omit [FiniteDimensional F E] in
lemma combine_apply {s k : ℕ} (τ : Fin s → AltFormOn E k) (a : Fin s → F) (v : Fin k → E) :
    combine τ a v = ∑ i, a i * τ i v := by
  change (∑ i, a i • τ i) v = _
  rw [altFormOn_sum_apply]; rfl

lemma triple_cut_bound {s : ℕ} (τ u : Fin s → AltFormOn E 3)
    (h : ∑ i, wedgeAlt (τ i) (u i) = 0) (v : Fin 3 → E) :
    sliceRank (combine u (fun i => τ i v) + combine τ (fun i => u i v)) ≤ 6*s := by
  obtain ⟨W,hW,hw⟩ := common_cuts
    (fun p : Fin s × Fin 6 => tripleCuts (τ p.1) (u p.1) (v 0) (v 1) (v 2) p.2)
  refine sliceRank_le ⟨W, by simpa [mul_comm] using hW, ?_⟩
  ext t
  let w := W.subtype ∘ t
  let z := Matrix.vecCons (v 0) (Matrix.vecCons (v 1) (Matrix.vecCons (v 2) w))
  have hz : (∑ i, wedgeAlt (τ i) (u i)) z = 0 :=
    congrArg (fun f : AltFormOn E 6 => f z) h
  change combine u (fun i => τ i v) w + combine τ (fun i => u i v) w = 0
  rw [combine_apply,combine_apply,← Finset.sum_add_distrib,← hz,altFormOn_sum_apply]
  have hv : ![v 0,v 1,v 2] = v := by funext j; fin_cases j <;> rfl
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := cut33_eval (τ i) (u i) (v 0) (v 1) (v 2) w (fun a j => hw (i,a) (t j))
  rw [hv] at hi
  exact hi.symm

lemma sr_sum {ι : Type*} (S : Finset ι) {r : ℕ} (f : ι → AltFormOn E 3)
    (hf : ∀ i, sliceRank (f i) ≤ r) : sliceRank (∑ i ∈ S, f i) ≤ S.card*r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [sliceRank_zero]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,add_mul,one_mul,add_comm (_*r)]
    exact (sliceRank_add (by decide) _ _).trans (Nat.add_le_add (hf _) ih)

private lemma expand_vec {s : ℕ} (a : Fin s → F) : ∑ i, a i • Pi.single i (1 : F) = a := by
  ext j; simp [Finset.sum_apply,Pi.single_apply]

omit [FiniteDimensional F E] in
private lemma eval_span {s : ℕ} (τ : Fin s → AltFormOn E 3)
    (hli : LinearIndependent F τ) :
    span F (Set.range fun v : Fin 3 → E => fun i => τ i v) = ⊤ := by
  let W := span F (Set.range fun v : Fin 3 → E => fun i => τ i v)
  refine top_unique fun a _ => ?_
  apply (Submodule.Quotient.mk_eq_zero W).mp
  apply (Module.forall_dual_apply_eq_zero_iff F _).mp
  intro φ
  let L := φ.comp W.mkQ
  let c := fun i : Fin s => L (Pi.single i 1)
  have he : ∀ b, L b = ∑ i, b i * c i := by
    intro b
    conv_lhs => rw [← expand_vec b]
    simp [map_sum,c]
  have hz : ∑ i, c i • τ i = 0 := by
    ext v
    have hmem : (fun i => τ i v) ∈ W := subset_span ⟨v,rfl⟩
    have h0 := he (fun i => τ i v)
    have hq : W.mkQ (fun i => τ i v) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hmem
    rw [altFormOn_sum_apply]
    change ∑ i, c i * τ i v = 0
    simp only [L,LinearMap.comp_apply,hq,_root_.map_zero] at h0
    exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans h0.symm
  have hc := Fintype.linearIndependent_iff.mp hli c hz
  change L a = 0
  rw [he]; simp [hc]

omit [FiniteDimensional F E] in
lemma sr_independent {s k r : ℕ} (τ : Fin s → AltFormOn E k) (hr : 0 < r)
    (h : ∀ c : Fin s → F, c ≠ 0 → r ≤ sliceRank (∑ i, c i • τ i)) :
    LinearIndependent F τ := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hz : c = 0 := by
    by_contra hn
    have := h c hn
    rw [hc,sliceRank_zero] at this; omega
  exact fun i => congrFun hz i

omit [FiniteDimensional F E] in
private lemma symm_finish {s : ℕ} (τ u : Fin s → AltFormOn E 3)
    (hsr : ∀ c : Fin s → F, c ≠ 0 → 6*s*(s+1)+1 ≤ sliceRank (∑ i, c i • τ i))
    (M : (Fin s → F) →ₗ[F] (Fin s → F))
    (hM : ∀ w, M (fun i => τ i w) = fun i => u i w)
    (hd : ∀ a, sliceRank (combine u a + combine τ (M a)) ≤ s*(6*s)) :
    ∃ C : Fin s → Fin s → F, (∀ i j, C i j = C j i) ∧
      ∀ i, u i = ∑ j, C i j • τ j := by
  let T := fun v : Fin 3 → E => fun i => τ i v
  let U := fun v : Fin 3 → E => fun i => u i v
  let D := combine u + (combine τ).comp M
  change ∀ w, M (T w) = U w at hM
  let C : Fin s → Fin s → F := fun i j => M (Pi.single j 1) i
  have hu : ∀ i, u i = ∑ j, C i j • τ j := by
    intro i
    ext w
    change U w i = _
    rw [← hM,altFormOn_sum_apply]
    conv_lhs => rw [← expand_vec (T w), map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; exact mul_comm _ _
  refine ⟨C,fun i j => ?_,hu⟩
  have hz : (fun k => C i k + C k i) = 0 := by
    by_contra hn
    have he := hsr _ hn
    have hid : ∑ k, (C i k + C k i) • τ k = D (Pi.single i 1) := by
      have h1 : combine u (Pi.single i 1) = u i := by
        simp [combine,Pi.single_apply]
      dsimp only [D,LinearMap.add_apply,LinearMap.comp_apply]
      rw [h1,hu i]
      simp only [add_smul,Finset.sum_add_distrib]
      rfl
    rw [hid] at he
    have : sliceRank (D (Pi.single i 1)) ≤ s*(6*s) := hd (Pi.single i 1)
    nlinarith
  have he : C i j + C j i = 0 := congrFun hz j
  calc C i j = C i j + (C j i + C j i) := by rw [zmod2_add_self,add_zero]
       _ = C j i := by rw [← add_assoc,he,zero_add]

/-- Interpolate on a basis of evaluation vectors. One extra evaluation tests
the interpolant. This gives a quadratic threshold, including 13 at s = 1. -/
theorem cubic_relation {s : ℕ} (τ : Fin s → AltFormOn E 3)
    (hsr : ∀ c : Fin s → F, c ≠ 0 → 6*s*(s+1)+1 ≤ sliceRank (∑ i, c i • τ i))
    (u : Fin s → AltFormOn E 3) (h : ∑ i, wedgeAlt (τ i) (u i) = 0) :
    ∃ C : Fin s → Fin s → F, (∀ i j, C i j = C j i) ∧
      ∀ i, u i = ∑ j, C i j • τ j := by
  classical
  let T := fun v : Fin 3 → E => fun i => τ i v
  let U := fun v : Fin 3 → E => fun i => u i v
  have hli := sr_independent τ (by omega) hsr
  obtain ⟨I,hI,hspan,hind⟩ := exists_linearIndependent F (Set.range T)
  have htop : span F (Set.range ((↑) : I → (Fin s → F))) = ⊤ := by
    rw [Subtype.range_coe,hspan]
    exact eval_span τ hli
  let b : Module.Basis I F (Fin s → F) := Module.Basis.mk hind htop.ge
  have : Fintype I := Fintype.ofFinite _
  have hcard : Fintype.card I = s := by
    rw [← Module.finrank_eq_card_basis b,Module.finrank_fin_fun]
  choose v hv using fun i : I => hI i.property
  have hb : ∀ i, T (v i) = b i := fun i => by simpa [b] using hv i
  let M : (Fin s → F) →ₗ[F] (Fin s → F) := b.constr F (fun i => U (v i))
  have hm : ∀ i, M (b i) = U (v i) := fun i => b.constr_basis F _ _
  let D := combine u + (combine τ).comp M
  have hd : ∀ a, sliceRank (D a) ≤ s*(6*s) := by
    intro a
    have hd' : ∀ i, sliceRank (b.repr a i • D (b i)) ≤ 6*s := by
      intro i
      refine (sliceRank_smul _ _).trans ?_
      change sliceRank (combine u (b i) + combine τ (M (b i))) ≤ _
      rw [hm,← hb]
      exact triple_cut_bound τ u h (v i)
    have hh := sr_sum Finset.univ _ hd'
    rw [Finset.card_univ,hcard] at hh
    conv_lhs => rw [← b.sum_repr a, map_sum]
    simpa only [map_smul] using hh
  have hM : ∀ w, M (T w) = U w := by
    intro w
    have he : M (T w) + U w = 0 := by
      by_contra hn
      have he := hsr _ hn
      have hid : combine τ (M (T w) + U w) =
          D (T w) + (combine u (T w) + combine τ (U w)) := by
        rw [map_add]
        change _ = (combine u (T w) + combine τ (M (T w))) + _
        rw [add_add_add_comm,mod2_add_self,zero_add]
      change _ ≤ sliceRank (combine τ _) at he
      rw [hid] at he
      have hh := (sliceRank_add (by decide) _ _).trans
        (Nat.add_le_add (hd (T w)) (triple_cut_bound τ u h w))
      exact (by nlinarith : ¬ 6*s*(s+1)+1 ≤ s*(6*s)+6*s) (he.trans hh)
    calc
      M (T w) = M (T w) + (U w + U w) := by rw [mod2_add_self,add_zero]
      _ = U w := by rw [← add_assoc,he,zero_add]
  exact symm_finish τ u hsr M hM hd

private lemma card_upper_tri (s : ℕ) :
    Fintype.card { p : Fin s × Fin s // p.1 ≤ p.2 } = s * (s + 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hcard : Fintype.card { p : Fin (s + 1) × Fin (s + 1) // p.1 ≤ p.2 } =
        Fintype.card { p : Fin s × Fin s // p.1 ≤ p.2 } + (s + 1) := by
      let e : { p : Fin (s + 1) × Fin (s + 1) // p.1 ≤ p.2 } ≃
          Sum { p : Fin s × Fin s // p.1 ≤ p.2 } (Fin (s + 1)) :=
        { toFun := fun ⟨⟨a, b⟩, hab⟩ =>
            if hb : b.1 < s then
              Sum.inl ⟨⟨⟨a.1, lt_of_le_of_lt hab hb⟩, ⟨b.1, hb⟩⟩, hab⟩
            else Sum.inr a
          invFun := fun x => match x with
            | Sum.inl ⟨⟨a, b⟩, hab⟩ => ⟨⟨a.castSucc, b.castSucc⟩, hab⟩
            | Sum.inr a => ⟨⟨a, Fin.last s⟩, Fin.le_last a⟩
          left_inv := fun ⟨⟨a, b⟩, hab⟩ => by
            by_cases hb : b.1 < s
            · simp [hb]
            · have hbs : b = Fin.last s := Fin.ext (by dsimp [Fin.last]; omega)
              simp [hbs]
          right_inv := fun x => match x with
            | Sum.inl ⟨⟨a, b⟩, hab⟩ => by simp [b.isLt]
            | Sum.inr a => by simp [Fin.last] }
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
    rw [hcard, ih]
    have heven : 2 ∣ s * (s + 1) := Nat.even_mul_succ_self s |>.two_dvd
    rcases heven with ⟨k, hk⟩
    have h2 : (s + 1) * (s + 1 + 1) = 2 * (k + (s + 1)) := by linarith
    rw [hk, h2]; omega

/-- The triangular dimension computation follows the Track 42 construction,
with independence and surjectivity now coming from exterior slice rank. -/
theorem cubic_rigidity_quadratic_threshold {s : ℕ} (τ : Fin s → AltFormOn E 3)
    (hsr : ∀ c : Fin s → F, c ≠ 0 → 6*s*(s+1)+1 ≤ sliceRank (∑ i, c i • τ i)) :
    (∀ u : Fin s → AltFormOn E 3, ∑ i, wedgeAlt (τ i) (u i) = 0 →
      ∃ C : Fin s → Fin s → F, (∀ i j, C i j = C j i) ∧
        ∀ i, u i = ∑ j, C i j • τ j) ∧
    dim (LinearMap.ker (multiWedgeAlt3 τ)) = s*(s+1)/2 := by
  classical
  have : FiniteDimensional F (AltFormOn E 3) := finiteDimensional_altFormOn 3
  have hτ_li := sr_independent τ (by omega) hsr
  have hmain := cubic_relation τ hsr
  refine ⟨hmain, ?_⟩
  -- Compute exact finrank (ker (multiWedgeAlt3 τ)) = s * (s + 1) / 2 via linear equivalence with upper-triangular matrices!
  let Φ : ({ p : Fin s × Fin s // p.1 ≤ p.2 } → ZMod 2) →ₗ[ZMod 2] LinearMap.ker (multiWedgeAlt3 τ) :=
    { toFun := fun a =>
        ⟨fun i => ∑ j : Fin s, (if h : i ≤ j then a ⟨(i, j), h⟩ else a ⟨(j, i), le_of_not_ge h⟩) • τ j, by
          change ∑ i : Fin s, wedgeAlt (τ i) (∑ j : Fin s, (if h : i ≤ j then a ⟨(i, j), h⟩ else a ⟨(j, i), le_of_not_ge h⟩) • τ j) = 0
          let c : Fin s → Fin s → ZMod 2 := fun i j => if h : i ≤ j then a ⟨(i, j), h⟩ else a ⟨(j, i), le_of_not_ge h⟩
          have hcsym : ∀ i j, c i j = c j i := fun i j => by
            dsimp only [c]; by_cases hij : i ≤ j
            · by_cases hji : j ≤ i
              · have := le_antisymm hij hji; subst this; simp
              · simp [hij, hji]
            · simp [hij, le_of_not_ge hij]
          simp_rw [wedgeAlt_sum_right, wedgeAlt_smul_right]
          rw [← Finset.sum_product', Finset.univ_product_univ]
          have hu : (Finset.univ : Finset (Fin s × Fin s)) =
              (Finset.univ.filter fun p : Fin s × Fin s => p.1 = p.2) ∪
              ((Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2) ∪
               (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1)) := by
            ext p; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
            rcases lt_trichotomy p.1 p.2 with h | h | h <;> tauto
          have hd1 : Disjoint (Finset.univ.filter fun p : Fin s × Fin s => p.1 = p.2)
              ((Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2) ∪
               (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1)) := by
            rw [Finset.disjoint_left]; intro p h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at h1 h2
            rcases h2 with h | h <;> omega
          have hd2 : Disjoint (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2)
              (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1) :=
            Finset.disjoint_left.mpr fun _ h1 h2 => lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          conv_lhs => rw [hu]
          rw [Finset.sum_union hd1, Finset.sum_union hd2]
          have hdg : ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.1 = p.2),
              c p.1 p.2 • wedgeAlt (τ p.1) (τ p.2) = 0 :=
            Finset.sum_eq_zero fun p hp => by rw [(Finset.mem_filter.mp hp).2, wedgeAlt_self_three, smul_zero]
          have hsw : ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.2 < p.1),
              c p.1 p.2 • wedgeAlt (τ p.1) (τ p.2) =
              ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.1 < p.2),
              c p.1 p.2 • wedgeAlt (τ p.1) (τ p.2) :=
            Finset.sum_bij (fun p _ => (p.2, p.1))
              (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
              (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
              (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
              (fun p _ => by
                dsimp only; rw [hcsym p.1 p.2]
                refine congrArg (c p.2 p.1 • ·) ?_
                have hcm := wedgeAlt_comm_eq (τ p.1) (τ p.2)
                ext v; exact congrArg (fun f : AltFormOn E 6 => f v) hcm)
          rw [hdg, zero_add, hsw]; ext v; simp only [add_apply, zero_apply]; exact zmod2_add_self _⟩
      map_add' := fun a₁ a₂ => Subtype.ext (funext fun i => by
        change ∑ j : Fin s, (if h : i ≤ j then a₁ ⟨(i, j), h⟩ + a₂ ⟨(i, j), h⟩ else a₁ ⟨(j, i), le_of_not_ge h⟩ + a₂ ⟨(j, i), le_of_not_ge h⟩) • τ j =
          (∑ j : Fin s, (if h : i ≤ j then a₁ ⟨(i, j), h⟩ else a₁ ⟨(j, i), le_of_not_ge h⟩) • τ j) +
          (∑ j : Fin s, (if h : i ≤ j then a₂ ⟨(i, j), h⟩ else a₂ ⟨(j, i), le_of_not_ge h⟩) • τ j)
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> rw [add_smul])
      map_smul' := fun r a => Subtype.ext (funext fun i => by
        change ∑ j : Fin s, (if h : i ≤ j then r * a ⟨(i, j), h⟩ else r * a ⟨(j, i), le_of_not_ge h⟩) • τ j =
          r • ∑ j : Fin s, (if h : i ≤ j then a ⟨(i, j), h⟩ else a ⟨(j, i), le_of_not_ge h⟩) • τ j
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> rw [mul_smul]) }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro a ha
    ext ⟨⟨i, j⟩, hij⟩
    have hi : ∑ j' : Fin s, (if h : i ≤ j' then a ⟨(i, j'), h⟩ else a ⟨(j', i), le_of_not_ge h⟩) • τ j' = 0 :=
      congrFun (congrArg Subtype.val ha) i
    have hcoeff := Fintype.linearIndependent_iff.mp hτ_li _ hi j
    simpa [hij] using hcoeff
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨u, hu⟩
    obtain ⟨c, hcsym, hcu⟩ := hmain u hu
    refine ⟨fun p => c p.1.1 p.1.2, Subtype.ext (funext fun i => ?_)⟩
    change ∑ j : Fin s, (if h : i ≤ j then c i j else c j i) • τ j = u i
    rw [hcu i]; refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · rfl
    · rw [hcsym j i]
  have heq_dim := (LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩).finrank_eq
  rw [← heq_dim, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Module.finrank_self,
      smul_eq_mul, mul_one, card_upper_tri]

lemma cubic_threshold_le {s : ℕ} (hs : 1 ≤ s) : 6*s*(s+1)+1 ≤ sliceRankCubicBound s := by
  unfold sliceRankCubicBound
  have h : 2*(6*s*(s+1)+1) ≤ 2*(2*s^3+4) + (9*s^2+5*s) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs
    nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) k,Nat.zero_le (k^3)]
  omega

theorem multiform_cubic_wedge_cubic_sliceRank_rigidity {s : ℕ} (hs : 1 ≤ s)
    (τ : Fin s → AltFormOn E 3)
    (hsr : ∀ c : Fin s → F, c ≠ 0 → sliceRankCubicBound s ≤ sliceRank (∑ i, c i • τ i)) :
    (∀ u : Fin s → AltFormOn E 3, ∑ i, wedgeAlt (τ i) (u i) = 0 →
      ∃ C : Fin s → Fin s → F, (∀ i j, C i j = C j i) ∧
        ∀ i, u i = ∑ j, C i j • τ j) ∧
    dim (LinearMap.ker (multiWedgeAlt3 τ)) = s*(s+1)/2 :=
  cubic_rigidity_quadratic_threshold τ fun c hc => (cubic_threshold_le hs).trans (hsr c hc)

/-- A killing subspace contains a nonzero vector unless it already costs
the entire dimension. Its contraction vanishes on the same subspace. -/
lemma sliceRank_ge_of_contractions (τ : AltFormOn E 3) (r : ℕ) (hd : r ≤ dim E)
    (hr : ∀ x, x ≠ 0 → 2*r ≤ dim (LinearMap.range (contractAlt3 τ x).bilin)) :
    r ≤ sliceRank τ := by
  obtain ⟨W,hW,h⟩ := sliceRank_spec (by decide) τ
  by_contra! hl
  obtain ⟨x,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (show 0 < dim W by omega)
  have hh := hr x.val (fun he => hx (Subtype.ext he))
  have hz : restrictBilin (contractAlt3 τ x.val).bilin W = 0 := by
    ext y z
    change τ ![x.val,y.val,z.val] = 0
    rw [← show W.subtype ∘ ![x,y,z] = ![x.val,y.val,z.val] by funext i; fin_cases i <;> rfl]
    exact congrArg (fun g : AltFormOn W 3 => g ![x,y,z]) h
  have := finrank_range_le_two_mul_codim_of_restrict_zero _ _ hz
  omega

theorem galois_det3_and_rimWall42A_sliceRank_witness (s m : ℕ) (hs : 1 ≤ s) (hm : s ≤ m) :
    (∃ τ : Fin s → AltFormOn (Fin (3*m) → F) 3,
      ∀ c : Fin s → F, c ≠ 0 → m ≤ sliceRank (∑ i, c i • τ i)) ∧
    (∃ (τ : AltFormOn (Fin (3+3*m) → F) 3) (v : Fin (3+3*m) → F),
      v ≠ 0 ∧ dim (LinearMap.range (contractAlt3 τ v).bilin) = 2 ∧ m ≤ sliceRank τ) := by
  obtain ⟨τ,h⟩ := galois_det3_multiform_contraction_rank_exact s m hs hm
  obtain ⟨u,v,hv,hr,hu⟩ := low_contraction_rank_cubic_unbounded_kill_codim m (by omega)
  refine ⟨⟨τ,fun c hc => sliceRank_ge_of_contractions _ _
    (by rw [Module.finrank_fin_fun]; omega) (fun x hx => (h c hc x hx).ge)⟩,u,v,hv,hr,?_⟩
  obtain ⟨W,hW,hw⟩ := sliceRank_spec (by decide) u
  rw [Module.finrank_fin_fun] at hW
  exact le_of_not_gt fun hl => hu W (lt_of_le_of_lt hW hl) hw

/-- Add a common radical coordinate without changing a single slice rank. -/
theorem radical_extension {s : ℕ} (τ : Fin s → AltFormOn E 3) :
    ∃ (u : Fin s → AltFormOn (E × F) 3) (v : E × F), v ≠ 0 ∧
      ∀ c : Fin s → F, sliceRank (∑ i, c i • u i) = sliceRank (∑ i, c i • τ i) ∧
        (contractAlt3 (∑ i, c i • u i) v).bilin = 0 := by
  let p := LinearMap.fst F E F
  let j := LinearMap.inl F E F
  refine ⟨fun i => (τ i).compLinearMap p,(0,1),by simp,fun c => ?_⟩
  rw [show (∑ i, c i • (τ i).compLinearMap p) = (∑ i, c i • τ i).compLinearMap p by
    ext v; simp]
  refine ⟨le_antisymm (sliceRank_pull (by decide) _ _) ?_,?_⟩
  · have h := sliceRank_pull (by decide) ((∑ i, c i • τ i).compLinearMap p) j
    rwa [show ((∑ i, c i • τ i).compLinearMap p).compLinearMap j = (∑ i, c i • τ i) by rfl] at h
  · apply LinearMap.ext; intro a; apply LinearMap.ext; intro b
    exact (∑ i, c i • τ i).map_coord_zero (m:=p ∘ ![((0,1) : E × F),a,b]) 0 rfl

-- Laplace expansion with the first column repeated, as in Track 42.
private lemma det4_repeated_col_sum_zero {K : Type*} [CommRing K] [CharP K 2]
    (M : Matrix (Fin 4) (Fin 3) K) (j : Fin 3) :
    ∑ r : Fin 4, M r j * (M.submatrix r.succAbove id).det = 0 := by
  let N : Matrix (Fin 4) (Fin 4) K := fun r c => Fin.cases (M r j) (fun c' => M r c') c
  have hdet0 : N.det = 0 :=
    Matrix.det_zero_of_column_eq (i := 0) (j := j.succ) (Fin.succ_ne_zero j).symm fun r => by simp [N]
  rw [Matrix.det_succ_column_zero] at hdet0
  have hsign : ∀ r : Fin 4, (-1 : K) ^ r.1 = 1 := fun r => by
    have hm1 : (-1 : K) = 1 := by
      have h2 : (1 : K) + 1 = 0 := by
        rw [one_add_one_eq_two]; exact_mod_cast CharP.cast_eq_zero K 2
      calc (-1 : K) = (-1 : K) + (1 + 1) := by rw [h2, add_zero]
        _ = 1 := by ring
    rw [hm1, one_pow]
  rw [← hdet0]; refine Finset.sum_congr rfl fun r _ => ?_
  rw [hsign r, one_mul]; rfl

theorem galois_lin_wedge_cubic_sharp_s (s : ℕ) (hs : 1 ≤ s) :
    ∃ (τ : Fin s → AltFormOn (Fin 3 → GaloisField 2 s) 3)
      (ℓ : Fin s → (Fin 3 → GaloisField 2 s) →ₗ[F] F),
      (∀ c : Fin s → F, c ≠ 0 → sliceRank (∑ i, c i • τ i) = s) ∧
      ℓ ≠ 0 ∧ ∑ i, wedgeAlt (linToAlt1 (ℓ i)) (τ i) = 0 := by
  let L := GaloisField 2 s
  let V := Fin 3 → L
  have : CharP L 2 := charP_of_injective_algebraMap (algebraMap F L).injective 2
  have hd : dim L = s := GaloisField.finrank 2 (by omega)
  let b : Module.Basis (Fin s) F L := (Module.finBasis F L).reindex (finCongr hd)
  let p : V →ₗ[F] L := LinearMap.proj 0
  let j : Fin s := ⟨0,hs⟩
  let f := b.coord j
  let g : L → L →ₗ[F] F := fun y => f.comp (LinearMap.mul F L y)
  let τ := fun i => galoisDet3AltForm s (g (b i))
  let ℓ := fun i => (b.coord i).comp p
  have pair : ∀ x y : L, ∑ i, b.coord i x * g (b i) y = f (x*y) := by
    intro x y
    conv_rhs => rw [← b.sum_repr x,Finset.sum_mul,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc,map_smul]; rfl
  refine ⟨τ,ℓ,fun c hc => ?_,?_,?_⟩
  · let x := b.equivFun.symm c
    have hx : x ≠ 0 := fun he => hc (by rw [← b.equivFun.apply_symm_apply c,show b.equivFun.symm c = 0 from he,_root_.map_zero])
    have hg : g x ≠ 0 := by
      intro he
      have h0 : f (x*(x⁻¹*b j)) = 0 := LinearMap.congr_fun he (x⁻¹*b j)
      simp [f,hx] at h0
    have hsum : (∑ i, c i • τ i) = galoisDet3AltForm s (g x) := by
      ext v
      rw [altFormOn_sum_apply]
      have e : ∀ i, b.coord i x = c i := fun i => congrFun (b.equivFun.apply_symm_apply c) i
      have h := pair x (Matrix.detRowAlternating v)
      simp_rw [e] at h
      exact h
    rw [hsum]
    refine le_antisymm (sliceRank_le ⟨LinearMap.ker p,?_,?_⟩)
      (sliceRank_ge_of_contractions _ _ ?_ (fun v hv =>
        (det3_contraction_rank_exact_of_functional s hs _ hg v hv).ge))
    · have := LinearMap.finrank_range_add_finrank_ker p
      have := Submodule.finrank_le (LinearMap.range p)
      change dim V - dim (LinearMap.ker p) ≤ s
      omega
    · ext v
      change g x (Matrix.of ((LinearMap.ker p).subtype ∘ v)).det = 0
      have hz : (Matrix.of ((LinearMap.ker p).subtype ∘ v)).det = 0 := by
        apply Matrix.det_eq_zero_of_column_eq_zero 0; exact fun r => (v r).property
      rw [hz,_root_.map_zero]
    · change s ≤ dim (Fin 3 → L)
      rw [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        smul_eq_mul,hd]; omega
  · intro hz
    have hh : b.coord j (b j) = 0 := LinearMap.congr_fun (congrFun hz j) (fun _ => b j)
    simp at hh
  · ext v
    rw [altFormOn_sum_apply]
    simp_rw [wedgeAlt_linToAlt1_apply]
    rw [Finset.sum_comm]
    let M : Matrix (Fin 4) (Fin 3) L := Matrix.of v
    have hh := congrArg f (det4_repeated_col_sum_zero M 0)
    rw [map_sum,_root_.map_zero] at hh
    change _ = (0 : F)
    rw [← hh]
    refine Finset.sum_congr rfl fun r _ => ?_
    have he : finSuccAbove1 (m:=3) r = r.succAbove := by
      funext i; fin_cases r <;> fin_cases i <;> rfl
    rw [← pair]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he]; rfl

private lemma hyperplane_through (hd : 3 < dim E) (v : Fin 3 → E) :
    ∃ H : Submodule F E, dim H < dim E ∧ dim E - dim H ≤ 1 ∧ ∀ i, v i ∈ H := by
  have hl : span F (Set.range v) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    have h := finrank_span_range_le_card (K:=F) v
    rw [he,finrank_top] at h; omega
  obtain ⟨f,hf,hV⟩ := Submodule.exists_le_ker_of_lt_top _ hl
  have he : LinearMap.ker f < ⊤ := lt_top_iff_ne_top.mpr (mt LinearMap.ker_eq_top.mp hf)
  have hdim := Submodule.finrank_lt_finrank_of_lt he
  rw [finrank_top] at hdim
  refine ⟨_,hdim,?_,fun i => hV (subset_span ⟨i,rfl⟩)⟩
  have := LinearMap.finrank_range_add_finrank_ker f
  have h := Submodule.finrank_le (LinearMap.range f)
  rw [Module.finrank_self] at h; omega

private lemma keep_independent {s : ℕ} (τ : Fin s → AltFormOn E 3) (u : AltFormOn E 3)
    (hd : 3 < dim E) (hr : ∀ c : Fin s → F, c ≠ 0 → 3 ≤ sliceRank (∑ i, c i • τ i))
    (hu : ∀ c : Fin s → F, u ≠ ∑ i, c i • τ i) :
    ∃ H : Submodule F E, dim H < dim E ∧ dim E - dim H ≤ 1 ∧
      ∀ c : Fin s → F, u.compLinearMap H.subtype ≠ (∑ i, c i • τ i).compLinearMap H.subtype := by
  by_contra! h
  obtain ⟨H,hH,h₁,_⟩ := hyperplane_through hd 0
  obtain ⟨a,ha⟩ := h H hH h₁
  apply hu a
  ext v
  obtain ⟨K,hK,h₂,hv⟩ := hyperplane_through hd v
  obtain ⟨b,hb⟩ := h K hK h₂
  have he : a = b := by
    by_contra hn
    have hab : a+b ≠ 0 := fun hz => hn (by
      calc a = a+(b+b) := by rw [mod2_add_self,add_zero]
           _ = b := by rw [← add_assoc,hz,zero_add])
    have hl := hr _ hab
    have ha' : (u + (∑ i, a i • τ i)).compLinearMap H.subtype = 0 := by
      change u.compLinearMap H.subtype + (∑ i, a i • τ i).compLinearMap H.subtype = 0
      rw [ha]; exact mod2_add_self _
    have hb' : (u + (∑ i, b i • τ i)).compLinearMap K.subtype = 0 := by
      change u.compLinearMap K.subtype + (∑ i, b i • τ i).compLinearMap K.subtype = 0
      rw [hb]; exact mod2_add_self _
    have hm : (∑ i, (a+b) i • τ i) = (u + (∑ i, a i • τ i)) + (u + (∑ i, b i • τ i)) := by
      simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      rw [add_add_add_comm u _ u,mod2_add_self,zero_add]
    rw [hm] at hl
    have := hl.trans ((sliceRank_add (by decide) _ _).trans (Nat.add_le_add
      (sliceRank_le ⟨_,h₁,ha'⟩) (sliceRank_le ⟨_,h₂,hb'⟩)))
    omega
  subst b
  exact congrArg (fun f : AltFormOn K 3 => f fun i => ⟨v i,hv i⟩) hb

omit [FiniteDimensional F E] in
private lemma pull_sum3 {s : ℕ} {D : Type*} [AddCommGroup D] [Module F D]
    (τ : Fin s → AltFormOn E 3) (c : Fin s → F) (p : D →ₗ[F] E) :
    (∑ i, c i • (τ i).compLinearMap p) = (∑ i, c i • τ i).compLinearMap p := by
  ext v; simp

omit [FiniteDimensional F E] in
private lemma pull_syz {s : ℕ} {D : Type*} [AddCommGroup D] [Module F D]
    (τ u : Fin s → AltFormOn E 3) (h : ∑ i, wedgeAlt (τ i) (u i) = 0) (p : D →ₗ[F] E) :
    ∑ i, wedgeAlt ((τ i).compLinearMap p) ((u i).compLinearMap p) = 0 := by
  ext v
  have he := congrArg (fun f : AltFormOn E 6 => f (p ∘ v)) h
  rw [altFormOn_sum_apply] at he ⊢
  simp_rw [← wedgeAlt_compLinearMap]
  exact he

/-- Descend through hyperplanes while retaining an obstruction. At the first
target minimum, a projection back from the original space preserves all ranks. -/
private lemma exact_obstruction (s r : ℕ) (hs : 1 ≤ s) (hr : 3 ≤ r) (d : ℕ) :
    ∀ {D : Type*} [AddCommGroup D] [Module F D] [FiniteDimensional F D],
    dim D = d → ∀ (τ u : Fin s → AltFormOn D 3) (j : Fin s),
    (∀ c : Fin s → F, c ≠ 0 → r ≤ sliceRank (∑ i, c i • τ i)) →
    (∑ i, wedgeAlt (τ i) (u i) = 0) → (∀ c : Fin s → F, u j ≠ ∑ i, c i • τ i) →
    ∃ T U : Fin s → AltFormOn D 3,
      (∀ c : Fin s → F, c ≠ 0 → r ≤ sliceRank (∑ i, c i • T i)) ∧
      (∃ c : Fin s → F, c ≠ 0 ∧ sliceRank (∑ i, c i • T i) = r) ∧
      (∑ i, wedgeAlt (T i) (U i) = 0) ∧ (∀ c : Fin s → F, U j ≠ ∑ i, c i • T i) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro D _ _ _ hd τ u j hτ h hu
    by_cases hex : ∃ c : Fin s → F, c ≠ 0 ∧ sliceRank (∑ i, c i • τ i) = r
    · exact ⟨τ,u,hτ,hex,h,hu⟩
    push Not at hex
    have hl : ∀ c : Fin s → F, c ≠ 0 → r < sliceRank (∑ i, c i • τ i) :=
      fun c hc => lt_of_le_of_ne (hτ c hc) (hex c hc).symm
    have hd' : 3 < dim D := by
      have he := hl (fun _ => 1) (fun h0 => by have := congrFun h0 ⟨0,hs⟩; simp at this)
      exact lt_of_le_of_lt hr (he.trans_le (sliceRank_le ⟨⊥,Nat.sub_le _ _,zero_cut (by decide) _⟩))
    obtain ⟨H,hH,hcod,hn⟩ := keep_independent τ (u j) hd' (fun c hc => hr.trans (hτ c hc)) hu
    have hh : ∀ c : Fin s → F, c ≠ 0 →
        r ≤ sliceRank (∑ i, c i • (τ i).compLinearMap H.subtype) := by
      intro c hc
      rw [pull_sum3]
      have := (hl c hc).trans_le (sliceRank_le_codim_add_restrict (by decide) _ H)
      omega
    obtain ⟨T,U,hT,⟨a,ha,he⟩,hsz,hU⟩ := ih (dim H) (by omega) (D:=H) rfl
      (fun i => (τ i).compLinearMap H.subtype) (fun i => (u i).compLinearMap H.subtype)
      j hh (pull_syz _ _ h _) (fun c => by rw [pull_sum3]; exact hn c)
    obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective H.subtype H.ker_subtype
    have hj : ∀ f : AltFormOn H 3, (f.compLinearMap p).compLinearMap H.subtype = f := by
      intro f; ext v; exact congrArg f (funext fun i => LinearMap.congr_fun hp (v i))
    have eq : ∀ c : Fin s → F,
        sliceRank (∑ i, c i • (T i).compLinearMap p) = sliceRank (∑ i, c i • T i) := by
      intro c; rw [pull_sum3]
      refine le_antisymm (sliceRank_pull (by decide) _ _) ?_
      have he' := sliceRank_pull (by decide) ((∑ i, c i • T i).compLinearMap p) H.subtype
      rwa [hj] at he'
    exact ⟨fun i => (T i).compLinearMap p,fun i => (U i).compLinearMap p,
      fun c hc => (eq c).symm ▸ hT c hc,⟨a,ha,(eq a).trans he⟩,pull_syz T U hsz p,
      fun c hc => hU c (by dsimp only at hc; rw [pull_sum3] at hc; rw [← hj (U j),hc,hj])⟩

theorem galois_cubic_sliceRank_lower_bound_3s (s : ℕ) (hs : 1 ≤ s) :
    ∃ τ u : Fin s → AltFormOn (Fin (9*s) → F) 3,
      (∀ c : Fin s → F, c ≠ 0 → 3*s ≤ sliceRank (∑ i, c i • τ i)) ∧
      (∃ c : Fin s → F, c ≠ 0 ∧ sliceRank (∑ i, c i • τ i) = 3*s) ∧
      (∑ i, wedgeAlt (τ i) (u i) = 0) ∧
      ¬ ∃ C : Fin s → Fin s → F, ∀ i, u i = ∑ j, C i j • τ j := by
  obtain ⟨τ,u,hr,h,hn⟩ := galois_cubic_obstruction_family_all_s s hs
  obtain ⟨j,hj⟩ : ∃ j, ∀ c : Fin s → F, u j ≠ ∑ i, c i • τ i := by
    by_contra! he; choose C hC using he; exact hn ⟨C,hC⟩
  have hl : ∀ c : Fin s → F, c ≠ 0 → 3*s ≤ sliceRank (∑ i, c i • τ i) := by
    intro c hc
    exact sliceRank_ge_of_contractions _ _ (by rw [Module.finrank_fin_fun]; omega)
      fun x hx => by rw [hr c hc x hx]; omega
  obtain ⟨T,U,hT,he,hsz,hU⟩ := exact_obstruction s (3*s) hs (by omega) _ rfl τ u j hl h hj
  exact ⟨T,U,hT,he,hsz,fun ⟨C,hC⟩ => hU (C j) (hC j)⟩

end
end RhoFloor.Frontier.Track44
