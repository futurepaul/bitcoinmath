module

public import RhoFloor.Frontier.Track48VarietyMM
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace RhoFloor.Frontier.Track53
open Finset Module Submodule Track23 Track30 Track35 Track36 Track39 Track42 Track44 Track48
local notation "F" => ZMod 2
local notation "dim" => Module.finrank F

section Light
variable {E : Type} [AddCommGroup E] [Module F E] [Fintype E]

omit [Fintype E] in
private lemma twice (x : E) : x+x = 0 := by
  simpa only [add_smul,one_smul,zero_smul] using
    congrArg (fun c : F => c • x) (zmod2_add_self 1)

private lemma minimum {d : ℕ} {q : E → F} (hq : IsDegLe d q) (hn : q ≠ 0) :
    Fintype.card E ≤ 2^d * wtZ2 q := by
  classical
  have ⟨x,hx⟩ := Function.ne_iff.mp hn
  have h := reed_muller_min_weight hq ⟨x,hx⟩
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at h
  have he : (fun x => q x ≠ 0) = (fun x => q x = 1) := by
    funext x; rcases zmod2_eq_zero_or_one (q x) with h|h <;> simp [h]
  simp only [he] at h
  rw [Module.card_eq_pow_finrank (K:=F),ZMod.card]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show dim E ≤ d + (dim E - d) by omega)).trans (by rw [pow_add]; exact Nat.mul_le_mul_left _ h)

omit [Module F E] in
private lemma overlap (q : E → F) (v : E) :
    wtZ2 (f2Deriv v q) + 2 * wtZ2 (fun x => q x * (1 + f2Deriv v q x)) = 2 * wtZ2 q := by
  have eq : ∑ x, (if q (x+v) = 1 then 1 else 0 : ℕ) = wtZ2 q := by
    rw [wtZ2,card_filter]
    exact Fintype.sum_equiv (Equiv.addRight v) _ _ fun _ => rfl
  have pt : ∀ a b : F, (if b+a = 1 then 1 else 0 : ℕ) +
      2 * (if a*(1+(b+a)) = 1 then 1 else 0) =
      (if a = 1 then 1 else 0) + (if b = 1 then 1 else 0) := by decide
  simp only [wtZ2,card_filter] at eq ⊢
  have h := sum_congr (s₁ := univ) rfl (fun x _ => pt (q x) (q (x+v)))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,eq,← two_mul] at h
  exact h

private abbrev Polar (E : Type) [AddCommGroup E] [Module F E] := E →ₗ[F] E →ₗ[F] F

private def Light (A : Polar E) (q : E → F) : Prop :=
  (∀ x y, A x y = polarForm q x y) ∧ q ≠ 0 ∧ A ≠ 0 ∧
    ∀ x y, q x = 1 → q y = 1 → A (x+y) = 0

private lemma light {q : E → F} (hq : IsDegLe 2 q) (hn : q ≠ 0)
    (hw : 8 * wtZ2 q < 3 * Fintype.card E) : ∃ A, Light A q := by
  obtain ⟨A,hA⟩ := polarForm_bilinear hq
  refine ⟨A,hA,hn,?_,?_⟩
  · intro he
    have h1 := (isDegLe_one_iff_affine q).mpr ((polarForm_eq_zero_iff_affine q).mp
      (by intro x y; rw [← hA,he]; rfl))
    have := minimum h1 hn
    norm_num at this; omega
  intro x y hx hy
  let a := x+y
  have hx' : x+a = y := by rw [show a = x+y from rfl,← add_assoc,twice,zero_add]
  have hd : f2Deriv a q = 0 := by
    by_contra hne
    have h1 := minimum (isDegLe_deriv hq a) hne
    have h2 := minimum (isDegLe_mul hq (isDegLe_add (isDegLe_const 1 1)
      (isDegLe_deriv hq a))) (fun h => by
        have := congrFun h x
        simp [f2Deriv,hx',hx,hy,zmod2_add_self] at this)
    have h3 := overlap q a
    norm_num only [show 2^1 = 2 by decide,show 2^(2+1) = 8 by decide] at h1 h2
    change 8 * wtZ2 (fun x => q x * (1 + f2Deriv a q x)) ≥ Fintype.card E at h2
    omega
  have h (w : E) : q (w+a) = q w := by
    have h : q (w+a) + q w = 0 := congrFun hd w
    exact (eq_neg_of_add_eq_zero_left h).trans (zmod2_neg_eq _)
  ext w
  rw [hA,polarForm_symm,polarForm]
  change q (w+a) + q w + q a + q 0 = 0
  have h0 := h 0
  rw [zero_add] at h0
  rw [h,h0,zmod2_add_self,zero_add,zmod2_add_self]

omit [Fintype E] in
private lemma Light.symm {A : Polar E} {q} (h : Light A q) (x y) : A x y = A y x :=
  by rw [h.1,h.1,polarForm_symm]

omit [Fintype E] in
private lemma Light.alt {A : Polar E} {q} (h : Light A q) (x) : A x x = 0 :=
  by rw [h.1,polarForm_self]

/- A symplectic pair detects every nonzero row of a light quadratic.
Every translate of its four-point plane meets the support. -/
omit [Fintype E] in
private lemma Light.detect {A : Polar E} {q} (h : Light A q) (a b x : E)
    (hab : A a b ≠ 0) (ha : A a x = 0) (hb : A b x = 0) : A x = 0 := by
  have meets (w : E) : ∃ c d : F, q (w + c • a + d • b) = 1 := by
    by_contra! ht
    have hz (c d) := (zmod2_eq_zero_or_one _).resolve_right (ht c d)
    have h0 := hz 0 0
    have h1 := hz 1 0
    have h2 := hz 0 1
    have h3 := hz 1 1
    simp only [zero_smul,one_smul,add_zero] at h0 h1 h2 h3
    have he := LinearMap.congr_fun (map_add A w a) b
    simp only [LinearMap.add_apply,h.1,polarForm,h0,h1,h2,h3] at he
    apply hab
    rw [h.1,polarForm]
    grind [zmod2_add_self]
  obtain ⟨w,hw⟩ := Function.ne_iff.mp h.2.1
  obtain ⟨c,d,hd⟩ := meets (w+x)
  have e := h.2.2.2 w _ ((zmod2_eq_zero_or_one _).resolve_left hw) hd
  rw [← add_assoc,← add_assoc,← add_assoc,twice,zero_add] at e
  have hv (u : E) := LinearMap.congr_fun e u
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    LinearMap.zero_apply] at hv
  have ea := hv a
  have eb := hv b
  rw [h.symm x a,ha,h.alt,h.symm b a] at ea
  rw [h.symm x b,hb,h.alt] at eb
  simp [hab] at ea eb
  simpa [ea,eb] using e

omit [Fintype E] in
private lemma shared {A B C : Polar E} {p q r}
    (hp : Light A p) (hq : Light B q) (hr : Light C r)
    (hs : ∀ x, A x + B x + C x = 0) (ht : A.ker ⊔ B.ker ⊔ C.ker = ⊤) :
    C.ker ≤ A.ker := by
  have equal (x : E) (hx : x ∈ C.ker) : A x = B x := by
    have h := hs x
    rw [show C x = 0 from hx,add_zero] at h
    exact (eq_neg_of_add_eq_zero_left h).trans (by ext; simp)
  intro a ha
  have iso (b : E) (hb : b ∈ C.ker) : A a b = 0 := by
    by_contra hab
    apply hr.2.2.1
    ext x y
    let z := x + A b x • a + A a x • b
    have za : A a z = 0 := by
      have h1 := (zmod2_eq_zero_or_one _).resolve_left hab
      simp [z,hp.alt,h1,zmod2_add_self]
    have zb : A b z = 0 := by
      have h1 := (zmod2_eq_zero_or_one _).resolve_left hab
      simp [z,hp.alt,hp.symm b a,h1,zmod2_add_self]
    have h1 := hp.detect a b z hab za zb
    rw [equal a ha] at hab za
    rw [equal b hb] at zb
    have h2 := hq.detect a b z hab za zb
    have h3 := hs z
    rw [h1,h2,zero_add,zero_add] at h3
    simpa [z,map_add,map_smul,show C a = 0 from ha,show C b = 0 from hb] using
      LinearMap.congr_fun h3 y
  apply LinearMap.mem_ker.mpr
  ext w
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (show w ∈ A.ker ⊔ B.ker ⊔ C.ker by
    rw [ht]; trivial)
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hu
  rw [map_add,map_add,iso v hv,hp.symm a x,show A x = 0 from hx,
    equal a ha,hq.symm a y,show B y = 0 from hy]
  simp

omit [Fintype E] in
private lemma common {A B C : Polar E} {p q r}
    (hp : Light A p) (hq : Light B q) (hr : Light C r)
    (hs : ∀ x, A x + B x + C x = 0) :
    ∃ L : E →ₗ[F] F, L ≠ 0 ∧ A.ker ≤ L.ker ∧ B.ker ≤ L.ker ∧ C.ker ≤ L.ker := by
  have hn : A.ker ⊔ B.ker ⊔ C.ker ≠ ⊤ := by
    intro ht
    have h1 := shared hp hq hr hs ht
    have h3 := shared hr hp hq (fun x => by rw [← hs x]; abel) (by rw [← ht]; ac_rfl)
    exact hp.2.2.1 (LinearMap.ker_eq_top.mp (top_unique (by
      rw [← ht]; exact sup_le (sup_le le_rfl (h3.trans h1)) h1)))
  obtain ⟨L,hL,hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  exact ⟨L,hL,(le_sup_left.trans le_sup_left).trans hle,
    (le_sup_right.trans le_sup_left).trans hle,le_sup_right.trans hle⟩
end Light

section Flats
variable {E U : Type} [AddCommGroup E] [Module F E] [Fintype E]
  [AddCommGroup U] [Module F U] [Fintype U]

omit [Fintype E] in
private theorem avoidFiber {q : E → F} {A : Polar E} (h : Light A q)
    (L : E →ₗ[F] F) (hle : A.ker ≤ L.ker) :
    ∃ t : F, ∀ w, L w = t → q w = 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp h.2.1
  refine ⟨L x + 1,fun w hw => ?_⟩
  by_contra hn
  have he : L (x+w) = 0 := hle (show x+w ∈ A.ker from
    h.2.2.2 x w ((zmod2_eq_zero_or_one _).resolve_left hx) ((zmod2_eq_zero_or_one _).resolve_left hn))
  rw [map_add,hw,← add_assoc,zmod2_add_self,zero_add] at he
  exact one_ne_zero he

omit [Module F E] in
private lemma light_plane (q : U → E → F) (hU : 8 ≤ Fintype.card U)
    (hm : ∀ u, u ≠ 0 → Fintype.card E ≤ 4 * wtZ2 (q u))
    (hw : 4 * ∑ u, wtZ2 (q u) ≤ Fintype.card E * Fintype.card U) :
    ∃ a b : U, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      8 * wtZ2 (q a) < 3 * Fintype.card E ∧ 8 * wtZ2 (q b) < 3 * Fintype.card E ∧
      8 * wtZ2 (q (a+b)) < 3 * Fintype.card E := by
  classical
  let S := univ.filter (fun u => u ≠ 0 ∧ 8 * wtZ2 (q u) < 3 * Fintype.card E)
  let n := Fintype.card E
  have hd : ∀ u, 3*n ≤ 8*wtZ2 (q u) + (if u ∈ S then n else 0) +
      (if u = 0 then 3*n else 0) := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    have h := hm u hu
    simp [S,hu,n]; split <;> omega
  have h := sum_le_sum (s := univ) (fun u _ => hd u)
  simp only [sum_add_distrib,← mul_sum,sum_ite_mem,univ_inter,sum_const,card_univ,smul_eq_mul,
    sum_ite_eq',mem_univ,ite_true] at h
  have hn : 0 < n := Fintype.card_pos
  change 4 * _ ≤ n * Fintype.card U at hw
  have hh : Fintype.card U < 2*S.card := by
    by_contra! hn'
    nlinarith [Nat.mul_le_mul_right n hn',Nat.mul_le_mul_right n hU]
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  have hi : ¬ Disjoint S (S.image (a + ·)) := by
    intro hd
    have hc := card_le_univ (S ∪ S.image (a + ·))
    rw [card_union_of_disjoint hd,card_image_of_injective _ (add_right_injective a)] at hc
    omega
  obtain ⟨_,hab,hm⟩ := not_disjoint_iff.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hm
  have h1 := (mem_filter.mp ha).2
  have h2 := (mem_filter.mp hb).2
  have h3 := (mem_filter.mp hab).2
  exact ⟨a,b,h1.1,h2.1,fun he => h3.1 (by rw [he,twice]),h1.2,h2.2,h3.2⟩

private def ZeroFlat (f : E → F) (W : Submodule F E) := ∃ z, ∀ x ∈ W, f (x+z) = 0

private theorem enlarge {f : E → F} {W V : Submodule F E} (hWV : IsCompl W V)
    (z : E) (hz : ∀ w ∈ W, f (w+z) = 0)
    (a b : V) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (L : W →ₗ[F] F) (hL : L ≠ 0)
    (s t u : F) (hs : ∀ w : W, L w = s → f (w.val+a.val+z) = 0)
    (ht : ∀ w : W, L w = t → f (w.val+b.val+z) = 0)
    (hu : ∀ w : W, L w = u → f (w.val+(a.val+b.val)+z) = 0) :
    ∃ W' : Submodule F E, ZeroFlat f W' ∧ dim W < dim W' := by
  classical
  obtain ⟨e,he⟩ : ∃ e, L e = 1 := by
    by_contra! h
    exact hL (LinearMap.ext fun x => (zmod2_eq_zero_or_one _).resolve_right (h x))
  let c := s+t+u
  let P : L.ker × F × F →ₗ[F] W :=
    L.ker.subtype.comp (LinearMap.fst ..) +
      ((LinearMap.fst F F F).comp (LinearMap.snd ..)).smulRight ((s+c) • e) +
      ((LinearMap.snd F F F).comp (LinearMap.snd ..)).smulRight ((t+c) • e)
  let Q : L.ker × F × F →ₗ[F] V :=
    ((LinearMap.fst F F F).comp (LinearMap.snd ..)).smulRight a +
      ((LinearMap.snd F F F).comp (LinearMap.snd ..)).smulRight b
  let J := (prodEquivOfIsCompl W V hWV).toLinearMap.comp (P.prod Q)
  have hin : Function.Injective J := by
    apply (injective_iff_map_eq_zero J).mpr
    rintro ⟨x,i,j⟩ h
    have hh := (prodEquivOfIsCompl W V hWV).map_eq_zero_iff.mp h
    have hq : i • a + j • b = 0 := congrArg Prod.snd hh
    have hp : x.val + i • ((s+c) • e) + j • ((t+c) • e) = 0 := congrArg Prod.fst hh
    rcases zmod2_eq_zero_or_one i with rfl|rfl <;> rcases zmod2_eq_zero_or_one j with rfl|rfl <;>
      simp [ha,hb] at hq hp
    · exact Prod.ext hp rfl
    · exact (hab ((eq_neg_of_add_eq_zero_left hq).trans
        ((eq_neg_of_add_eq_zero_left (twice b)).symm))).elim
  refine ⟨J.range,⟨(c • e).val + z,?_⟩,?_⟩
  · rintro _ ⟨⟨x,i,j⟩,rfl⟩
    let w := P (x,i,j) + c • e
    have hval : L w = i*(s+c)+j*(t+c)+c := by
      change L (x.val + i • ((s+c) • e) + j • ((t+c) • e) + c • e) = _
      simp [map_add,show L x.val = 0 from x.property,he]
    have hrewrite : J (x,i,j) + ((c • e).val + z) =
        w.val + (i • a.val+j • b.val) + z := by
      change (P (x,i,j)).val + (i • a.val+j • b.val) + _ =
        ((P (x,i,j)).val + (c • e).val) + _ + _
      abel
    rw [hrewrite]
    rcases zmod2_eq_zero_or_one i with rfl|rfl <;> rcases zmod2_eq_zero_or_one j with rfl|rfl
    · simpa using hz w.val w.property
    · simpa using ht w (by rw [hval]; simp [add_assoc,zmod2_add_self])
    · simpa using hs w (by rw [hval]; simp [add_assoc,zmod2_add_self])
    · simpa using hu w (by rw [hval]; unfold c; grind [zmod2_add_self])
  · rw [LinearMap.finrank_range_of_inj hin,Module.finrank_prod,Module.finrank_prod,
      Module.finrank_self]
    have h := L.finrank_range_add_finrank_ker
    have hl := L.range.finrank_le
    rw [Module.finrank_self] at hl
    omega

private theorem flat_bound {f : E → F} (hf : IsDegLe 3 f)
    (hw : 4 * wtZ2 f ≤ Fintype.card E) (W : Submodule F E)
    (hz : ∀ w ∈ W, f w = 0) (maximal : ∀ W', ZeroFlat f W' → dim W' ≤ dim W) :
    dim E - dim W ≤ 2 := by
  classical
  by_contra! hdim
  obtain ⟨V,hV⟩ := Submodule.exists_isCompl W
  let q (v : V) (w : W) := f (w.val + v.val)
  have hn (v : V) (hv : v ≠ 0) : q v ≠ 0 := by
    intro he
    have hle := maximal (W ⊔ span F {v.val}) (by
      refine ⟨0,fun x hx => ?_⟩
      obtain ⟨y,hy,z,hz',rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz'
      rcases zmod2_eq_zero_or_one c with rfl|rfl
      · simpa using hz y hy
      · simp only [one_smul,add_zero]; exact congrFun he ⟨y,hy⟩)
    have hm : v.val ∈ W := (Submodule.eq_of_le_of_finrank_le le_sup_left hle).symm ▸
      (show v.val ∈ W ⊔ span F {v.val} from mem_sup_right (subset_span (by simp)))
    exact hv (Subtype.ext (show v.val ∈ (⊥ : Submodule F E) from
      hV.inf_eq_bot ▸ (show v.val ∈ W ⊓ V from ⟨hm,v.property⟩)))
  have hq (v : V) : IsDegLe 2 (q v) := by
    have eq : q v = fun w : W => f2Deriv v.val f (W.subtype w) := by
      funext w; simp [q,f2Deriv,hz w.val w.property]
    rw [eq]
    exact isDegLe_comp_linear W.subtype (isDegLe_deriv hf _)
  have hv8 : 8 ≤ Fintype.card V := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W V
    rw [hV.inf_eq_bot,hV.sup_eq_top,finrank_top,finrank_bot] at h
    rw [Module.card_eq_pow_finrank (K:=F),ZMod.card]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ dim V by omega)
  have ht : 4 * ∑ v, wtZ2 (q v) ≤ Fintype.card W * Fintype.card V := by
    have he : wtZ2 f = ∑ v, wtZ2 (q v) := by
      simp only [wtZ2,card_filter]
      rw [sum_comm,← Fintype.sum_prod_type' (fun w v => if q v w = 1 then 1 else (0:ℕ))]
      exact Fintype.sum_equiv (prodEquivOfIsCompl W V hV).toEquiv.symm _ _ fun x =>
        congrArg (fun t => if f t = 1 then 1 else (0:ℕ))
          ((prodEquivOfIsCompl W V hV).apply_symm_apply x).symm
    rw [← he,← Fintype.card_prod,Fintype.card_congr (prodEquivOfIsCompl W V hV).toEquiv]
    exact hw
  obtain ⟨a,b,ha,hb,hab,h1,h2,h3⟩ := light_plane q hv8
    (fun v hv => minimum (hq v) (hn v hv)) ht
  have hab' : a+b ≠ 0 := fun h => hab ((eq_neg_of_add_eq_zero_left h).trans
    (eq_neg_of_add_eq_zero_left (twice b)).symm)
  obtain ⟨A,hA⟩ := light (hq _) (hn a ha) h1
  obtain ⟨B,hB⟩ := light (hq _) (hn b hb) h2
  obtain ⟨C,hC⟩ := light (hq _) (hn _ hab') h3
  have hsum : ∀ x, A x + B x + C x = 0 := by
    intro x; ext y
    have h := hf ![a.val,b.val,x.val,y.val] 0
    change f2Deriv a.val (f2Deriv b.val (f2Deriv x.val (f2Deriv y.val f))) 0 = 0 at h
    simp only [LinearMap.add_apply,hA.1,hB.1,hC.1,LinearMap.zero_apply,polarForm,q,
      Submodule.coe_add,Submodule.coe_zero,zero_add]
    simp only [f2Deriv_two_eq,zero_add,hz _ (W.add_mem x.property y.property),
      hz _ x.property,hz _ y.property,hz _ W.zero_mem] at h
    simp only [add_comm,add_left_comm,add_assoc] at h ⊢
    simpa only [add_zero,zero_add] using h
  obtain ⟨L,hL,hA',hB',hC'⟩ := common hA hB hC hsum
  obtain ⟨s,hs⟩ := avoidFiber hA L hA'
  obtain ⟨t,ht⟩ := avoidFiber hB L hB'
  obtain ⟨u,hu⟩ := avoidFiber hC L hC'
  obtain ⟨W',hw',hgt⟩ := enlarge hV 0 (by simpa using hz) a b ha hb hab L hL s t u
    (by simpa using hs) (by simpa using ht) (by simpa [q] using hu)
  exact (not_lt_of_ge (maximal W' hw')) hgt

theorem quarter_weight_sliceRank_le_two {f : E → F} (hf : IsDegLe 3 f)
    (hw : 4 * wtZ2 f ≤ Fintype.card E) : sliceRank (topFormOn 3 f hf) ≤ 2 := by
  classical
  let S := univ.filter (ZeroFlat f)
  have hn : S.Nonempty := by
    obtain ⟨x,hx⟩ : ∃ x, f x = 0 := by
      by_contra! h
      have hall (x : E) := (zmod2_eq_zero_or_one _).resolve_left (h x)
      simp [wtZ2,hall] at hw
      have := Fintype.card_pos (α := E)
      omega
    exact ⟨⊥,mem_filter.mpr ⟨mem_univ _,x,by simpa using hx⟩⟩
  obtain ⟨W,hW,hm⟩ := exists_max_image S (fun W => dim W) hn
  obtain ⟨z,hz⟩ := (mem_filter.mp hW).2
  let g (x : E) := f (x+z)
  have hg : IsDegLe 3 g := isDegLe_comp_affine LinearMap.id z hf
  have hwg : wtZ2 g = wtZ2 f := by
    simp only [wtZ2,card_filter]
    exact Fintype.sum_equiv (Equiv.addRight z) _ _ fun _ => rfl
  have hle := flat_bound hg (hwg.symm ▸ hw) W hz (by
    rintro V ⟨y,hy⟩
    exact hm V (mem_filter.mpr ⟨mem_univ _,y+z,fun x hx => by rw [← add_assoc]; exact hy x hx⟩))
  refine sliceRank_le ⟨W,hle,?_⟩
  ext v
  have eq : (fun w : W => f (W.subtype w + z)) = 0 := funext fun w => hz w w.property
  have h := f2DerivIter_comp_affine W.subtype z v f 0
  rw [eq,map_zero,zero_add] at h
  have hh := hf (Fin.cons z (W.subtype ∘ v)) 0
  change f2DerivIter (W.subtype ∘ v) f (0+z) + f2DerivIter (W.subtype ∘ v) f 0 = 0 at hh
  have he : f2DerivIter v (0 : W → F) 0 = 0 := isDegLe_const 2 0 _ _
  rw [zero_add,← show f2DerivIter v (0 : W → F) 0 = f2DerivIter (W.subtype ∘ v) f z from h,
    he,zero_add] at hh
  exact hh
end Flats

theorem rm3_product_coset_sliceRank_le_two {n : ℕ} {u v : (Fin n → F) → F}
    (hu : IsDegLe 3 u) (hv : IsDegLe 3 v) (hp : IsDegLe 3 (u*v)) :
    ∃ a b : F, sliceRank (topFormOn 3 (u*v) hp + a • topFormOn 3 u hu +
      b • topFormOn 3 v hv) ≤ 2 := by
  obtain ⟨b,a,h⟩ := exists_quarter_weight_fiber u v
  let g := fun x => (u x + b) * (v x + a)
  have he : g = u*v + (fun x => a * u x) + (fun x => b * v x) + (fun _ => a*b) := by
    ext; simp [g]; ring
  have hg : IsDegLe 3 g := he.symm ▸ isDegLe_add
    (isDegLe_add (isDegLe_add hp (isDegLe_smul a hu)) (isDegLe_smul b hv)) (isDegLe_const 3 _)
  have ht : topFormOn 3 g hg = topFormOn 3 (u*v) hp + a • topFormOn 3 u hu +
      b • topFormOn 3 v hv := by
    ext w
    simp only [topFormOn_apply,add_apply,smul_apply,smul_eq_mul]
    rw [he]
    simp only [f2DerivIter_add,Pi.add_apply,f2DerivIter_smul,
      show f2DerivIter w (fun _ => b) 0 = 0 from isDegLe_const 2 _ w _,mul_zero,add_zero]
  refine ⟨a,b,ht ▸ quarter_weight_sliceRank_le_two hg ?_⟩
  rwa [card_fin_fun_zmod2]

section Prefix
variable {n m r : ℕ}
local notation "V" => Fin n → F

abbrev IsDeg3Program (P : MCProgram n m) := IsDegLeProgram 3 P

def circuitOutput (C : MCCircuit n r) (x : V) (i : Fin r) : F :=
  boolToZ2 (C.eval (fun j => z2ToBool (x j)) i)

def combine (f : (Fin n → F) → Fin r → F) (c : Fin r → F) (x : V) := ∑ i, c i * f x i

private theorem affine_prefix (P : MCProgram n m) (p : ℕ) (hp : p ≤ m) :
    ∃ W : Submodule F (Fin n → F), dim (Fin n → F) - dim W ≤ p ∧
      ∀ i : Fin (n+m), i.val < n+p → IsDegLe 1 (fun x : W => P.wireZ2 i x.val) := by
  induction p with
  | zero =>
    refine ⟨⊤,by simp,fun i hi => ?_⟩
    let L : (Fin n → F) →ₗ[F] F := LinearMap.proj ⟨i.val,hi⟩
    have he : P.wireZ2 i = L := funext fun x => mcProgram_input_wire_eq P ⟨i.val,hi⟩ x
    rw [he]
    exact isDegLe_linear 1 le_rfl (L.comp (⊤ : Submodule F (Fin n → F)).subtype)
  | succ p ih =>
    obtain ⟨W,hw,ha⟩ := ih (by omega)
    obtain ⟨A,B,hAB⟩ := mcProgram_gate_wire_eq_mul P p hp
    let g (A : MCAffine (n+p)) (x : W) := boolToZ2 A.const +
      ∑ j : Fin (n+p), boolToZ2 (A.mask j) * P.wireZ2 ⟨j.val,by omega⟩ x.val
    have hg (A) : IsDegLe 1 (g A) := isDegLe_affine_wire_comb P W _ _ (by omega) _
      (fun j => ha _ j.isLt)
    obtain ⟨L,t,ht⟩ := (isDegLe_one_iff_affine _).mp (hg A)
    let U := L.ker.map W.subtype
    have hle : U ≤ W := by rintro _ ⟨x,_,rfl⟩; exact x.property
    let I := Submodule.inclusion hle
    refine ⟨U,?_,fun i hi => ?_⟩
    · have h := L.finrank_range_add_finrank_ker
      have hl := L.range.finrank_le
      rw [Module.finrank_self] at hl
      rw [finrank_map_subtype_eq]; omega
    by_cases hj : i.val < n+p
    · exact isDegLe_comp_linear I (ha i hj)
    have he : (fun x : U => P.wireZ2 i x.val) = fun x : U => t * g B (I x) := by
      rw [show i = ⟨n+p,by omega⟩ from Fin.ext (by dsimp; omega)]
      funext x
      rw [hAB]
      change g A (I x) * g B (I x) = _
      have hl : I x ∈ L.ker := by
        obtain ⟨w,hw,he⟩ := x.property
        rwa [show I x = w from Subtype.ext he.symm]
      rw [ht,show L (I x) = 0 from hl,zero_add]
    rw [he]
    exact isDegLe_smul _ (isDegLe_comp_linear I (hg B))

/-- Cancel the last r−1 columns by rank-nullity, then use one linear
restriction per earlier gate. This argument allows unrestricted wires. -/
private theorem affine_combination_prefix (C : MCCircuit n r) (hr : 1 ≤ r) :
    ∃ (c : Fin r → F) (W : Submodule F (Fin n → F)), c ≠ 0 ∧
      dim (Fin n → F) - dim W ≤ C.mcSize + 1 - r ∧
      IsDegLe 1 (fun x : W => combine (circuitOutput C) c x.val) := by
  classical
  let p := C.mcSize + 1 - r
  have hp : p ≤ C.mcSize := by unfold p; omega
  obtain ⟨W,hW,ha⟩ := affine_prefix C.program p hp
  let b (j : Fin (n+C.mcSize)) (i : Fin r) := boolToZ2 ((C.outputs i).mask j)
  let L : (Fin r → F) →ₗ[F] Fin (C.mcSize-p) → F :=
    { toFun := fun c j => ∑ i, c i * b ⟨n+p+j.val,by omega⟩ i
      map_add' := by intros; ext; simp [add_mul,sum_add_distrib]
      map_smul' := by intros; ext; simp [mul_sum,mul_assoc] }
  have hk : L.ker ≠ ⊥ := by
    intro he
    have h := L.finrank_range_add_finrank_ker
    have hl := L.range.finrank_le
    rw [he,finrank_bot,Module.finrank_fin_fun] at h
    rw [Module.finrank_fin_fun] at hl
    unfold p at *; omega
  obtain ⟨c,hc,hn⟩ := exists_mem_ne_zero_of_ne_bot hk
  refine ⟨c,W,hn,hW,?_⟩
  have he : (fun x : W => combine (circuitOutput C) c x.val) = fun x : W =>
      (∑ i, c i * boolToZ2 (C.outputs i).const) +
      ∑ j, (∑ i, c i * b j i) * C.program.wireZ2 j x.val := by
    funext x
    simp only [combine,circuitOutput,MCCircuit.eval,MCAffine.eval,boolToZ2_z2ToBool,
      MCAffine.evalZ2,mul_add,sum_add_distrib,mul_sum,b,MCProgram.wireZ2,sum_mul,mul_assoc]
    rw [sum_comm (γ := Fin (n+C.mcSize))]
  rw [he]
  apply isDegLe_add_fun (isDegLe_const _ _)
  apply isDegLe_sum
  intro j _
  by_cases hj : j.val < n+p
  · exact isDegLe_smul _ (ha j hj)
  have hz : ∑ i, c i * b j i = 0 := by
    let l : Fin (C.mcSize-p) := ⟨j.val-(n+p),by omega⟩
    have h := congrFun (show L c = 0 from hc) l
    change ∑ i, c i * b ⟨n+p+l.val,by omega⟩ i = 0 at h
    rwa [show (⟨n+p+l.val,by omega⟩ : Fin (n+C.mcSize)) = j from Fin.ext (by dsimp [l]; omega)] at h
  simp only [hz,zero_mul]; exact isDegLe_const _ _

theorem isDeg3Program_arbitrary_depth_sliceRank_prefix_lb (C : MCCircuit n r)
    (hr : 1 ≤ r) (hC : IsDeg3Program C.program) (f : (Fin n → F) → Fin r → F)
    (he : circuitOutput C = f) (S : ℕ) (hS : 1 ≤ S)
    (hs : ∀ (c : Fin r → F), c ≠ 0 → ∀ h : IsDegLe 3 (combine f c),
      S ≤ sliceRank (topFormOn 3 (combine f c) h)) :
    r + (S+1)/2 - 1 ≤ C.mcSize ∧ r + S - 1 ≤ C.mcSize := by
  subst f
  obtain ⟨c,W,hc,hw,h⟩ := affine_combination_prefix C hr
  have hd (i : Fin r) : IsDegLe 3 (fun x => circuitOutput C x i) := by
    simp only [circuitOutput,MCCircuit.eval,MCAffine.eval,boolToZ2_z2ToBool,MCAffine.evalZ2]
    exact isDegLe_affine_comb _ _ _ hC
  have hg : IsDegLe 3 (combine (circuitOutput C) c) :=
    isDegLe_sum univ _ fun i _ => isDegLe_smul _ (hd i)
  have hu : sliceRank (topFormOn 3 _ hg) ≤ C.mcSize + 1 - r := by
    apply sliceRank_le
    refine ⟨W,hw,?_⟩
    ext v
    have hh := isDegLe_mono (show 1 ≤ 2 by decide) h v 0
    change f2DerivIter v (fun x => combine (circuitOutput C) c (W.subtype x)) 0 = 0 at hh
    rw [f2DerivIter_comp_linear W.subtype v (combine (circuitOutput C) c),map_zero] at hh
    exact hh
  have := hs c hc hg
  omega
end Prefix

section Determinant
variable {E : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E] {m : ℕ}

/-- Dimension estimate for three independently filtered rows. -/
private theorem row_bound (τ : AltFormOn E 3) (hd : dim E = 3*m)
    (hr : ∀ x, x ≠ 0 → dim (contractAlt3 τ x).bilin.range = 2*m)
    (A B C : Submodule F E)
    (h : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, τ ![x,y,z] = 0) :
    dim A + dim B + dim C ≤ 6*m := by
  have aux (X Y Z : Submodule F E) (hx : X ≠ ⊥)
      (hz : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, τ ![x,y,z] = 0) : dim Y + dim Z ≤ 4*m := by
    obtain ⟨x,hx,hne⟩ := exists_mem_ne_zero_of_ne_bot hx
    let L := (contractAlt3 τ x).bilin
    have hle : (L.comp Y.subtype).range ≤ Z.dualAnnihilator := by
      rintro _ ⟨y,rfl⟩
      exact (Submodule.mem_dualAnnihilator _).mpr (hz x hx y y.property)
    have hk : (L.comp Y.subtype).ker.map Y.subtype ≤ L.ker := by
      rintro _ ⟨y,hy,rfl⟩; exact hy
    have hk' := finrank_mono hk
    rw [finrank_map_subtype_eq] at hk'
    have hZ : dim Z + dim Z.dualAnnihilator = dim E := Subspace.finrank_add_finrank_dualAnnihilator_eq Z
    have hleZ : dim (L.comp Y.subtype).range ≤ dim Z.dualAnnihilator := finrank_mono hle
    have := (L.comp Y.subtype).finrank_range_add_finrank_ker
    have := L.finrank_range_add_finrank_ker
    have : dim L.range = 2*m := hr _ hne
    omega
  have ha := A.finrank_le
  have hb := B.finrank_le
  have hc := C.finrank_le
  by_cases h1 : A = ⊥
  · rw [h1,finrank_bot]; omega
  by_cases h2 : B = ⊥
  · rw [h2,finrank_bot]; omega
  by_cases h3 : C = ⊥
  · rw [h3,finrank_bot]; omega
  have := aux A B C h1 h
  have := aux B A C h2 (fun x hx y hy z hz => by rw [alt3_swap]; exact h _ hy _ hx _ hz)
  have := aux C A B h3 (fun x hx y hy z hz => by
    rw [alt3_swap]
    exact ((contractAlt3 τ y).symm x z).trans (h _ hy _ hz _ hx))
  omega

omit [FiniteDimensional F E] in
private theorem on_subspace {G : Type} [AddCommGroup G] [Module F G] [FiniteDimensional F G]
    (S : Submodule F G) (L : G →ₗ[F] E) :
    dim (S.map L) + dim ↥(S ⊓ L.ker) = dim S := by
  have h := (L.comp S.subtype).finrank_range_add_finrank_ker
  have he : (L.comp S.subtype).ker.map S.subtype = S ⊓ L.ker := by
    ext x
    exact ⟨fun ⟨y,hy,e⟩ => e ▸ (show y.val ∈ S ⊓ L.ker from ⟨y.property,hy⟩),
      fun hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩⟩
  rw [← he,finrank_map_subtype_eq]
  rwa [LinearMap.range_comp,Submodule.range_subtype] at h

private theorem flag_bound {n : ℕ} (τ : AltFormOn E 3) (hd : dim E = 3*m)
    (hr : ∀ x, x ≠ 0 → dim (contractAlt3 τ x).bilin.range = 2*m)
    (e : (Fin n → F) ≃ₗ[F] E × E × E) (W : Submodule F (Fin n → F))
    (h : IsDegLe 1 (fun x : W => τ ![(e x.val).1,(e x.val).2.1,(e x.val).2.2])) :
    dim W ≤ 6*m := by
  let U : W →ₗ[F] E × E × E := e.toLinearMap.comp W.subtype
  let R : W →ₗ[F] E × E := (LinearMap.snd F E (E × E)).comp U
  let Z : W →ₗ[F] E := (LinearMap.snd F E E).comp R
  let Y := (LinearMap.fst F E E).comp R
  let X := (LinearMap.fst F E (E × E)).comp U
  let S := Z.ker ⊓ Y.ker
  have he := row_bound τ hd hr (S.map X) (Z.ker.map Y) Z.range (by
    rintro _ ⟨x,⟨hxz,hxy⟩,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,rfl⟩
    let f (u : W) := τ ![X u,Y u,Z u]
    have dx : f2Deriv x f = fun u => τ ![X x,Y u,Z u] := by
      funext u
      simp only [f2Deriv,f,map_add,show Z x = 0 from hxz,show Y x = 0 from hxy,add_zero]
      change τ.curryLeft (X u + X x) ![Y u,Z u] +
        τ.curryLeft (X u) ![Y u,Z u] = τ.curryLeft (X x) ![Y u,Z u]
      rw [map_add,add_apply,add_comm _ (τ.curryLeft (X x) _),add_assoc,zmod2_add_self,add_zero]
    have hh : f2Deriv y (f2Deriv x f) z = 0 := h ![y,x] z
    rw [dx] at hh
    simp only [f2Deriv,map_add,show Z y = 0 from hy,add_zero] at hh
    let B := (contractAlt3 τ (X x)).bilin
    change B (Y z + Y y) (Z z) + B (Y z) (Z z) = 0 at hh
    rw [map_add,LinearMap.add_apply,add_comm _ (B (Y y) _),add_assoc,zmod2_add_self,add_zero] at hh
    exact hh)
  have hi : S ⊓ X.ker = ⊥ := by
    apply eq_bot_iff.mpr
    rintro x ⟨⟨hz,hy⟩,hx⟩
    change x = 0
    apply Subtype.ext
    apply e.injective
    rw [Submodule.coe_zero,map_zero]
    exact Prod.ext (show X x = 0 from hx) (Prod.ext (show Y x = 0 from hy) (show Z x = 0 from hz))
  have h1 := on_subspace S X
  rw [hi,finrank_bot] at h1
  have h2 := on_subspace Z.ker Y
  have := Z.finrank_range_add_finrank_ker
  unfold S at *
  omega

abbrev Row (m : ℕ) := Fin 3 → GaloisField 2 m

def detOutput (e : (Fin (9*m) → F) ≃ₗ[F] Row m × Row m × Row m)
    (b : GaloisField 2 m ≃ₗ[F] (Fin m → F)) (x : Fin (9*m) → F) :=
  b (Matrix.detRowAlternating ![(e x).1,(e x).2.1,(e x).2.2])

theorem galois_det3 (m : ℕ) (hm : 1 ≤ m)
    (e : (Fin (9*m) → F) ≃ₗ[F] Row m × Row m × Row m)
    (b : GaloisField 2 m ≃ₗ[F] (Fin m → F)) (C : MCCircuit (9*m) m)
    (h : circuitOutput C = detOutput e b) :
    (5*m+1)/2 - 1 ≤ C.mcSize ∧ 4*m - 1 ≤ C.mcSize := by
  obtain ⟨c,W,hc,hw,hf⟩ := affine_combination_prefix C hm
  rw [h] at hf
  let L : GaloisField 2 m →ₗ[F] F :=
    { toFun := fun y => ∑ i, c i * b y i
      map_add' := by intros; simp [mul_add,sum_add_distrib]
      map_smul' := by intros; simp [mul_sum,mul_left_comm] }
  have hl : L ≠ 0 := by
    intro he
    apply hc; ext i
    have h0 := LinearMap.congr_fun he (b.symm (Pi.single i 1))
    simpa [L,Pi.single_apply] using h0
  have hd : dim (Row m) = 3*m := by
    simp [Row,Module.finrank_pi_fintype,GaloisField.finrank 2 (show m ≠ 0 by omega)]
  have hb := flag_bound (galoisDet3AltForm m L) hd
    (det3_contraction_rank_exact_of_functional m hm L hl) e W hf
  rw [Module.finrank_fin_fun] at hw
  omega
end Determinant

section Balls
variable {E I : Type} [AddCommGroup E] {d : ℕ}

/-- A degree-d function on a Boolean cube is determined by the points
of weight at most d. The generating directions may repeat. -/
private theorem ball (v : I → E) (S : Finset I) {f : E → F} (hf : IsDegLe d f)
    (hz : ∀ T ⊆ S, T.card ≤ d → f (∑ i ∈ T, v i) = 0) : f (∑ i ∈ S, v i) = 0 := by
  classical
  induction S using Finset.induction_on generalizing d f with
  | empty => exact hz _ (by simp) (by simp)
  | @insert i S hi ih =>
    have h0 := ih hf (fun T hT => hz T (hT.trans (subset_insert ..)))
    rw [sum_insert hi,add_comm]
    suffices h : f2Deriv (v i) f (∑ j ∈ S, v j) = 0 by
      simpa only [f2Deriv,h0,add_zero] using h
    cases d with
    | zero => exact hf ![v i] _
    | succ d =>
      apply ih (isDegLe_deriv hf _)
      intro T hT ht
      have hn : i ∉ T := fun h => hi (hT h)
      have h := hz (insert i T) (insert_subset_insert i hT) (by rw [card_insert_of_notMem hn]; omega)
      rw [sum_insert hn,add_comm] at h
      rw [f2Deriv,h,hz _ (hT.trans (subset_insert ..)) (by omega),zero_add]
end Balls

section Avoid
variable {N r s : ℕ}
abbrev Square (N : ℕ) := Matrix (Fin N) (Fin N) F

def f2Degree (P : Square N → F) := sInf {d | IsDegLe d P}

private theorem degree_spec (P : Square N → F) : IsDegLe (f2Degree P) P := by
  classical
  let val (i : Fin N × Fin N) : Square N →ₗ[F] F :=
    { toFun := fun A => A i.1 i.2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let g (A : Square N) (i : Fin N × Fin N) (B : Square N) := (1+val i A) + val i B
  have hd (A : Square N) : IsDegLe (∑ _ : Fin N × Fin N, 1)
      (fun B => ∏ i, g A i B) :=
    deg_prod48 univ _ (fun _ => 1) (fun i _ =>
      isDegLe_add_fun (isDegLe_const 1 _) (isDegLe_linear 1 le_rfl (val i)))
  have he (A B : Square N) : (∏ i, g A i B) = if A = B then 1 else 0 := by
    split
    · subst B; simp [g,add_assoc,zmod2_add_self]
    · rename_i h
      obtain ⟨i,j,hij⟩ : ∃ i j, A i j ≠ B i j := by by_contra! h0; exact h (Matrix.ext h0)
      apply prod_eq_zero (mem_univ (i,j))
      change 1 + A i j + B i j = 0
      revert hij; generalize A i j = a; generalize B i j = b; revert a b; decide
  have h := isDegLe_sum univ (fun A B => P A * ∏ i, g A i B)
    (fun A _ => isDegLe_smul _ (hd A))
  simp [he] at h
  exact Nat.sInf_mem (s := {d | IsDegLe d P}) ⟨_,h⟩

def sparsity (B : Square N) := (univ.filter fun i : Fin N × Fin N => B i.1 i.2 ≠ 0).card

def RigidityImage (N r s : ℕ) (M : Square N) : Prop :=
  ∃ A B : Square N, A.rank ≤ r ∧ sparsity B ≤ s ∧ M = A + B

private def atom (M : Square N) (i : Fin N × Fin N) := Matrix.single i.1 i.2 (M i.1 i.2)

private theorem atom_bound (M : Square N) (T : Finset (Fin N × Fin N)) :
    (∑ i ∈ T, atom M i).rank ≤ T.card ∧ sparsity (∑ i ∈ T, atom M i) ≤ T.card := by
  classical
  let A : Matrix (Fin N) T F := Matrix.of fun j i => if i.val.1 = j then M i.val.1 i.val.2 else 0
  let B : Matrix T (Fin N) F := Matrix.of fun i j => if i.val.2 = j then 1 else 0
  constructor
  · have he : (∑ i ∈ T, atom M i) = A*B := by
      ext j k
      rw [Matrix.sum_apply,Matrix.mul_apply,← T.sum_attach]
      refine sum_congr rfl fun i _ => ?_
      simp [A,B,atom,Matrix.single_apply,ite_and]; split_ifs <;> rfl
    rw [he]
    exact (Matrix.rank_mul_le_left A B).trans (by simpa using A.rank_le_card_width)
  · apply card_le_card
    intro i hi
    by_contra h
    apply (mem_filter.mp hi).2
    rw [Matrix.sum_apply]
    apply sum_eq_zero
    intro j hj
    have hn : ¬ (j.1 = i.1 ∧ j.2 = i.2) := fun he => h ((Prod.ext he.1 he.2) ▸ hj)
    simp [atom,hn]

theorem avoid_isRigidityGen_min_deg_ge (_hr : r < N) (P : Square N → F) (hp : P ≠ 0)
    (hz : ∀ M, RigidityImage N r s M → P M = 0) : r+s+1 ≤ f2Degree P := by
  classical
  by_contra! h
  apply hp
  ext M
  have he : ∑ i, atom M i = M := by
    rw [Fintype.sum_prod_type]; exact (Matrix.matrix_eq_sum_single M).symm
  change P M = 0
  conv_lhs => rw [← he]
  apply ball (atom M) _ (degree_spec P)
  intro T _ ht
  obtain ⟨A,hA,hc⟩ := exists_subset_card_eq (s := T) (min_le_right r T.card)
  refine hz _ ⟨∑ i ∈ A, atom M i,∑ i ∈ T \ A, atom M i,?_,?_,by rw [add_comm,sum_sdiff hA]⟩
  · exact (atom_bound M A).1.trans (by omega)
  · exact (atom_bound M _).2.trans (by rw [card_sdiff_of_subset hA]; omega)

theorem valiant_min_degree (hN : 0 < N) (P : Square N → F) (hp : P ≠ 0)
    (hz : ∀ M, RigidityImage N (N/4) (N*N/16) M → P M = 0) :
    N*N/16 + N/4 + 1 ≤ f2Degree P := by
  rw [add_comm (N*N/16)]
  exact avoid_isRigidityGen_min_deg_ge (by omega) P hp hz

def sylvester (k : ℕ) : Matrix (Fin k → F) (Fin k → F) F :=
  Matrix.of fun x y => ∑ i, x i * y i

theorem sylvester_hadamard_f2_rank_eq_log (k : ℕ) : (sylvester k).rank = k := by
  let B : Matrix (Fin k → F) (Fin k) F := Matrix.of fun x i => x i
  have he : sylvester k = B * B.transpose := by ext; rfl
  apply le_antisymm
  · rw [he]; exact (Matrix.rank_mul_le_left _ _).trans (by simpa using B.rank_le_card_width)
  let e (i : Fin k) : Fin k → F := Pi.single i (1 : F)
  have hi : (sylvester k).submatrix e e = 1 := by
    ext i j
    simp [sylvester,e,Pi.single_apply,Matrix.one_apply,eq_comm]
  have h := (sylvester k).rank_submatrix_le e e
  rwa [hi,Matrix.rank_one,Fintype.card_fin] at h
end Avoid

section Immunity
variable {k : ℕ}

/-- Exact algebraic immunity. A nonzero annihilator of one color
vanishes everywhere on that fiber. -/
def HasAI (P : (Fin k → F) → F) (t : ℕ) : Prop :=
  (∃ (b : F) (q : (Fin k → F) → F), IsDegLe t q ∧ q ≠ 0 ∧ ∀ x, P x = b → q x = 0) ∧
    ∀ (b : F) (q : (Fin k → F) → F), IsDegLe (t-1) q → (∀ x, P x = b → q x = 0) → q = 0

def gatePredicate (x : Fin 3 → F) := x 2 + x 0 * x 1
def goldreich4 (x : Fin 4 → F) := x 0 + x 1 + x 2 * x 3
def maj5 (x : Fin 5 → F) : F := if 3 ≤ (univ.filter fun i => x i = 1).card then 1 else 0

private lemma quadratic_ai (P : (Fin k → F) → F) (a b z : Fin k → F)
    (hd : IsDegLe 2 P) (hz : P z = 1)
    (hf : ∀ x, P (x+z) = P x + 1)
    (h0 : P (a+b) = 1)
    (hp : P 0 = 0 ∧ P a = 0 ∧ P b = 0) : HasAI P 2 := by
  refine ⟨⟨0,P,hd,fun h => one_ne_zero (hz.symm.trans (congrFun h z)),fun _ h => h⟩,?_⟩
  intro t q hq h
  obtain ⟨L,c,hc⟩ := (isDegLe_one_iff_affine q).mp hq
  have hl : L z = 0 := by
    rcases zmod2_eq_zero_or_one t with rfl|rfl
    · have e := h 0 hp.1
      have ea := h a hp.2.1
      have eb := h b hp.2.2
      have eab := h (a+b+z) (by rw [hf,h0,zmod2_add_self])
      simp only [hc,map_add,map_zero] at e ea eb eab
      grind [zmod2_add_self]
    · have e := h z hz
      have ea := h (a+z) (by rw [hf,hp.2.1,zero_add])
      have eb := h (b+z) (by rw [hf,hp.2.2,zero_add])
      have eab := h (a+b) h0
      simp only [hc,map_add] at e ea eb eab
      grind [zmod2_add_self]
  ext x
  by_cases hx : P x = t
  · exact h x hx
  have h' := h (x+z) (by rw [hf]; exact (show ∀ s t : F, s ≠ t → s+1 = t by decide) _ _ hx)
  simpa only [hc,map_add,hl,add_zero,Pi.zero_apply] using h'

private lemma coord (i : Fin k) : IsDegLe 1 (fun x : Fin k → F => x i) :=
  isDegLe_linear 1 le_rfl (LinearMap.proj i : (Fin k → F) →ₗ[F] F)

theorem gate_ai_two : HasAI gatePredicate 2 := by
  apply quadratic_ai _ ![1,0,0] ![0,1,0] ![0,0,1]
  · exact isDegLe_add_fun (isDegLe_mono (by decide : 1 ≤ 2) (coord 2))
      (isDegLe_mul (coord 0) (coord 1))
  · decide
  · intro x; simp [gatePredicate]; ring
  · decide
  · decide

theorem goldreich_ai_two : HasAI goldreich4 2 := by
  apply quadratic_ai _ ![0,0,1,0] ![0,0,0,1] ![1,0,0,0]
  · exact isDegLe_add_fun (isDegLe_mono (by decide : 1 ≤ 2) (isDegLe_add_fun (coord 0) (coord 1)))
      (isDegLe_mul (coord 2) (coord 3))
  · decide
  · intro x; simp [goldreich4]; ring
  · decide
  · decide

private theorem majBall (b : F) (x : Fin 5 → F) (T : Finset (Fin 5)) (ht : T.card ≤ 2) :
    maj5 ((∑ i ∈ T, Pi.single i (x i) : Fin 5 → F) + fun _ => b) = b := by
  let y : Fin 5 → F := (∑ i ∈ T, Pi.single i (x i)) + fun _ => b
  have hv (i) (hi : i ∉ T) : y i = b := by simp [y,Finset.sum_apply,Pi.single_apply,hi]
  let S := univ.filter fun i => y i = 1
  change (if 3 ≤ S.card then (1:F) else 0) = b
  rcases zmod2_eq_zero_or_one b with hb|hb
  · have hle : S ⊆ T := by
      intro i hi
      by_contra hn
      have := (mem_filter.mp hi).2
      rw [hv _ hn,hb] at this
      exact zero_ne_one this
    have := card_le_card hle
    rw [ite_eq_right (by omega),hb]
  · have hle : univ \ T ⊆ S := fun i hi =>
      mem_filter.mpr ⟨mem_univ _,(hv _ (mem_sdiff.mp hi).2).trans hb⟩
    have h := card_le_card hle
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at h
    rw [ite_eq_left (by omega),hb]

theorem maj5_ai_three : HasAI maj5 3 := by
  refine ⟨⟨0,fun x => x 0 * x 1 * x 2,isDegLe_mul (isDegLe_mul (coord 0) (coord 1)) (coord 2),
    fun h => by simpa using congrFun h (fun _ => 1),?_⟩,?_⟩
  · intro x hx
    by_contra hn
    have hle : ({0,1,2} : Finset (Fin 5)) ⊆ univ.filter (fun i => x i = 1) := by
      simp at hn ⊢
      have h0 := zmod2_eq_zero_or_one (x 0)
      have h1 := zmod2_eq_zero_or_one (x 1)
      have h2 := zmod2_eq_zero_or_one (x 2)
      grind
    have hc := card_le_card hle
    rw [show ({0,1,2} : Finset (Fin 5)).card = 3 by decide] at hc
    simp [maj5,hc] at hx
  · intro b q hq h
    ext x
    let y : Fin 5 → F := fun _ => b
    let v (i : Fin 5) : Fin 5 → F := Pi.single i ((x-y) i)
    have he : (∑ i, v i) + y = x := by
      ext i
      simp [v,Finset.sum_apply,Pi.single_apply]
    have hh := ball v univ (isDegLe_comp_affine LinearMap.id y hq)
      (fun T _ ht => h _ (majBall b (x-y) T ht))
    simpa only [LinearMap.id_apply,he,Pi.zero_apply] using hh

theorem ai_ge_three_submodular_threshold (k t : ℕ) :
    ((k:ℚ) - t/2 < (k:ℚ) - 1 ↔ 3 ≤ t) ∧ HasAI gatePredicate 2 ∧
      HasAI goldreich4 2 ∧ HasAI maj5 3 := by
  refine ⟨?_,gate_ai_two,goldreich_ai_two,maj5_ai_three⟩
  rw [show ((k:ℚ) - t/2 < (k:ℚ) - 1) ↔ (2:ℚ) < t by constructor <;> intro h <;> linarith]
  exact_mod_cast (show 2 < t ↔ 3 ≤ t by omega)
end Immunity

def booleanIdeal (ι : Type) : Ideal (MvPolynomial ι F) :=
  Ideal.span (Set.range fun i : ι => MvPolynomial.X i ^ 2 - MvPolynomial.X i)

theorem frobenius_mod_boolean {ι : Type} (P : MvPolynomial ι F) :
    P^2 - P ∈ booleanIdeal ι := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [← map_pow,sq,zmod2_mul_self,sub_self]
    exact Ideal.zero_mem _
  | add p q hp hq =>
    rw [show (p+q)^2 - (p+q) = (p^2-p) + (q^2-q) by
      rw [add_sq, two_mul,add_mul,twice,add_zero]; ring]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    let x : MvPolynomial ι F := MvPolynomial.X i
    have hx : x^2-x ∈ booleanIdeal ι := Ideal.subset_span ⟨i,rfl⟩
    change (p*x)^2-p*x ∈ _
    rw [show (p*x)^2-p*x = x^2*(p^2-p)+p*(x^2-x) by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hp) (Ideal.mul_mem_left _ _ hx)

theorem frobenius_sq_formal_grad_zero {ι : Type} (P : MvPolynomial ι F) :
    (∀ x : ι → F, MvPolynomial.eval x (P^2) = MvPolynomial.eval x P) ∧
    (∀ i, MvPolynomial.pderiv i (P^2) = 0) := by
  constructor
  · intro x; rw [map_pow,sq,zmod2_mul_self]
  · intro i; rw [sq,MvPolynomial.pderiv_mul,mul_comm,twice]

def mod3Adder (a b c d : F) : F × F :=
  let p := (a+b)*(c+d)
  let q := a*c
  let r := b*d
  (a+c+p+q,b+d+p+r)

def adderComponent (i : Bool) (x : Fin 4 → F) : F :=
  let y := mod3Adder (x 0) (x 1) (x 2) (x 3)
  if i then y.1 else y.2

theorem mod3_adder_3and_deg2 :
    (∀ a b c d : F, a*b = 0 → c*d = 0 →
      let y := mod3Adder a b c d
      y.1*y.2 = 0 ∧ (y.1.val + 2*y.2.val)%3 = (a.val + 2*b.val + c.val + 2*d.val)%3) ∧
    (∀ i, IsDegLe 2 (adderComponent i) ∧ ¬ IsDegLe 1 (adderComponent i)) := by
  refine ⟨by decide,fun i => ⟨?_,?_⟩⟩
  · have h := isDegLe_mul (isDegLe_add_fun (coord (0 : Fin 4)) (coord 1))
      (isDegLe_add_fun (coord 2) (coord 3))
    cases i
    · exact isDegLe_add_fun (isDegLe_add_fun (isDegLe_mono (by decide : 1 ≤ 2)
        (isDegLe_add_fun (coord 1) (coord 3))) h) (isDegLe_mul (coord 1) (coord 3))
    · exact isDegLe_add_fun (isDegLe_add_fun (isDegLe_mono (by decide : 1 ≤ 2)
        (isDegLe_add_fun (coord 0) (coord 2))) h) (isDegLe_mul (coord 0) (coord 2))
  · intro h
    have ht := h ![![1,0,0,0],![0,0,0,1]] 0
    cases i <;> revert ht <;> decide

end RhoFloor.Frontier.Track53
