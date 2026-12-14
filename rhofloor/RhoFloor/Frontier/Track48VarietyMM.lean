module

public import RhoFloor.Frontier.Track44

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track48

open scoped BigOperators Matrix
open Module Submodule AlternatingMap
open RhoFloor.Frontier.Track23 RhoFloor.Frontier.Track30 RhoFloor.Frontier.Track35
open RhoFloor.Frontier.Track36 RhoFloor.Frontier.Track39 RhoFloor.Frontier.Track42
open RhoFloor.Frontier.Track44

noncomputable section

local notation "F" => ZMod 2
local notation "dim" => Module.finrank F
variable {E : Type*} [AddCommGroup E] [Module F E]

/-- Finite differences give the minimum weight bound without choosing coordinates. -/
theorem reed_muller_min_weight [FiniteDimensional F E] {d : ℕ} {f : E → F}
    (hf : IsDegLe d f) (hne : ∃ x, f x ≠ 0) :
    2^(dim E-d) ≤ Nat.card {x // f x ≠ 0} := by
  classical
  let : Finite E := Module.finite_of_finite F
  let : Fintype E := Fintype.ofFinite E
  induction d generalizing f with
  | zero =>
    obtain ⟨x,hx⟩ := hne
    have h : ∀ y, f y ≠ 0 := by
      intro y hy
      have h := hf ![y-x] x
      change f (x + (y-x)) + f x = 0 at h
      simp [hy,hx] at h
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp [h,Module.card_eq_pow_finrank (K:=F) (V:=E),ZMod.card]
  | succ d ih =>
    by_cases he : ∃ a x, f2Deriv a f x ≠ 0
    · obtain ⟨a,x,hx⟩ := he
      have h := ih (isDegLe_deriv hf a) ⟨x,hx⟩
      let S := {x // f x ≠ 0}
      let g : {x // f2Deriv a f x ≠ 0} → S ⊕ S := fun y =>
        if h : f y.val = 0 then .inl ⟨y.val+a,by simpa [f2Deriv,h] using y.property⟩
        else .inr ⟨y.val,h⟩
      have hg : Function.Injective g := by
        intro y z h
        unfold g at h
        split_ifs at h
        · exact Subtype.ext (add_right_cancel (congrArg (fun t : S => t.val) (Sum.inl.inj h)))
        · exact Subtype.ext (congrArg (fun t : S => t.val) (Sum.inr.inj h))
      have hle := Nat.card_le_card_of_injective g hg
      rw [Nat.card_sum] at hle
      by_cases hd : d < dim E
      · rw [show dim E-d = dim E-(d+1)+1 by omega,pow_succ] at h
        change 2^(dim E-(d+1)) ≤ Nat.card S
        omega
      · obtain ⟨y,hy⟩ := hne
        have : Nonempty {x // f x ≠ 0} := ⟨⟨y,hy⟩⟩
        rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
        exact Nat.card_pos
    · push Not at he
      have h0 : IsDegLe 0 f := fun v x => he _ _
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_left (Nat.le_succ d) _)).trans
        (ih (isDegLe_mono (Nat.zero_le _) h0) hne)

omit [Module F E] in
lemma deg_prod48 {I : Type*} (S : Finset I) (f : I → E → F) (d : I → ℕ)
    (hf : ∀ i ∈ S, IsDegLe (d i) (f i)) :
    IsDegLe (∑ i ∈ S, d i) (fun x => ∏ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp; exact isDegLe_const _ _
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi,Finset.prod_insert hi]
    exact isDegLe_mul (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

variable {r m n k d : ℕ}

def zeroMask (q : Fin r → E → F) (x : E) := ∏ i, (1 + q i x)

omit [Module F E] in
lemma mask_deg (q : Fin r → E → F) (d : Fin r → ℕ) (h : ∀ i, IsDegLe (d i) (q i)) :
    IsDegLe (∑ i, d i) (zeroMask q) :=
  deg_prod48 Finset.univ (fun i x => 1 + q i x) d
    (fun i _ => isDegLe_add (isDegLe_const _ _) (h i))

omit [AddCommGroup E] [Module F E] in
lemma mask_ne (q : Fin r → E → F) (x : E) : zeroMask q x ≠ 0 ↔ ∀ i, q i x = 0 := by
  have e : ∀ a : F, 1+a ≠ 0 ↔ a = 0 := by decide
  simp [zeroMask,Finset.prod_ne_zero_iff,e]

theorem warning_f2_variety_card [FiniteDimensional F E] (q : Fin r → E → F)
    (d : Fin r → ℕ) (h : ∀ i, IsDegLe (d i) (q i)) (hn : ∃ x, ∀ i, q i x = 0) :
    2^(dim E - ∑ i, d i) ≤ Nat.card {x // ∀ i, q i x = 0} := by
  obtain ⟨x,hx⟩ := hn
  simpa only [mask_ne] using reed_muller_min_weight (mask_deg q d h) ⟨x,(mask_ne q x).mpr hx⟩

/-- A minimum degree assertion for the code of functions supported in S. -/
def DegreeFloor (S : Set E) (b : ℕ) : Prop :=
  ∀ ⦃d : ℕ⦄ (f : E → F), IsDegLe d f → (∃ x, f x ≠ 0) → (∀ x, f x ≠ 0 → x ∈ S) → b ≤ d

def ExactDegree (S : Set E) (b : ℕ) : Prop :=
  DegreeFloor S b ∧ ∃ f : E → F, IsDegLe b f ∧ (∃ x, f x ≠ 0) ∧ ∀ x, f x ≠ 0 → x ∈ S

lemma subspace_floor [FiniteDimensional F E] (W : Submodule F E) :
    DegreeFloor (W : Set E) (dim E - dim W) := by
  intro d f hf hn hs
  let : Finite E := Module.finite_of_finite F
  have h := (reed_muller_min_weight hf hn).trans
    (Nat.card_le_card_of_injective (fun x : {x // f x ≠ 0} => (⟨x.val,hs _ x.property⟩ : W))
      (fun _ _ e => Subtype.ext (congrArg (fun z : W => z.val) e)))
  rw [Module.natCard_eq_pow_finrank (K:=F) (V:=W),Nat.card_eq_fintype_card,ZMod.card] at h
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  omega

private lemma delta_bound [FiniteDimensional F E] {f : E → F} (hf : IsDegLe d f)
    (x : E) (hx : f x ≠ 0) (hs : ∀ y, f y ≠ 0 → y = x) : dim E ≤ d := by
  have ha := isDegLe_comp_affine (LinearMap.id (R:=F)) x hf
  have h := subspace_floor (⊥ : Submodule F E) _ ha ⟨0,by simpa⟩ (fun y hy => by
    have := hs _ hy
    simpa using this)
  simpa using h

section Fibre
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]

omit [Module F E] in
private lemma iter_deg {f : E → F} {b : ℕ} (h : IsDegLe (d+b) f) (v : Fin b → E) :
    IsDegLe d (f2DerivIter v f) := by
  induction b generalizing d with
  | zero => exact h
  | succ b ih =>
    exact isDegLe_deriv (ih (d:=d+1) (isDegLe_mono (by omega) h) (Fin.tail v)) (v 0)

omit [Module F Y] in
private lemma iter_zero {b : ℕ} (v : Fin b → Y) (f : Y → F) (h : ∀ y, f y = 0) :
    ∀ y, f2DerivIter v f y = 0 := by
  induction b with
  | zero => exact h
  | succ b ih =>
    intro y
    change f2Deriv (v 0) (f2DerivIter (Fin.tail v) f) y = 0
    simp only [f2Deriv,ih,add_zero]

/-- A difference in the second variable extracts a coefficient function in
the first. Every such function inherits the same support constraint. -/
lemma fibre_degree {S : Set X} {a : ℕ} (hs : DegreeFloor S a)
    (P : X × Y → F) (hp : IsDegLe d P) (hz : ∀ x y, P (x,y) ≠ 0 → x ∈ S)
    (x : X) (hn : ∃ y, P (x,y) ≠ 0) :
    a ≤ d ∧ IsDegLe (d-a) (fun y => P (x,y)) := by
  obtain ⟨y,hy⟩ := hn
  let u := LinearMap.inl F X Y
  let v := LinearMap.inr F X Y
  have hdeg (y : Y) : IsDegLe d (fun z => P (z,y)) := by
    simpa [u,v] using isDegLe_comp_affine u (v y) hp
  have hle := hs _ (hdeg y) ⟨x,hy⟩ (fun z => hz z y)
  refine ⟨hle,?_⟩
  by_cases ha : a = 0
  · subst a; simpa [u,v] using isDegLe_comp_affine v (u x) hp
  intro t w
  let g := f2DerivIter (fun i => v (t i)) P
  have he (z : X) : g (z,w) = f2DerivIter t (fun y => P (z,y)) w := by
    simpa [u,v,g] using (f2DerivIter_comp_affine v (u z) t P w).symm
  have hg : IsDegLe (a-1) (fun z => g (z,w)) := by
    have hh : IsDegLe (a-1) g := iter_deg (isDegLe_mono (by omega) hp) _
    simpa [u,v] using isDegLe_comp_affine u (v w) hh
  rw [← he]
  by_contra hh
  have := hs _ hg ⟨_,hh⟩ fun z ht => by
    by_contra h
    rw [he] at ht
    exact ht (iter_zero t _ (fun l => by_contra fun h' => h (hz z l h')) _)
  omega

end Fibre

abbrev Mat48 (m n : ℕ) := Matrix (Fin m) (Fin n) F

def detSet (m n k : ℕ) : Set (Mat48 m n) := {A | A.rank ≤ k}

private lemma increase_rank (A : Mat48 m n)
    (T : Submodule F (Fin m → F)) (ht : IsCompl (LinearMap.range (Matrix.toLin' A)) T)
    (U : Submodule F (Fin n → F)) (hu : IsCompl (LinearMap.ker (Matrix.toLin' A)) U)
    (X : LinearMap.ker (Matrix.toLin' A) →ₗ[F] T)
    (h : dim (LinearMap.range (Matrix.toLin' A + T.subtype.comp
        (X.comp ((LinearMap.ker (Matrix.toLin' A)).projectionOnto U hu)))) ≤ A.rank) : X = 0 := by
  let L := Matrix.toLin' A
  let P := (LinearMap.ker L).projectionOnto U hu
  let H := L + T.subtype.comp (X.comp P)
  have le : LinearMap.range L ≤ LinearMap.range H := by
    rintro _ ⟨x,rfl⟩
    refine ⟨x - (P x).val,?_⟩
    have hz : L (P x).val = 0 := (P x).property
    have hp : P (P x).val = P x := Submodule.projectionOnto_apply_left hu _
    simp [H,map_sub,hz,hp]
  have eq : LinearMap.range L = LinearMap.range H := Submodule.eq_of_le_of_finrank_le le h
  ext x
  have hx : H x.val ∈ LinearMap.range L := by rw [eq]; exact ⟨_,rfl⟩
  have hpx : P x.val = x := Submodule.projectionOnto_apply_left hu _
  have hz : L x.val = 0 := x.property
  have hh : (X x).val ∈ LinearMap.range L := by simpa [H,hz,hpx] using hx
  have hw : (X x).val ∈ (⊥ : Submodule F (Fin m → F)) :=
    ht.inf_eq_bot ▸ (show (X x).val ∈ LinearMap.range L ⊓ T from ⟨hh,(X x).property⟩)
  exact congrFun (show (X x).val = 0 from hw) _

/-- The free perturbations are precisely maps from the kernel to a complement
of the image. This also gives the rectangular version. -/
theorem determinantal_min_deg_sq_floor (m n k : ℕ) :
    DegreeFloor (detSet m n k) ((n-k)*(m-k)) := by
  intro d g hg hn hs
  classical
  obtain ⟨A,hA,hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun A => g A ≠ 0)
    Matrix.rank (by obtain ⟨A,h⟩ := hn; exact ⟨A,by simp [h]⟩)
  have ha := (Finset.mem_filter.mp hA).2
  have hr : A.rank ≤ k := hs A ha
  let L := Matrix.toLin' A
  let K := LinearMap.ker L
  obtain ⟨U,hu⟩ := K.exists_isCompl
  obtain ⟨T,ht⟩ := (LinearMap.range L).exists_isCompl
  let P := K.projectionOnto U hu
  let H : (K →ₗ[F] T) →ₗ[F] Mat48 m n :=
    { toFun := fun X => Matrix.toLin'.symm (T.subtype.comp (X.comp P))
      map_add' := fun X Y => by rw [← map_add]; congr 1
      map_smul' := fun a X => by simp only [RingHom.id_apply,← map_smul]; congr 1 }
  have hf := isDegLe_comp_affine (E:=K →ₗ[F] T) H A hg
  have hle := delta_bound hf 0 (by simpa using ha) fun X hx =>
    increase_rank A T ht U hu X (by
      have hm := hmax (H X+A) (by simp [hx])
      change dim (LinearMap.range (Matrix.toLin' (H X+A))) ≤ _ at hm
      rw [map_add,add_comm] at hm
      have eq : Matrix.toLin' (H X) = T.subtype.comp (X.comp P) := LinearEquiv.apply_symm_apply _ _
      rw [eq] at hm
      exact hm)
  rw [Module.finrank_linearMap] at hle
  have hk : A.rank + dim K = n := (L.finrank_range_add_finrank_ker).trans (Module.finrank_fin_fun ..)
  have ht' : A.rank + dim T = m :=
    (Submodule.finrank_add_eq_of_isCompl ht).trans (Module.finrank_fin_fun ..)
  exact (Nat.mul_le_mul (by omega : n-k ≤ dim K) (by omega : m-k ≤ dim T)).trans hle

private lemma row_bound (A : Mat48 m n) (k : ℕ) (hs : ∀ i, k ≤ i.val → ∀ j, A i j = 0) :
    A.rank ≤ k := by
  by_cases h : m ≤ k
  · exact A.rank_le_height.trans h
  let b : Fin k → Fin n → F := fun i => A ⟨i.val,by omega⟩
  rw [Matrix.rank_eq_finrank_span_row]
  have hle : span F (Set.range A.row) ≤ span F (Set.range b) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases hi : i.val < k
    · exact subset_span ⟨⟨i.val,hi⟩,rfl⟩
    · rw [show A.row i = 0 from funext (hs i (by omega))]
      exact Submodule.zero_mem _
  exact (Submodule.finrank_mono hle).trans ((finrank_range_le_card b).trans (Fintype.card_fin k).le)

private def entry (i : Fin m) (j : Fin n) : Mat48 m n →ₗ[F] F where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem determinantal_upper (m n k : ℕ) :
    ∃ g : Mat48 m n → F, IsDegLe (n*(m-k)) g ∧ (∃ A, g A ≠ 0) ∧
      ∀ A, g A ≠ 0 → A ∈ detSet m n k := by
  let I := Fin (m-k) × Fin n
  let f := fun p : I => entry (m:=m) ⟨k+p.1.val,by omega⟩ p.2
  refine ⟨fun A => ∏ p : I, (1+f p A),?_,⟨0,by simp⟩,?_⟩
  · have h := deg_prod48 Finset.univ (fun p A => 1+f p A) (fun _ => 1)
      (fun p _ => isDegLe_add (isDegLe_const _ _) (isDegLe_linear 1 le_rfl (f p)))
    simpa [I,mul_comm] using h
  · intro A ha
    apply row_bound
    intro i hi j
    let p : I := (⟨i.val-k,by omega⟩,j)
    have h := Finset.prod_ne_zero_iff.mp ha p (Finset.mem_univ p)
    have he : f p A = A i j := by
      change A ⟨k+(i.val-k),_⟩ j = _
      rw [show (⟨k+(i.val-k),by omega⟩ : Fin m) = i by ext; simp; omega]
    rw [he] at h
    exact (zmod2_eq_zero_or_one _).resolve_right fun e => h (by rw [e,zmod2_add_self])

theorem determinantal_min_deg_k0 (m n : ℕ) : ExactDegree (detSet m n 0) (n*m) :=
  ⟨by simpa using determinantal_min_deg_sq_floor m n 0,by simpa using determinantal_upper m n 0⟩

private lemma rank_one_rect (A : Mat48 m n) (ha : A.rank ≤ 1) {i i' : Fin m} {j j' : Fin n}
    (h : A i j' ≠ 0) (h' : A i' j ≠ 0) : A i j ≠ 0 := by
  rw [Matrix.rank_eq_finrank_span_row] at ha
  have hn : A.row i ≠ 0 := fun e => h (congrFun e j')
  have he : span F {A.row i} = span F (Set.range A.row) :=
    Submodule.eq_of_le_of_finrank_le (span_mono (Set.singleton_subset_iff.mpr ⟨_,rfl⟩))
      (by rw [finrank_span_singleton hn]; exact ha)
  have hm : A.row i' ∈ span F {A.row i} := he.symm ▸ subset_span ⟨i',rfl⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hm
  intro hz
  apply h'
  change A.row i' j = 0
  rw [← hc,Pi.smul_apply,show A.row i j = 0 from hz,smul_zero]

private lemma cover48 {l : ℕ} (hl : l ≤ n) (S : Set (Fin l)) (hn : S.Nonempty) :
    ∃ u : Fin n → Fin l, Set.range u = S := by
  classical
  let : Nonempty S := hn.to_subtype
  let f : S → Fin n := fun i => Fin.castLE hl i.val
  have hi : Function.Injective f := (Fin.castLE_injective hl).comp Subtype.val_injective
  refine ⟨fun i => (Function.invFun f i).val,Set.ext fun x => ⟨?_,?_⟩⟩
  · rintro ⟨i,rfl⟩; exact (Function.invFun f i).property
  · intro hx
    exact ⟨f ⟨x,hx⟩,congrArg (fun t : S => t.val) (Function.leftInverse_invFun hi ⟨x,hx⟩)⟩

/-- A product of n entries singles out a maximal nonempty rectangle in the
support. This avoids invoking duality for the entire Reed–Muller code. -/
theorem determinantal_min_deg_k1 (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    ExactDegree (detSet m n 1) (n*(m-1)) := by
  classical
  refine ⟨?_,determinantal_upper ..⟩
  intro d g hg hn hs
  let R := fun A : Mat48 m n => {p : Fin m × Fin n | A p.1 p.2 ≠ 0}
  obtain ⟨A,hA,hmax⟩ := Set.Finite.exists_maximalFor R {A | g A ≠ 0} (Set.toFinite _) hn
  have hA' : g A ≠ 0 := hA
  have huniq (B : Mat48 m n) (hb : g B ≠ 0) (he : R A ⊆ R B) : B = A := by
    have hsub : R B ⊆ R A := hmax hb he
    ext i j
    have h₁ : A i j ≠ 0 → B i j ≠ 0 := fun h => he (show (i,j) ∈ R A from h)
    have h₂ : B i j ≠ 0 → A i j ≠ 0 := fun h => hsub (show (i,j) ∈ R B from h)
    rcases zmod2_eq_zero_or_one (A i j) with ha|ha <;>
      rcases zmod2_eq_zero_or_one (B i j) with hb|hb <;> simp_all
  have heq : n*(m-1)+n = m*n := by rw [← Nat.mul_succ, Nat.succ_eq_add_one,Nat.sub_add_cancel hm,mul_comm]
  by_cases hem : (R A).Nonempty
  · obtain ⟨⟨i,j⟩,hij⟩ := hem
    obtain ⟨u,hu⟩ := cover48 hmn (Prod.fst '' R A) ⟨i,⟨(i,j),hij,rfl⟩⟩
    obtain ⟨v,hv⟩ := cover48 (le_refl n) (Prod.snd '' R A) ⟨j,⟨(i,j),hij,rfl⟩⟩
    let f := fun l => entry (u l) (v l)
    have hf : IsDegLe n (fun X => ∏ l, f l X) := by
      simpa using deg_prod48 Finset.univ (fun l => ⇑(f l)) (fun _ => 1)
        (fun i _ => isDegLe_linear 1 le_rfl (f i))
    have hnz : ∏ l, f l A ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro l _
      obtain ⟨⟨a,b⟩,hab,h⟩ := (show u l ∈ Prod.fst '' R A by rw [← hu]; exact Set.mem_range_self l)
      obtain ⟨⟨c,e⟩,hce,h'⟩ := (show v l ∈ Prod.snd '' R A by rw [← hv]; exact Set.mem_range_self l)
      change a = u l at h
      change e = v l at h'
      subst a; subst e
      exact rank_one_rect A (hs A hA) (j':=b) (i':=c) hab hce
    have hle := delta_bound (isDegLe_mul hg hf) A (mul_ne_zero hA' hnz) fun B hb => by
      obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hb
      apply huniq B h₁
      rintro ⟨a,b⟩ hab
      obtain ⟨l,rfl⟩ : a ∈ Set.range u := hu.symm ▸ (show a ∈ Prod.fst '' R A from ⟨_,hab,rfl⟩)
      obtain ⟨t,rfl⟩ : b ∈ Set.range v := hv.symm ▸ (show b ∈ Prod.snd '' R A from ⟨_,hab,rfl⟩)
      exact rank_one_rect B (hs B h₁) (i':=u t) (j':=v l)
        (Finset.prod_ne_zero_iff.mp h₂ l (Finset.mem_univ l))
        (Finset.prod_ne_zero_iff.mp h₂ t (Finset.mem_univ t))
    rw [finrank_matrix_fin] at hle
    omega
  · have hle := delta_bound hg A hA' (fun B hb =>
      huniq B hb fun p hp => (hem ⟨p,hp⟩).elim)
    rw [finrank_matrix_fin] at hle
    omega
omit [Module F E] in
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

section Tuples
variable [FiniteDimensional F E]

private def prepend (m : ℕ) : (E × (Fin m → E)) →ₗ[F] Fin (m+1) → E where
  toFun x := Fin.cons x.1 x.2
  map_add' _ _ := by funext i; cases i using Fin.cases <;> rfl
  map_smul' _ _ := by funext i; cases i using Fin.cases <;> rfl

omit [FiniteDimensional F E] in
private lemma extend_span (a : E) (t : Fin m → E) :
    span F (Set.range (Fin.cons a t : Fin (m+1) → E)) = span F {a} ⊔ span F (Set.range t) := by
  have he : Set.range (Fin.cons a t : Fin (m+1) → E) = insert a (Set.range t) := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ i => exact Or.inr ⟨i,rfl⟩
    · rintro (rfl|⟨i,rfl⟩)
      · exact ⟨0,rfl⟩
      · exact ⟨i.succ,rfl⟩
  rw [he,span_insert]

omit [FiniteDimensional F E] in
private lemma shift_span (W : Submodule F E) (t u : Fin m → E) (hu : ∀ i, u i ∈ W) :
    W ⊔ span F (Set.range (t+u)) = W ⊔ span F (Set.range t) := by
  refine le_antisymm (sup_le le_sup_left (span_le.mpr ?_)) (sup_le le_sup_left (span_le.mpr ?_))
  · rintro _ ⟨i,rfl⟩
    exact Submodule.add_mem _ (Submodule.mem_sup_right (subset_span (Set.mem_range_self i)))
      (Submodule.mem_sup_left (hu i))
  · rintro _ ⟨i,rfl⟩
    rw [show t i = (t+u) i - u i by simp]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right (subset_span (Set.mem_range_self i)))
      (Submodule.mem_sup_left (hu i))

omit [FiniteDimensional F E] in
private lemma tail_drop (W : Submodule F E) (a : E) (ha : a ∉ W)
    (P : E × (Fin m → E) → F) (hp : IsDegLe (d+1) P)
    (h : ∀ b, b ∉ W → ∀ i : Fin m, ∀ t, f2Deriv (Pi.single i b) (fun x => P (b,x)) t = 0) :
    IsDegLe d (fun x => P (a,x)) := by
  let L := LinearMap.inr F E (Fin m → E)
  have shift (b : E) (t : Fin (d+1) → Fin m → E) (x : Fin m → E) :
      f2DerivIter t (fun z => P (b,z)) x = topFormOn _ _ hp (fun i => L (t i)) := by
    have hh := f2DerivIter_comp_affine L (b,0) t P x
    rw [f2DerivIter_base_indep hp] at hh
    simpa [L,topFormOn_apply] using hh
  intro v x
  let T := topFormOn _ _ hp
  let w := fun i => L (Fin.tail v i)
  have kill (b : E) (hb : b ∉ W) (i : Fin m) : T.curryLeft (L (Pi.single i b)) w = 0 := by
    have he := shift b (Matrix.vecCons (Pi.single i b) (Fin.tail v)) 0
    rw [iter_front] at he
    refine Eq.trans ?_ (he.symm.trans (iter_zero _ _ (h b hb i) _))
    rw [curryLeft_apply_apply]
    exact congrArg T (by funext j; cases j using Fin.cases <;> rfl)
  have kill' (b : E) (i : Fin m) : T.curryLeft (L (Pi.single i b)) w = 0 := by
    by_cases hb : b ∈ W
    · have hn : b+a ∉ W := fun he => ha (by simpa using W.sub_mem he hb)
      have he := kill _ hn i
      rw [Pi.single_add,map_add,map_add,add_apply,kill a ha i,add_zero] at he
      exact he
    exact kill b hb i
  rw [shift]
  have he : T.curryLeft (L (v 0)) w = 0 := by
    rw [← Finset.univ_sum_single (v 0),map_sum,map_sum,altFormOn_sum_apply]
    exact Finset.sum_eq_zero (fun i _ => kill' _ _)
  refine Eq.trans ?_ he
  rw [curryLeft_apply_apply]
  exact congrArg T (by funext j; cases j using Fin.cases <;> rfl)

private lemma relative_dependence (W : Submodule F E) (hm : dim W+m ≤ dim E)
    (hd : d+dim W < dim E) (f : (Fin m → E) → F) (hf : IsDegLe d f)
    (hs : ∀ t, f t ≠ 0 → dim ↥(W ⊔ span F (Set.range t)) < dim W+m) :
    ∀ t, f t = 0 := by
  induction m generalizing W d with
  | zero =>
    intro t
    by_contra hn
    have e := Submodule.finrank_mono (show W ≤ W ⊔ span F (Set.range t) from le_sup_left)
    have := hs t hn
    omega
  | succ m ih =>
    let P := fun x => f (prepend (E:=E) m x)
    have hp : IsDegLe d P := isDegLe_comp_linear _ hf
    let V := fun a => W ⊔ span F {a}
    have hspan (a : E) (ha : a ∉ W) (t : Fin m → E) (ht : P (a,t) ≠ 0) :
        dim ↥(V a ⊔ span F (Set.range t)) < dim (V a)+m := by
      have he := hs (Fin.cons a t) ht
      rw [extend_span,← sup_assoc] at he
      unfold V
      rw [Submodule.finrank_sup_span_singleton ha]
      omega
    have hzero (a : E) (ha : a ∉ W) : ∀ t, P (a,t) = 0 := by
      have he : dim (V a) = dim W+1 := Submodule.finrank_sup_span_singleton ha
      cases d with
      | zero =>
        by_cases h : m = 0
        · subst m
          intro t
          by_contra hn
          have e := Submodule.finrank_mono (show V a ≤ V a ⊔ span F (Set.range t) from le_sup_left)
          have := hspan a ha t hn
          omega
        have hg : IsDegLe 0 (fun t => P (a,t)) := by
          simpa using isDegLe_comp_affine (LinearMap.inr F E (Fin m → E)) (a,0) hp
        exact ih _ (by omega) (by omega) _ hg (hspan a ha)
      | succ d =>
        apply ih (V a) (by omega) (d:=d) (by omega) _ _ (hspan a ha)
        apply tail_drop W a ha P hp
        intro b hb i
        have hV : dim (V b) = dim W+1 := Submodule.finrank_sup_span_singleton hb
        have hg : IsDegLe (d+1) (fun t => P (b,t)) := by
          simpa using isDegLe_comp_affine (LinearMap.inr F E (Fin m → E)) (b,0) hp
        apply ih (V b) (by omega) (by omega) _ (isDegLe_deriv hg _)
        intro t ht
        by_cases hn : P (b,t) = 0
        · have hu : ∀ j, (Pi.single i b : Fin m → E) j ∈ V b := by
            intro j
            by_cases hji : j = i
            · subst j; rw [Pi.single_eq_same]; exact Submodule.mem_sup_right (subset_span (by simp))
            · rw [Pi.single_eq_of_ne hji]; exact Submodule.zero_mem _
          rw [← shift_span (V b) t _ hu]
          exact hspan b hb _ (by simpa [f2Deriv,hn] using ht)
        exact hspan b hb t hn
    intro t
    by_contra hn
    let g := fun a => P (a, Fin.tail t)
    have hg : IsDegLe d g := by
      simpa [g] using isDegLe_comp_affine (LinearMap.inl F E (Fin m → E)) (0,Fin.tail t) hp
    have hg' : g (t 0) ≠ 0 := by
      change f (Fin.cons (t 0) (Fin.tail t)) ≠ 0
      rwa [Fin.cons_self_tail]
    have := subspace_floor W g hg ⟨_,hg'⟩ (fun a h => by
      by_contra h'
      exact h (hzero a h' _))
    omega

end Tuples

theorem determinantal_min_deg_km1 (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    ExactDegree (detSet m n (m-1)) n := by
  refine ⟨?_,by simpa [show m-(m-1) = 1 by omega] using determinantal_upper m n (m-1)⟩
  intro d f hf hn hs
  by_contra! hd
  obtain ⟨A,hA⟩ := hn
  apply hA
  refine relative_dependence (m:=m) (⊥ : Submodule F (Fin n → F)) (by simpa)
    (d:=d) (by simpa) (fun t => f (Matrix.of t)) hf ?_ A.row
  intro t ht
  have h : (Matrix.of t).rank ≤ m-1 := hs _ ht
  rw [Matrix.rank_eq_finrank_span_row] at h
  rw [bot_sup_eq,finrank_bot,zero_add]
  exact lt_of_le_of_lt h (by omega)

private def newColumn (m n : ℕ) : (Mat48 m n × (Fin m → F)) →ₗ[F] Mat48 m (n+1) where
  toFun p := (Matrix.of (Fin.cons p.2 p.1.col : Fin (n+1) → Fin m → F))ᵀ
  map_add' _ _ := by ext i j; cases j using Fin.cases <;> rfl
  map_smul' _ _ := by ext i j; cases j using Fin.cases <;> rfl

private lemma col_rank (A : Mat48 m n) (x : Fin m → F) :
    (newColumn m n (A,x)).rank = dim ↥(span F (Set.range A.col) ⊔ span F {x}) := by
  rw [Matrix.rank_eq_finrank_span_cols]
  change dim (span F (Set.range (Fin.cons x A.col : Fin (n+1) → Fin m → F))) = _
  rw [extend_span,sup_comm]

theorem determinantal_min_deg_rect_lift (m n k : ℕ) (hm : m ≤ n) (hk : 1 ≤ k) (hkm : k < m)
    (h : DegreeFloor (detSet m n k) (n*(m-k)))
    (h' : DegreeFloor (detSet m n (k-1)) (n*(m-(k-1)))) :
    ExactDegree (detSet m (n+1) k) ((n+1)*(m-k)) := by
  refine ⟨?_,determinantal_upper ..⟩
  intro d g hg hn hs
  let P := fun p => g (newColumn m n p)
  have hp : IsDegLe d P := isDegLe_comp_linear (newColumn m n) hg
  have hr (A : Mat48 m n) (x) (hx : P (A,x) ≠ 0) : A.rank ≤ k := by
    have he : (newColumn m n (A,x)).rank ≤ k := hs _ hx
    rw [col_rank] at he
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (Submodule.finrank_mono le_sup_left).trans he
  by_cases ha : ∃ A x, P (A,x) ≠ 0 ∧ A.rank = k
  · obtain ⟨A,x,hx,he⟩ := ha
    obtain ⟨hle,hy⟩ := fibre_degree h P hp hr A ⟨x,hx⟩
    have hw := subspace_floor (span F (Set.range A.col)) _ hy ⟨x,hx⟩ fun y hyy => by
      have hb : (newColumn m n (A,y)).rank ≤ k := hs _ hyy
      rw [col_rank] at hb
      by_contra hy'
      rw [Submodule.finrank_sup_span_singleton hy',← Matrix.rank_eq_finrank_span_cols,he] at hb
      omega
    rw [Module.finrank_fin_fun,← Matrix.rank_eq_finrank_span_cols,he] at hw
    rw [Nat.succ_mul]
    omega
  · obtain ⟨A,hA⟩ := hn
    let B : Mat48 m n := Matrix.of fun i j => A i j.succ
    let x := A.col 0
    have he : newColumn m n (B,x) = A := by ext i j; cases j using Fin.cases <;> rfl
    have hx : P (B,x) ≠ 0 := by unfold P; rwa [he]
    have hmin := (fibre_degree h' P hp (fun C y hy => by
      have := hr C y hy
      have hn : C.rank ≠ k := fun e => ha ⟨C,y,hy,e⟩
      change C.rank ≤ k-1
      omega) B ⟨x,hx⟩).1
    rw [show m-(k-1) = m-k+1 by omega,mul_add,mul_one] at hmin
    rw [Nat.succ_mul]
    omega

abbrev MMInput (n : ℕ) := Fin (n*n+n*n) → F

def output48 (n : ℕ) (x : MMInput n) : Mat48 n n :=
  ((packMatPair n).symm x).1 * ((packMatPair n).symm x).2

def outputSpan {n : ℕ} (V : Set (MMInput n)) : Submodule F (V → F) :=
  span F (insert (fun _ => (1 : F))
    (Set.range fun p : Fin n × Fin n => fun x : V => output48 n x.val p.1 p.2))

def outputDim {n : ℕ} (V : Set (MMInput n)) := dim (outputSpan V) - 1

lemma output48_pack (A B : Mat48 n n) :
    output48 n (packMatPair n (A,B)) = A * B := by simp [output48]

/-- Evaluations lie in an affine hyperplane of the dual. Translate once by
a fixed evaluation to count the second coset as well. -/
private lemma separate48 {Y : Type*} (V : Set (MMInput n)) (f : Y → V)
    (hn : Nonempty Y) (hi : Function.Injective (fun y => output48 n (f y).val)) :
    Nat.card Y ≤ 2^outputDim V := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let W := outputSpan V
  let ev := fun y => (LinearMap.proj (R:=F) (φ:=fun _ : V => F) (f y)).comp W.subtype
  obtain ⟨a⟩ := hn
  let g : Y × F → W →ₗ[F] F := fun p => ev p.1 + p.2 • ev a
  have inj : Function.Injective g := by
    rintro ⟨x,c⟩ ⟨y,d⟩ he
    have hc : c = d := by
      have h : 1 + c * (1 : F) = 1 + d * 1 :=
        LinearMap.congr_fun he ⟨fun _ => 1,subset_span (Set.mem_insert _ _)⟩
      simpa using h
    subst d
    have hxy : ev x = ev y := add_right_cancel he
    refine Prod.ext (hi (Matrix.ext (fun i j => ?_))) rfl
    exact LinearMap.congr_fun hxy ⟨_,subset_span (Or.inr ⟨(i,j),rfl⟩)⟩
  let : Finite (W →ₗ[F] F) := Module.finite_of_finite F
  have h := Nat.card_le_card_of_injective g inj
  rw [Nat.card_prod,Nat.card_zmod,Module.natCard_eq_pow_finrank (K:=F) (V:=W →ₗ[F] F),Nat.card_zmod,
    Module.finrank_linearMap,Module.finrank_self,mul_one] at h
  have hle : dim W ≤ outputDim V + 1 := by unfold outputDim; dsimp only [W]; omega
  have hh := h.trans (Nat.pow_le_pow_right (by decide) hle)
  rw [pow_succ] at hh
  omega

private def variedColumns (T : Submodule F (Fin n → F)) :
    (Fin n → T) →ₗ[F] Mat48 n n where
  toFun p := Matrix.of fun i j => (p j).val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma fibre_output (V : Set (MMInput n)) (A B : Mat48 n n)
    (f : Mat48 n n → F) (hf : IsDegLe d f) (hb : f B ≠ 0)
    (hs : ∀ Y, f Y ≠ 0 → packMatPair n (A,Y) ∈ V) :
    n*A.rank ≤ d + outputDim V := by
  classical
  let L := Matrix.toLin' A
  obtain ⟨T,ht⟩ := (LinearMap.ker L).exists_isCompl
  let H := variedColumns T
  let g := fun y => f (H y+B)
  have hn : g 0 ≠ 0 := by simpa [g]
  have h := reed_muller_min_weight (isDegLe_comp_affine H B hf) ⟨0,hn⟩
  let z : {y // g y ≠ 0} → V :=
    fun y => ⟨packMatPair n (A,H y.val+B),hs _ y.property⟩
  have hi : Function.Injective (fun y => output48 n (z y).val) := by
    intro x y hxy
    change output48 n (packMatPair n (A,H x.val+B)) = output48 n (packMatPair n (A,H y.val+B)) at hxy
    rw [output48_pack,output48_pack,mul_add,mul_add,add_left_inj] at hxy
    refine Subtype.ext (funext fun j => Subtype.ext (sub_eq_zero.mp ?_))
    have he : L (x.val j).val = L (y.val j).val := by
      funext i
      exact congrArg (fun M : Mat48 n n => M i j) hxy
    have hk : (x.val j).val - (y.val j).val ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker,map_sub,he,sub_self]
    exact (show (x.val j).val - (y.val j).val ∈ (⊥ : Submodule F (Fin n → F)) from
      ht.inf_eq_bot ▸ (show _ ∈ LinearMap.ker L ⊓ T from
        ⟨hk,T.sub_mem (x.val j).property (y.val j).property⟩))
  have hd := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (h.trans (separate48 V z ⟨⟨0,hn⟩⟩ hi))
  have hT : dim T = A.rank := by
    have e₁ := Submodule.finrank_add_eq_of_isCompl ht
    have e₂ : A.rank + dim (LinearMap.ker L) = dim (Fin n → F) := L.finrank_range_add_finrank_ker
    omega
  rw [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,hT] at hd
  omega

/-- A single maximal-rank fibre suffices. The first-coordinate cost is
deducted before applying the minimum weight bound on that fibre. -/
theorem mm_support_floor {b : ℕ} (cost : ℕ → ℕ)
    (hcost : ∀ j, j ≤ n → DegreeFloor (detSet n n j) (cost j))
    (hb : ∀ j, j ≤ n → b ≤ cost j + n*j)
    (V : Set (MMInput n)) (P : MMInput n → F) (hp : IsDegLe d P)
    (hne : ∃ x, P x ≠ 0) (hs : ∀ x, P x ≠ 0 → x ∈ V) :
    b ≤ outputDim V + d := by
  classical
  let g := fun p => P (packMatPair n p)
  have hg : IsDegLe d g := isDegLe_comp_linear (packMatPair n).toLinearMap hp
  obtain ⟨x,hx⟩ := hne
  obtain ⟨⟨A,B⟩,hAB,hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun p => g p ≠ 0)
    (fun p => p.1.rank) ⟨(packMatPair n).symm x,by simp [g,hx]⟩
  have ha : g (A,B) ≠ 0 := (Finset.mem_filter.mp hAB).2
  have he : ∀ C D, g (C,D) ≠ 0 → C ∈ detSet n n A.rank := fun C D h =>
    hmax (C,D) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  obtain ⟨hle,hf⟩ := fibre_degree (hcost _ A.rank_le_width) g hg he A ⟨B,ha⟩
  have hh := fibre_output V A B _ hf ha (fun Y h => hs _ h)
  have := hb _ A.rank_le_width
  omega

private lemma three_quarters (n j : ℕ) (h : j ≤ n) :
    (3*n*n+3)/4 ≤ (n-j)*(n-j)+n*j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  have : 3*(j+k)*(j+k) ≤ 4*(k*k+(j+k)*j) := by nlinarith [sq_nonneg ((j:ℤ)-k)]
  omega

lemma square_floor_le3 (n : ℕ) (h : n ≤ 3) (j : ℕ) (hj : j ≤ n) :
    DegreeFloor (detSet n n j) (n*(n-j)) := by
  rcases (show j = 0 ∨ j = n ∨ (j = 1 ∧ 1 ≤ n) ∨ (j = n-1 ∧ 1 ≤ n) by omega) with
    rfl|rfl|⟨rfl,hh⟩|⟨rfl,hh⟩
  · exact (determinantal_min_deg_k0 ..).1
  · simp [DegreeFloor]
  · exact (determinantal_min_deg_k1 n n hh le_rfl).1
  · simpa [show n-(n-1) = 1 by omega] using (determinantal_min_deg_km1 n n hh le_rfl).1

lemma mm_support_floor_sharp_le3 (hn : n ≤ 3) (V : Set (MMInput n))
    (P : MMInput n → F) (hp : IsDegLe d P) (hne : ∃ x, P x ≠ 0)
    (hs : ∀ x, P x ≠ 0 → x ∈ V) : n*n ≤ outputDim V + d :=
  mm_support_floor (fun j => n*(n-j)) (square_floor_le3 n hn)
    (fun j hj => by rw [← mul_add,Nat.sub_add_cancel hj]) V P hp hne hs

theorem variety_cut_mm_output_non_erasure_unconditional
    (q : Fin r → MMInput n → F) (d : Fin r → ℕ) (hd : ∀ i, IsDegLe (d i) (q i))
    (V : Set (MMInput n)) (hV : V = {x | ∀ i, q i x = 0}) (hn : V.Nonempty) :
    (3*n*n+3)/4 ≤ outputDim V + ∑ i, d i := by
  subst V
  obtain ⟨x,hx⟩ := hn
  exact mm_support_floor (fun j => (n-j)*(n-j)) (fun j _ => determinantal_min_deg_sq_floor n n j)
    (three_quarters n) _ _ (mask_deg q d hd) ⟨x,(mask_ne q x).mpr hx⟩ (fun y => (mask_ne q y).mp)

theorem variety_cut_mm_output_non_erasure_sharp_le3 (hn : n ≤ 3)
    (q : Fin r → MMInput n → F) (d : Fin r → ℕ) (hd : ∀ i, IsDegLe (d i) (q i))
    (V : Set (MMInput n)) (hV : V = {x | ∀ i, q i x = 0}) (hne : V.Nonempty) :
    n*n ≤ outputDim V + ∑ i, d i := by
  subst V
  obtain ⟨x,hx⟩ := hne
  exact mm_support_floor_sharp_le3 hn _ _ (mask_deg q d hd)
    ⟨x,(mask_ne q x).mpr hx⟩ (fun y => (mask_ne q y).mp)

private lemma out_le {I : Type*} [Fintype I] (V : Set (MMInput n)) (b : I → V → F)
    (h : ∀ i j : Fin n, (fun x : V => output48 n x.val i j) ∈ span F (Set.range b)) :
    outputDim V ≤ Fintype.card I := by
  let a := fun _ : V => (1 : F)
  let u : Option I → V → F := fun o => o.elim a b
  have hle : outputSpan V ≤ span F (Set.range u) := by
    apply span_le.mpr
    rintro _ (rfl|⟨⟨i,j⟩,rfl⟩)
    · exact subset_span ⟨none,rfl⟩
    · have hb : Set.range b ⊆ Set.range u := by rintro _ ⟨i,rfl⟩; exact ⟨some i,rfl⟩
      exact span_mono hb (h i j)
  have hm := (Submodule.finrank_mono hle).trans (finrank_range_le_card u)
  rw [Fintype.card_option] at hm
  unfold outputDim
  omega

def firstZero (n c : ℕ) : Set (MMInput n) :=
  {x | ∀ i : Fin n, i.val < c → ∀ j, ((packMatPair n).symm x).1 i j = 0}

lemma firstZero_output {c : ℕ} (x : firstZero n c) (i : Fin n) (hi : i.val < c) (j : Fin n) :
    output48 n x.val i j = 0 := by
  rw [output48,Matrix.mul_apply]
  exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_left (x.property i hi l) _

private def padRows (c n : ℕ) (A : Mat48 (n-c) n) : Mat48 n n :=
  Matrix.of fun i j => if h : c ≤ i.val then A ⟨i.val-c,by omega⟩ j else 0

lemma firstZero_dim {c : ℕ} (hc : c ≤ n) : outputDim (firstZero n c) = n*n-c*n := by
  rw [← Nat.sub_mul]
  let b := fun (p : Fin (n-c) × Fin n) (x : firstZero n c) =>
    output48 n x.val ⟨c+p.1.val,by omega⟩ p.2
  refine le_antisymm ?_ ?_
  · have h := out_le (firstZero n c) b (fun i j => by
      by_cases hi : i.val < c
      · rw [show (fun x : firstZero n c => output48 n x.val i j) = 0 from
          funext fun x => firstZero_output x i hi j]
        exact Submodule.zero_mem _
      · apply subset_span
        refine ⟨(⟨i.val-c,by omega⟩,j),?_⟩
        have e : (⟨c+(i.val-c),by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
        funext x
        exact congrArg (fun l => output48 n x.val l j) e)
    simpa using h
  · let z : Mat48 (n-c) n → firstZero n c := fun A =>
      ⟨packMatPair n (padRows c n A,1),by
        intro i hi j
        simp [padRows,show ¬c ≤ i.val by omega]⟩
    have hi : Function.Injective (fun A => output48 n (z A).val) := by
      intro A B h
      simp only [z,output48_pack,Matrix.mul_one] at h
      ext i j
      have he := congrArg (fun Y : Mat48 n n => Y ⟨c+i.val,by omega⟩ j) h
      simpa [padRows] using he
    have hh := separate48 _ z ⟨0⟩ hi
    rw [Module.natCard_eq_pow_finrank (K:=F),Nat.card_zmod,finrank_matrix_fin] at hh
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh

omit [AddCommGroup E] [Module F E] in
private lemma or_eq (x y : F) : x+y+x*y = 0 ↔ x = 0 ∧ y = 0 := by
  revert x y; decide

private lemma pack_linear (s : ℕ) (l : Fin s → E →ₗ[F] F) :
    ∃ (q : Fin ((s+1)/2) → E → F) (d : Fin ((s+1)/2) → ℕ),
      (∀ i, d i ≤ 2 ∧ IsDegLe (d i) (q i)) ∧ ∑ i, d i = s ∧
      ∀ x, (∀ i, q i x = 0) ↔ ∀ i, l i x = 0 := by
  induction s using Nat.twoStepInduction with
  | zero => exact ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,by simp,by simp⟩
  | one =>
    exact ⟨fun _ => l 0, fun _ => 1,fun _ => ⟨by exact Nat.le_succ 1,isDegLe_linear 1 le_rfl _⟩,
      by change ∑ _ : Fin 1, 1 = (1 : ℕ); simp,fun x => ⟨fun h i => Subsingleton.elim (0:Fin 1) i ▸ h 0,
        fun h _ => h 0⟩⟩
  | more s ih _ =>
    obtain ⟨q,d,hd,he,hq⟩ := ih (fun i => l i.succ.succ)
    rw [show (s+2+1)/2 = (s+1)/2+1 by omega]
    let f := fun x => l 0 x + l 1 x + l 0 x * l 1 x
    have hf : IsDegLe 2 f := isDegLe_add
      (isDegLe_add (isDegLe_linear _ (by decide) _) (isDegLe_linear _ (by decide) _))
      (isDegLe_mul (isDegLe_linear 1 le_rfl _) (isDegLe_linear 1 le_rfl _))
    refine ⟨Fin.cons f q, Fin.cons 2 d, Fin.cases ⟨le_rfl,hf⟩ hd,?_,?_⟩
    · rw [Fin.sum_univ_succ]; simp [he,add_comm]
    · intro x
      rw [Fin.forall_fin_succ,Fin.forall_fin_succ (P:=fun i => l i x = 0),
        Fin.forall_fin_succ (P:=fun i : Fin (s+1) => l i.succ x = 0)]
      simp only [Fin.cons_zero,Fin.cons_succ,f,or_eq,hq,and_assoc]
      rfl

theorem rim_wall_48B_or_packing_quadratic_sharpness (n c : ℕ) (hc : c ≤ n) :
    ∃ (q : Fin ((c*n+1)/2) → MMInput n → F) (d : Fin ((c*n+1)/2) → ℕ),
      (∀ i, d i ≤ 2 ∧ IsDegLe (d i) (q i)) ∧ ∑ i, d i = c*n ∧
      {x | ∀ i, q i x = 0} = firstZero n c ∧ (firstZero n c).Nonempty ∧
      outputDim (firstZero n c) = n*n-c*n ∧
      ∀ x ∈ firstZero n c, c = n → output48 n x = 0 := by
  let l := fun p : Fin c × Fin n =>
    (entry (Fin.castLE hc p.1) p.2).comp
      ((LinearMap.fst F _ _).comp (packMatPair n).symm.toLinearMap)
  obtain ⟨q,d,hd,he,hq⟩ := pack_linear (c*n) (l ∘ finProdFinEquiv.symm)
  refine ⟨q,d,hd,he,?_,⟨0,by intro i _ j; simp⟩,firstZero_dim hc,?_⟩
  · ext x
    change (∀ i, q i x = 0) ↔ _
    rw [hq]
    constructor
    · intro h i hi j
      have hh := h (finProdFinEquiv (⟨i.val,hi⟩,j))
      rw [Function.comp_apply,Equiv.symm_apply_apply] at hh
      exact hh
    · intro h i
      exact h (Fin.castLE hc (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).1.isLt _
  · rintro x hx rfl
    exact Matrix.ext fun i j => firstZero_output ⟨x,hx⟩ i i.isLt j

theorem mm_zero_min_deg_le3 (n : ℕ) (hn : n ≤ 3) :
    ExactDegree {x | output48 n x = 0} (n*n) := by
  constructor
  · intro d f hf hne hs
    let V := {x | output48 n x = 0}
    have ho := out_le V (I:=Fin 0) Fin.elim0 (fun i j => by
      rw [show (fun x : V => output48 n x.val i j) = 0 from
        funext fun x => congrArg (fun M : Mat48 n n => M i j) x.property]
      exact Submodule.zero_mem _)
    have h := mm_support_floor_sharp_le3 hn V f hf hne hs
    rw [Fintype.card_fin] at ho
    omega
  · obtain ⟨q,d,hd,he,hv,⟨x,hx⟩,_,hz⟩ := rim_wall_48B_or_packing_quadratic_sharpness n n le_rfl
    have hm := mask_deg q d (fun i => (hd i).2)
    rw [he] at hm
    refine ⟨_,hm,⟨x,(mask_ne q x).mpr ?_⟩,fun y hy => hz y ?_ rfl⟩
    · rw [← hv] at hx; exact hx
    · rw [← hv]; exact (mask_ne q y).mp hy

end
end RhoFloor.Frontier.Track48
