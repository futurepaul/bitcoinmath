module

public import RhoFloor.AlmanSuperlogRigidityFloor
public import RhoFloor.RangeAvoidanceDeepFloor

/-! Rectangular binary coset certificates. Projections are linear maps
from a common parameter space, so projected kernels need no enumeration. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track63
open Finset Matrix Module AlmanSuperlogRigidityFloor RangeAvoidanceDeepFloor
open scoped Classical

abbrev F := ZMod 2
abbrev Rect (h w : ℕ) := Matrix (Fin h) (Fin w) F
abbrev Flat (n : ℕ) := Fin n × Fin n → F

def unvec {n : ℕ} (v : Flat n) : Rect n n := of fun i j => v (i,j)

variable {N M h w d r s : ℕ} {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] in
private theorem charge {α : Type} (B : Finset I) (f : I → α → Fin N × Fin N)
    (disj : ∀ i j x y, f i x = f j y → i = j)
    (X L : Rect N N) (hit : ∀ i ∈ B, ∃ x, X (f i x).1 (f i x).2 ≠ L (f i x).1 (f i x).2) :
    B.card ≤ matHammingDist X L := by
  let _ : DecidableEq F := Classical.decEq _
  choose a ha using hit
  rw [← Fintype.card_coe]
  let b : B → Fin N × Fin N := fun i => f i (a i i.property)
  have inj : Function.Injective b := fun i j e => Subtype.ext (disj _ _ _ _ e)
  rw [← card_univ, ← card_image_of_injective _ inj]
  apply card_le_card
  intro p hp
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
  exact mem_filter.mpr ⟨mem_univ _, ha i i.property⟩

/-- The row and column packings can leave unused coordinates. -/
theorem rectBlockRankCertifier_sound
    (R : I × Fin h ↪ Fin N) (C : J × Fin w ↪ Fin N) (X : Rect N N)
    (good : s < #{p : I × J | r < (X.submatrix (fun i => R (p.1,i))
      (fun j => C (p.2,j))).rank}) : s < matrixRigidity X r := by
  apply (matrixRigidity_gt_iff _ _ _).mpr
  intro L hL
  refine good.trans_le (charge _ (fun p (q : Fin h × Fin w) =>
    (R (p.1,q.1), C (p.2,q.2))) ?_ X L ?_)
  · intro p q x y e
    exact Prod.ext (congrArg (@Prod.fst I (Fin h)) (R.injective (congrArg Prod.fst e)))
      (congrArg (@Prod.fst J (Fin w)) (C.injective (congrArg Prod.snd e)))
  · intro p hp
    by_contra! he
    have eq : X.submatrix (fun i => R (p.1,i)) (fun j => C (p.2,j)) =
        L.submatrix (fun i => R (p.1,i)) (fun j => C (p.2,j)) :=
      Matrix.ext fun i j => he (i,j)
    have high := (mem_filter.mp hp).2
    rw [eq] at high
    exact high.not_ge ((rank_submatrix_le _ _ _).trans hL)

private theorem full {A : Rect h w} (hz : ∀ x, A *ᵥ x = 0 → x = 0) : A.rank = w := by
  have hi : Function.Injective A.mulVecLin :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hz)
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hi, finrank_pi, Fintype.card_fin]

variable {K : Type} [AddCommGroup K] [Module F K] [Module.Finite F K]

/-- Lift an injection into the quotient by the joint column space. -/
theorem quotientComplement_block_allCoset_fullRank (P : K →ₗ[F] Rect h w)
    (hd : finrank F K ≤ d) (fit : (d+1)*w ≤ h) :
    ∃ B : Rect h w, ∀ z, (B + P z).rank = w := by
  let T : (Fin w → K) →ₗ[F] G h :=
    { toFun := fun a i => ∑ j, P (a j) i j
      map_add' := by intros; ext; simp [sum_add_distrib]
      map_smul' := by intros; ext; simp [mul_sum] }
  let U := LinearMap.range T
  have dim : finrank F U ≤ d*w := calc
    _ ≤ finrank F (Fin w → K) := LinearMap.finrank_range_le T
    _ = w * finrank F K := by simp [finrank_pi_fintype]
    _ ≤ d*w := by rw [mul_comm]; gcongr
  have hq : finrank F (G w) ≤ finrank F (G h ⧸ U) := by
    have e := U.finrank_quotient_add_finrank
    simp only [G, finrank_pi, Fintype.card_fin] at e ⊢
    rw [add_mul, one_mul] at fit
    apply Nat.le_of_add_le_add_right (b := finrank F U)
    exact (show w + finrank F U ≤ h by omega).trans_eq e.symm
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp hq
  obtain ⟨l,hl⟩ := U.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr U.mkQ_surjective)
  let B : Rect h w := Matrix.toLin'.symm (l.comp f)
  refine ⟨B, fun z => full fun x hx => ?_⟩
  have hin : P z *ᵥ x ∈ U := by
    refine ⟨fun j => x j • z, ?_⟩
    ext i
    simp [T, mulVec, dotProduct, mul_comm]
  have hzero : U.mkQ (P z *ᵥ x) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hin
  have e : B *ᵥ x = l (f x) := by rw [← toLin'_apply]; simp [B]
  rw [add_mulVec, e] at hx
  have hh := congrArg U.mkQ hx
  have hid := LinearMap.congr_fun hl (f x)
  rw [map_add, hzero, add_zero, map_zero] at hh
  apply hf
  rw [map_zero, ← hh]
  exact hid.symm

private theorem packing (N h : ℕ) : Nonempty (Fin (N/h) × Fin h ↪ Fin N) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa using Nat.div_mul_le_self N h

omit [Module.Finite F K] in
private theorem tile (P : K →ₗ[F] Rect N N)
    (hw : w = r+1) (hs : s < N / h * (N / w))
    (build : ∀ Q : K →ₗ[F] Rect h w, ∃ B : Rect h w, ∀ z, (B + Q z).rank = w) :
    ∃ X : Rect N N, ∀ z, s < matrixRigidity (X + P z) r := by
  obtain ⟨R⟩ := packing N h
  obtain ⟨C⟩ := packing N w
  let I := Fin (N/h) × Fin (N/w)
  let Q : I → K →ₗ[F] Rect h w := fun p =>
    { toFun := fun z => (P z).submatrix (fun i => R (p.1,i)) (fun j => C (p.2,j))
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  choose B hB using fun p => build (Q p)
  let g := fun (v : (Fin (N/h) × Fin h) × (Fin (N/w) × Fin w)) => (R v.1, C v.2)
  have hg : Function.Injective g :=
    fun _ _ e => Prod.ext (R.injective (congrArg Prod.fst e)) (C.injective (congrArg Prod.snd e))
  let X := unvec (Function.extend g (fun v => B (v.1.1,v.2.1) v.1.2 v.2.2) 0)
  refine ⟨X, fun z => rectBlockRankCertifier_sound R C _ ?_⟩
  have all (p : I) : r < ((X + P z).submatrix (fun i => R (p.1,i))
      (fun j => C (p.2,j))).rank := by
    have e : (X + P z).submatrix (fun i => R (p.1,i)) (fun j => C (p.2,j)) =
        B p + Q p z := by
      ext i j
      exact congrArg (· + P z (R (p.1,i)) (C (p.2,j)))
        (hg.extend_apply (fun v => B (v.1.1,v.2.1) v.1.2 v.2.2) 0 ((p.1,i),(p.2,j)))
    rw [e, hB, hw]
    omega
  rw [filter_true_of_mem (fun p _ => all p), card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  exact hs

private def atVector (h : ℕ) (x : G w) : Rect h w →ₗ[F] G h :=
  { toFun := fun A => A *ᵥ x
    map_add' := fun _ _ => add_mulVec _ _ _
    map_smul' := fun _ _ => Matrix.smul_mulVec _ _ _ }

private theorem atVector_surj (h : ℕ) (x : G w) (hx : x ≠ 0) :
    Function.Surjective (atVector h x) := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by by_contra! he; exact hx (funext he)
  intro y
  refine ⟨of (fun i l => if l = j then y i else 0), ?_⟩
  ext i
  simp [atVector, mulVec, dotProduct, ite_mul, zmod2_eq_one_of_ne_zero hj]

private def badMap (P : K →ₗ[F] Rect h w) (x : G w) :=
  (LinearMap.range ((atVector h x).comp P)).mkQ.comp (atVector h x)

private theorem badSize (P : K →ₗ[F] Rect h w) (hd : finrank F K ≤ d)
    (fit : d+w+1 ≤ h) (x : G w) (hx : x ≠ 0) :
    #{B : Rect h w | badMap P x B = 0} ≤ 2^(h*w-(w+1)) := by
  let U := LinearMap.range ((atVector h x).comp P)
  have hu : finrank F U ≤ d := (LinearMap.finrank_range_le _).trans hd
  have hq : w+1 ≤ finrank F (G h ⧸ U) := by
    have e := U.finrank_quotient_add_finrank
    have eh : finrank F (G h) = h := by simp [G]
    exact Nat.le_of_add_le_add_right
      ((show w+1 + finrank F U ≤ h by omega).trans_eq (e.trans eh).symm)
  have surj : Function.Surjective (badMap P x) :=
    U.mkQ_surjective.comp (atVector_surj h x hx)
  have e := (badMap P x).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj, finrank_top, finrank_matrix,
    Fintype.card_fin, Fintype.card_fin, finrank_self, mul_one] at e
  have dim : finrank F (LinearMap.ker (badMap P x)) ≤ h*w-(w+1) := by
    rw [← e]
    change _ ≤ finrank F (G h ⧸ U) + _ - _
    omega
  have c : #{B : Rect h w | badMap P x B = 0} =
      2^finrank F (LinearMap.ker (badMap P x)) := by
    rw [← Fintype.card_subtype]
    change Fintype.card (LinearMap.ker (badMap P x)) = _
    simpa [Nat.card_eq_fintype_card, F, ZMod.card] using
      Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker (badMap P x))
  rw [c]
  exact Nat.pow_le_pow_right (by decide) dim

/-- Strict first-moment bound for the reduced-height block. -/
theorem condExp_reducedHeight_block_exists
    (P : K →ₗ[F] Rect (d+r+2) (r+1)) (hd : finrank F K ≤ d) :
    ∃ B : Rect (d+r+2) (r+1), ∀ z, (B + P z).rank = r+1 := by
  let h := d+r+2
  let w := r+1
  let bad := fun x => univ.filter (fun B => badMap P x B = 0)
  let S := univ.erase (0 : G w)
  have eh : w+1 ≤ h*w := (show w+1 ≤ h by unfold w h; omega).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have small : (S.biUnion bad).card < (univ : Finset (Rect h w)).card := calc
    _ ≤ ∑ x ∈ S, (bad x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ S, 2^(h*w-(w+1)) := sum_le_sum fun x hx =>
      badSize P hd (by omega) x (mem_erase.mp hx).1
    _ ≤ 2^w * 2^(h*w-(w+1)) := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (card_G w))
    _ < 2^(h*w) := by rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    _ = _ := by
      rw [card_univ]
      simpa [Nat.card_eq_fintype_card, F, ZMod.card, finrank_matrix] using
        (Module.card_eq_pow_finrank (K := F) (V := Rect h w)).symm
  obtain ⟨B, _, hg⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨B, fun z => full fun x hx => ?_⟩
  by_contra hn
  apply hg
  refine mem_biUnion.mpr ⟨x, mem_erase.mpr ⟨hn, mem_univ _⟩,
    mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  rw [add_mulVec] at hx
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨-z, by simp only [LinearMap.comp_apply, map_neg]; exact
    (eq_neg_of_add_eq_zero_left hx).symm⟩

private def project (A : Matrix (Fin M) (Fin N × Fin N) F) :
    LinearMap.ker A.mulVecLin →ₗ[F] Rect N N :=
  { toFun := fun z => unvec z
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def flatten (X : Rect N N) : Flat N := fun p => X p.1 p.2

def MixedWitness (A : Matrix (Fin M) (Fin N × Fin N) F) (b : G M)
    (r s : ℕ) (X : Rect N N) : Prop :=
  (∀ Z ∈ LinearMap.ker A.mulVecLin, s < matrixRigidity (X + unvec Z) r) ∧
  ∀ L S : Rect N N, L.rank ≤ r → matNnz S ≤ s →
    A *ᵥ flatten (L + S) + b ≠ A *ᵥ flatten X + b

private theorem witness (A : Matrix (Fin M) (Fin N × Fin N) F) (b : G M)
    (X : Rect N N) (hx : ∀ z, s < matrixRigidity (X + project A z) r) :
    MixedWitness A b r s X := by
  refine ⟨fun Z hZ => hx ⟨Z,hZ⟩, ?_⟩
  intro L S hL hS he
  let Z := flatten (L + S) - flatten X
  have hz : Z ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, show Z = _ from rfl, mulVec_sub,
      add_right_cancel he, sub_self]
  have e : X + project A ⟨Z,hz⟩ = L+S := by
    change X + (L+S-X) = _
    abel
  have hh := hx ⟨Z,hz⟩
  rw [e, matrixRigidity_gt_iff] at hh
  have hl := hh L hL
  rw [matHammingDist_eq_nnz_sub, add_sub_cancel_left] at hl
  exact hl.not_ge hS

theorem mixedRigidityGen_superlog_d_quotient_avoid
    (A : Matrix (Fin M) (Fin N × Fin N) F) (b : G M)
    (hd : finrank F (LinearMap.ker A.mulVecLin) ≤ d)
    (_hfit : (d+1)*(r+1) ≤ N) (hs : s < N / ((d+1)*(r+1)) * (N / (r+1))) :
    ∃ X, MixedWitness A b r s X := by
  obtain ⟨X,hX⟩ := tile (project A) rfl hs fun P =>
    quotientComplement_block_allCoset_fullRank P hd le_rfl
  exact ⟨X, witness A b X hX⟩

theorem reducedHeight_coset_avoid
    (A : Matrix (Fin M) (Fin N × Fin N) F) (b : G M)
    (hd : finrank F (LinearMap.ker A.mulVecLin) ≤ d)
    (_hfit : d+r+2 ≤ N) (hs : s < N / (d+r+2) * (N / (r+1))) :
    ∃ X, MixedWitness A b r s X := by
  obtain ⟨X,hX⟩ := tile (project A) rfl hs fun P => condExp_reducedHeight_block_exists P hd
  exact ⟨X, witness A b X hX⟩

theorem pureSparse_r0_constantRate_coset_avoid
    (A : Matrix (Fin M) (Fin N × Fin N) F) (b : G M)
    (hd : finrank F (LinearMap.ker A.mulVecLin) ≤ d)
    (_hdN : d < N^2) (hs : s < N^2 / (d+1)) :
    ∃ X, MixedWitness A b 0 s X := by
  let I := Fin (N^2/(d+1))
  obtain ⟨e⟩ : Nonempty (I × Fin (d+1) ↪ Fin N × Fin N) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [I, sq] using Nat.div_mul_le_self (N*N) (d+1)
  let P : I → LinearMap.ker A.mulVecLin →ₗ[F] Rect (d+1) 1 := fun i =>
    { toFun := fun z => of (fun j _ => z.val (e (i,j)))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  choose B hB using fun i => quotientComplement_block_allCoset_fullRank
    (P i) hd (by simp)
  let X := unvec (Function.extend e (fun p => B p.1 p.2 0) 0)
  refine ⟨X, witness A b X fun z => (matrixRigidity_gt_iff _ _ _).mpr ?_⟩
  intro L hL
  have el : L = 0 := by
    obtain ⟨U,V,rfl⟩ := (hasRankLe_iff_rank_le _ _).mpr hL
    ext; simp
  rw [el]
  have hI : s < (univ : Finset I).card := by simpa [I] using hs
  refine hI.trans_le (charge _ (fun i j => e (i,j)) ?_ _ _ ?_)
  · intro _ _ _ _ he
    exact congrArg Prod.fst (e.injective he)
  intro i _
  by_contra! he
  have ez : B i + P i z = 0 := by
    ext j t
    have ht : t = 0 := Subsingleton.elim _ _
    rw [ht]
    have hj := he j
    change Function.extend e (fun p => B p.1 p.2 0) 0 (e (i,j)) + z.val (e (i,j)) = 0 at hj
    rw [e.injective.extend_apply] at hj
    exact hj
  have hh := hB i z
  rw [ez, rank_zero] at hh
  contradiction

theorem cosetAvoidRankLe_iff_not_mem_bilinearRange {V : Type} [AddCommGroup V] [Module F V]
    (H : Rect N N →ₗ[F] V) (X : Rect N N) (r : ℕ) :
    (∀ Z ∈ LinearMap.ker H, r < (X + Z).rank) ↔
    H X ∉ Set.range (fun p : Rect N r × Rect r N => H (p.1 * p.2)) := by
  constructor
  · rintro h ⟨⟨L,R⟩,he⟩
    change H (L*R) = H X at he
    have hh := h (L*R-X) (by rw [LinearMap.mem_ker, map_sub, he, sub_self])
    rw [add_sub_cancel] at hh
    exact hh.not_ge ((hasRankLe_iff_rank_le r _).mp ⟨L,R,rfl⟩)
  intro h Z hz
  by_contra! he
  obtain ⟨L,R,eq⟩ := (hasRankLe_iff_rank_le r _).mpr he
  apply h
  refine ⟨(L,R), ?_⟩
  change H (L*R) = H X
  rw [← eq, map_add, LinearMap.mem_ker.mp hz, add_zero]

end RhoFloor.Track63
