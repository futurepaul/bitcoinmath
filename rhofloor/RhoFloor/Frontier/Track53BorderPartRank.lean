module

public import RhoFloor.Frontier.Track47Mod2SliceRank
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Dimension.LinearMap

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace RhoFloor.Frontier.Track53
open Module Submodule Polynomial Finset Track47

section DVR
variable {K : Type} [Field K] {n : ℕ}
local notation "L" => FractionRing K[X]
local notation "ι₀" => algebraMap K[X] (FractionRing K[X])

/-- Reduce the polynomial points of the whole rational subspace. -/
def evalSpace (V : Submodule L (Fin n → L)) : Submodule K (Fin n → K) where
  carrier := {x | ∃ z : Fin n → K[X], (ι₀ ∘ z) ∈ V ∧ (eval 0 ∘ z) = x}
  zero_mem' := ⟨0,by simp only [Function.comp_def,Pi.zero_apply,map_zero]; exact V.zero_mem,by ext; simp⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,by simpa [Function.comp_def,Pi.add_def] using V.add_mem hx hy,by ext; simp⟩
  smul_mem' := by
    rintro c _ ⟨x,hx,rfl⟩
    exact ⟨fun i => C c * x i, by
      simpa only [Function.comp_def,Pi.smul_def,map_mul,smul_eq_mul] using V.smul_mem (ι₀ (C c)) hx,by ext; simp⟩

private theorem pivot (V : Submodule L (Fin n → L)) (h : V ≠ ⊥) :
    ∃ (z : Fin n → K[X]) (j : Fin n), ι₀ ∘ z ∈ V ∧ eval 0 (z j) ≠ 0 := by
  classical
  have inj := IsFractionRing.injective K[X] L
  obtain ⟨x,hx,hn⟩ := exists_mem_ne_zero_of_ne_bot h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  change x j ≠ 0 at hj
  have ex : ∃ k, ∃ z : Fin n → K[X], ι₀ ∘ z ∈ V ∧ z j ≠ 0 ∧ (z j).natTrailingDegree = k := by
    choose a b hb eq using fun i => IsFractionRing.div_surjective K[X] (x i)
    have hn (i) : ι₀ (b i) ≠ 0 := (map_ne_zero_iff _ inj).mpr (nonZeroDivisors.ne_zero (hb i))
    let z (i) := (∏ l ∈ univ.erase i, b l) * a i
    let c := ∏ l, ι₀ (b l)
    have hc : c ≠ 0 := prod_ne_zero_iff.mpr fun l _ => hn l
    have hz (i) : ι₀ (z i) = c * x i := by
      unfold z c
      rw [map_mul,map_prod,← prod_erase_mul univ _ (mem_univ i),← eq i,mul_assoc,
        mul_div_cancel₀ _ (hn i)]
    have he : ι₀ ∘ z = c • x := funext hz
    refine ⟨_,z,he.symm ▸ V.smul_mem _ hx,fun he' => ?_,rfl⟩
    have hne := mul_ne_zero hc hj
    exact hne ((hz j).symm.trans (by rw [he',map_zero]))
  obtain ⟨z,hz,hjz,hk⟩ := Nat.find_spec ex
  by_contra! bad
  choose y hy using (show ∀ i, ∃ p, z i = X * p from fun i =>
    X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero,bad z i hz]))
  have hX : ι₀ X ≠ 0 := (map_ne_zero_iff _ inj).mpr X_ne_zero
  have he : ι₀ ∘ y = (ι₀ X)⁻¹ • (ι₀ ∘ z) := by
    funext i
    simp [hy, hX]
  have hny : y j ≠ 0 := fun he => hjz (by rw [hy,he,mul_zero])
  have hmin := Nat.find_min' ex (m := (y j).natTrailingDegree)
    ⟨y,he.symm ▸ V.smul_mem _ hz,hny,rfl⟩
  rw [hy,natTrailingDegree_mul X_ne_zero hny,natTrailingDegree_X] at hk
  omega

private theorem rise {F : Type} [Field F] {U V : Submodule F (Fin n → F)}
    (hle : U ≤ V) {x} (hx : x ∈ V) (hn : x ∉ U) :
    finrank F U < finrank F V :=
  lt_of_not_ge fun h => hn ((Submodule.eq_of_le_of_finrank_le hle h).symm ▸ hx)

/-- Descent on one-by-one minors, followed by elimination at the unit pivot. -/
theorem dvr_poly_subspace_eval0_dim (V : Submodule L (Fin n → L)) :
    finrank L V ≤ finrank K (evalSpace V) := by
  classical
  by_cases h : V = ⊥
  · rw [h,finrank_bot]; exact Nat.zero_le _
  obtain ⟨z,j,hz,hj⟩ := pivot V h
  let f : V →ₗ[L] L := (LinearMap.proj j).comp V.subtype
  let W := f.ker.map V.subtype
  have le : W ≤ V := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have ker (x) (hx : x ∈ W) : x j = 0 := by obtain ⟨y,hy,rfl⟩ := hx; exact hy
  have vanish (a : Fin n → K[X]) (ha : ι₀ ∘ a ∈ W) : eval 0 (a j) = 0 := by
    have he := (map_eq_zero_iff _ (IsFractionRing.injective K[X] L)).mp
      (show ι₀ (a j) = 0 from ker _ ha)
    rw [he,eval_zero]
  have lt : finrank L W < finrank L V := rise le hz fun h => hj (vanish _ h)
  have red : evalSpace W ≤ evalSpace V := by
    rintro _ ⟨a,ha,rfl⟩; exact ⟨a,le ha,rfl⟩
  have inc : finrank K (evalSpace W) < finrank K (evalSpace V) := by
    apply rise red (show eval 0 ∘ z ∈ evalSpace V from ⟨z,hz,rfl⟩)
    rintro ⟨a,ha,he⟩
    exact hj ((congrFun he j).symm.trans (vanish _ ha))
  have ih := dvr_poly_subspace_eval0_dim W
  have hr := f.finrank_range_add_finrank_ker
  have he : finrank L W = finrank L f.ker := finrank_map_subtype_eq _ _
  have hn : finrank L f.range ≤ 1 := by simpa using f.range.finrank_le
  omega
termination_by finrank (FractionRing K[X]) V
decreasing_by exact lt

theorem dvr_independent_rows {t : ℕ} (w : Fin t → Fin n → K[X])
    (h : LinearIndependent L (fun i => ι₀ ∘ w i)) :
    t ≤ finrank K (evalSpace (span L (Set.range fun i => ι₀ ∘ w i))) := by
  have he := dvr_poly_subspace_eval0_dim (span L (Set.range fun i => ι₀ ∘ w i))
  rwa [finrank_span_eq_card h,Fintype.card_fin] at he
end DVR

section Slice
variable {k d : ℕ}
local notation "Idx" => (Fin k → Fin d)

def HasSliceRankLe (K : Type) [Field K] (T : Idx → K) (r : ℕ) : Prop :=
  ∃ V : Fin k → Submodule K (Fin d → K),
    SliceWitness (d := fun _ => d) (pairing T) V ∧ ∑ i, (d - finrank K (V i)) ≤ r

/-- Dual border definition. Over the fraction field a common power of X
can be cancelled. The error after this normalization must vanish at zero. -/
def HasBorderSliceRank (K : Type) [Field K] (T : Idx → K) (r : ℕ) : Prop :=
  ∃ P : Idx → K[X], (∀ a, eval 0 (P a) = T a) ∧
    HasSliceRankLe (FractionRing K[X]) (algebraMap K[X] (FractionRing K[X]) ∘ P) r

private theorem extend_slice {K F : Type} [Field K] [Field F] (φ : K →+* F)
    {T : Idx → K} {r : ℕ} (h : HasSliceRankLe K T r) :
    HasSliceRankLe F (φ ∘ T) r := by
  classical
  let : Algebra K F := φ.toAlgebra
  change HasSliceRankLe F (algebraMap K F ∘ T) r
  obtain ⟨V,hV,hr⟩ := h
  let b (i : Fin k) := finBasis K (V i)
  let B (i : Fin k) : Matrix (Fin d) (Fin (finrank K (V i))) F :=
    Matrix.of fun j t => algebraMap K F ((b i t).val j)
  refine ⟨fun i => (B i).mulVecLin.range, ?_, le_trans (sum_le_sum fun i _ => ?_) hr⟩
  · intro x hx
    choose c hc using hx
    have eq (i : Fin k) (j : Fin d) : x i j =
        ∑ t, algebraMap K F ((b i t).val j) * c i t := congrFun (hc i).symm j
    simp only [pairing,eq,Fintype.prod_sum,mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun t _ => ?_
    have hz := congrArg (algebraMap K F) (hV (fun i => (b i (t i)).val)
      (fun i => (b i (t i)).property))
    simp only [pairing,map_sum,map_mul,map_prod,map_zero] at hz
    simp only [Function.comp_apply,prod_mul_distrib,← mul_assoc,← sum_mul,hz,zero_mul]
  · have li : LinearIndependent F (B i).col := by
      exact linearIndependent_algebraMap_comp_iff.mpr
        ((b i).linearIndependent.map' (V i).subtype (Submodule.ker_subtype _))
    change d - (B i).rank ≤ _
    rw [Matrix.rank_eq_finrank_span_cols,finrank_span_eq_card li,Fintype.card_fin]

theorem borderSliceRank_eq_sliceRank (K : Type) [Field K] (T : Idx → K) (r : ℕ) :
    HasBorderSliceRank K T r ↔ HasSliceRankLe K T r := by
  constructor
  · rintro ⟨P,hP,V,hV,hr⟩
    refine ⟨fun i => evalSpace (V i),?_,le_trans (sum_le_sum fun i _ =>
      Nat.sub_le_sub_left (dvr_poly_subspace_eval0_dim (V i)) _) hr⟩
    intro x hx
    choose z hz he using fun i => (show ∃ y : Fin d → K[X],
      algebraMap K[X] (FractionRing K[X]) ∘ y ∈ V i ∧ eval 0 ∘ y = x i from hx i)
    have hp : pairing (d := fun _ : Fin k => d) P z = 0 := by
      apply IsFractionRing.injective K[X] (FractionRing K[X])
      simpa [pairing] using hV _ hz
    rw [← funext he]
    have hh := congrArg (evalRingHom (0 : K)) hp
    simp only [pairing,map_sum,map_mul,map_prod,map_zero] at hh
    simpa [pairing,hP] using hh
  · intro h
    refine ⟨fun a => C (T a),by simp,?_⟩
    exact extend_slice ((algebraMap K[X] (FractionRing K[X])).comp C) h

theorem mod2_borderSliceRank_rigidity (Z G : Idx → ℤ) (r : ℕ)
    (h : HasBorderSliceRank ℚ (fun a => ((Z a + 2 * G a : ℤ) : ℚ)) r) :
    sliceRank (d := fun _ : Fin k => d) (liftTensor (ZMod 2) Z) ≤ r := by
  obtain ⟨V,hV,hr⟩ := (borderSliceRank_eq_sliceRank _ _ _).mp h
  by_cases hk : k = 0
  · subst k
    have hh : ∀ i : Fin 0, (0 : Fin 0 → Fin d → ℚ) i ∈ V i := fun i => Fin.elim0 i
    have ht := hV _ hh
    simp [pairing] at ht
    have he : Z default + 2 * G default = 0 := by
      apply Int.cast_injective (α := ℚ)
      simpa using ht
    refine le_trans (Nat.sInf_le (s := {n : ℕ | ∃ U, SliceWitness (d := fun _ : Fin 0 => d)
      (liftTensor (ZMod 2) Z) U ∧ (∑ i, (d - finrank (ZMod 2) (U i))) = n})
      ⟨fun _ => ⊤,?_,rfl⟩) (by simp)
    intro x _
    have h2 : (2 : ZMod 2) = 0 := by decide
    simpa [liftTensor,pairing,h2] using congrArg (Int.castRingHom (ZMod 2)) he
  let : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  let Y : Idx → ℤ := fun a => Z a + 2 * G a
  have he : liftTensor (d := fun _ : Fin k => d) (ZMod 2) Z =
      liftTensor (d := fun _ : Fin k => d) (ZMod 2) Y := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [liftTensor,Y,h2]
  rw [he]
  refine (mod2_sliceRank_rigidity Y).trans (le_trans ?_ hr)
  exact Nat.sInf_le (s := {n : ℕ | ∃ U, SliceWitness (d := fun _ : Fin k => d)
    (liftTensor ℚ Y) U ∧ (∑ i, (d - finrank ℚ (U i))) = n}) ⟨V,hV,rfl⟩
private def unitAt {K : Type} [Field K] (i : Fin d) : Fin d → K := Pi.single i 1

private theorem decompose {K : Type} [Field K] (V : Submodule K (Fin d → K)) :
    ∃ (v : Fin d → Fin d → K) (w : Fin (d-finrank K V) → Fin d → K)
      (c : Fin (d-finrank K V) → Fin d → K), (∀ i, v i ∈ V) ∧
        ∀ i, unitAt i = v i + ∑ t, c t i • w t := by
  classical
  obtain ⟨U,hU⟩ := Submodule.exists_isCompl V
  have hd : finrank K U = d-finrank K V := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V U
    rw [hU.sup_eq_top,hU.inf_eq_bot,finrank_top,finrank_bot,Module.finrank_fin_fun] at h
    omega
  let b := (finBasis K U).reindex (finCongr hd)
  let p (i : Fin d) := (prodEquivOfIsCompl V U hU).symm (unitAt i)
  refine ⟨fun i => (p i).1.val,fun t => (b t).val,fun t i => b.repr (p i).2 t,
    fun i => (p i).1.property,fun i => ?_⟩
  have he : (p i).1.val + (p i).2.val = unitAt i :=
    (prodEquivOfIsCompl V U hU).apply_symm_apply _
  have hs := congrArg U.subtype (b.sum_repr (p i).2)
  rw [map_sum] at hs
  simp only [map_smul] at hs
  exact he.symm.trans (congrArg ((p i).1.val + ·) hs.symm)

/-- The second factor of each slice is independent of the singled-out index. -/
def SliceDecomposition (R : Type) [CommRing R] (T : Idx → R) (r : ℕ) : Prop :=
  ∃ (n : Fin k → ℕ) (u : ∀ i, Fin (n i) → Fin d → R)
      (B : ∀ i, Fin (n i) → Idx → R), (∑ i, n i) ≤ r ∧
    (∀ i t x y, (∀ j, j ≠ i → x j = y j) → B i t x = B i t y) ∧
    ∀ x, T x = ∑ i, ∑ t, u i t (x i) * B i t x

def PolynomialSliceDegeneration (K : Type) [Field K] (T : Idx → K) (r : ℕ) : Prop :=
  ∃ (e : ℕ) (P : Idx → K[X]), (∀ x, eval 0 (P x) = T x) ∧
    SliceDecomposition K[X] (fun x => X^e * P x) r

private theorem single_zero {K : Type} [Field K] (i : Fin k) (u : Fin d → K)
    (B : Idx → K) (hB : ∀ x y, (∀ j, j ≠ i → x j = y j) → B x = B y)
    (x : Fin k → Fin d → K) (hx : ∑ a, u a * x i a = 0) :
    ∑ y : Idx, u (y i) * B y * ∏ j, x j (y j) = 0 := by
  let e := Equiv.funSplitAt i (Fin d)
  let g (y : Idx) := u (y i) * B y * ∏ j, x j (y j)
  change ∑ y, g y = 0
  rw [← Equiv.sum_comp e.symm g,Fintype.sum_prod_type,sum_comm]
  refine sum_eq_zero fun z _ => ?_
  let y (a : Fin d) := e.symm (a,z)
  have he (a : Fin d) : e (y a) = (a,z) := e.apply_symm_apply _
  have ho (a b : Fin d) (j) (hj : j ≠ i) : y a j = y b j :=
    congrFun ((congrArg Prod.snd (he a)).trans (congrArg Prod.snd (he b)).symm) ⟨j,hj⟩
  by_cases h : Nonempty (Fin d)
  · obtain ⟨b⟩ := h
    let q := B (y b) * ∏ j ∈ univ.erase i, x j (y b j)
    have eq (a : Fin d) : g (y a) = u a * x i a * q := by
      have hy : y a i = a := congrArg Prod.fst (he a)
      have hp : ∏ j ∈ univ.erase i, x j (y a j) = ∏ j ∈ univ.erase i, x j (y b j) :=
        prod_congr rfl fun j hj => congrArg _ (ho a b j (mem_erase.mp hj).1)
      unfold g q
      rw [← prod_erase_mul _ _ (mem_univ i),hy,hB _ _ (ho a b),hp]
      ring
    change ∑ a, g (y a) = 0
    simp_rw [eq,← sum_mul,hx,zero_mul]
  · have := not_nonempty_iff.mp h
    simp

private theorem slice_of_sum {K : Type} [Field K] {T : Idx → K} {r : ℕ}
    (h : SliceDecomposition K T r) : HasSliceRankLe K T r := by
  obtain ⟨n,u,B,hn,hB,h⟩ := h
  let A (i) := (Matrix.of (u i)).mulVecLin
  refine ⟨fun i => (A i).ker,?_,le_trans (sum_le_sum fun i _ => ?_) hn⟩
  · intro x hx
    simp only [pairing,h,sum_mul]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    rw [sum_comm]
    exact sum_eq_zero fun t _ => single_zero i (u i t) (B i t) (hB i t) x
      (congrFun (show A i (x i) = 0 from hx i) t)
  · have h₁ := (A i).finrank_range_add_finrank_ker
    have h₂ := (A i).range.finrank_le
    rw [Module.finrank_fin_fun] at h₁ h₂
    change d - finrank K (A i).ker ≤ n i
    omega

private theorem sum_of_slice {K : Type} [Field K] {T : Idx → K} {r : ℕ}
    (h : HasSliceRankLe K T r) : SliceDecomposition K T r := by
  classical
  obtain ⟨V,hV,hn⟩ := h
  choose v w c hv hc using fun i => decompose (V i)
  let f (s : ℕ) (x : Idx) (i : Fin k) : Fin d → K :=
    if i.val < s then v i (x i) else unitAt (x i)
  let B (i : Fin k) (t : Fin (d-finrank K (V i))) (x : Idx) :=
    ∑ y : Idx, T y * (∏ j ∈ univ.erase i, f i.val x j (y j)) * w i t (y i)
  refine ⟨fun i => d-finrank K (V i),c,B,hn,?_,fun x => ?_⟩
  · intro i t x z h
    refine sum_congr rfl fun y _ => ?_
    have he : ∏ j ∈ univ.erase i, f i.val x j (y j) = ∏ j ∈ univ.erase i, f i.val z j (y j) := by
      refine prod_congr rfl fun j hj => ?_
      simp only [f,h j (mem_erase.mp hj).1]
    rw [he]
  let g (s : ℕ) := pairing (d := fun _ : Fin k => d) T (f s x)
  have h0 : g 0 = T x := by
    unfold g pairing
    rw [sum_eq_single x]
    · simp [f,unitAt]
    · intro y _ hy
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
      exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (by simp [f,unitAt,hi]))
    · simp
  have hk : g k = 0 := hV _ (fun i => by simp [f,i.isLt,hv])
  have step (i : Fin k) : g i.val - g (i.val+1) = ∑ t, c i t (x i) * B i t x := by
    simp only [g,pairing,B,← sum_sub_distrib,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    have he : ∏ j ∈ univ.erase i, f (i.val+1) x j (y j) =
        ∏ j ∈ univ.erase i, f i.val x j (y j) := by
      refine prod_congr rfl fun j hj => ?_
      have hj' := (mem_erase.mp hj).1
      have hh : j.val < i.val+1 ↔ j.val < i.val := by omega
      simp only [f,hh]
    have hf : f i.val x i = unitAt (x i) := ite_eq_right (lt_irrefl _)
    have hg : f (i.val+1) x i = v i (x i) := ite_eq_left (Nat.lt_succ_self _)
    rw [← prod_erase_mul univ (fun j => f i.val x j (y j)) (mem_univ i),
      ← prod_erase_mul univ (fun j => f (i.val+1) x j (y j)) (mem_univ i),he,hf,hg,hc i]
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_add,
      add_sub_cancel_left,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [← h0,show g 0 = g 0 - g k by rw [hk,sub_zero],← sum_range_sub',
    ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => step i

theorem slice_decomposition_iff (K : Type) [Field K] (T : Idx → K) (r : ℕ) :
    SliceDecomposition K T r ↔ HasSliceRankLe K T r := ⟨slice_of_sum,sum_of_slice⟩

theorem polynomial_slice_iff_border (K : Type) [Field K] (T : Idx → K) (r : ℕ) :
    PolynomialSliceDegeneration K T r ↔ HasBorderSliceRank K T r := by
  constructor
  · rintro ⟨e,P,hP,n,u,B,hn,hB,h⟩
    let g := algebraMap K[X] (FractionRing K[X])
    have he : g (X^e) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective K[X]
      (FractionRing K[X]))).mpr (pow_ne_zero _ X_ne_zero)
    refine ⟨P,hP,slice_of_sum ⟨n,fun i t j => (g (X^e))⁻¹ * g (u i t j),
      fun i t x => g (B i t x),hn,fun i t x y hxy => congrArg g (hB i t x y hxy),?_⟩⟩
    intro x
    have h' := congrArg g (h x)
    simp only [map_sum,map_mul] at h'
    change g (P x) = _
    simp only [mul_assoc,← mul_sum,← h',inv_mul_cancel_left₀ he]
  · intro h
    obtain ⟨n,u,B,hn,hB,h⟩ := sum_of_slice ((borderSliceRank_eq_sliceRank K T r).mp h)
    refine ⟨0,C ∘ T,by simp,n,fun i t => C ∘ u i t,fun i t => C ∘ B i t,hn,
      fun i t x y hxy => congrArg C (hB i t x y hxy),fun x => ?_⟩
    simp only [Function.comp_apply,pow_zero,one_mul,h,map_sum,map_mul]
end Slice

section Part
variable {m : ℕ} {R K : Type} [CommRing R] [IsDomain R] [Field K]
local notation "D" => Fin (m+2)
local notation "M" => Matrix (Fin m) (Fin m) R

abbrev Four (m : ℕ) (R : Type) := Fin (m+2) → Fin (m+2) → Fin (m+2) → Fin (m+2) → R

def wedge (R : Type) [CommRing R] (i j : D) : R :=
  (if i = 0 then 1 else 0) * (if j = 1 then 1 else 0) -
  (if i = 1 then 1 else 0) * (if j = 0 then 1 else 0)

def eye (R : Type) [CommRing R] (i j : D) : R :=
  if 2 ≤ i.val ∧ i = j then 1 else 0

def T_m (R : Type) [CommRing R] (m : ℕ) : Four m R := fun i j k l =>
  wedge R i j * eye R k l + eye R i j * wedge R k l -
  wedge R i k * eye R j l - eye R i k * wedge R j l +
  wedge R i l * eye R j k + eye R i l * wedge R j k

def remainder (R : Type) [CommRing R] (m : ℕ) : Four m R := fun i j k l =>
  eye R i j * eye R k l - eye R i k * eye R j l + eye R i l * eye R j k

def Z_m (m : ℕ) : Four m ℤ := fun i j k l =>
  T_m ℤ m i j k l + 2 * remainder ℤ m i j k l

def entries (T : Four m R) (x : Fin 4 → D) := T (x 0) (x 1) (x 2) (x 3)

abbrev Cut (m : ℕ) (R : Type) (s : ℕ) :=
  (Fin s → Fin (m+2) → R) × (Fin s → Fin (m+2) → Fin (m+2) → Fin (m+2) → R)
abbrev Split (m : ℕ) (R : Type) (s : ℕ) :=
  (Fin s → Fin (m+2) → Fin (m+2) → R) × (Fin s → Fin (m+2) → Fin (m+2) → R)

def sl {s : ℕ} (A : Cut m R s) (i j k l : D) :=
  ∑ x, A.1 x i * A.2 x j k l
def pr {s : ℕ} (A : Split m R s) (i j k l : D) :=
  ∑ x, A.1 x i j * A.2 x k l

/-- The four singleton bipartitions and three pair bipartitions. -/
def Profile (T : Four m R) (a b c d p q r : ℕ) : Prop :=
  ∃ (A : Cut m R a) (B : Cut m R b) (C : Cut m R c) (D' : Cut m R d)
    (P : Split m R p) (Q : Split m R q) (U : Split m R r), ∀ i j k l,
      T i j k l = sl A i j k l + sl B j i k l + sl C k i j l + sl D' l i j k +
        pr P i j k l + pr Q i k j l + pr U i l j k

def HasPartRank (R : Type) [CommRing R] (T : Four m R) (s : ℕ) : Prop :=
  ∃ a b c d p q r, a+b+c+d+p+q+r ≤ s ∧ Profile T a b c d p q r

def HasBorderPartRank (K : Type) [Field K] (T : Four m K) (s : ℕ) : Prop :=
  ∃ (e : ℕ) (P : Four m K[X]), (∀ i j k l, eval 0 (P i j k l) = T i j k l) ∧
    HasPartRank K[X] (fun i j k l => X^e * P i j k l) s

private theorem rank_add (A B : M) : (A+B).rank ≤ A.rank + B.rank := by
  have h := LinearMap.rank_add_le A.mulVecLin B.mulVecLin
  unfold LinearMap.rank at h
  rw [← Matrix.mulVecLin_add,← Submodule.finrank_eq_rank,
    ← Submodule.finrank_eq_rank,← Submodule.finrank_eq_rank] at h
  unfold Matrix.rank
  exact_mod_cast h

private theorem thin {s : ℕ} (u v : Fin s → Fin m → R) :
    (Matrix.of fun i j => ∑ x, u x i * v x j).rank ≤ s := by
  change ((Matrix.of fun i x => u x i) * (Matrix.of v)).rank ≤ s
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

private def hi (i : Fin m) : D := i.succ.succ

private theorem big {B : M} (φ : R →+* K) (z : R) (hz : z ≠ 0)
    (u : K) (hu : u ≠ 0) (hb : ∀ i j, φ (B i j) = if i = j then u else 0) :
    (z • B).rank = m := by
  have he : φ.mapMatrix B = u • (1 : Matrix (Fin m) (Fin m) K) := by
    ext i j
    simp [hb,Matrix.one_apply]
  have hd : B.det ≠ 0 := by
    intro h
    have he' := φ.map_det B
    rw [h,map_zero,he,Matrix.det_smul,Matrix.det_one,mul_one] at he'
    exact pow_ne_zero _ hu he'.symm
  rw [Matrix.rank_of_det_ne_zero (by rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hz) hd),
    Fintype.card_fin]

private def Primitive (φ : R →+* K) : Prop :=
  ∀ u v : R, ∃ a b : R, a*u + b*v = 0 ∧ (φ a ≠ 0 ∨ φ b ≠ 0)

private theorem primId (K : Type) [Field K] : Primitive (RingHom.id K) := by
  intro u v
  by_cases hu : u = 0
  · exact ⟨1,0,by simp [hu],Or.inl one_ne_zero⟩
  exact ⟨v,-u,by ring,Or.inr (neg_ne_zero.mpr hu)⟩

private theorem primEval (K : Type) [Field K] : Primitive (evalRingHom (0 : K)) := by
  intro u v
  let L := FractionRing K[X]
  let g := algebraMap K[X] L
  let f : (Fin 2 → L) →ₗ[L] L :=
    g u • LinearMap.proj 0 + g v • LinearMap.proj 1
  have hk : f.ker ≠ ⊥ := by
    intro he
    have h := f.finrank_range_add_finrank_ker
    have hl := f.range.finrank_le
    rw [he,finrank_bot,Module.finrank_fin_fun] at h
    rw [Module.finrank_self] at hl
    omega
  obtain ⟨z,j,hz,hj⟩ := pivot _ hk
  refine ⟨z 0,z 1,?_,?_⟩
  · apply IsFractionRing.injective K[X] L
    change g u * g (z 0) + g v * g (z 1) = 0 at hz
    simpa only [map_add,map_mul,map_zero,mul_comm,g] using hz
  · fin_cases j
    · exact Or.inl hj
    · exact Or.inr hj

variable {a b c d p q r : ℕ} {T : Four m R}

omit [IsDomain R] in
private theorem swap12 (h : Profile T a b c d p q r) :
    Profile (fun i j k l => T j i k l) b a c d p r q := by
  obtain ⟨A,B,C,D',P,Q,U,h⟩ := h
  refine ⟨B,A,(C.1,fun x i j => C.2 x j i),(D'.1,fun x i j => D'.2 x j i),
    (fun x i j => P.1 x j i,P.2),U.swap,Q.swap,fun i j k l => ?_⟩
  dsimp only
  rw [h]
  simp only [sl,pr,Prod.fst_swap,Prod.snd_swap,mul_comm]
  ac_rfl

omit [IsDomain R] in
private theorem swap23 (h : Profile T a b c d p q r) :
    Profile (fun i j k l => T i k j l) a c b d q p r := by
  obtain ⟨A,B,C,D',P,Q,U,h⟩ := h
  refine ⟨(A.1,fun x i j => A.2 x j i),C,B,(D'.1,fun x i j k => D'.2 x i k j),
    Q,P,(U.1,fun x i j => U.2 x j i),fun i j k l => ?_⟩
  dsimp only
  rw [h]
  simp only [sl,pr]
  ac_rfl

omit [IsDomain R] in
private theorem pairswap (h : Profile T a b c d p q r) :
    Profile (fun i j k l => T k l i j) c d a b p q r := by
  obtain ⟨A,B,C,D',P,Q,U,h⟩ := h
  refine ⟨(C.1,fun x i j k => C.2 x j k i),(D'.1,fun x i j k => D'.2 x j k i),
    (A.1,fun x i j k => A.2 x k i j),(B.1,fun x i j k => B.2 x k i j),
    P.swap,(fun x i j => Q.1 x j i,fun x i j => Q.2 x j i),
    (fun x i j => U.2 x j i,fun x i j => U.1 x j i),fun i j k l => ?_⟩
  dsimp only
  rw [h]
  simp only [sl,pr,Prod.fst_swap,Prod.snd_swap,mul_comm]
  ac_rfl

private def Block (φ : R →+* K) (T : Four m R) : Prop :=
  ∃ u : K, u ≠ 0 ∧ ∀ i j : D, (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) →
    ∀ k l, φ (T i j (hi k) (hi l)) = u * wedge K i j * (if k = l then 1 else 0)

private theorem low (hm : 7 ≤ m) {φ : R →+* K} (prim : Primitive φ)
    (h : Block φ T) (z : R) (hz : z ≠ 0)
    (hp : Profile (fun i j k l => z * T i j k l) a 0 c d 0 q r)
    (ha : a ≤ 1) (hs : c+d+q+r ≤ 3) : False := by
  obtain ⟨A,B,C,D',P,Q,U,hp⟩ := hp
  obtain ⟨u,hu,h⟩ := h
  obtain ⟨x,y,hxy,hne⟩ : ∃ x y : R, (∀ i, x*A.1 i 0 + y*A.1 i 1 = 0) ∧
      (φ x ≠ 0 ∨ φ y ≠ 0) := by
    by_cases h0 : a = 0
    · subst a; exact ⟨1,0,fun i => Fin.elim0 i,Or.inl (by simp)⟩
    have h1 : a = 1 := by omega
    subst a
    obtain ⟨x,y,he,hn⟩ := prim (A.1 0 0) (A.1 0 1)
    exact ⟨x,y,fun i => Subsingleton.elim (0 : Fin 1) i ▸ he,hn⟩
  obtain ⟨j,hj,hh⟩ : ∃ j : D, (j = 0 ∨ j = 1) ∧
      φ x * wedge K (0 : D) j + φ y * wedge K (1 : D) j ≠ 0 := by
    rcases hne with hne|hne
    · exact ⟨1,Or.inr rfl,by simp [wedge,hne]⟩
    · exact ⟨0,Or.inl rfl,by simp [wedge,hne]⟩
  let W : M := Matrix.of fun k l => x*T 0 j (hi k) (hi l) + y*T 1 j (hi k) (hi l)
  have hw : (z • W).rank = m := by
    apply big φ z hz _ (mul_ne_zero hu hh)
    intro k l
    simp only [W,Matrix.of_apply,map_add,map_mul,h 0 j (.inl rfl) hj,h 1 j (.inr rfl) hj]
    split <;> ring
  let L₁ : M := Matrix.of fun k l =>
    ∑ t, C.1 t (hi k) * (x*C.2 t 0 j (hi l) + y*C.2 t 1 j (hi l))
  let L₂ : M := Matrix.of fun k l =>
    ∑ t, (x*D'.2 t 0 j (hi k) + y*D'.2 t 1 j (hi k)) * D'.1 t (hi l)
  let L₃ : M := Matrix.of fun k l =>
    ∑ t, (x*Q.1 t 0 (hi k) + y*Q.1 t 1 (hi k)) * Q.2 t j (hi l)
  let L₄ : M := Matrix.of fun k l =>
    ∑ t, U.2 t j (hi k) * (x*U.1 t 0 (hi l) + y*U.1 t 1 (hi l))
  have he : z • W = L₁ + L₂ + L₃ + L₄ := by
    ext k l
    change z * (x * T 0 j (hi k) (hi l) + y * T 1 j (hi k) (hi l)) = _
    dsimp only at hp
    rw [mul_add,mul_left_comm z x,mul_left_comm z y,hp,hp]
    have van : x * sl A 0 j (hi k) (hi l) + y * sl A 1 j (hi k) (hi l) = 0 := by
      simp only [sl,mul_sum,← sum_add_distrib,← mul_assoc,← add_mul,hxy,zero_mul,sum_const_zero]
    simp only [sl,pr,Fin.sum_univ_zero,add_zero,L₁,L₂,L₃,L₄,Matrix.add_apply,Matrix.of_apply,mul_add,
      add_mul,sum_add_distrib,mul_sum] at van ⊢
    simp only [mul_assoc,mul_comm,mul_left_comm] at van ⊢
    linear_combination van
  have h1 : L₁.rank ≤ c := thin (fun t k => C.1 t (hi k))
    (fun t l => x*C.2 t 0 j (hi l) + y*C.2 t 1 j (hi l))
  have h2 : L₂.rank ≤ d := thin (fun t k => x*D'.2 t 0 j (hi k) + y*D'.2 t 1 j (hi k))
    (fun t l => D'.1 t (hi l))
  have h3 : L₃.rank ≤ q := thin (fun t k => x*Q.1 t 0 (hi k) + y*Q.1 t 1 (hi k))
    (fun t l => Q.2 t j (hi l))
  have h4 : L₄.rank ≤ r := thin (fun t k => U.2 t j (hi k))
    (fun t l => x*U.1 t 0 (hi l) + y*U.1 t 1 (hi l))
  rw [he] at hw
  have := rank_add L₁ L₂
  have := rank_add (L₁+L₂) L₃
  have := rank_add (L₁+L₂+L₃) L₄
  omega

private theorem cover (hm : 7 ≤ m) {φ : R →+* K} (prim : Primitive φ)
    (h : Block φ T) (z : R) (hz : z ≠ 0)
    (hp : Profile (fun i j k l => z * T i j k l) a b c d p q r)
    (hs : a+b+c+d+p+q+r ≤ 3) : 1 ≤ p ∨ 2 ≤ a+b := by
  by_contra! hn
  obtain rfl : p = 0 := by omega
  by_cases hb : b = 0
  · subst b; exact low hm prim h z hz hp (by omega) (by omega)
  obtain rfl : a = 0 := by omega
  have hb' : Block φ (fun i j k l => T j i k l) := by
    obtain ⟨u,hu,h⟩ := h
    refine ⟨-u,neg_ne_zero.mpr hu,fun i j hi hj k l => ?_⟩
    rw [h j i hj hi]
    unfold wedge
    ring
  exact low hm prim hb' z hz (swap12 hp) (by omega) (by omega)

private theorem unique_profile (hm : 7 ≤ m) {φ : R →+* K} (prim : Primitive φ)
    (t : K) (h : ∀ i j k l, φ (T i j k l) = T_m K m i j k l + t * remainder K m i j k l)
    (z : R) (hz : z ≠ 0)
    (hp : Profile (fun i j k l => z * T i j k l) a b c d p q r)
    (hs : a+b+c+d+p+q+r ≤ 3) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ p = 1 ∧ q = 1 ∧ r = 1 := by
  have h0 : Block φ (fun i j k l => T i j k l) := by
    refine ⟨1,one_ne_zero,fun i j hi hj k l => ?_⟩
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      simp [h,T_m,remainder,wedge,eye,hi,Fin.ext_iff]
  have w0 := cover hm prim h0 z hz hp (by omega)
  have h1 : Block φ (fun i j k l => T k l i j) := by
    refine ⟨1,one_ne_zero,fun i j hi hj k l => ?_⟩
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      simp [h,T_m,remainder,wedge,eye,hi,Fin.ext_iff]; split <;> simp
  have w1 := cover hm prim h1 z hz (pairswap hp) (by omega)
  have h2 : Block φ (fun i j k l => T i k j l) := by
    refine ⟨-1,neg_ne_zero.mpr one_ne_zero,fun i j hi hj k l => ?_⟩
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      simp [h,T_m,remainder,wedge,eye,hi,Fin.ext_iff] <;> split <;> simp
  have w2 := cover hm prim h2 z hz (swap23 hp) (by omega)
  have h3 : Block φ (fun i j k l => T k i l j) := by
    refine ⟨-1,neg_ne_zero.mpr one_ne_zero,fun i j hi hj k l => ?_⟩
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      simp [h,T_m,remainder,wedge,eye,hi,Fin.ext_iff]; split <;> simp
  have w3 := cover hm prim h3 z hz (pairswap (swap23 hp)) (by omega)
  have h4 : Block φ (fun i j k l => T k i j l) := by
    refine ⟨1,one_ne_zero,fun i j hi hj k l => ?_⟩
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      simp [h,T_m,remainder,wedge,eye,hi,Fin.ext_iff]; split <;> simp
  have w4 := cover hm prim h4 z hz (swap23 (swap12 hp)) (by omega)
  have h5 : Block φ (fun i j k l => T i k l j) := by
    refine ⟨1,one_ne_zero,fun i j hi hj k l => ?_⟩
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      simp [h,T_m,remainder,wedge,eye,hi,Fin.ext_iff]
  have w5 := cover hm prim h5 z hz (pairswap (swap23 (swap12 hp))) (by omega)
  omega

private theorem lower_two (hm : 7 ≤ m) {φ : R →+* K} (prim : Primitive φ)
    (t : K) (h : ∀ i j k l, φ (T i j k l) = T_m K m i j k l + t * remainder K m i j k l)
    (z : R) (hz : z ≠ 0) : ¬ HasPartRank R (fun i j k l => z * T i j k l) 2 := by
  rintro ⟨a,b,c,d,p,q,r,hs,hp⟩
  obtain ⟨_,_,_,_,h1,h2,h3⟩ := unique_profile hm prim t h z hz hp (by omega)
  omega

private theorem four_cross (hm : 7 ≤ m) (A : Matrix (Fin m) (Fin m) K)
    (hA : A.rank ≤ 2) (u v w x : Fin m → K)
    (h : ∀ i j, (if i = j then 1 else 0) = A i j + u i * v j + w i * x j) : False := by
  have he : 1 = A + Matrix.vecMulVec u v + Matrix.vecMulVec w x := by
    ext i j
    rw [Matrix.one_apply]; exact h i j
  have h1 := rank_add A (Matrix.vecMulVec u v)
  have h2 := rank_add (A + Matrix.vecMulVec u v) (Matrix.vecMulVec w x)
  rw [← he, Matrix.rank_one,Fintype.card_fin] at h2
  have := Matrix.rank_vecMulVec_le u v
  have := Matrix.rank_vecMulVec_le w x
  omega

private theorem final_pair (hm : 7 ≤ m) (h : Profile (T_m K m) 0 0 0 0 1 1 1) : False := by
  obtain ⟨A,B,C,D',P,Q,U,h⟩ := h
  simp only [sl,pr,Fin.sum_univ_zero,zero_add,Fin.sum_univ_one] at h
  by_cases hp : ∀ i j, P.1 0 (hi i) (hi j) = 0
  · apply four_cross hm (0 : Matrix (Fin m) (Fin m) K) (by simp)
      (fun i => Q.1 0 (hi i) 0) (fun j => Q.2 0 (hi j) 1)
      (fun i => U.1 0 (hi i) 1) (fun j => U.2 0 (hi j) 0)
    intro i j
    specialize h (hi i) (hi j) 0 1
    rw [hp] at h
    simpa [T_m,wedge,eye,hi,Fin.ext_iff] using h
  push Not at hp
  obtain ⟨i,j,hp⟩ := hp
  let V := Matrix.of fun k l => P.1 0 0 1 * P.2 0 (hi k) (hi l)
  let t := -P.1 0 0 1 / P.1 0 (hi i) (hi j)
  let L := Matrix.vecMulVec (fun k => t * Q.1 0 (hi i) (hi k)) (fun l => Q.2 0 (hi j) (hi l))
  let N := Matrix.vecMulVec (fun k => t * U.2 0 (hi j) (hi k)) (fun l => U.1 0 (hi i) (hi l))
  have he : V = L+N := by
    ext k l
    have hh := h (hi i) (hi j) (hi k) (hi l)
    rw [show T_m K m (hi i) (hi j) (hi k) (hi l) = 0 by simp [T_m,wedge,hi,Fin.ext_iff]] at hh
    simp only [V,L,N,Matrix.add_apply,Matrix.vecMulVec_apply,Matrix.of_apply,t]
    field_simp
    linear_combination -P.1 0 0 1 * hh
  have hr : V.rank ≤ 2 := by
    rw [he]
    exact (rank_add L N).trans (Nat.add_le_add (Matrix.rank_vecMulVec_le _ _)
      (Matrix.rank_vecMulVec_le _ _))
  apply four_cross hm V hr (fun k => Q.1 0 0 (hi k)) (fun l => Q.2 0 1 (hi l))
    (fun k => U.2 0 1 (hi k)) (fun l => U.1 0 0 (hi l))
  intro k l
  simpa [V,T_m,wedge,eye,hi,Fin.ext_iff,mul_comm] using h 0 1 (hi k) (hi l)

omit [IsDomain R] in
private theorem four_upper (R : Type) [CommRing R] (m : ℕ) : HasPartRank R (T_m R m) 4 := by
  let e (i : Fin (m+2)) : R := if i = 0 then 1 else 0
  let f (i : Fin (m+2)) : R := if i = 1 then 1 else 0
  let A : Cut m R 1 := (fun _ => e,fun _ i j k =>
    f i * eye R j k - f j * eye R i k + f k * eye R i j)
  let B : Cut m R 1 := (A.1,fun t i j k => -A.2 t i j k)
  refine ⟨1,1,1,1,0,0,0,by decide,A,B,A,B,0,0,0,fun i j k l => ?_⟩
  simp only [T_m,wedge,sl,pr,Fin.sum_univ_one,Fin.sum_univ_zero,A,B,e,f]
  ring

private theorem slice_four (K : Type) [Field K] (m : ℕ) :
    HasSliceRankLe K (entries (T_m K m)) 4 := by
  let f : (Fin (m+2) → K) →ₗ[K] K := LinearMap.proj 0
  refine ⟨fun _ => f.ker,?_,?_⟩
  · intro x hx
    have hh (i : Fin 4) : x i 0 = 0 := hx i
    apply sum_eq_zero
    intro y _
    by_cases h : ∃ i, y i = 0
    · obtain ⟨i,hi⟩ := h
      exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (by rw [hi,hh]))
    push Not at h
    simp [entries,T_m,wedge,h]
  · have h := f.finrank_range_add_finrank_ker
    have hl := f.range.finrank_le
    rw [Module.finrank_self] at hl
    rw [Module.finrank_fin_fun] at h
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    omega

theorem plucker_sep_tensor_partRank_eq_4 (K : Type) [Field K] (m : ℕ) (hm : 7 ≤ m) :
    HasPartRank K (T_m K m) 4 ∧ ¬ HasPartRank K (T_m K m) 3 := by
  refine ⟨four_upper K m,?_⟩
  rintro ⟨a,b,c,d,p,q,r,hs,hp⟩
  have hp' : Profile (fun i j k l => (1:K)*T_m K m i j k l) a b c d p q r := by simpa
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ :=
    unique_profile hm (primId K) 0 (T := T_m K m) (by simp) 1 one_ne_zero hp' hs
  exact final_pair hm hp

omit [IsDomain R] in
private theorem plucker (i j k l : D) :
    wedge R i j * wedge R k l - wedge R i k * wedge R j l + wedge R i l * wedge R j k = 0 := by
  unfold wedge
  ring

omit [IsDomain R] in
private theorem deform (t u : R) :
    HasPartRank R (fun i j k l => u * (t * (T_m R m i j k l + t * remainder R m i j k l))) 3 := by
  let A (i j : D) := wedge R i j + t * eye R i j
  refine ⟨0,0,0,0,1,1,1,by decide,0,0,0,0,
    (fun _ i j => u * A i j,fun _ => A),(fun _ i j => -u * A i j,fun _ => A),
    (fun _ i j => u * A i j,fun _ => A),fun i j k l => ?_⟩
  simp only [sl,pr,Fin.sum_univ_zero,Fin.sum_univ_one,T_m,remainder,A]
  linear_combination -u * plucker (R := R) i j k l

theorem plucker_sep_tensor_border_partRank_eq_3 (K : Type) [Field K] (m : ℕ) (hm : 7 ≤ m) :
    HasBorderPartRank K (T_m K m) 3 ∧ ¬ HasBorderPartRank K (T_m K m) 2 ∧
    HasPartRank ℚ (fun i j k l => (Z_m m i j k l : ℚ)) 3 ∧
    ¬ HasPartRank ℚ (fun i j k l => (Z_m m i j k l : ℚ)) 2 ∧
    (∀ i j k l, (Z_m m i j k l : ZMod 2) = T_m (ZMod 2) m i j k l) ∧
    HasSliceRankLe K (entries (T_m K m)) 4 := by
  have lift : ∀ i j k l, (Z_m m i j k l : ℚ) =
      T_m ℚ m i j k l + 2 * remainder ℚ m i j k l := by
    intros; simp [Z_m,T_m,remainder,wedge,eye,apply_ite Int.cast]
  refine ⟨?_,?_,?_,?_,?_,slice_four K m⟩
  · refine ⟨1,fun i j k l => T_m K[X] m i j k l + X * remainder K[X] m i j k l,?_,?_⟩
    · intros; simp [T_m,wedge,eye,apply_ite (eval (0:K))]
    · simpa using deform (m := m) (X : K[X]) 1
  · rintro ⟨e,P,hP,h⟩
    exact lower_two hm (primEval K) 0 (T := P) (by simpa using hP) (X^e)
      (pow_ne_zero _ X_ne_zero) h
  · simpa [lift,← mul_assoc] using deform (m := m) (2:ℚ) (1/2)
  · simpa using lower_two hm (primId ℚ) 2 (T := fun i j k l => (Z_m m i j k l : ℚ))
      lift 1 one_ne_zero
  · have h2 : (2 : ZMod 2) = 0 := by decide
    intros; simp [Z_m,T_m,wedge,eye,h2,apply_ite Int.cast]

/-- Every ordinary slice is one of the four singleton partitions. -/
theorem part_le_slice (A : Four m K) (s : ℕ)
    (h : HasSliceRankLe K (entries A) s) : HasPartRank K A s := by
  obtain ⟨n,u,B,hn,hB,h⟩ := sum_of_slice h
  refine ⟨n 0,n 1,n 2,n 3,0,0,0,?_,(u 0,fun t j k l => B 0 t ![0,j,k,l]),
    (u 1,fun t i k l => B 1 t ![i,0,k,l]),(u 2,fun t i j l => B 2 t ![i,j,0,l]),
    (u 3,fun t i j k => B 3 t ![i,j,k,0]),0,0,0,fun i j k l => ?_⟩
  · simpa [Fin.sum_univ_succ,add_assoc] using hn
  specialize h ![i,j,k,l]
  simp [entries,Fin.sum_univ_succ,sl,pr,add_assoc] at h ⊢
  rw [h]
  congr 1
  · exact sum_congr rfl fun t _ => congrArg _ (hB 0 t _ _ (by intro j h; fin_cases j <;> simp_all))
  congr 1
  · exact sum_congr rfl fun t _ => congrArg _ (hB 1 t _ _ (by intro j h; fin_cases j <;> simp_all))
  congr 1
  · exact sum_congr rfl fun t _ => congrArg _ (hB 2 t _ _ (by intro j h; fin_cases j <;> simp_all))
  exact sum_congr rfl fun t _ => congrArg _ (hB 3 t _ _ (by intro j h; fin_cases j <;> simp_all))

theorem plucker_slice_exact (K : Type) [Field K] (m : ℕ) (hm : 7 ≤ m) :
    HasSliceRankLe K (entries (T_m K m)) 4 ∧ ¬ HasSliceRankLe K (entries (T_m K m)) 3 :=
  ⟨slice_four K m,fun h => (plucker_sep_tensor_partRank_eq_4 K m hm).2 (part_le_slice _ _ h)⟩

end Part
end RhoFloor.Frontier.Track53
