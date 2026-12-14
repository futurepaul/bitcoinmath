module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Module Submodule Finset

/-! Integral specialization of the dual characterization of slice rank. -/
noncomputable section
namespace RhoFloor.Frontier.Track47
variable {n m : ℕ}

/-- Integral points of V, reduced modulo two. Clearing odd denominators does
not change their residues. -/
def modSpace (V : Submodule ℚ (Fin n → ℚ)) : Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {x | ∃ z : Fin n → ℤ, (fun i => (z i : ℚ)) ∈ V ∧ (fun i => (z i : ZMod 2)) = x}
  zero_mem' := ⟨0,by simp only [Pi.zero_apply,Int.cast_zero]; exact V.zero_mem, by ext; simp⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a+b, by simpa [Pi.add_def] using V.add_mem ha hb, by ext; simp⟩
  smul_mem' := by
    rintro c _ ⟨a,ha,rfl⟩
    refine ⟨fun i => (c.val : ℤ)*a i, ?_, ?_⟩
    · simpa [Pi.smul_def] using V.smul_mem (c.val : ℚ) ha
    · ext; simp

private theorem primitive (V : Submodule ℚ (Fin n → ℚ)) (h : V ≠ ⊥) :
    ∃ (z : Fin n → ℤ) (j : Fin n), (fun i => (z i : ℚ)) ∈ V ∧ (z j : ZMod 2) ≠ 0 := by
  classical
  obtain ⟨x,hx,hne⟩ := exists_mem_ne_zero_of_ne_bot h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  let D := ∏ i, (x i).den
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr fun i _ => Rat.den_ne_zero _
  have ex : ∃ k, ∃ z : Fin n → ℤ, (fun i => (z i : ℚ)) ∈ V ∧ z j ≠ 0 ∧ (z j).natAbs = k := by
    let w (i : Fin n) := ∏ a ∈ univ.erase i, (x a).den
    let z (i : Fin n) := (w i : ℤ) * (x i).num
    have e : (fun i => (z i : ℚ)) = (D : ℚ) • x := by
      funext i
      have he : D = w i * (x i).den := (prod_erase_mul _ _ (mem_univ i)).symm
      simp [z,he,mul_assoc,Rat.den_mul_eq_num]
    refine ⟨_,z,e.symm ▸ V.smul_mem (D : ℚ) hx,?_,rfl⟩
    have hh := congrFun e j
    change x j ≠ 0 at hj
    intro hz
    simp [hz,hD,hj] at hh
  obtain ⟨z,hz,hjz,hk⟩ := Nat.find_spec ex
  by_contra! hn
  have hd (i : Fin n) : (2:ℤ) ∣ z i := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (z i) 2).mp (hn z i hz)
  choose y hy using hd
  have he : (fun i => (y i : ℚ)) = (2:ℚ)⁻¹ • (fun i => (z i : ℚ)) := by
    funext i
    simp [hy]
  have hmin := Nat.find_min' ex (m := (y j).natAbs)
    ⟨y,he.symm ▸ V.smul_mem _ hz,fun he => hjz (by rw [hy,he,mul_zero]),rfl⟩
  have hp := Int.natAbs_pos.mpr hjz
  rw [hy,Int.natAbs_mul] at hk hp
  norm_num at hk hp
  omega

private theorem dim_strict {K : Type} [Field K] {U V : Submodule K (Fin n → K)}
    (hle : U ≤ V) {x} (hx : x ∈ V) (hn : x ∉ U) :
    finrank K U < finrank K V :=
  lt_of_not_ge fun h => hn ((Submodule.eq_of_le_of_finrank_le hle h).symm ▸ hx)

/-- Pick a primitive integral row, then recurse in the kernel of its odd pivot.
Minimizing a nonzero coordinate and dividing common factors of two implements
minimum-valuation normalization without constructing a valuation ring. -/
theorem z2_localized_subspace_mod2_dim (V : Submodule ℚ (Fin n → ℚ)) :
    finrank ℚ V ≤ finrank (ZMod 2) (modSpace V) := by
  classical
  by_cases h : V = ⊥
  · rw [h,finrank_bot]; exact Nat.zero_le _
  obtain ⟨z,j,hz,hj⟩ := primitive V h
  let f : V →ₗ[ℚ] ℚ := (LinearMap.proj j).comp V.subtype
  let W := f.ker.map V.subtype
  have le : W ≤ V := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have ker (x) (hx : x ∈ W) : x j = 0 := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact hy
  have lt : finrank ℚ W < finrank ℚ V := by
    refine dim_strict le hz fun h => hj ?_
    have hn := ker _ h
    have he : z j = 0 := by exact_mod_cast hn
    simp [he]
  have red : modSpace W ≤ modSpace V := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨a,le ha,rfl⟩
  have inc : finrank (ZMod 2) (modSpace W) < finrank (ZMod 2) (modSpace V) := by
    apply dim_strict red (show (fun i => (z i : ZMod 2)) ∈ modSpace V from ⟨z,hz,rfl⟩)
    rintro ⟨a,ha,he⟩
    have he0 := ker _ ha
    have he' : a j = 0 := by exact_mod_cast he0
    apply hj
    simpa [he'] using (congrFun he j).symm
  have ih := z2_localized_subspace_mod2_dim W
  have hr := f.finrank_range_add_finrank_ker
  have he : finrank ℚ W = finrank ℚ f.ker := finrank_map_subtype_eq _ _
  have hn : finrank ℚ f.range ≤ 1 := by simpa using f.range.finrank_le
  omega
termination_by finrank ℚ V
decreasing_by exact lt

theorem mod2_cutRank_rigidity (M : Matrix (Fin m) (Fin n) ℤ) :
    (M.map (Int.castRingHom (ZMod 2))).rank ≤ (M.map (Int.castRingHom ℚ)).rank := by
  let A := (M.map (Int.castRingHom ℚ)).mulVecLin
  let B := (M.map (Int.castRingHom (ZMod 2))).mulVecLin
  have h : modSpace A.ker ≤ B.ker := by
    rintro _ ⟨z,hz,rfl⟩
    change A _ = 0 at hz
    apply LinearMap.mem_ker.mpr
    ext i
    have he : ∑ j, M i j * z j = (0:ℤ) := by
      have hq : ∑ j, (M i j : ℚ) * z j = 0 := congrFun hz i
      exact_mod_cast hq
    change ∑ j, (M i j : ZMod 2) * z j = 0
    simpa using congrArg (Int.castRingHom (ZMod 2)) he
  have hle := (z2_localized_subspace_mod2_dim A.ker).trans (finrank_mono h)
  have ha := A.finrank_range_add_finrank_ker
  have hb := B.finrank_range_add_finrank_ker
  simp only [finrank_pi, Fintype.card_fin] at ha hb
  change finrank (ZMod 2) B.range ≤ finrank ℚ A.range
  omega


section Tensors
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ι → ℕ} {K : Type} [Field K]

/-- Dual definition of slice rank. Minimize total codimension of a product
of subspaces on which the multilinear form vanishes. -/
def SliceWitness (T : (∀ i, Fin (d i) → K) → K)
    (V : ∀ i, Submodule K (Fin (d i) → K)) : Prop :=
  ∀ x, (∀ i, x i ∈ V i) → T x = 0

def sliceRank (T : (∀ i, Fin (d i) → K) → K) : ℕ :=
  sInf {r : ℕ | ∃ V, SliceWitness T V ∧ (∑ i, (d i - finrank K (V i))) = r}

def pairing {R : Type} [CommRing R] (Z : (∀ i, Fin (d i)) → R)
    (x : ∀ i, Fin (d i) → R) : R :=
  ∑ a : (∀ i, Fin (d i)), Z a * ∏ i, x i (a i)

def liftTensor (K : Type) [Field K] (Z : (∀ i, Fin (d i)) → ℤ) :
    (∀ i, Fin (d i) → K) → K :=
  pairing (fun a => (Z a : K))

omit [Nonempty ι] in
private theorem lift_pair (Z : (∀ i, Fin (d i)) → ℤ) (x : ∀ i, Fin (d i) → ℤ) :
    liftTensor K Z (fun i j => (x i j : K)) = ((pairing Z x : ℤ) : K) := by
  simp [liftTensor, pairing]

omit [DecidableEq ι] [Nonempty ι] in
private theorem attain {T : (∀ i, Fin (d i) → K) → K} (h : T 0 = 0) :
    ∃ V, SliceWitness T V ∧ (∑ i, (d i - finrank K (V i))) = sliceRank T := by
  apply Nat.sInf_mem (s := {r : ℕ | ∃ V, SliceWitness T V ∧ (∑ i, (d i - finrank K (V i))) = r})
  refine ⟨_,fun _ => ⊥,?_,rfl⟩
  intro x hx
  have : x = 0 := funext fun i => by simpa using hx i
  rwa [this]

omit [DecidableEq ι] [Nonempty ι] in
private theorem slice_le {T : (∀ i, Fin (d i) → K) → K}
    {V : ∀ i, Submodule K (Fin (d i) → K)} (h : SliceWitness T V) :
    sliceRank T ≤ ∑ i, (d i - finrank K (V i)) :=
  Nat.sInf_le (s := {r : ℕ | ∃ U, SliceWitness T U ∧ (∑ i, (d i - finrank K (U i))) = r})
    ⟨V,h,rfl⟩

theorem mod2_sliceRank_rigidity (Z : (∀ i, Fin (d i)) → ℤ) :
    sliceRank (liftTensor (ZMod 2) Z) ≤ sliceRank (liftTensor ℚ Z) := by
  classical
  have h0 : liftTensor ℚ Z 0 = 0 := by
    obtain ⟨j⟩ := ‹Nonempty ι›
    exact sum_eq_zero fun a _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) rfl)
  obtain ⟨V,hV,he⟩ := attain h0
  have h : SliceWitness (liftTensor (ZMod 2) Z) (fun i => modSpace (V i)) := by
    intro x hx
    choose z hz he using fun i => (show ∃ y : Fin (d i) → ℤ, (fun j => (y j : ℚ)) ∈ V i ∧
      (fun j => (y j : ZMod 2)) = x i from hx i)
    have hv := hV _ hz
    rw [lift_pair] at hv
    have hn : pairing Z z = 0 := by exact_mod_cast hv
    rw [← funext he,lift_pair,hn,Int.cast_zero]
  rw [← he]
  exact (slice_le h).trans (sum_le_sum fun i _ =>
    Nat.sub_le_sub_left (z2_localized_subspace_mod2_dim (V i)) _)
end Tensors


private abbrev F := ZMod 2

private theorem largeSupport (V : Submodule F (Fin n → F)) :
    ∃ x ∈ V, finrank F V ≤ (univ.filter fun j => x j ≠ 0).card := by
  classical
  let s (x : V) := univ.filter fun j => x.val j ≠ 0
  obtain ⟨x,_,h⟩ := exists_max_image univ (fun x => (s x).card) univ_nonempty
  let f : V →ₗ[F] (↥(s x) → F) :=
    { toFun := fun y i => y.val i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro y hy
    have he (i) (hi : i ∈ s x) : y.val i = 0 := congrFun hy ⟨i,hi⟩
    have hs : s x ⊆ s (x+y) := by
      intro i hi
      have hne := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,show x.val i + y.val i ≠ 0 by rw [he i hi,add_zero]; exact hne⟩
    have eq := eq_of_subset_of_card_le hs (h (x+y) (mem_univ _))
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s x
    · exact he i hi
    · have h' : i ∉ s (x+y) := eq ▸ hi
      simp [s] at hi h'
      simpa [hi] using h'
  refine ⟨x.val,x.property,?_⟩
  simpa only [finrank_pi,Fintype.card_coe,s] using LinearMap.finrank_le_finrank_of_injective hinj

private def dotMap (x : Fin n → F) (V : Submodule F (Fin n → F)) :
    V →ₗ[F] Dual F (Fin n → F) where
  toFun y :=
    { toFun := fun z => ∑ i, x i * y.val i * z i
      map_add' := by intros; simp [mul_add,sum_add_distrib]
      map_smul' := by intros; simp [mul_left_comm, ← mul_sum] }
  map_add' := by intros; ext; simp [mul_add,add_mul,sum_add_distrib]
  map_smul' := by
    intro c y
    apply LinearMap.ext; intro z
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk,
      AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply, mul_sum]
    exact sum_congr rfl fun i _ => by ring

private theorem diag_bound (U V W : Submodule F (Fin n → F))
    (h : ∀ x ∈ U, ∀ y ∈ V, ∀ z ∈ W, ∑ i, x i * y i * z i = 0) :
    n ≤ (n-finrank F U) + ((n-finrank F V) + (n-finrank F W)) := by
  classical
  obtain ⟨x,hx,hs⟩ := largeSupport U
  let f := dotMap x V
  have hr : f.range ≤ W.dualAnnihilator := by
    rintro _ ⟨y,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr (h x hx y y.property)
  let T := univ.filter fun j => x j = 0
  let g : f.ker →ₗ[F] (↥T → F) :=
    { toFun := fun y i => y.val.val i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hinj : Function.Injective g := by
    intro y z hy
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hi : x i = 0
    · exact congrFun hy ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have aux (w : f.ker) : w.val.val i = 0 := by
      have he := LinearMap.congr_fun (show f w.val = 0 from w.property) (Pi.single i 1)
      change (fun j => x j * w.val.val j) ⬝ᵥ Pi.single i (1:F) = 0 at he
      rw [dotProduct_single_one] at he
      exact (mul_eq_zero.mp he).resolve_left hi
    exact (aux y).trans (aux z).symm
  have hk := LinearMap.finrank_le_finrank_of_injective hinj
  have ha := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have hc := card_filter_add_card_filter_not (s := univ) (fun j => x j = 0)
  have hn := f.finrank_range_add_finrank_ker
  have hle := finrank_mono hr
  simp only [finrank_pi,Fintype.card_fin,Fintype.card_coe,card_univ] at hk ha hc
  unfold T at hk
  change T.card + (univ.filter fun j => x j ≠ 0).card = n at hc
  unfold T at hc
  omega


def ghost (G : (Fin 3 → Fin n) → ℤ) (a : Fin 3 → Fin n) : ℤ :=
  (∑ j : Fin n, if (fun _ : Fin 3 => j) = a then (1:ℤ) else 0) + 2 * G a

def littleCW (n : ℕ) [NeZero n] (x : Fin 3 → Fin n → ℚ) : ℚ :=
  ∑ j ∈ univ.erase 0, (x 0 0 * x 1 j * x 2 j + x 0 j * x 1 0 * x 2 j + x 0 j * x 1 j * x 2 0)

private theorem ghost_pair (G : (Fin 3 → Fin n) → ℤ) (x : Fin 3 → Fin n → F) :
    liftTensor (d := fun _ => n) F (ghost G) x = ∑ j, x 0 j * x 1 j * x 2 j := by
  have h2 : (2:F) = 0 := by decide
  simp only [liftTensor,pairing,ghost,Int.cast_add,Int.cast_mul,Int.cast_ofNat,h2,
    zero_mul,add_zero,Int.cast_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp [Fin.prod_univ_succ, mul_assoc]

theorem diagonal_ghost_lower (G : (Fin 3 → Fin n) → ℤ) :
    n ≤ sliceRank (d := fun _ => n) (liftTensor (d := fun _ => n) ℚ (ghost G)) := by
  refine le_trans ?_ (mod2_sliceRank_rigidity (d := fun _ => n) (ghost G))
  have h0 : liftTensor (d := fun _ => n) F (ghost G) 0 = 0 := by rw [ghost_pair]; simp
  obtain ⟨V,hv,he⟩ := attain (d := fun _ => n) h0
  rw [← he]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  apply diag_bound
  intro x hx y hy z hz
  have hh := hv ![x,y,z] (by intro i; fin_cases i <;> assumption)
  rw [ghost_pair] at hh
  exact hh

theorem littleCW_upper (n : ℕ) [NeZero n] :
    sliceRank (d := fun _ => n) (littleCW n) ≤ 3 := by
  let f : (Fin n → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj 0
  have hh : SliceWitness (d := fun _ => n) (littleCW n) (fun _ => f.ker) := by
    intro x hx
    have he (i) : x i 0 = 0 := hx i
    simp [littleCW, he]
  refine (slice_le hh).trans ?_
  have h := f.finrank_range_add_finrank_ker
  have hl : finrank ℚ f.range ≤ 1 := by simpa using f.range.finrank_le
  simp only [finrank_pi,Fintype.card_fin] at h
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  omega

theorem mod2_diagonal_ghost_separates_cw (hn : 4 ≤ n) (G : (Fin 3 → Fin n) → ℤ) :
    letI : NeZero n := ⟨by omega⟩
    n ≤ sliceRank (d := fun _ => n) (liftTensor (d := fun _ => n) ℚ (ghost G)) ∧
      3 < n ∧ sliceRank (d := fun _ => n) (littleCW n) ≤ 3 := by
  let : NeZero n := ⟨by omega⟩
  exact ⟨diagonal_ghost_lower G,hn,littleCW_upper n⟩


def parityEntry (K : Type) [Field K] (i j k : Fin 2) : K :=
  if (i.val+j.val+k.val)%2 = 1 then 1 else 0

def parityCP (K : Type) [Field K] (r : ℕ) : Prop :=
  ∃ a b c : Fin r → Fin 2 → K, ∀ i j k, parityEntry K i j k = ∑ t, a t i * b t j * c t k

private theorem parity01 (K : Type) [Field K] : ¬ parityCP K 0 ∧ ¬ parityCP K 1 := by
  constructor
  · rintro ⟨a,b,c,h⟩
    simpa [parityEntry] using h 0 0 1
  · rintro ⟨a,b,c,h⟩
    have h1 := h 0 0 0
    have h2 := h 0 0 1
    have h3 := h 0 1 0
    simp only [Fin.sum_univ_one] at h1 h2 h3
    change 0 = a 0 0 * b 0 0 * c 0 0 at h1
    change 1 = a 0 0 * b 0 0 * c 0 1 at h2
    change 1 = a 0 0 * b 0 1 * c 0 0 at h3
    have he : (a 0 0 * b 0 0 * c 0 1) * (a 0 0 * b 0 1 * c 0 0) =
        (a 0 0 * b 0 0 * c 0 0) * (a 0 0 * b 0 1 * c 0 1) := by ring
    rw [← h2,← h3,← h1,zero_mul,one_mul] at he
    exact one_ne_zero he

private theorem noTwo : ¬ parityCP F 2 := by
  rintro ⟨a,b,c,h⟩
  simp only [Fin.sum_univ_two] at h
  have hn (i : Fin 2) (u v : Fin 2 → F)
      (hu : ∀ j k, parityEntry F i j k = u j * v k) : False := by
    have he : parityEntry F i 0 0 * parityEntry F i 1 1 =
        parityEntry F i 0 1 * parityEntry F i 1 0 := by simp only [hu]; ring
    fin_cases i <;> revert he <;> decide
  have hbit (x : F) : x = 0 ∨ x = 1 := by revert x; decide
  have h0 (i) : a 0 i = 1 := by
    rcases hbit (a 0 i) with ha | ha
    · exact (hn i (fun j => a 1 i * b 1 j) (c 1) (by intro j k; simpa [ha] using h i j k)).elim
    · exact ha
  have h1 (i) : a 1 i = 1 := by
    rcases hbit (a 1 i) with ha | ha
    · exact (hn i (fun j => a 0 i * b 0 j) (c 0) (by intro j k; simpa [ha] using h i j k)).elim
    · exact ha
  have h' : parityEntry F 0 0 0 = parityEntry F 1 0 0 := by rw [h,h,h0,h0,h1,h1]
  revert h'
  decide

theorem odd_parity_CP_counterexample :
    (parityCP ℚ 2 ∧ ∀ r < 2, ¬ parityCP ℚ r) ∧
    (parityCP (ZMod 2) 3 ∧ ∀ r < 3, ¬ parityCP (ZMod 2) r) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · refine ⟨![![1/2,1/2],![-1/2,1/2]], ![![1,1],![1,-1]], ![![1,1],![1,-1]], ?_⟩
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [Fin.sum_univ_two, parityEntry]
  · intro r hr
    have := parity01 ℚ
    match r with
    | 0 => exact this.1
    | 1 => exact this.2
    | _+2 => omega
  · refine ⟨![![0,1],![1,1],![1,1]], ![![1,1],![0,1],![1,1]], ![![1,1],![1,1],![0,1]], ?_⟩
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  · intro r hr
    have := parity01 F
    match r with
    | 0 => exact this.1
    | 1 => exact this.2
    | 2 => exact noTwo
    | _+3 => omega

end RhoFloor.Frontier.Track47
