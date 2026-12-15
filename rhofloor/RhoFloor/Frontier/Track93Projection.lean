module

public import RhoFloor.Frontier.Track93Assembly

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

open Module
variable {n m l d t k tail : ℕ}

def Layout (read : Fin m → Cube n →ₗ[B] Cube l) (rest : Cube n →ₗ[B] Cube tail) :=
  ∀ x y, (∀ i, read i x = read i y) → rest x = rest y → x = y

def LocalHit (c : Cube l → ℕ) (t : ℕ) :=
  ∀ (U : Space (Fin l)) (w : Cube l), ∃ v ∈ U, c (w+v) + dim U ≤ l+t

theorem projection_step {read : Fin m → Cube n →ₗ[B] Cube l}
    {rest : Cube n →ₗ[B] Cube tail} (layout : Layout read rest)
    {c : Cube l → ℕ} (hit : LocalHit c t) (A : Finset (Fin m))
    (U : Space (Fin n)) (fixed : ∀ v ∈ U, ∀ i ∉ A, read i v = 0)
    (w : Cube n) :
    ∃ v ∈ U, (∑ i ∈ A, c (read i (w+v))) + dim U ≤ A.card*(l+t)+tail := by
  induction A using Finset.induction_on generalizing U w with
  | empty =>
    have inj : Function.Injective (rest.domRestrict U) := by
      intro x y h
      exact Subtype.ext (layout _ _ (fun i => (fixed _ x.property i (by simp)).trans
        (fixed _ y.property i (by simp)).symm) h)
    have le := LinearMap.finrank_le_finrank_of_injective inj
    rw [finrank_pi,Fintype.card_fin] at le
    exact ⟨0,zero_mem _,by simpa using le⟩
  | @insert i A hi ih =>
    let f := (read i).domRestrict U
    let V := f.ker.map U.subtype
    have e : dim f.range + dim V = dim U := by
      unfold V dim
      rw [finrank_map_subtype_eq,LinearMap.finrank_range_add_finrank_ker]
    have sub : V ≤ U := map_subtype_le _ _
    have killed (y) (hy : y ∈ V) : read i y = 0 := by
      obtain ⟨x,hx,rfl⟩ := hy
      exact LinearMap.mem_ker.mp hx
    obtain ⟨_,⟨u,rfl⟩,hu⟩ := hit f.range (read i w)
    obtain ⟨v,hv,le⟩ := ih V (by
      intro y hy j hj
      by_cases h : j = i
      · rw [h]; exact killed _ hy
      exact fixed _ (sub hy) _ (by simp [h,hj])) (w+u.val)
    refine ⟨u.val+v,add_mem u.property (sub hv),?_⟩
    rw [← add_assoc,sum_insert hi,map_add,killed _ hv,add_zero,
      card_insert_of_notMem hi,Nat.succ_mul]
    have h : c (read i (w+u.val)) + dim f.range ≤ l+t := by rw [map_add]; exact hu
    omega

def equations (A : List (Word (Cube n))) (affine : ∀ a ∈ A, a ∈ Masks n) :
    Cube n →ₗ[B] Cube A.length where
  toFun x i := A.get i x + A.get i 0
  map_add' x y := by
    ext i
    change A.get i (x+y) + A.get i 0 = _ + _
    rw [affine_add (affine _ (A.get_mem i)) x y,add_add_add_comm (A.get i x) (A.get i 0),
      add_assoc _ (A.get i 0),twice,add_zero]
  map_smul' s x := by rcases bit s with rfl|rfl <;> ext <;> simp

theorem projection_hit {read : Fin m → Cube n →ₗ[B] Cube l}
    {rest : Cube n →ₗ[B] Cube tail} (layout : Layout read rest)
    (length : m*l+tail = n) {c : Cube l → ℕ} (hit : LocalHit c t)
    {w : Cube n} {F : Set (Cube n)} (flat : Flat n k w F) :
    ∃ x ∈ F, (∑ i, c (read i x)) ≤ k+m*t := by
  obtain ⟨A,hl,affine,hF⟩ := flat
  let f := equations A affine
  obtain ⟨v,hv,le⟩ := projection_step layout hit univ f.ker (by simp) w
  refine ⟨w+v,(hF _).mpr ?_,?_⟩
  · intro a ha
    obtain ⟨j,rfl⟩ := List.get_of_mem ha
    have e := congrFun (LinearMap.mem_ker.mp hv) j
    change A.get j v + A.get j 0 = 0 at e
    rw [affine_add (affine _ ha),add_assoc,e,add_zero]
  have eq := f.finrank_range_add_finrank_ker
  have rank := f.range.finrank_le
  rw [finrank_pi,Fintype.card_fin] at rank eq
  rw [card_univ,Fintype.card_fin,Nat.mul_add] at le
  have e : dim f.range + dim f.ker = n := eq
  have r : dim f.range ≤ A.length := rank
  omega

theorem block_volume {read : Fin m → Cube n →ₗ[B] Cube l}
    {rest : Cube n →ₗ[B] Cube tail} (layout : Layout read rest)
    {c : Cube l → ℕ} (cap : ∀ x, c x ≤ l)
    (volume : ∀ j ≤ l, (univ.filter fun x => c x ≤ j).card ≤ 2^(j+t)) (a : ℕ) :
    (univ.filter fun x => (∑ i, c (read i x)) ≤ a).card ≤
      2^(a+m*t+tail)*(l+1)^m := by
  let H := univ.filter fun x => (∑ i, c (read i x)) ≤ a
  let vec (x : Cube n) (i : Fin m) : Fin (l+1) := ⟨c (read i x),Nat.lt_succ_of_le (cap _)⟩
  have size : (H.image vec).card ≤ (l+1)^m := by
    simpa [Fintype.card_fun] using card_le_univ (H.image vec)
  apply le_trans _ (Nat.mul_le_mul_left (2^(a+m*t+tail)) size)
  apply card_le_mul_card_image
  intro b hb
  let fiber := H.filter fun x => vec x = b
  let box (i : Fin m) := univ.filter fun y => c y ≤ (b i).val
  let enc : fiber → ((i : Fin m) → ↥(box i)) × Cube tail := fun x =>
    (fun i => ⟨read i x,mem_filter.mpr ⟨mem_univ _,by
      have e := congrArg Fin.val (congrFun (mem_filter.mp x.property).2 i)
      exact e.le⟩⟩,rest x)
  have inj : Function.Injective enc := fun x y e =>
    Subtype.ext (layout _ _ (fun i => congrArg Subtype.val (congrFun (congrArg Prod.fst e) i))
      (congrArg Prod.snd e))
  have h := Fintype.card_le_of_injective enc inj
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_pi,Fintype.card_fun,
    Fintype.card_fin,ZMod.card] at h
  apply h.trans
  rw [pow_add]
  apply Nat.mul_le_mul_right
  calc
    _ ≤ ∏ i, 2^((b i).val+t) := by
      apply prod_le_prod
      intro i _
      rw [Fintype.card_coe]
      exact volume _ (Nat.le_of_lt_succ (b i).isLt)
    _ ≤ _ := by
      rw [prod_pow_eq_pow_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add (mem_filter.mp hx).2 le_rfl)

end RhoFloor.Track93
