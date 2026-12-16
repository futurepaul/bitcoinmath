module

public import RhoFloor.Frontier.Track100Isolation
public import RhoFloor.Frontier.Track100Existence
public import RhoFloor.Frontier.Track100Grid
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Module RhoFloor.Track67 Submodule
namespace RhoFloor.Track100

open Finset
variable {m k R H t : ℕ} {K : Type} [Field K] [Algebra B K]

private theorem rank_cut (f : Cube m →ₗ[B] K) (U : Submodule B (Cube m)) :
    finrank B (U.map f) + finrank B ↥(U ⊓ LinearMap.ker f) = finrank B U := by
  have e := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    (equivMapOfInjective U.subtype U.subtype_injective _).finrank_eq,
    map_comap_eq,range_subtype] at e
  exact e

theorem flag_decomposition (E : Cube m →ₗ[B] (Fin R → K)) (inj : Function.Injective E)
    (V : Submodule B (Cube m)) :
    ∃ Y : Fin R → Submodule B K, (∑ i, finrank B (Y i)) = finrank B V ∧
      ∀ i, ∀ z ∈ Y i, ∃ v ∈ V, E v i = z ∧ ∀ j < i, E v j = 0 := by
  let f (i : Fin R) : Cube m →ₗ[B] K := (LinearMap.proj i).comp E
  let W (n : ℕ) := V ⊓ ⨅ i : Fin R, ⨅ _ : i.val < n, LinearMap.ker (f i)
  have mem (n : ℕ) (x : Cube m) : x ∈ W n ↔ x ∈ V ∧ ∀ i : Fin R, i.val < n → E x i = 0 := by
    simp [W,f]
  have step (i : Fin R) : W (i.val+1) = W i.val ⊓ LinearMap.ker (f i) := by
    ext x
    rw [mem,Submodule.mem_inf,mem]
    constructor
    · exact fun ⟨hx,h⟩ => ⟨⟨hx,fun j lt => h j (by omega)⟩,h i (by omega)⟩
    rintro ⟨⟨hx,h⟩,hi⟩
    refine ⟨hx,fun j lt => ?_⟩
    by_cases e : i = j
    · subst j; exact hi
    exact h j (by omega)
  have last : W R = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    apply (mem_bot B).mpr
    apply inj
    rw [map_zero]
    exact funext fun i => ((mem R x).mp hx).2 i i.isLt
  have first : W 0 = V := by ext x; simp [mem]
  let Y := fun i : Fin R => (W i.val).map (f i)
  refine ⟨Y,?_,?_⟩
  · let d := fun n => finrank B (W n)
    have each (i : Fin R) : finrank B (Y i) + d (i.val+1) = d i.val := by
      unfold d
      rw [step]; exact rank_cut _ _
    have sum := sum_congr (s₁ := univ) rfl fun i _ => each i
    rw [sum_add_distrib,Fin.sum_univ_eq_sum_range (fun j => d (j+1)),
      Fin.sum_univ_eq_sum_range d] at sum
    have e := sum_range_succ' d R
    rw [sum_range_succ,show d R = 0 by simp [d,last],show d 0 = finrank B V by unfold d; rw [first]] at e
    omega
  intro i z hz
  obtain ⟨x,hx,eq⟩ := Submodule.mem_map.mp hz
  exact ⟨x,((mem _ _).mp hx).1,eq,((mem _ _).mp hx).2⟩


theorem rich_count {p b : ℕ} (w : Fin R → ℕ) (a : Fin R) (zero : w a = 0)
    (bound : ∀ i, w i ≤ p) (cost : b ≤ p) (h : 1 ≤ H)
    (mass : (H-1)*p+(R-H)*b < ∑ i, w i) :
    H ≤ (univ.filter (fun i => b ≤ w i)).card := by
  let S := univ.filter fun i => b ≤ w i
  by_contra! small
  have each (i : Fin R) :
      w i + (if i = a then b else 0) ≤ b + (if b ≤ w i then p-b else 0) := by
    have := bound i
    split
    · subst i; split <;> omega
    split <;> omega
  have bill := sum_le_sum (s := univ) fun i _ => each i
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter] at bill
  simp only [filter_eq',mem_univ,↓reduceIte,card_singleton,one_mul,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul] at bill
  have cap := Nat.mul_le_mul_right (p-b) (show S.card ≤ H-1 by exact Nat.le_sub_one_of_lt small)
  have e : (H-1)*(p-b)+(H-1)*b = (H-1)*p := by rw [← mul_add,Nat.sub_add_cancel cost]
  have t : R*b ≤ (R-H)*b + (H-1)*b + b := by
    rw [← add_mul,← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold S at cap
  omega

theorem residue_blocks [Fact R.Prime] (ht : 0 < t) (htH : t ≤ H)
    (hH : H < R) (room : R-1 ≤ t*(H-t)) (S : Finset (Fin R)) (size : H ≤ S.card)
    (a : Fin R) : ∃ I ⊆ S, I.card = t ∧ ∑ i ∈ I, i = a := by
  let e := ZMod.finEquiv R
  obtain ⟨J,hJ,eq⟩ := restricted_sums ht htH hH room (S.image e)
    (by rw [card_image_of_injective _ e.injective]; exact size) (e a)
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hJ
  refine ⟨J.image e.symm,?_,(card_image_of_injective _ e.symm.injective).trans card,?_⟩
  · intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (sub hz)
    simpa
  rw [sum_image e.symm.injective.injOn,← map_sum,eq,e.symm_apply_apply]


theorem dense_blocks [Fact R.Prime] [FiniteDimensional B K] {p b : ℕ}
    (E : Cube m →ₗ[B] (Fin R → K)) (inj : Function.Injective E) (dim : finrank B K = p)
    (cost : b ≤ p) (ht : 0 < t) (htH : t ≤ H) (hH : H < R) (room : R-1 ≤ t*(H-t))
    (hk : k = H*p+(R-H)*b+1)
    (F : Finset (Cube m)) (cl : closedFlat F) (size : 2^k ≤ F.card) (a : Fin R) :
    ∃ (x : Cube m) (V : Submodule B (Cube m)) (I : Finset (Fin R)) (Y : Fin R → Submodule B K),
      (∀ v ∈ V, x+v ∈ F ∧ E v a = 0) ∧ I.card = t ∧ (∑ i ∈ I, i) = a ∧
      ∀ i ∈ I, b ≤ finrank B (Y i) ∧
        ∀ z ∈ Y i, ∃ v ∈ V, E v i = z ∧ ∀ j < i, E v j = 0 := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) size)
  obtain ⟨v,hv⟩ := flat_code F cl x hx
  let U := lin v
  have du : k ≤ finrank B U := by
    let g (y : F) : U := ⟨y.val+x,(hv _).mp y.property⟩
    have gi : Function.Injective g := fun _ _ eq => Subtype.ext (add_right_cancel (congrArg Subtype.val eq))
    have h := Fintype.card_le_of_injective g gi
    rw [Fintype.card_coe,Module.card_eq_pow_finrank (K := B),show Fintype.card B = 2 by rfl] at h
    exact (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).le_iff_le.mp (size.trans h)
  let f : Cube m →ₗ[B] K := (LinearMap.proj a).comp E
  let V := U ⊓ LinearMap.ker f
  have fix (z) (hz : z ∈ V) : x+z ∈ F ∧ E z a = 0 := by
    refine ⟨(hv _).mpr ?_,hz.2⟩
    rw [add_comm x z,add_assoc,double,add_zero]
    exact hz.1
  obtain ⟨Y,sum,lift⟩ := flag_decomposition E inj V
  have zero : Y a = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    obtain ⟨w,hw,rfl,_⟩ := lift a z hz
    exact (fix _ hw).2
  have big : k-p ≤ ∑ i, finrank B (Y i) := by
    rw [sum]
    have h := rank_cut f U
    have l := (U.map f).finrank_le
    exact Nat.sub_le_iff_le_add.mpr (du.trans (h ▸ (by rw [add_comm]; exact Nat.add_le_add_left (l.trans_eq dim) _)))
  have many := rich_count (fun i => finrank B (Y i)) a (by rw [zero,finrank_bot])
    (fun i => (Y i).finrank_le.trans_eq dim) cost (ht.trans_le htH)
    (rich_threshold p H b R k _ hk (ht.trans_le htH) big)
  obtain ⟨I,sub,c,eq⟩ := residue_blocks ht htH hH room _ many a
  exact ⟨x,V,I,Y,fix,c,eq,fun i hi => ⟨(mem_filter.mp (sub hi)).2,lift i⟩⟩

end RhoFloor.Track100
