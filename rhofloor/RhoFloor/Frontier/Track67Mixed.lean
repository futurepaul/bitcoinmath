module

public import RhoFloor.Frontier.Track67Swaps

/-!
# Exact triangular moments and cancellation of the salt

Paper proofs from cave-math/geometry/reverse/ (commit 00150da).
-/

@[expose] public section
noncomputable section
namespace RhoFloor.Track67
open Finset Module Submodule

variable {n r k u : ℕ}
abbrev Mono (s : Finset (Fin n)) := mon (coords (id : Cube n → Cube n)) s

theorem linear_coord (f : Cube u →ₗ[B] B) : (⇑f : Word (Cube u)) ∈ lin (coords id) := by
  apply (mem_span_range_iff_exists_fun B).mpr
  refine ⟨fun i => f (Pi.single i 1),?_⟩
  ext x
  have he : ∑ i, x i • (Pi.single i 1 : Cube u) = x := by
    ext i; simp [Pi.single_apply]
  conv_rhs => rw [← he,map_sum]
  simp [coords,mul_comm]

theorem salt_zero (f : Word (Cube u)) (h : ∑ z, f z = 0) :
    ∑ z : {z : Cube u // z ≠ 0}, f z.val = f 0 := by
  have he : ∑ z : {z : Cube u // z ≠ 0}, f z.val + f 0 = 0 := by
    rw [← Finset.sum_subtype (univ.erase 0) (by simp : ∀ z : Cube u, z ∈ univ.erase 0 ↔ z ≠ 0) f,
      sum_erase_add _ _ (mem_univ _),h]
  exact add_right_cancel (he.trans (twice _).symm)

def faceSum (s : Finset (Fin n)) (x : Cube n) (f : Word (Cube n)) :=
  ∑ p : Word s, f (x + mask s p)

theorem face_missing {s t : Finset (Fin n)} (x : Cube n) (hn : ¬s ⊆ t) :
    faceSum s x (Mono t) = 0 := by
  obtain ⟨i,hi,ht⟩ := not_subset.mp hn
  let j : s := ⟨i,hi⟩
  let e : Word s := Pi.single j 1
  apply sum_involution (fun p _ => p + e)
  · intro p _
    have eq : Mono t (x + mask s (p+e)) = Mono t (x + mask s p) := by
      rw [Mono,mon_apply,mon_apply]
      apply prod_congr rfl
      intro l hl
      change x l + mask s (p+e) l = x l + mask s p l
      by_cases h : l ∈ s
      · have hne : (⟨l,h⟩ : s) ≠ j := by
          intro he; have he' : l = i := congrArg Subtype.val he; exact ht (he' ▸ hl)
        rw [mask_at s _ ⟨l,h⟩,mask_at s _ ⟨l,h⟩]
        simp [e,hne]
      · rw [mask_off _ _ _ h,mask_off _ _ _ h]
    rw [eq,twice]
  · intro p _ _ he
    have hz : e = 0 := add_left_cancel (he.trans (add_zero p).symm)
    simpa [e] using congrFun hz j
  · intros; exact mem_univ _
  · intros; simp [add_assoc]

theorem face_diag (s : Finset (Fin n)) (x : Cube n) : faceSum s x (Mono s) = 1 := by
  let p : Word s := fun i => x i + 1
  unfold faceSum
  rw [Fintype.sum_eq_single p]
  · rw [Mono,mon_apply]
    apply prod_eq_one
    intro i hi
    change x i + mask s p i = 1
    rw [mask_at s p ⟨i,hi⟩]
    exact (show ∀ a : B, a + (a+1) = 1 by decide) _
  intro q hq
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hq
  rw [Mono,mon_apply]
  apply prod_eq_zero i.property
  change x i + mask s q i = 0
  rw [mask_at]
  exact (show ∀ a b : B, b ≠ a+1 → a+b = 0 by decide) _ _ hi

theorem face_exact {s t : Finset (Fin n)} (x : Cube n) (h : t.card ≤ s.card) :
    faceSum s x (Mono t) = if s = t then 1 else 0 := by
  split
  · subst t; exact face_diag _ _
  · next hn => exact face_missing x (fun hs => hn (eq_of_subset_of_card_le hs h))

theorem repeat_zero {s : Finset (Fin n)} (h : 0 < s.card) (c : B) :
    ∑ _ : Word s, c = 0 := by
  have hz := missing_sum (I := ↥s) ∅ (by simpa using h)
  rcases bit c with rfl|rfl
  · simp
  · simpa using hz

theorem cycle_sum {s t : Finset (Fin n)} (hs : 0 < s.card) (ht : 0 < t.card)
    (a b : Word s → B) (c d : Word t → B) (e f : B) :
    (∑ p, ∑ q, (a p * (d q + b p) + c q * (f + d q) + e * (b p + f))) =
    (∑ p, a p)*(∑ q, d q) := by
  simp_rw [mul_add (a _) _ _,sum_add_distrib,← Finset.mul_sum,repeat_zero ht]
  simp [sum_mul,repeat_zero hs]

namespace Layout
variable (L : Layout n r k) (T : Table n k)
theorem point_linear (a : Key n k) (p : L.Data a) (i : Fin 3) :
    aff (coords (fun z => L.point a p z i)) ≤ aff (coords id) := by
  apply aff_le (aff_one _)
  intro j
  let g := ((padMap (L.loc a i)).comp (L.payload a p))
  let h : Cube (U r k) →ₗ[B] B := (LinearMap.proj j).comp g
  apply Submodule.mem_sup.mpr
  exact ⟨_,mem_one.mpr ⟨(L.base a i + L.patch a p i) j,rfl⟩,_,linear_coord h,rfl⟩

theorem without_salt (a : Key n k) (p : L.Data a) (i)
    (s t : Finset (Fin n)) (h : s.card + t.card < U r k) :
    ∑ z : Salt r k, L.changeAt T (Mono s) (Mono t) a p z.val i =
      L.changeAt T (Mono s) (Mono t) a p 0 i := by
  have hm (S : Finset (Fin n)) (j : Fin 3) :
      (fun z => Mono S (L.point a p z j)) ∈ aff (coords id) ^ S.card := by
    have he : (fun z => Mono S (L.point a p z j)) =
        mon (coords (fun z => L.point a p z j)) S := by ext; simp [Mono,coords]
    rw [he]; exact pow_mono (L.point_linear a p j) _ (mon_mem _ le_rfl)
  apply salt_zero (fun z => L.changeAt T (Mono s) (Mono t) a p z i)
  apply low_sum (d := s.card+t.card) _ (by simpa using h)
  rw [pow_add]
  exact mul_mem_mul (hm s i) (add_mem (hm t _) (hm t _))

theorem block (a : Key n k) (s t : Finset (Fin n)) (h : s.card+t.card < U r k)
    (hr : 0 < r) (ht : T a = 1 → 0 < (right a).card) :
    ∑ p, ∑ z : Salt r k, ∑ i, L.changeAt T (Mono s) (Mono t) a p z.val i =
      T a * faceSum (L.left a) (L.base a 0) (Mono s) * faceSum (right a) (L.base a 1) (Mono t) := by
  have he (p : L.Data a) :
      ∑ z : Salt r k, ∑ i, L.changeAt T (Mono s) (Mono t) a p z.val i =
        ∑ i, L.changeAt T (Mono s) (Mono t) a p 0 i := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => L.without_salt T a p i s t h
  simp_rw [he]
  rcases bit (T a) with hz | ho
  · simp [changeAt,rot,hz]
  have hh := ht ho
  have h0 : rot 1 0 = 1 := by decide
  have h1 : rot 1 1 = 2 := by decide
  have h2 : rot 1 2 = 0 := by decide
  rw [ho,one_mul,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three,changeAt,ho,h0,h1,h2,at_zero,patch,↓reduceIte,
    show (1:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,add_zero]
  exact cycle_sum (s := L.left a) (t := right a) (by rw [left_size]; exact hr) hh
    (fun p => Mono s (L.base a 0 + mask (L.left a) p))
    (fun p => Mono t (L.base a 0 + mask (L.left a) p))
    (fun q => Mono s (L.base a 1 + mask (right a) q))
    (fun q => Mono t (L.base a 1 + mask (right a) q)) _ _

end Layout

end RhoFloor.Track67
