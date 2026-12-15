module

public import RhoFloor.Frontier.Track82Swaps

/-! Specialization of Track 67's Mixed proof to unrounded field degrees. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule
variable {n r k d : ℕ}

open Track67.Layout (rot)
namespace Plan
variable (L : Plan n r k) (T : Table n k)
theorem point_linear (a : Key n k) (p : L.Data a) (i : Fin 3) :
    aff (coords (fun z => L.point a p z i)) ≤ aff (coords id) := by
  apply aff_le (aff_one _)
  intro j
  let g := ((padMap (L.loc a i)).comp (L.payload a p))
  let h : Cube (saltSize r k) →ₗ[B] B := (LinearMap.proj j).comp g
  apply Submodule.mem_sup.mpr
  exact ⟨_,mem_one.mpr ⟨(L.base a i + L.patch a p i) j,rfl⟩,_,linear_coord h,rfl⟩

theorem without_salt (a : Key n k) (p : L.Data a) (i)
    (s t : Finset (Fin n)) (h : s.card + t.card < saltSize r k) :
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

theorem block (a : Key n k) (s t : Finset (Fin n)) (h : s.card+t.card < saltSize r k)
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

end Plan

end RhoFloor.Track82
