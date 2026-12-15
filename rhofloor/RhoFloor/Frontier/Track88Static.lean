module

public import RhoFloor.Frontier.Track88Leaves

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

open Module
variable {n m k : ℕ}

/-- A section of the quotient determines exactly k independent input tests. -/
theorem parity_cut (U : Submodule F (Cube n)) (hk : finrank F U + k = n) :
    ∃ L : Cube n →ₗ[F] Cube k, Function.Surjective L ∧ L.ker = U := by
  have h := U.finrank_quotient_add_finrank
  rw [finrank_pi,Fintype.card_fin] at h
  let e := LinearEquiv.ofFinrankEq (R := F) (Cube n ⧸ U) (Cube k) (by
    rw [finrank_pi,Fintype.card_fin]
    exact Nat.add_right_cancel (h.trans (hk.symm.trans (Nat.add_comm ..))))
  refine ⟨e.toLinearMap.comp U.mkQ,e.surjective.comp U.mkQ_surjective,?_⟩
  ext x
  simp

theorem slice_quadratic (H : Cube n → Cube m) (U : Submodule F (Cube n))
    (h : ∀ x, Aff (fun u : U => H (x+u.val))) (q : Cube n × Cube m → F)
    (hq : Deg 2 q) (x : Cube n) : ∃ p : Cube n → F, Deg 2 p ∧
    ∀ y, y-x ∈ U → p y = q (y,H y) := by
  obtain ⟨r,hr⟩ := U.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  let f := fun y => (y,H (x+(r (y-x)).val))
  have ha : Aff f := by
    intro u
    obtain ⟨v,hv⟩ := h x (r u)
    refine ⟨(u,v),fun y => Prod.ext rfl ?_⟩
    change H (x+↑(r (y+u-x))) = H (x+↑(r (y-x)))+v
    rw [add_sub_right_comm,map_add]
    exact hv _
  refine ⟨q ∘ f,hq.comp ha,fun y hy => ?_⟩
  have he : r (y-x) = ⟨y-x,hy⟩ := congrArg (fun l : U →ₗ[F] U => l ⟨y-x,hy⟩) hr
  change q (y,H (x+↑(r (y-x)))) = q (y,H y)
  rw [he]
  simp

theorem static_degree (H : Cube n → Cube m) (U : Submodule F (Cube n))
    (hk : finrank F U + k = n) (h : ∀ x, Aff (fun u : U => H (x+u.val)))
    (q : Cube n × Cube m → F) (hq : Deg 2 q) : Deg (k+2) (fun y => q (y,H y)) := by
  obtain ⟨L,sur,ker⟩ := parity_cut U hk
  choose r hr using sur
  choose p hp good using fun a => slice_quadratic H U h q hq (r a)
  let test := fun (a : Cube k) (j : Fin k) (y : Cube n) => 1+(L y j+a j)
  have ha (a j) : Deg 1 (test a j) :=
    (Deg.const _ _).add ((Deg.linear (fun x y => congrFun (L.map_add x y) j)).add (.const _ _))
  convert path_degree p test hp ha using 1
  funext y
  rw [sum_eq_single (L y)]
  · have e : y-r (L y) ∈ U := by rw [← ker,LinearMap.mem_ker,map_sub,hr,sub_self]
    simp [test,good _ y e]
  · intro a _ hne
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
    have e : test a j y = 0 := (show ∀ i j : F, j ≠ i → 1+(i+j) = 0 by decide) _ _ hj
    rw [prod_eq_zero (mem_univ j) e,zero_mul]
  · simp

theorem adaptive_helpers {V : Type} [AddCommGroup V] {p : V → F} (hp : Helpers k p)
    (t : Cube n → V) (ht : Aff t) : ∃ l, Tree k (p ∘ t) l ∧ l ≤ 2^k := by
  induction hp with
  | done hq => exact ⟨1,⟨hq.degree.comp ht,rfl⟩,le_rfl⟩
  | @gate V _ a b k p ha hb _ ih =>
    have branch (c : F) : Aff fun x => (t x,c*b (t x)) :=
      ht.extend ((Deg.const c 0).mul (hb.comp ht))
    obtain ⟨i,hi,bi⟩ := ih _ (branch 0)
    obtain ⟨j,hj,bj⟩ := ih _ (branch 1)
    refine ⟨i+j,Or.inr ⟨_,_,_,i,j,ha.comp ht,hi,hj,rfl,?_⟩,by rw [pow_succ]; omega⟩
    intro x
    rcases bit (a (t x)) with h|h <;> simp [h]

end RhoFloor.Track88
