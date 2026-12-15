module

public import RhoFloor.Frontier.Track88Local

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

open Module
variable {n k m : ℕ} {V : Type} [AddCommGroup V] [Module F V]

def mixed (H : Cube n → Cube m) (u v : Cube n) :=
  ∀ x, H (x+v+u) - H (x+v) = H (x+u) - H x

def periods (H : Cube n → Cube m) (u : Cube n) : Submodule F (Cube n) where
  carrier := {v | mixed H u v}
  zero_mem' := by intro x; simp
  add_mem' := by
    intro v w hv hw x
    rw [← add_assoc x v w,hw (x+v),hv x]
  smul_mem' := by
    intro c v hv
    rcases bit c with rfl|rfl
    · rw [zero_smul]; intro x; simp
    · rw [one_smul]; exact hv

theorem mixed_symm {H : Cube n → Cube m} {u v : Cube n} (h : mixed H u v) :
    mixed H v u := by
  intro x
  rw [add_right_comm x u v]
  have he := h x
  rw [sub_eq_iff_eq_add.mp he]
  abel

theorem basis_cut (H : Cube n → Cube m) (U : Submodule F (Cube n))
    {I : Type} (b : Basis I F U) :
    (∀ x, Aff (fun u : U => H (x+u.val))) ↔
    ∀ i j, mixed H (b i).val (b j).val := by
  constructor
  · intro h i j x
    obtain ⟨c,hc⟩ := h x (b i)
    have e := hc (b j)
    have z := hc 0
    simp only [Submodule.coe_add,zero_add,Submodule.coe_zero,add_zero,← add_assoc] at e z
    rw [e,z,add_sub_cancel_left,add_sub_cancel_left]
  · intro h x u
    have gen (v : Cube n) (hv : ∀ i, mixed H v (b i).val) (w : U) :
        mixed H v w.val := by
      have sub : Submodule.span F (Set.range b) ≤ (periods H v).comap U.subtype := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact hv i
      rw [b.span_eq] at sub
      exact sub (show w ∈ (⊤ : Submodule F U) from trivial)
    refine ⟨H (x+u.val)-H x,fun w => ?_⟩
    have e := gen u.val (fun i => mixed_symm (gen _ (h i) u)) w x
    dsimp only
    rw [Submodule.coe_add,← add_assoc,add_comm (H (x+w.val))]
    exact (sub_eq_iff_eq_add.mp e)

theorem product_affine (a b : V →ₗ[F] F) (c e : F) :
    Deg 1 (fun x => (a x+c)*(b x+e)) ↔ a = 0 ∨ b = 0 ∨ a = b := by
  have lin (l : V →ₗ[F] F) (z : F) : Deg 1 (fun x => l x + z) :=
    (Deg.linear (map_add l)).add (.const _ _)
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    obtain ⟨x,hx⟩ := Function.ne_iff.mp (show (a : V → F) ≠ 0 from fun h => ha (LinearMap.ext
      (fun x => congrFun h x)))
    have h1 : a x = 1 := (bit _).resolve_left hx
    have eq (y : V) : b y = a y*b x := by
      have he := h.affine x y 0
      simp only [add_zero,map_add,map_zero,zero_add,h1] at he
      exact (show ∀ i j k l r : F, (1+i+l)*(k+j+r)+(1+l)*(k+r) =
        (i+l)*(j+r)+l*r → j = i*k by decide) _ _ _ _ _ he
    rcases bit (b x) with h0|h0
    · exact Or.inr (Or.inl (LinearMap.ext fun y => by simp [eq y,h0]))
    · exact Or.inr (Or.inr (LinearMap.ext fun y => by simp [eq y,h0]))
  · rintro (rfl|rfl|rfl)
    · simpa only [LinearMap.zero_apply,zero_add] using (Deg.const c 0).mul (lin b e)
    · simpa only [LinearMap.zero_apply,zero_add] using (lin a c).mul (Deg.const e 0)
    · by_cases he : c = e
      · subst e
        simpa only [show ∀ x : F, x*x = x by decide] using
          (show Deg 1 (fun x => a x + c) from lin a c)
      · simp only [show ∀ x : F, (x+c)*(x+e) = 0 from fun x =>
          (show ∀ x c e : F, c ≠ e → (x+c)*(x+e) = 0 by decide) x c e he]
        exact .const _ _

open scoped Classical in
theorem coset_count (U : Submodule F (Cube n)) (h : finrank F U + k = n)
    (f : Cube n → ℕ) :
    ∃ reps : Cube k → Cube n, Fintype.card (Cube k) = 2^k ∧
      ∑ x, f x = ∑ a, ∑ u : U, f (reps a + u.val) := by
  obtain ⟨W,hw⟩ := U.exists_isCompl
  let e := W.prodEquivOfIsCompl U hw.symm
  have he := e.finrank_eq
  simp [Module.finrank_prod,Cube] at he
  let l := LinearEquiv.ofFinrankEq (R := F) (Cube k) W (by
    simp [Cube]; exact Nat.add_right_cancel ((Nat.add_comm ..).trans (h.trans he.symm)))
  refine ⟨fun a => (l a).val,cube_size _,?_⟩
  rw [← Equiv.sum_comp e.toEquiv f,Fintype.sum_prod_type,← Equiv.sum_comp l.toEquiv]
  rfl

end RhoFloor.Track88
