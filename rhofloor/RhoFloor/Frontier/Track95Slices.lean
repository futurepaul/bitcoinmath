module

public import RhoFloor.Frontier.Track88Transfer

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88
open Finset hiding val
open scoped BigOperators

variable {n k d R c : ℕ}

def sliced (u v : Cube c → Cube k → Cube R) (x : Cube c × Cube k × Cube k) :=
  dot (u x.1 x.2.1) (v x.1 x.2.2)

def sharedBasis (n : ℕ) (f : Cube n → F) :=
  ∃ (k R : ℕ) (e : Cube n ≃ₗ[F] Cube (n-2*k) × Cube k × Cube k)
    (b : Cube (n-2*k) × Cube k × Cube k) (u v : Cube (n-2*k) → Cube k → Cube R)
    (E : Finset (Cube n)),
    let w := Nat.clog 2 n
    1 ≤ R ∧ w^3 ≤ k ∧ 2*k ≤ n ∧ Nat.clog 2 (2*R+2)*w*Nat.clog 2 w ≤ k ∧
    E.card*R ≤ 2^(n-w^2) ∧ ∀ x, f x = sliced u v (e x+b) + if x ∈ E then 1 else 0

theorem common_shift (e : Cube n ≃ₗ[F] Cube c × Cube k × Cube k)
    (b : Cube c × Cube k × Cube k) (x δ : Cube n) (u v : Cube c → Cube k → Cube R) :
    let y := e x+b
    let z := e δ
    sliced u v y + sliced u v (e (x+δ)+b) =
      dot (Fin.append (u y.1 y.2.1) (u (y.1+z.1) (y.2.1+z.2.1)))
          (Fin.append (v y.1 y.2.2) (v (y.1+z.1) (y.2.2+z.2.2))) := by
  intro y z
  rw [map_add,add_right_comm (e x)]
  change sliced u v y + sliced u v (y+z) = _
  simp only [sliced,dot,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Prod.fst_add,Prod.snd_add]

theorem flat_character (x y : Cube d) (t : ℝ) :
    (∑ a, chi a x*chi a y*t) = if x = y then 2^d*t else 0 := by
  rw [← sum_mul,chi_kernel,cube_size]
  simp [ite_mul]

theorem key_rectangles {A B : Type} [Fintype A] [Fintype B] (u : A → Cube d)
    (v : B → Cube d) (f : A → B → ℤ) :
    (∑ z, ∑ a with u a = z, ∑ b with v b = z, f a b) =
      ∑ a, ∑ b with u a = v b, f a b := by
  simp_rw [show ∀ z, (∑ a with u a = z, ∑ b with v b = z, f a b) =
    ∑ a with u a = z, ∑ b with u a = v b, f a b from fun z =>
      sum_congr rfl (fun a ha => by rw [(mem_filter.mp ha).2]; simp [eq_comm])]
  exact sum_fiberwise _ _ _

theorem key_size (L : Cube k →ₗ[F] Cube d) (a : Cube k) :
    ∃ ℓ, k-d ≤ ℓ ∧ Fintype.card {x // L x = L a} = 2^ℓ := by
  let e : {x // L x = L a} ≃ L.ker :=
    { toFun := fun x => ⟨x.val-a,by simp [x.property]⟩
      invFun := fun y => ⟨y.val+a,by simp [LinearMap.mem_ker.mp y.property]⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel ..)
      right_inv := fun y => Subtype.ext (add_sub_cancel_right ..) }
  have h := L.finrank_range_add_finrank_ker
  have g := L.range.finrank_le
  let := Fintype.ofFinite L.ker
  rw [show Module.finrank F (Cube k) = k by simp [Cube]] at h
  rw [show Module.finrank F (Cube d) = d by simp [Cube]] at g
  refine ⟨Module.finrank F L.ker,by omega,?_⟩
  rw [Fintype.card_congr e,Module.card_eq_pow_finrank (K := F)]
  simp [F,ZMod.card]

theorem tile {A B : Type} [Fintype A] [Fintype B] {j ℓ : ℕ}
    (ha : Fintype.card A = 2^j) (hb : Fintype.card B = 2^ℓ) (h : ℓ ≤ j) :
    ∃ e : A ≃ Cube (j-ℓ) × B, ∀ f : A → B → ℤ,
      (∑ a, ∑ b, f a b) = ∑ z, ∑ a, ∑ b, f (e.symm (z,a)) b := by
  let e : A ≃ Cube (j-ℓ) × B := Fintype.equivOfCardEq (by
    rw [ha,Fintype.card_prod,cube_size,hb,← pow_add,Nat.sub_add_cancel h])
  refine ⟨e,fun f => ?_⟩
  rw [← Equiv.sum_comp e.symm (fun a => ∑ b, f a b),Fintype.sum_prod_type]

def flip (E : Finset (Cube n)) (x : Cube n) : F := if x ∈ E then 1 else 0

theorem sparse_correction (A E : Finset (Cube n)) (δ : Cube n) (f : Cube n → F) :
    let affected := A ∩ (E ∪ E.image (· + δ))
    let g := fun x => f x + flip E x
    (∑ x ∈ A, sign (g x + g (x+δ))) =
      (∑ x ∈ A, sign (f x + f (x+δ))) -
      2 * ∑ x ∈ affected with flip E x ≠ flip E (x+δ), sign (f x + f (x+δ)) := by
  intro affected g
  have eq : (∑ x ∈ affected with flip E x ≠ flip E (x+δ), sign (f x + f (x+δ))) =
      ∑ x ∈ A with flip E x ≠ flip E (x+δ), sign (f x + f (x+δ)) := by
    congr 1
    ext x
    simp only [mem_filter,affected,mem_inter,mem_union]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    by_cases hx : x ∈ E
    · exact .inl hx
    have hy : x+δ ∈ E := by by_contra hn; exact h.2 (by simp [flip,hx,hn])
    exact .inr (mem_image.mpr ⟨x+δ,hy,undo ..⟩)
  rw [eq,sum_filter,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  dsimp [g]
  generalize f x = a; generalize f (x+δ) = b
  generalize flip E x = i; generalize flip E (x+δ) = j
  rcases bit i with rfl|rfl <;> rcases bit j with rfl|rfl <;>
    simp [sign_add] <;> ring

end RhoFloor.Track95
