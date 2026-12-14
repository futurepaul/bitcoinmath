module

public import RhoFloor.Frontier.Track59TopologyCnotAndToffoli
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
namespace RhoFloor.Track65
open Track59 Module Equiv Equiv.Perm Matrix
noncomputable section
variable {n : ℕ}

lemma bit01 (x : Bit) : x = 0 ∨ x = 1 := by revert x; decide

lemma double {ι : Type} (x : ι → Bit) : x + x = 0 := by
  funext i; exact CharTwo.add_self_eq_zero (x i)

/-- A reversible shear controlled by at most two affine tests. -/
def toggle (v : Input n) (p : BFun n) (h : ∀ x, p (x + p x • v) = p x) :
    Perm (Input n) :=
  let f := fun x => x + p x • v
  have hi : Function.Involutive f := by
    intro x
    unfold f
    rw [h, add_assoc, double, add_zero]
  ⟨f,f,hi,hi⟩

lemma fiber_four (hn : 4 ≤ n) (L : Input n →ₗ[Bit] Bit × Bit) (u : Bit × Bit) :
    4 ∣ Fintype.card {x // L x = u} := by
  classical
  by_cases h : ∃ x, L x = u
  · obtain ⟨x,rfl⟩ := h
    let e : (LinearMap.ker L) ≃ {y // L y = L x} :=
      { toFun := fun z => ⟨z.val + x, by simp [LinearMap.mem_ker.mp z.property]⟩
        invFun := fun z => ⟨z.val - x, by simp [z.property]⟩
        left_inv := by intro; ext; simp
        right_inv := by intro; ext; simp }
    rw [← Fintype.card_congr e, Module.card_eq_pow_finrank (K := Bit), ZMod.card]
    have hr := L.finrank_range_add_finrank_ker
    have hu := Submodule.finrank_le (LinearMap.range L)
    rw [Module.finrank_pi,Fintype.card_fin] at hr
    rw [Module.finrank_prod, Module.finrank_self] at hu
    exact pow_dvd_pow 2 (show 2 ≤ finrank Bit (LinearMap.ker L) by omega)
  · have : IsEmpty {x // L x = u} := ⟨fun x => h ⟨_, x.property⟩⟩
    simp

lemma toggle_even (hn : 4 ≤ n) (v : Input n) (p : BFun n)
    (h : ∀ x, p (x + p x • v) = p x)
    (L M : Dual Bit (Input n)) (a b : Bit)
    (hp : ∀ x, p x = (L x + a) * (M x + b)) : sign (toggle v p h) = 1 := by
  classical
  by_cases hv : v = 0
  · have he : toggle v p h = 1 := by ext x; simp [toggle,hv]
    simp [he]
  have he : toggle v p h ^ 2 = 1 := by
    rw [sq]
    ext x i
    change (x + p x • v + p (x + p x • v) • v) i = x i
    rw [h, add_assoc, double, add_zero]
  rw [sign_of_pow_two_eq_one he]
  have hm : ∀ x, ¬ Function.IsFixedPt (toggle v p h) x ↔
      (L.prod M) x = (1-a,1-b) := by
    intro x
    change (¬ x + p x • v = x) ↔ (L x, M x) = _
    rw [add_eq_left, smul_eq_zero, or_iff_left hv, hp, Prod.mk.injEq,
      eq_sub_iff_add_eq, eq_sub_iff_add_eq]
    generalize L x + a = u
    generalize M x + b = w
    revert u w
    decide
  have hc := Fintype.card_subtype_compl (fun x => Function.IsFixedPt (toggle v p h) x)
  change _ = Fintype.card (Input n) - Fintype.card (Function.fixedPoints (toggle v p h)) at hc
  rw [← hc, Fintype.card_congr (Equiv.subtypeEquivRight hm)]
  obtain ⟨k,hk⟩ := fiber_four hn (L.prod M) (1-a,1-b)
  rw [hk, show 4*k/2 = 2*k by omega, pow_mul, neg_one_sq, one_pow]

def EvenMap (f : Input n → Input n) := ∃ e : Perm (Input n), sign e = 1 ∧ ∀ x, e x = f x

lemma even_comp {f g : Input n → Input n} (hf : EvenMap f) (hg : EvenMap g) :
    EvenMap (fun x => f (g x)) := by
  obtain ⟨e,he,he'⟩ := hf
  obtain ⟨d,hd,hd'⟩ := hg
  exact ⟨e*d, by rw [map_mul,he,hd,one_mul], fun x => by rw [mul_apply,hd',he']⟩

lemma linear_even (hn : 4 ≤ n) (A : Matrix (Fin n) (Fin n) Bit) (ha : A.det ≠ 0) :
    EvenMap A.mulVec := by
  apply diagonal_transvection_induction_of_det_ne_zero (fun M => EvenMap M.mulVec) A ha
  · intro D hd
    have hd' : D = 1 := by
      funext i
      exact (bit01 (D i)).resolve_left fun hi => hd (by
        rw [det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi)
    exact ⟨1,sign_one,fun x => by simp [hd']⟩
  · rintro ⟨i,j,hij,c⟩
    let v : Input n := Pi.single i c
    let p : BFun n := fun x => x j
    have h : ∀ x, p (x + p x • v) = p x := by simp [p,v,hij.symm]
    refine ⟨toggle v p h, toggle_even hn v p h (LinearMap.proj j) 0 0 1
      (by simp [p]), ?_⟩
    intro x
    change x + x j • v = transvection i j c *ᵥ x
    simp [transvection, add_mulVec, single_mulVec, v]
    funext k
    by_cases hk : k = i <;> simp [hk, mul_comm]
  · intro A B _ _ hA hB
    convert even_comp hA hB using 1
    funext x; exact (mulVec_mulVec _ _ _).symm

lemma affine_even (hn : 4 ≤ n) (f : Perm (Input n))
    (L : Input n →ₗ[Bit] Input n) (v : Input n) (hf : ∀ x, f x = L x + v) :
    sign f = 1 := by
  have ht : EvenMap (fun x => x + v) :=
    ⟨toggle v 1 (fun _ => rfl), toggle_even hn v 1 _ 0 0 1 1 (by simp),
      fun x => by change x + (1 : Bit) • v = _; rw [one_smul]⟩
  have hl : EvenMap L := by
    have inj : Function.Injective L := fun x y h => f.injective (by rw [hf,hf,h])
    have hh : (LinearMap.toMatrix' L).mulVec = L := by funext x; simp
    rw [← hh] at inj ⊢
    exact linear_even hn _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (mulVec_injective_iff_isUnit.mp inj)).ne_zero
  obtain ⟨g,hg,hg'⟩ := even_comp ht hl
  exact (congrArg sign (show f = g by ext x; rw [hf, hg'])).trans hg

end
end RhoFloor.Track65
