module

public import RhoFloor.Frontier.Track73Dickson

@[expose] public section
namespace RhoFloor.Track73
open Module LinearMap
noncomputable section

variable {a b m r : ℕ}

/-- On a chart with a nonsingular principal block, the other rows are fixed
by their first a entries. This also works in characteristic two. -/
theorem rank_chart (A : (Bits a × Bits b) →ₗ[F] (Bits a × Bits b) →ₗ[F] F)
    (T : Bits a ≃ₗ[F] (Bits a →ₗ[F] F))
    (C : Bits b →ₗ[F] Bits a)
    (hs : ∀ x y, A x y = A y x)
    (h : ∀ x u, A x (u,0) = T (x.1 + C x.2) u) :
    finrank F (LinearMap.range A) ≤ a ↔
      ∀ x y, A x y = T (x.1 + C x.2) (y.1 + C y.2) := by
  let B := A.comp (LinearMap.inl F (Bits a) (Bits b))
  have ht (u : Bits a) (v) : B u (v,0) = T u v := by
    change A (u,0) (v,0) = _
    rw [h]; simp
  have hin : Function.Injective B := by
    intro u v e
    apply T.injective
    apply LinearMap.ext; intro z
    rw [← ht,← ht,e]
  have hb : finrank F (LinearMap.range B) = a := by
    rw [finrank_range_of_inj hin,finrank_pi,Fintype.card_fin]
  constructor
  · intro hr
    have eq : LinearMap.range B = LinearMap.range A :=
      Submodule.eq_of_le_of_finrank_le (range_comp_le_range _ _) (hr.trans hb.ge)
    have row (x) : A x = B (x.1 + C x.2) := by
      obtain ⟨u,hu⟩ : A x ∈ LinearMap.range B := eq.symm ▸ LinearMap.mem_range_self _ _
      have e : u = x.1 + C x.2 := by
        apply T.injective
        apply LinearMap.ext; intro z
        rw [← ht,hu,h]
      exact hu.symm.trans (congrArg B e)
    intro x y
    rw [hs,row y]
    exact (hs (y.1 + C y.2,0) x).trans (h x _)
  intro e
  apply le_trans _ hb.le
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  refine ⟨x.1+C x.2,?_⟩
  change A (x.1+C x.2,0) = A x
  apply LinearMap.ext; intro y
  rw [e,e x]
  simp

/-- The remaining alternating block has one free coefficient per unordered pair. -/
abbrev triangle (k : ℕ) := ↥(Finset.powersetCard 2 (Finset.univ : Finset (Fin k)))

theorem triangle_dim (k : ℕ) : finrank F (triangle k → F) = k.choose 2 := by
  rw [finrank_pi]
  simp [triangle]

theorem split_pairs (a b : ℕ) :
    (a+b).choose 2 = a.choose 2 + b*a + b.choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc,Nat.choose_succ_succ,Nat.choose_succ_succ b,ih]
    simp only [Nat.choose_one_right,Nat.succ_mul, show Nat.succ 1 = 2 by rfl]
    omega

/-- Parameter codimension on the rank-2r chart, followed by the independent
constraints on the linear tail. Constants are immaterial to absolute bias. -/
theorem codimensions (h : 2*r ≤ m) :
    let ambient := finrank F (triangle m → F)
    let chart := finrank F (triangle (2*r) → F) +
      finrank F (Bits (m-2*r) →ₗ[F] Bits (2*r))
    ambient - chart = (m-2*r).choose 2 ∧
    ambient - chart + (m-2*r) = (m-2*r+1).choose 2 := by
  dsimp only
  rw [triangle_dim,triangle_dim,finrank_linearMap F F,finrank_pi,finrank_pi,
    Fintype.card_fin,Fintype.card_fin]
  have he := split_pairs (2*r) (m-2*r)
  rw [Nat.add_sub_of_le h] at he
  rw [Nat.choose_succ_succ,Nat.choose_one_right,show Nat.succ 1 = 2 by rfl]
  omega

theorem radical_linear {q : Bits m → F} {A : Polar m} (h : Polarizes q A) :
    ∃ f : LinearMap.ker A →ₗ[F] F, ∀ x : LinearMap.ker A, f x = q x := by
  have hz := h 0 0
  simp at hz
  refine ⟨{ toFun := fun x => q x
            map_add' := ?_
            map_smul' := ?_ },fun _ => rfl⟩
  · intro x y
    rw [Submodule.coe_add,h,LinearMap.mem_ker.mp x.property,LinearMap.zero_apply,add_zero]
  intro c x
  rcases bit01 c with rfl|rfl <;> simp [hz]

theorem good_tail {q : Bits m → F} {A : Polar m} (h : Polarizes q A)
    (hr : finrank F (LinearMap.range A) = 2*r) :
    ∃ l : Bits m →ₗ[F] F, ∀ x ∈ LinearMap.ker A, q x + l x = 0 := by
  obtain ⟨f,hf⟩ := radical_linear h
  obtain ⟨l,hl⟩ := (tail_codimension A hr).1 (-f)
  refine ⟨l,fun x hx => ?_⟩
  have he : l x = - f ⟨x,hx⟩ := LinearMap.congr_fun hl ⟨x,hx⟩
  rw [he,hf]; exact add_neg_cancel _
