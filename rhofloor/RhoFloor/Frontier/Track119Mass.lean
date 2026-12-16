module
public import RhoFloor.Frontier.Track119Density

@[expose] public section
namespace RhoFloor.Track119
open Finset Module Track105 Track114 Track115
open scoped Classical
noncomputable section

/-- Involutive shear on the inside variables. On the single replacement
coordinates its action is translation by the chosen coefficient row. -/
def triangular {U W : Type} [AddCommGroup U] [Module Bit U] (r : W → U) : U × W ≃ U × W :=
  Equiv.mk (fun x => (x.1 + r x.2,x.2)) (fun x => (x.1 - r x.2,x.2))
    (by intro x; simp) (by intro x; simp)

theorem clear_cross {I J : Type} [Fintype I] (q : I → J → Bit)
    (p : I → J → Bit) (j : J) :
    (∀ i, q i j + 1*q i j = 0) ∧ ∑ i, (q i j + 1*q i j)*p i j = 0 := by
  simp [bit_cancel]

theorem top_pair {I : Type} [Fintype I] (a b : Bit) (u v : I → Bit)
    (known target : Bit) :
    (a+known+∑ i, (u i+u i)*v i = target ↔ a = target-known) ∧
    (b+known = target ↔ b = target-known) := by
  simp only [bit_cancel,zero_mul,sum_const_zero,add_zero,eq_sub_iff_add_eq,and_self]

/-- Conditioning on one half of the random rows gives a linear map in
the other half. Translate any nonempty fiber into the zero fiber. -/
theorem peak_zero {U W : Type} [AddCommGroup U] [AddCommGroup W]
    [Module Bit U] [Module Bit W] [Fintype U] (f : U →ₗ[Bit] W) (q : W) :
    #{x | f x = q} ≤ #{x | f x = 0} := by
  by_cases h : ∃ y, f y = q
  · obtain ⟨y,rfl⟩ := h
    exact card_le_card_of_injOn (fun x => x-y)
      (fun x hx => mem_filter.mpr ⟨mem_univ _,by rw [map_sub,(mem_filter.mp hx).2,sub_self]⟩)
      (fun _ _ _ _ e => sub_left_inj.mp e)
  push Not at h
  simp [h]

theorem gram_cover {V : Type} [AddCommGroup V] [Module Bit V] [Fintype V]
    [FiniteDimensional Bit V] (b r : ℕ) (dimV : finrank Bit V = 2*b)
    (pair : V →ₗ[Bit] Dual Bit V) (regular : Function.Injective pair)
    (S : Finset (Fin r → V)) (subspaces : Finset (Submodule Bit V))
    (lists : subspaces.card ≤ 2^(4*b^2))
    (iso : ∀ W ∈ subspaces, ∀ x ∈ W, ∀ y ∈ W, pair x y = 0)
    (covered : ∀ x ∈ S, ∃ W ∈ subspaces, ∀ i, x i ∈ W) :
    S.card * 2^(b*r) ≤ 2^(4*b^2)*Fintype.card (Fin r → V) := by
  let event (W : Submodule Bit V) := Fintype.piFinset (fun _ : Fin r => univ.filter (· ∈ W))
  have h : S ⊆ subspaces.biUnion event := by
    intro x hx
    obtain ⟨W,e,p⟩ := covered x hx
    exact mem_biUnion.mpr ⟨W,e,Fintype.mem_piFinset.mpr fun i =>
      mem_filter.mpr ⟨mem_univ _,p i⟩⟩
  have cap (W) (hw : W ∈ subspaces) : (event W).card ≤ (2^b)^r := by
    have bd := alternating_obstruction pair regular W (iso W hw)
    have card : #{x | x ∈ W} = 2^(finrank Bit W) := by
      rw [← Fintype.card_subtype,Module.card_eq_pow_finrank (K := Bit) (V := W)]
      simp [Bit,ZMod.card]
    simp only [event,Fintype.card_piFinset,card,prod_const,card_univ,Fintype.card_fin]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by omega)) _
  have c := ((card_le_card h).trans card_biUnion_le).trans (sum_le_sum cap)
  rw [sum_const,smul_eq_mul] at c
  apply (Nat.mul_le_mul_right _ (c.trans (Nat.mul_le_mul_right _ lists))).trans
  rw [Fintype.card_fun,Fintype.card_fin,Module.card_eq_pow_finrank (K := Bit) (V := V),
    dimV,show Fintype.card Bit = 2 by simp [Bit,ZMod.card],mul_assoc,← pow_mul,← pow_add,
    ← pow_mul,show b*r+b*r = 2*b*r by ring]

/-- Conditional two-stage exposure. For each passing quadratic table the
outside affine columns are uniquely forced, with all other bits fixed. -/
theorem point_mass {Y : Type} [Fintype Y] (b r : ℕ)
    (quadratic : Finset Y) (passes : Finset (Y × Cube r))
    (peak : quadratic.card*2^(b*r) ≤ 2^(4*b^2)*Fintype.card Y)
    (proj : ∀ p ∈ passes, p.1 ∈ quadratic)
    (fixed : ∀ p ∈ passes, ∀ q ∈ passes, p.1 = q.1 → p.2 = q.2) :
    passes.card*2^((b+1)*r) ≤ 2^(4*b^2)*Fintype.card (Y × Cube r) := by
  have a := card_le_card_of_injOn Prod.fst proj (fun p hp q hq e => Prod.ext e (fixed p hp q hq e))
  rw [add_mul,one_mul,pow_add,← mul_assoc,Fintype.card_prod,
    show Fintype.card (Cube r) = 2^r by simp [Cube,Bit,ZMod.card],← mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ a).trans peak)

/-- Union over the old span after both independent mask tests. -/
theorem filtered_mass (b d D j h : ℕ) (small : j ≤ D) (_inside : j ≤ d) :
    2^h*2^(4*b^2)*2^(height b d) ≤ (2:ℕ)^(2*h)*2^((b+1)*(d-j))*2^(4*b^2+(b+1)*D) := by
  simp only [← pow_add,height]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left (b+1) small
  omega

theorem low_degree_cases (b d : ℕ) :
    (1 ≤ b → height b d ≤ 2*b*d) ∧ height 0 d ≤ 2*d ∧ height 0 d = d := by
  unfold height
  constructor
  · intro h
    exact Nat.mul_le_mul_right _ (by omega)
  simp; omega

theorem condition_predecessor (b D : ℕ) :
    4*(D+1)*2*2^(8*b^2+(b+1)*D) ≤ (2:ℕ)^margin b D := by
  have h : D+1 ≤ 2^D := by
    induction D with
    | zero => simp
    | succ d ih => rw [pow_succ]; omega
  unfold margin
  rw [pow_add _ _ 4,pow_add _ _ D]
  calc
    _ ≤ 4*2^D*2*2^(8*b^2+(b+1)*D) := by gcongr
    _ = 2^(8*b^2+(b+1)*D)*2^D*8 := by ring
    _ ≤ _ := by gcongr; decide

theorem deterministic_collapse (b t d N : ℕ) (enough : (b+1)*t ≤ N-d) (hd : d ≤ N)
    (rank : ℕ → ℕ) (initial : N ≤ rank 0)
    (transition : ∀ i < t, rank i ≤ rank (i+1)+b+1) : d ≤ rank t := by
  have bound (i : ℕ) (hi : i ≤ t) : N ≤ rank i+(b+1)*i := by
    induction i with
    | zero => simpa using initial
    | succ i ih =>
      rw [Nat.mul_succ]
      have := transition i hi
      have := ih (by omega)
      omega
  have := bound t le_rfl
  omega

theorem graph_threshold (b d N : ℕ) (h : 4*b^2 < b*d) :
    (d+1)*N < (b*d-4*b^2)*(1+((d+1)*N)/(b*d-4*b^2)) := by
  rw [add_comm 1]
  exact Nat.lt_mul_div_succ _ (by omega)

end
end RhoFloor.Track119
