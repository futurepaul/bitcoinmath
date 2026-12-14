module

public import MMBeyondHalfRM3.RM3Dichotomy

/-!
# Non-Erasure 1-Cut Peeling & Shattering `1/2 → 1` for Degree-3, Affine-Stepped, & Rank-Bounded Degree-4 Circuits

Sections 6–7 of the standalone `MMBeyondHalfRM3` formalization:
6. Non-erasure 1-cut peeling (`deg3_non_erasure_one_cut_peeling`) and shattering the `1/2 → 1`
   degree-3 `MM_n` barrier (`track23_deg3_mc_f2mm_beyond_half`, `track23_deg3_mc_f2mm_linear_scale`).
7. Pure-induction isotropic subspace existence (`alternating_exists_isotropic_codim_le`), Front B
   bounded-rank degree-4 / higher-degree peeling (`track23_bounded_rank_deg4_beyond_track12`),
   unbounded-degree `IsAffineSteppedAbove 3` (`track23_affine_stepped_above3_beyond_half`),
   arbitrary-depth quadratic wire span (`deg2_all_wires_polarForm_span_two_mul_m`), and the factor-`2`
   upper bound for `IsAffineSteppedAbove 2` (`track23_affine_stepped_above2_sharp`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MMBeyondHalfRM3.Proofs

open scoped BigOperators Matrix
open Module Submodule

/-!
## Section 6: Non-Erasure 1-Cut Peeling & Shattering the Degree-3 `liminf t / n² = 1/2` Barrier

Combining Section 5 (`rm3_quarter_weight_dichotomy` and `light_deg2_polarForm_rank_le_two`) with
Section 2 (`separable_polarForm_span_tensor_rank_le`), we prove:
1. `deg3_non_erasure_one_cut_peeling`: on any subspace `V` where all wires of an `MCProgram` have
   `IsDegLe 3`, we find `W ≤ V` with `codim_V(W) ≤ degQuotDimOn P 2 V` such that every wire's
   `polarForm` on `W` lies in the span of `3150 * m` separable products `G r x * H r y`.
2. `track23_deg3_mc_f2mm_beyond_half`: for EVERY arbitrary-depth degree-3 `MCCircuit C` computing
   `f2MM n`, **`f2MMTensorRank (n - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize`**!
3. `track23_deg3_mc_f2mm_linear_scale`: for ANY rational ratio `num / den < 1` (arbitrarily close
   to `1`, shattering Track 19's `1/2` barrier), `den * cubicSpanDim C.program ≤ num * n²` forces a
   linear-scale matrix-multiplication tensor-rank lower bound `c ≥ ((den - num) * n) / (2 * den)`.
-/

section Degree3BeyondHalf

open Module

/-- **Four-Fiber Pigeonhole:** For any two Boolean functions `u, v : (Fin d → ZMod 2) → ZMod 2`,
at least one of the 4 shifted products `(u + a) * (v + b)` has Hamming weight at most `2^d / 4`. -/
lemma exists_quarter_weight_fiber {d : ℕ} (u v : (Fin d → ZMod 2) → ZMod 2) :
    ∃ a b : ZMod 2, 4 * wtZ2 (fun x => (u x + a) * (v x + b)) ≤ 2 ^ d := by
  let F : ZMod 2 → ZMod 2 → Finset (Fin d → ZMod 2) := fun a b =>
    Finset.univ.filter (fun x => (u x + a) * (v x + b) = 1)
  have hmem : ∀ a b x, x ∈ F a b ↔ u x = a + 1 ∧ v x = b + 1 := fun a b x => by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod2_eq_zero_or_one (u x) with hu | hu <;>
      rcases zmod2_eq_zero_or_one (v x) with hv | hv <;>
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
      simp [hu, hv, zmod2_add_self]
  have hdisj : ∀ a₁ b₁ a₂ b₂ : ZMod 2, (a₁, b₁) ≠ (a₂, b₂) → Disjoint (F a₁ b₁) (F a₂ b₂) := by
    intro a₁ b₁ a₂ b₂ hne
    refine Finset.disjoint_left.mpr fun x h1 h2 => hne ?_
    rw [hmem] at h1 h2
    have ha : a₁ = a₂ := by
      have h : a₁ + 1 = a₂ + 1 := h1.1.symm.trans h2.1
      calc a₁ = (a₁ + 1) + 1 := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = (a₂ + 1) + 1 := by rw [h]
        _ = a₂ := by rw [add_assoc, zmod2_add_self, add_zero]
    have hb : b₁ = b₂ := by
      have h : b₁ + 1 = b₂ + 1 := h1.2.symm.trans h2.2
      calc b₁ = (b₁ + 1) + 1 := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = (b₂ + 1) + 1 := by rw [h]
        _ = b₂ := by rw [add_assoc, zmod2_add_self, add_zero]
    exact Prod.ext ha hb
  have hsum_le : (F 0 0).card + (F 0 1).card + (F 1 0).card + (F 1 1).card ≤ 2 ^ d := by
    have hd1 : Disjoint (F 0 0) (F 0 1) := hdisj 0 0 0 1 (by decide)
    have hd2 : Disjoint (F 0 0 ∪ F 0 1) (F 1 0) :=
      Finset.disjoint_union_left.mpr ⟨hdisj 0 0 1 0 (by decide), hdisj 0 1 1 0 (by decide)⟩
    have hd3 : Disjoint ((F 0 0 ∪ F 0 1) ∪ F 1 0) (F 1 1) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hdisj 0 0 1 1 (by decide), hdisj 0 1 1 1 (by decide)⟩,
          hdisj 1 0 1 1 (by decide)⟩
    have hcard := Finset.card_le_univ (((F 0 0 ∪ F 0 1) ∪ F 1 0) ∪ F 1 1)
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1, card_fin_fun_zmod2] at hcard
    exact hcard
  by_contra hall
  push Not at hall
  have h00 : 2 ^ d < 4 * (F 0 0).card := hall 0 0
  have h01 : 2 ^ d < 4 * (F 0 1).card := hall 0 1
  have h10 : 2 ^ d < 4 * (F 1 0).card := hall 1 0
  have h11 : 2 ^ d < 4 * (F 1 1).card := hall 1 1
  omega

/-- Helper: any affine combination of wires of `P` restricted to `V` lies in the span of wire
classes modulo `degLeSubmodule V d`. -/
lemma affine_wire_comb_mem_degQuot_span {N m d : ℕ} (P : MCProgram N m)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2))
    (c : ZMod 2) (coeff : Fin (N + m) → ZMod 2) :
    Submodule.Quotient.mk (p := degLeSubmodule V d)
        (fun x : V => c + ∑ j : Fin (N + m), coeff j * P.wireZ2 j x.1) ∈
      Submodule.span (ZMod 2)
        (Set.range fun i : Fin (N + m) =>
          Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i x.1)) := by
  have hsplit : (fun x : V => c + ∑ j : Fin (N + m), coeff j * P.wireZ2 j x.1) =
      (fun _ : V => c) + ∑ j : Fin (N + m), coeff j • (fun x : V => P.wireZ2 j x.1) := by
    funext x; simp [Finset.sum_apply, smul_eq_mul]
  rw [hsplit, Submodule.Quotient.mk_add]
  have hc0 : Submodule.Quotient.mk (p := degLeSubmodule V d) (fun _ : V => c) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (isDegLe_const d c)
  rw [hc0, zero_add]
  change (degLeSubmodule V d).mkQ (∑ j : Fin (N + m), coeff j • (fun x : V => P.wireZ2 j x.1)) ∈ _
  rw [map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Pointwise-lambda form of `isDegLe_add` (syntactically matches `fun x => f x + g x` with zero unfolding). -/
lemma isDegLe_add_fun {E : Type*} [AddCommGroup E] {d : ℕ} {f g : E → ZMod 2}
    (hf : IsDegLe d f) (hg : IsDegLe d g) : IsDegLe d (fun x => f x + g x) :=
  fun dirs x => by
    have h := congrFun (f2DerivIter_add dirs f g) x
    change f2DerivIter dirs (fun z => f z + g z) x = f2DerivIter dirs f x + f2DerivIter dirs g x at h
    rw [h, hf dirs x, hg dirs x, add_zero]

/-- General affine combination of `IsDegLe d` functions on any `AddCommGroup E`. -/
lemma isDegLe_affine_comb {E : Type*} [AddCommGroup E] {d k : ℕ}
    (c : ZMod 2) (mask : Fin k → ZMod 2) (F : Fin k → E → ZMod 2)
    (hdeg : ∀ j : Fin k, IsDegLe d (F j)) :
    IsDegLe d (fun x : E => c + ∑ j : Fin k, mask j * F j x) :=
  isDegLe_add_fun (isDegLe_const d c)
    (isDegLe_sum Finset.univ (fun j x => mask j * F j x)
      fun j _ => isDegLe_smul (mask j) (hdeg j))

/-- Helper: any affine combination of wires of `P` restricted to `V` is `IsDegLe d` if all
participating wires are `IsDegLe d` on `V`. -/
lemma isDegLe_affine_wire_comb {N m d : ℕ} (P : MCProgram N m)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2))
    (c : ZMod 2) (k : ℕ) (hk : k ≤ N + m) (mask : Fin k → ZMod 2)
    (hdeg : ∀ j : Fin k, IsDegLe d (fun x : V => P.wireZ2 ⟨j.1, by omega⟩ x.1)) :
    IsDegLe d (fun x : V => c + ∑ j : Fin k, mask j * P.wireZ2 ⟨j.1, by omega⟩ x.1) :=
  isDegLe_affine_comb (E := V) c mask (fun j x => P.wireZ2 ⟨j.1, by omega⟩ x.1) hdeg

/-- Fast restriction of `IsDegLe d` to a smaller submodule `V₁ ≤ V` without higher-order unification. -/
private lemma isDegLe_restrict_le {N d : ℕ} {V₁ V : Submodule (ZMod 2) (Fin N → ZMod 2)} (hle : V₁ ≤ V)
    (g : (Fin N → ZMod 2) → ZMod 2) (hg : IsDegLe d (fun x : V => g x.1)) :
    IsDegLe d (fun x : V₁ => g x.1) := fun dirs x => by
  have h := f2DerivIter_comp_linear (Submodule.inclusion hle) dirs (fun y : V => g y.1) x
  change f2DerivIter dirs (fun z : V₁ => g (Submodule.inclusion hle z).1) x = 0
  rw [h]; exact hg _ _

/-- **Single-Gate Non-Erasure Dichotomy on a Subspace `V`:**
Given `P : MCProgram N m` whose wires are all `IsDegLe 3` on `V`, and any gate `g : Fin m` with
operands `u, v` (`wireZ2 (N + g) = u * v`):
- **Either** there exists a single-cut subspace `V₁ ≤ V` (`finrank V - finrank V₁ ≤ 1`) strictly
  dropping `degQuotDimOn P 2` (`degQuotDimOn P 2 V₁ + 1 ≤ degQuotDimOn P 2 V`),
- **Or** some fiber `(u + a) * (v + b)` has `polarForm` separable rank `≤ 3150` on `V`. -/
private lemma gate_fiber_dichotomy_on_subspace {N m : ℕ} (P : MCProgram N m)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hdeg3 : ∀ i : Fin (N + m), IsDegLe 3 (fun x : V => P.wireZ2 i x.1))
    (g : Fin m) (L₁ L₂ : MCAffine (N + g.1))
    (hgate : ∀ x : Fin N → ZMod 2,
      P.wireZ2 ⟨N + g.1, by omega⟩ x =
        (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
        (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) :
    (∃ V₁ : Submodule (ZMod 2) (Fin N → ZMod 2), V₁ ≤ V ∧
      finrank (ZMod 2) V - finrank (ZMod 2) V₁ ≤ 1 ∧
      degQuotDimOn P 2 V₁ + 1 ≤ degQuotDimOn P 2 V) ∨
    (∃ (a b : ZMod 2) (G H : Fin 3150 → V → ZMod 2),
      ∀ x y : V,
        polarForm (fun z : V =>
          ((boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + a) *
          ((boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + b)) x y =
        ∑ r : Fin 3150, G r x * H r y) := by
  classical
  let u : V → ZMod 2 := fun z =>
    boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
  let v : V → ZMod 2 := fun z =>
    boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
  set d := finrank (ZMod 2) V
  let eV : V ≃ₗ[ZMod 2] (Fin d → ZMod 2) := (Module.finBasis (ZMod 2) V).equivFun
  let u' : (Fin d → ZMod 2) → ZMod 2 := fun t => u (eV.symm t)
  let v' : (Fin d → ZMod 2) → ZMod 2 := fun t => v (eV.symm t)
  obtain ⟨a, b, hwt⟩ := exists_quarter_weight_fiber u' v'
  let f : V → ZMod 2 := fun z => (u z + a) * (v z + b)
  let f' : (Fin d → ZMod 2) → ZMod 2 := fun t => (u' t + a) * (v' t + b)
  have hf_eq_f' : ∀ z : V, f z = f' (eV z) := fun z => by
    change (u z + a) * (v z + b) = (u (eV.symm (eV z)) + a) * (v (eV.symm (eV z)) + b)
    rw [eV.symm_apply_apply]
  have hf_expand : ∀ z : V, f z = P.wireZ2 ⟨N + g.1, by omega⟩ z.1 + b * u z + a * v z + a * b := fun z => by
    change (u z + a) * (v z + b) = _
    rw [hgate z.1]; change (u z + a) * (v z + b) = u z * v z + b * u z + a * v z + a * b; ring
  have hu_deg3 : IsDegLe 3 u :=
    isDegLe_affine_wire_comb P V (boolToZ2 L₁.const) (N + g.1) (by omega)
      (fun j => boolToZ2 (L₁.mask j)) (fun j => hdeg3 ⟨j.1, by omega⟩)
  have hv_deg3 : IsDegLe 3 v :=
    isDegLe_affine_wire_comb P V (boolToZ2 L₂.const) (N + g.1) (by omega)
      (fun j => boolToZ2 (L₂.mask j)) (fun j => hdeg3 ⟨j.1, by omega⟩)
  have hf_deg3 : IsDegLe 3 f := by
    have hfn : f = fun z : V => P.wireZ2 ⟨N + g.1, by omega⟩ z.1 + b * u z + a * v z + a * b :=
      funext hf_expand
    rw [hfn]
    exact isDegLe_add_fun (isDegLe_add_fun (isDegLe_add_fun (hdeg3 ⟨N + g.1, by omega⟩)
      (isDegLe_smul b hu_deg3)) (isDegLe_smul a hv_deg3)) (isDegLe_const 3 (a * b))
  have hf'_deg3 : IsDegLe 3 f' := fun dirs x => by
    have h := f2DerivIter_comp_linear eV.symm.toLinearMap dirs f x
    change f2DerivIter dirs f' x = f2DerivIter (fun i => eV.symm (dirs i)) f (eV.symm x) at h
    rw [h]; exact hf_deg3 _ _
  -- First check if `f'` is ALREADY `IsDegLe 2`: if so, `light_deg2_polarForm_rank_le_two` gives rank ≤ 2 ≤ 3150!
  by_cases hf2 : IsDegLe 2 f'
  · right
    obtain ⟨G2, H2, hGH2⟩ := light_deg2_polarForm_rank_le_two hf2 hwt
    let G : Fin 3150 → V → ZMod 2 := fun r z => if h : r.1 < 2 then G2 ⟨r.1, h⟩ (eV z) else 0
    let H : Fin 3150 → V → ZMod 2 := fun r z => if h : r.1 < 2 then H2 ⟨r.1, h⟩ (eV z) else 0
    refine ⟨a, b, G, H, fun x y => ?_⟩
    have hpf : polarForm f x y = polarForm f' (eV x) (eV y) := by
      simp only [polarForm, hf_eq_f', map_add, map_zero]
    change polarForm f x y = _
    rw [hpf, hGH2 (eV x) (eV y)]
    symm
    calc ∑ r : Fin 3150, G r x * H r y
        = ∑ r ∈ Finset.univ.filter (fun r : Fin 3150 => r.1 < 2), G r x * H r y := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          dsimp only [G, H]; simp only [hr, ↓reduceDIte, zero_mul]
      _ = ∑ j : Fin 2, G2 j (eV x) * H2 j (eV y) := by
          refine Finset.sum_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro r₁ _ r₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
          · intro r hr; have hlt : r.1 < 2 := (Finset.mem_filter.mp hr).2; dsimp only [G, H]; simp only [hlt, ↓reduceDIte]
  · -- `¬ IsDegLe 2 f'`: invoke `rm3_quarter_weight_dichotomy`!
    rcases rm3_quarter_weight_dichotomy hf'_deg3 hwt with ⟨L', hL'⟩ | ⟨G', H', hGH'⟩
    · left
      let L_V : V →ₗ[ZMod 2] ZMod 2 := L'.comp eV.toLinearMap
      let V₁ : Submodule (ZMod 2) (Fin N → ZMod 2) := (LinearMap.ker L_V).map V.subtype
      have hle : V₁ ≤ V := by rintro _ ⟨z, _, rfl⟩; exact z.2
      have hcodim1 : finrank (ZMod 2) V - finrank (ZMod 2) V₁ ≤ 1 := by
        have hdim_eq : finrank (ZMod 2) V₁ = finrank (ZMod 2) (LinearMap.ker L_V) :=
          Submodule.finrank_map_subtype_eq V (LinearMap.ker L_V)
        have hrn := LinearMap.finrank_range_add_finrank_ker L_V
        have hrg_le : finrank (ZMod 2) (LinearMap.range L_V) ≤ 1 := by
          have := Submodule.finrank_le (LinearMap.range L_V)
          rwa [Module.finrank_self] at this
        omega
      have hf_not2 : ¬ IsDegLe 2 f := fun h2 => hf2 fun dirs x => by
        have h := f2DerivIter_comp_linear eV.symm.toLinearMap dirs f x
        change f2DerivIter dirs f' x = f2DerivIter (fun i => eV.symm (dirs i)) f (eV.symm x) at h
        rw [h]; exact h2 _ _
      have hf_on_V1 : IsDegLe 2 (fun x : V₁ => f (Submodule.inclusion hle x)) := by
        let φ : V₁ →ₗ[ZMod 2] LinearMap.ker L' :=
          { toFun := fun x => ⟨eV (Submodule.inclusion hle x), by
              rcases x.2 with ⟨z, hz, hzx⟩
              have hzeq : Submodule.inclusion hle x = z := Subtype.ext hzx.symm
              rw [hzeq]; exact hz⟩
            map_add' := fun _ _ => Subtype.ext (by simp [map_add])
            map_smul' := fun _ _ => Subtype.ext (by simp [map_smul]) }
        intro dirs x
        have hfun : (fun z : V₁ => f (Submodule.inclusion hle z)) =
            fun z => (fun y : LinearMap.ker L' => f' y.1) (φ z) := by
          funext z; exact hf_eq_f' (Submodule.inclusion hle z)
        rw [hfun, f2DerivIter_comp_linear φ dirs (fun y : LinearMap.ker L' => f' y.1) x]
        exact hL' _ _
      -- Show `f` is an affine combination of wires of `P`, hence in `span{wireZ2 i|_V}` mod `degLeSubmodule V 2`!
      have hf_mem : Submodule.Quotient.mk (p := degLeSubmodule V 2) f ∈
          Submodule.span (ZMod 2)
            (Set.range fun i : Fin (N + m) =>
              Submodule.Quotient.mk (p := degLeSubmodule V 2) (fun x : V => P.wireZ2 i x.1)) := by
        let c0 : ZMod 2 := b * boolToZ2 L₁.const + a * boolToZ2 L₂.const + a * b
        let coeff : Fin (N + m) → ZMod 2 := fun i =>
          (if i.1 = N + g.1 then (1 : ZMod 2) else 0) +
          (if h : i.1 < N + g.1 then b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0)
        have hcomb : f = fun z : V => c0 + ∑ i : Fin (N + m), coeff i * P.wireZ2 i z.1 := by
          funext z
          rw [hf_expand z]
          have hsum_split : ∑ i : Fin (N + m), coeff i * P.wireZ2 i z.1 =
              P.wireZ2 ⟨N + g.1, by omega⟩ z.1 +
              (b * ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 +
               a * ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := by
            have h1 : ∑ i : Fin (N + m), coeff i * P.wireZ2 i z.1 =
                (∑ i : Fin (N + m), (if i.1 = N + g.1 then (1 : ZMod 2) else 0) * P.wireZ2 i z.1) +
                (∑ i : Fin (N + m), (if h : i.1 < N + g.1 then
                  b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by simp only [coeff]; ring
            rw [h1]
            have hleft : ∑ i : Fin (N + m), (if i.1 = N + g.1 then (1 : ZMod 2) else 0) * P.wireZ2 i z.1 =
                P.wireZ2 ⟨N + g.1, by omega⟩ z.1 := by
              have heq : ∀ i : Fin (N + m), (if i.1 = N + g.1 then (1 : ZMod 2) else 0) * P.wireZ2 i z.1 =
                  if i = ⟨N + g.1, by omega⟩ then P.wireZ2 i z.1 else 0 := fun i => by
                by_cases hi : i = ⟨N + g.1, by omega⟩
                · subst hi; simp
                · have hne : i.1 ≠ N + g.1 := fun h => hi (Fin.ext h)
                  simp [hi, hne]
              simp_rw [heq]; simp
            have hright : ∑ i : Fin (N + m), (if h : i.1 < N + g.1 then
                  b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1 =
                b * ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 +
                a * ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 := by
              calc ∑ i : Fin (N + m), (if h : i.1 < N + g.1 then
                      b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1
                  = ∑ i ∈ Finset.univ.filter (fun i : Fin (N + m) => i.1 < N + g.1),
                      (if h : i.1 < N + g.1 then
                        b * boolToZ2 (L₁.mask ⟨i.1, h⟩) + a * boolToZ2 (L₂.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1 := by
                    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                    simp [hi]
                _ = ∑ j : Fin (N + g.1),
                      (b * boolToZ2 (L₁.mask j) + a * boolToZ2 (L₂.mask j)) * P.wireZ2 ⟨j.1, by omega⟩ z.1 := by
                    refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
                    · intro _ _; exact Finset.mem_univ _
                    · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                    · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
                    · intro i hi; have hlt : i.1 < N + g.1 := (Finset.mem_filter.mp hi).2; simp [hlt]
                _ = b * ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 +
                    a * ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 := by
                    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun j _ => by ring
            rw [hleft, hright]
          rw [hsum_split]
          dsimp only [c0, u, v]; ring
        rw [hcomb]
        exact affine_wire_comb_mem_degQuot_span P V c0 coeff
      have hdrop := degQuotDimOn_strict_drop_span P 2 hle f hf_mem hf_not2 hf_on_V1
      exact ⟨V₁, hle, hcodim1, hdrop⟩
    · right
      refine ⟨a, b, fun r z => G' r (eV z), fun r z => H' r (eV z), fun x y => ?_⟩
      have hpf : polarForm f x y = polarForm f' (eV x) (eV y) := by
        simp only [polarForm, hf_eq_f', map_add, map_zero]
      change polarForm f x y = _
      rw [hpf, hGH' (eV x) (eV y)]

/-- **`[KEY PEELING THEOREM — NON-ERASURE 1-CUT PEELING FOR DEGREE-3 CIRCUITS]`:**
On ANY subspace `V ≤ 𝔽₂^N` where every wire of `P : MCProgram N m` has `IsDegLe 3`, there exist
a subspace `W ≤ V` with `finrank V - finrank W ≤ degQuotDimOn P 2 V` (at most **1 cut per cubic
quotient dimension**, beating the sharp `2`-cut erasure wall!) and `3150 * m` separable factors
`G, H : Fin (3150 * m) → W → ZMod 2` spanning the `polarForm` of EVERY wire of `P` on `W`. -/
theorem deg3_non_erasure_one_cut_peeling {N m : ℕ} (P : MCProgram N m) :
    ∀ (k : ℕ) (V : Submodule (ZMod 2) (Fin N → ZMod 2)),
      degQuotDimOn P 2 V = k →
      (∀ i : Fin (N + m), IsDegLe 3 (fun x : V => P.wireZ2 i x.1)) →
      ∃ (W : Submodule (ZMod 2) (Fin N → ZMod 2)), W ≤ V ∧
        finrank (ZMod 2) V - finrank (ZMod 2) W ≤ k ∧
        ∃ (G H : Fin (3150 * m) → W → ZMod 2),
          ∀ w : Fin (N + m), ∃ coeff : Fin (3150 * m) → ZMod 2,
            ∀ x y : W, polarForm (fun z : W => P.wireZ2 w z.1) x y =
              ∑ r : Fin (3150 * m), coeff r * (G r x * H r y) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro V hk hdeg3
      by_cases hcut : ∃ V₁ : Submodule (ZMod 2) (Fin N → ZMod 2), V₁ ≤ V ∧
          finrank (ZMod 2) V - finrank (ZMod 2) V₁ ≤ 1 ∧
          degQuotDimOn P 2 V₁ + 1 ≤ degQuotDimOn P 2 V
      · obtain ⟨V₁, hle1, hcodim1, hdrop⟩ := hcut
        have hdeg3_V1 : ∀ i : Fin (N + m), IsDegLe 3 (fun x : V₁ => P.wireZ2 i x.1) := fun i =>
          isDegLe_restrict_le hle1 (P.wireZ2 i) (hdeg3 i)
        obtain ⟨W, hleW, hcodimW, G, H, hspan⟩ :=
          ih (degQuotDimOn P 2 V₁) (by omega) V₁ rfl hdeg3_V1
        have hle_tot : W ≤ V := le_trans hleW hle1
        have hV1_le : finrank (ZMod 2) V₁ ≤ finrank (ZMod 2) V := Submodule.finrank_mono hle1
        have hW_le : finrank (ZMod 2) W ≤ finrank (ZMod 2) V₁ := Submodule.finrank_mono hleW
        exact ⟨W, hle_tot, by omega, G, H, hspan⟩
      · -- No gate triggers a 1-cut: EVERY gate `g : Fin m` has a fiber of `polarForm` rank `≤ 3150` on `V`!
        have hgate_data : ∀ g : Fin m,
            ∃ (L₁ L₂ : MCAffine (N + g.1)) (a b : ZMod 2) (G_g H_g : Fin 3150 → V → ZMod 2),
              (∀ x : Fin N → ZMod 2,
                P.wireZ2 ⟨N + g.1, by omega⟩ x =
                  (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
                  (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
              (∀ x y : V,
                polarForm (fun z : V =>
                  ((boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + a) *
                  ((boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + b)) x y =
                ∑ r : Fin 3150, G_g r x * H_g r y) := by
          intro g
          obtain ⟨L₁, L₂, hgate⟩ := mcProgram_gate_wire_eq_mul P g.1 g.isLt
          rcases gate_fiber_dichotomy_on_subspace P V hdeg3 g L₁ L₂ hgate with hc | hsep
          · exact absurd hc hcut
          · obtain ⟨a, b, G_g, H_g, hpf⟩ := hsep
            exact ⟨L₁, L₂, a, b, G_g, H_g, hgate, hpf⟩
        choose L₁ L₂ a b Gg Hg hgate hpf using hgate_data
        -- Pack `(Gg, Hg)` across `g : Fin m` into `G, H : Fin (3150 * m) → V → ZMod 2` via `finProdFinEquiv`!
        let eIdx : Fin 3150 × Fin m ≃ Fin (3150 * m) := finProdFinEquiv
        let G : Fin (3150 * m) → V → ZMod 2 := fun r => Gg (eIdx.symm r).2 (eIdx.symm r).1
        let H : Fin (3150 * m) → V → ZMod 2 := fun r => Hg (eIdx.symm r).2 (eIdx.symm r).1
        refine ⟨V, le_refl V, by omega, G, H, ?_⟩
        -- Strong induction on wire index `idx < N + m`!
        have hwire_span : ∀ idx : ℕ, (hidx : idx < N + m) →
            ∃ coeff : Fin (3150 * m) → ZMod 2,
              ∀ x y : V, polarForm (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1) x y =
                ∑ r : Fin (3150 * m), coeff r * (G r x * H r y) := by
          intro idx
          induction idx using Nat.strong_induction_on with
          | ind idx ih_w =>
              intro hidx
              by_cases hin : idx < N
              · -- Input wire: linear, so `polarForm = 0`!
                refine ⟨fun _ => 0, fun x y => ?_⟩
                have hlin : (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1) =
                    fun z => (coordLin ⟨idx, hin⟩).comp V.subtype z := by
                  funext z; exact mcProgram_input_wire_eq P ⟨idx, hin⟩ z.1
                rw [hlin, polarForm_linear]; simp
              · -- Gate wire `idx = N + g`!
                let g : Fin m := ⟨idx - N, by omega⟩
                have hg_eq : N + g.1 = idx := by dsimp only [g]; omega
                have hprev : ∀ j : Fin (N + g.1), ∃ c : Fin (3150 * m) → ZMod 2,
                    ∀ x y : V, polarForm (fun z : V => P.wireZ2 ⟨j.1, by omega⟩ z.1) x y =
                      ∑ r : Fin (3150 * m), c r * (G r x * H r y) := fun j =>
                  ih_w j.1 (by omega) (by omega)
                choose cprev hcprev using hprev
                let c_u : Fin (3150 * m) → ZMod 2 := fun r =>
                  ∑ j : Fin (N + g.1), boolToZ2 ((L₁ g).mask j) * cprev j r
                let c_v : Fin (3150 * m) → ZMod 2 := fun r =>
                  ∑ j : Fin (N + g.1), boolToZ2 ((L₂ g).mask j) * cprev j r
                let c_f : Fin (3150 * m) → ZMod 2 := fun r =>
                  if (eIdx.symm r).2 = g then 1 else 0
                let coeff : Fin (3150 * m) → ZMod 2 := fun r =>
                  c_f r + b g * c_u r + a g * c_v r
                refine ⟨coeff, fun x y => ?_⟩
                let u_g : V → ZMod 2 := fun z =>
                  boolToZ2 (L₁ g).const + ∑ j : Fin (N + g.1), boolToZ2 ((L₁ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
                let v_g : V → ZMod 2 := fun z =>
                  boolToZ2 (L₂ g).const + ∑ j : Fin (N + g.1), boolToZ2 ((L₂ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
                let f_g : V → ZMod 2 := fun z => (u_g z + a g) * (v_g z + b g)
                have hpf_u : polarForm u_g x y = ∑ r : Fin (3150 * m), c_u r * (G r x * H r y) := by
                  have hsp : u_g = (fun _ : V => boolToZ2 (L₁ g).const) +
                      (fun z : V => ∑ j : Fin (N + g.1), boolToZ2 ((L₁ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := rfl
                  rw [hsp, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
                  calc ∑ j : Fin (N + g.1),
                          polarForm (fun z : V => boolToZ2 ((L₁ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) x y
                      = ∑ j : Fin (N + g.1),
                          boolToZ2 ((L₁ g).mask j) * ∑ r : Fin (3150 * m), cprev j r * (G r x * H r y) :=
                        Finset.sum_congr rfl fun j _ => by rw [polarForm_smul_fn, hcprev j x y]
                    _ = ∑ r : Fin (3150 * m), c_u r * (G r x * H r y) := by
                        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl fun r _ => ?_
                        dsimp only [c_u]; rw [Finset.sum_mul]
                        refine Finset.sum_congr rfl fun j _ => by ring
                have hpf_v : polarForm v_g x y = ∑ r : Fin (3150 * m), c_v r * (G r x * H r y) := by
                  have hsp : v_g = (fun _ : V => boolToZ2 (L₂ g).const) +
                      (fun z : V => ∑ j : Fin (N + g.1), boolToZ2 ((L₂ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := rfl
                  rw [hsp, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
                  calc ∑ j : Fin (N + g.1),
                          polarForm (fun z : V => boolToZ2 ((L₂ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) x y
                      = ∑ j : Fin (N + g.1),
                          boolToZ2 ((L₂ g).mask j) * ∑ r : Fin (3150 * m), cprev j r * (G r x * H r y) :=
                        Finset.sum_congr rfl fun j _ => by rw [polarForm_smul_fn, hcprev j x y]
                    _ = ∑ r : Fin (3150 * m), c_v r * (G r x * H r y) := by
                        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl fun r _ => ?_
                        dsimp only [c_v]; rw [Finset.sum_mul]
                        refine Finset.sum_congr rfl fun j _ => by ring
                have hpf_f : polarForm f_g x y = ∑ r : Fin (3150 * m), c_f r * (G r x * H r y) := by
                  rw [hpf g x y, ← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
                  symm
                  calc ∑ q : Fin 3150, ∑ g' : Fin m,
                          c_f (eIdx (q, g')) * (G (eIdx (q, g')) x * H (eIdx (q, g')) y)
                      = ∑ q : Fin 3150, ∑ g' : Fin m,
                          (if g' = g then (1 : ZMod 2) else 0) * (Gg g' q x * Hg g' q y) := by
                        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun g' _ => ?_
                        simp [c_f, G, H]
                    _ = ∑ q : Fin 3150, Gg g q x * Hg g q y := by
                        refine Finset.sum_congr rfl fun q _ => ?_
                        have : ∀ g' : Fin m, (if g' = g then (1 : ZMod 2) else 0) * (Gg g' q x * Hg g' q y) =
                            if g' = g then Gg g' q x * Hg g' q y else 0 := fun g' => by split_ifs <;> simp
                        simp_rw [this]; simp
                have hw_eq : (fun z : V => P.wireZ2 ⟨idx, hidx⟩ z.1) =
                    fun z : V => f_g z + b g * u_g z + a g * v_g z + a g * b g := by
                  funext z
                  have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g.1, by omega⟩ := Fin.ext hg_eq.symm
                  rw [hidx_eq, hgate g z.1]
                  dsimp only [f_g, u_g, v_g]
                  have hmul : (u_g z + a g) * (v_g z + b g) =
                      u_g z * v_g z + b g * u_g z + a g * v_g z + a g * b g := by ring
                  rw [hmul]
                  calc u_g z * v_g z
                      = u_g z * v_g z + (b g * u_g z + b g * u_g z) + (a g * v_g z + a g * v_g z) +
                        (a g * b g + a g * b g) := by simp [zmod2_add_self]
                    _ = u_g z * v_g z + b g * u_g z + a g * v_g z + a g * b g + b g * u_g z + a g * v_g z + a g * b g := by ring
                rw [hw_eq]
                have hsp1 : (fun z : V => f_g z + b g * u_g z + a g * v_g z + a g * b g) =
                    ((f_g + fun z => b g * u_g z) + fun z => a g * v_g z) + fun _ => a g * b g := rfl
                rw [hsp1, polarForm_add_fn, polarForm_const, add_zero, polarForm_add_fn, polarForm_add_fn,
                  polarForm_smul_fn, polarForm_smul_fn, hpf_f, hpf_u, hpf_v]
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun r _ => by dsimp only [coeff]; ring
        exact fun w => hwire_span w.1 w.2

/-- **`[MAIN BREAKTHROUGH THEOREM — SHATTERING TRACK 19'S liminf t / n² = 1/2 BARRIER]`:**
For **EVERY** `n : ℕ` and **EVERY** arbitrary-depth degree-3 multiplicative-complexity circuit
`C : MCCircuit (n * n + n * n) (n * n)` computing `f2MM n` over `𝔽₂`:
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{\mathrm{cubicSpanDim}(C)} \rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C). $$
No factor-of-2 penalty on `cubicSpanDim`: the extraction stays strictly positive all the way to
`cubicSpanDim C < n²` (instead of hitting Track 19's `n² / 2` wall)! -/
theorem track23_deg3_mc_f2mm_beyond_half {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hdeg3 : IsDegLeProgram 3 C.program) :
    f2MMTensorRank (n - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize := by
  have hdeg3_top : ∀ i : Fin (n * n + n * n + C.mcSize),
      IsDegLe 3 (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) => C.program.wireZ2 i x.1) :=
    fun i => isDegLe_comp_linear (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)).subtype (hdeg3 i)
  obtain ⟨W, _, hcodimW, G, H, hspan⟩ :=
    deg3_non_erasure_one_cut_peeling C.program (cubicSpanDim C.program) ⊤ rfl hdeg3_top
  rw [finrank_top, Module.finrank_fin_fun] at hcodimW
  exact separable_polarForm_span_tensor_rank_le C hcomp W hcodimW G H hspan

/-- **`[LINEAR-SCALE COROLLARY — ANY RATIO num / den < 1]`:**
For ANY `num < den` (e.g. `num = 99, den = 100`, arbitrarily close to `1`!), if a degree-3
`MCCircuit C` computes `f2MM n` with `den * cubicSpanDim C.program ≤ num * (n * n)`, then:
1. `((den - num) * n) / (2 * den) ≤ n - Nat.sqrt (cubicSpanDim C.program)`, AND
2. `f2MMTensorRank (n - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize`. -/
theorem track23_deg3_mc_f2mm_linear_scale {n num den : ℕ}
    (hnum : num < den)
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hdeg3 : IsDegLeProgram 3 C.program)
    (hbound : den * cubicSpanDim C.program ≤ num * (n * n)) :
    ((den - num) * n) / (2 * den) ≤ n - Nat.sqrt (cubicSpanDim C.program) ∧
    f2MMTensorRank (n - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize :=
  ⟨sub_sqrt_ge_half_gap (by omega) hnum hbound, track23_deg3_mc_f2mm_beyond_half C hcomp hdeg3⟩

end Degree3BeyondHalf

/-!
## Section 7: Unbounded-Degree `IsAffineSteppedAbove 3`, Factor-2 `IsAffineSteppedAbove 2`,
## and Front B Bounded-Rank Degree-4 (`d₂ + r · d₃`)

We extend the Section 6 breakthrough far beyond degree 3:
1. `track23_affine_stepped_above3_beyond_half`: For EVERY unbounded-degree circuit satisfying
   `IsAffineSteppedAbove 3` (each wire exceeding degree 3 admits an equivalent factorization through
   earlier wires with at least one affine factor), we peel all `> 3` gates in `≤ 1` cut per `d₂`-drop
   and compose with `deg3_non_erasure_one_cut_peeling` to get
   `f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize` (breaking `1/2 → 1`
   with ZERO extra penalty from degree-`> 3` wires!).
2. `track23_affine_stepped_above2_sharp`: For EVERY arbitrary-depth `IsAffineSteppedAbove 2` circuit
   (each wire exceeding degree 2 admits an equivalent factorization through earlier wires with an
   affine factor), peeling to `IsDegLe 2` + four-fiber `light_deg2_polarForm_rank_le_two` yields the
   factor-`2` tensor-rank upper bound:
   `f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 2 * C.mcSize`
   (matching Track 19's degree-2 rank multiplier `2`; this is a factor-`2` upper bound, not an
   optimality claim for the constant `2` in `MM` circuits).
3. `track23_bounded_rank_deg4_beyond_track12`: For EVERY unbounded-degree circuit satisfying
   `IsRankBoundedAbove3 r` (each wire exceeding degree 3 admits an equivalent factorization through
   earlier wires with a quadratic factor of symplectic half-rank `≤ r`),
   we prove via a self-contained isotropic-subspace induction (`alternating_exists_isotropic_codim_le`)
   and the two-level potential `Φ = d₂ + r · d₃`:
   `f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + r * degQuotDim C.program 3)) ≤ 3150 * C.mcSize`,
   strictly improving Track 12's codimension budget `2 * d₂ + (r - 1) * d₃` for `r ≥ 1` and `d₃ < d₂`
   (at rank multiplier `3150` vs `2`, saving a full factor of 2 on all degree-3 quotient wires and
   breaking `1/2 → 1` whenever `r * d₃ = o(n²)` — in particular for fixed `r` and `d₃ = o(n²)`!).
-/

section UnboundedDegreeAndDeg4

open Module

/-- **Isotropic Subspace Existence (Pure Induction on `r`):**
Any alternating bilinear form `B : E →ₗ E →ₗ 𝔽₂` of rank `≤ 2 * r` vanishes identically on a
subspace `I ≤ E` of codimension `≤ r`. -/
theorem alternating_exists_isotropic_codim_le :
    ∀ (r : ℕ) {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
      (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (_halt : ∀ x, B x x = 0)
      (_hrk : finrank (ZMod 2) (LinearMap.range B) ≤ 2 * r),
      ∃ I : Submodule (ZMod 2) E,
        finrank (ZMod 2) E - finrank (ZMod 2) I ≤ r ∧ ∀ x ∈ I, ∀ y ∈ I, B x y = 0 := by
  intro r
  induction r with
  | zero =>
      intro E _ _ _ B _ hrk
      have hrg : LinearMap.range B = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have hB0 : B = 0 := LinearMap.range_eq_bot.mp hrg
      refine ⟨⊤, by rw [finrank_top]; omega, fun x _ y _ => by simp [hB0]⟩
  | succ r ih =>
      intro E _ _ _ B halt hrk
      by_cases hB0 : B = 0
      · refine ⟨⊤, by rw [finrank_top]; omega, fun x _ y _ => by simp [hB0]⟩
      · have hex : ∃ u v : E, B u v = 1 := by
          by_contra hall; push Not at hall
          apply hB0; exact LinearMap.ext fun u => LinearMap.ext fun v => by
            rcases zmod2_eq_zero_or_one (B u v) with h0 | h1
            · exact h0
            · exact absurd h1 (hall u v)
        obtain ⟨u, v, huv⟩ := hex
        have hsymm : ∀ x y, B x y = B y x := fun x y => by
          have h := alternating_skew B halt x y
          rw [zmod2_neg_eq] at h; exact h.symm
        have hvu : B v u = 1 := by rw [hsymm]; exact huv
        let H : Submodule (ZMod 2) E := LinearMap.ker (B u) ⊓ LinearMap.ker (B v)
        let φ : E →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
          { toFun := fun x i => if i = 0 then B u x else B v x
            map_add' := fun _ _ => by funext i; simp only [Pi.add_apply, map_add]; split_ifs <;> rfl
            map_smul' := fun _ _ => by funext i; simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl }
        have hker_φ : LinearMap.ker φ = H := by
          ext x; simp only [LinearMap.mem_ker, H, Submodule.mem_inf]
          constructor
          · intro h; exact ⟨by simpa [φ] using congrFun h 0, by simpa [φ] using congrFun h 1⟩
          · rintro ⟨h1, h2⟩; funext i; fin_cases i <;> simp [φ, h1, h2]
        have hsurj_φ : Function.Surjective φ := fun w => by
          refine ⟨w 1 • u + w 0 • v, ?_⟩
          funext i; fin_cases i
          · change B u (w 1 • u + w 0 • v) = w 0
            simp [map_add, map_smul, halt u, huv]
          · change B v (w 1 • u + w 0 • v) = w 1
            simp [map_add, map_smul, halt v, hvu]
        have hH_dim : finrank (ZMod 2) H + 2 = finrank (ZMod 2) E := by
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          rw [LinearMap.range_eq_top.mpr hsurj_φ, finrank_top, Module.finrank_fin_fun, hker_φ] at hrn
          omega
        let BH : H →ₗ[ZMod 2] H →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun x => (B x.1).comp H.subtype
            map_add' := fun _ _ => LinearMap.ext fun _ => by change B (_ + _) _ = _; simp [map_add]
            map_smul' := fun _ _ => LinearMap.ext fun _ => by change B (_ • _) _ = _; simp [map_smul] }
        have hBH_alt : ∀ x : H, BH x x = 0 := fun x => halt x.1
        have hker_le_H : LinearMap.ker B ≤ H := fun x hx => by
          have hBx : B x = 0 := hx
          refine ⟨?_, ?_⟩
          · change B u x = 0; rw [hsymm]; exact LinearMap.congr_fun hBx u
          · change B v x = 0; rw [hsymm]; exact LinearMap.congr_fun hBx v
        have hker_eq : ∀ x : H, x ∈ LinearMap.ker BH ↔ x.1 ∈ LinearMap.ker B := fun x => by
          constructor
          · intro hx
            refine LinearMap.ext fun y => ?_
            let h : E := y + B v y • u + B u y • v
            have hh_mem : h ∈ H := by
              constructor
              · change B u (y + B v y • u + B u y • v) = 0
                simp [map_add, map_smul, halt u, huv, zmod2_add_self]
              · change B v (y + B v y • u + B u y • v) = 0
                simp [map_add, map_smul, halt v, hvu, add_right_comm, zmod2_add_self]
            have hy_eq : y = h + B v y • u + B u y • v := by
              dsimp only [h]
              have h2 : ∀ z : E, z + z = 0 := fun z => by
                have := add_smul (1 : ZMod 2) (1 : ZMod 2) z
                have h11 : (1 : ZMod 2) + 1 = 0 := rfl
                rw [h11, zero_smul, one_smul] at this; exact this.symm
              calc y = y + (B v y • u + B v y • u) + (B u y • v + B u y • v) := by rw [h2, h2, add_zero, add_zero]
                _ = (y + B v y • u + B u y • v) + B v y • u + B u y • v := by abel
            change B x.1 y = 0
            rw [hy_eq, map_add, map_add, map_smul, map_smul]
            have hxu : B x.1 u = 0 := by rw [hsymm]; exact x.2.1
            have hxv : B x.1 v = 0 := by rw [hsymm]; exact x.2.2
            have hxh : B x.1 h = 0 := LinearMap.congr_fun hx ⟨h, hh_mem⟩
            rw [hxh, hxu, hxv]; simp
          · intro hx; exact LinearMap.ext fun z => LinearMap.congr_fun hx z.1
        let eKer : LinearMap.ker BH ≃ₗ[ZMod 2] LinearMap.ker B :=
          { toFun := fun x => ⟨x.1.1, (hker_eq x.1).mp x.2⟩
            invFun := fun x => ⟨⟨x.1, hker_le_H x.2⟩, (hker_eq ⟨x.1, hker_le_H x.2⟩).mpr x.2⟩
            map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have hBH_rk : finrank (ZMod 2) (LinearMap.range BH) ≤ 2 * r := by
          have hrnB := LinearMap.finrank_range_add_finrank_ker B
          have hrnBH := LinearMap.finrank_range_add_finrank_ker BH
          rw [eKer.finrank_eq] at hrnBH
          omega
        obtain ⟨I_H, hIH_codim, hIH_iso⟩ := ih BH hBH_alt hBH_rk
        let I : Submodule (ZMod 2) E := I_H.map H.subtype ⊔ Submodule.span (ZMod 2) {u}
        have hu_not_H : u ∉ H := fun huH => by
          have : B v u = 0 := huH.2
          rw [hvu] at this; exact absurd this (by decide)
        have hu_not_map : u ∉ I_H.map H.subtype := fun hmem => by
          rcases hmem with ⟨z, _, hzu⟩; exact hu_not_H (hzu ▸ z.2)
        have hu_ne0 : u ≠ 0 := fun h0 => hu_not_H (h0 ▸ H.zero_mem)
        have hinf_bot : I_H.map H.subtype ⊓ Submodule.span (ZMod 2) {u} = ⊥ := by
          rw [eq_bot_iff]; rintro x ⟨hx1, hx2⟩
          change x ∈ Submodule.span (ZMod 2) {u} at hx2
          rw [Submodule.mem_span_singleton] at hx2; rcases hx2 with ⟨c, rfl⟩
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · simp
          · simp only [one_smul] at hx1; exact absurd hx1 hu_not_map
        have hI_dim : finrank (ZMod 2) I = finrank (ZMod 2) I_H + 1 := by
          have hsup := Submodule.finrank_sup_add_finrank_inf_eq (I_H.map H.subtype) (Submodule.span (ZMod 2) {u})
          rw [hinf_bot, finrank_bot, add_zero, Submodule.finrank_map_subtype_eq,
            finrank_span_singleton hu_ne0] at hsup
          exact hsup
        refine ⟨I, by omega, fun x hx y hy => ?_⟩
        rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
        rcases Submodule.mem_sup.mp hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
        rcases hx₁ with ⟨hx1, hx1_mem, rfl⟩
        rcases hy₁ with ⟨hy1, hy1_mem, rfl⟩
        rw [Submodule.mem_span_singleton] at hx₂ hy₂
        rcases hx₂ with ⟨cx, rfl⟩
        rcases hy₂ with ⟨cy, rfl⟩
        rw [map_add B, map_smul B, LinearMap.add_apply, LinearMap.smul_apply,
          map_add, map_add, map_smul, map_smul]
        have h11 : B hx1.1 hy1.1 = 0 := hIH_iso hx1 hx1_mem hy1 hy1_mem
        have h12 : B hx1.1 u = 0 := by rw [hsymm]; exact hx1.2.1
        have h21 : B u hy1.1 = 0 := hy1.2.1
        have h22 : B u u = 0 := halt u
        change (B hx1.1 hy1.1 + cy • B hx1.1 u) + cx • (B u hy1.1 + cy • B u u) = 0
        rw [h11, h12, h21, h22]; simp

/-- A quadratic function of symplectic half-rank `≤ r` becomes constant on a subspace of
codimension `≤ r + 1`. -/
lemma hasSympHalfRankLe_const_on_codim_le {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {r : ℕ} {f : E → ZMod 2}
    (hf : HasSympHalfRankLe r f) :
    ∃ (K : Submodule (ZMod 2) E) (c : ZMod 2),
      finrank (ZMod 2) E - finrank (ZMod 2) K ≤ r + 1 ∧ ∀ x ∈ K, f x = c := by
  obtain ⟨_, B, hB, hrk⟩ := hf
  have halt : ∀ x, B x x = 0 := fun x => by rw [hB, polarForm_self]
  obtain ⟨I, hI_codim, hI_iso⟩ := alternating_exists_isotropic_codim_le r B halt hrk
  have hpf0 : ∀ x y : I, polarForm (fun z : I => f z.1) x y = 0 := fun x y => by
    change polarForm f x.1 y.1 = 0
    rw [← hB x.1 y.1]
    exact hI_iso x.1 x.2 y.1 y.2
  obtain ⟨L, c, haff⟩ := (polarForm_eq_zero_iff_affine (fun z : I => f z.1)).mp hpf0
  let K : Submodule (ZMod 2) E := (LinearMap.ker L).map I.subtype
  have hK_dim : finrank (ZMod 2) I - finrank (ZMod 2) K ≤ 1 := by
    have hdim := Submodule.finrank_map_subtype_eq I (LinearMap.ker L)
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hrg : finrank (ZMod 2) (LinearMap.range L) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range L)
      rwa [Module.finrank_self] at this
    change finrank (ZMod 2) K = finrank (ZMod 2) (LinearMap.ker L) at hdim
    omega
  have hI_le : finrank (ZMod 2) I ≤ finrank (ZMod 2) E := Submodule.finrank_le I
  have hK_le : finrank (ZMod 2) K ≤ finrank (ZMod 2) I := by
    rw [Submodule.finrank_map_subtype_eq]; exact Submodule.finrank_le _
  refine ⟨K, c, by omega, fun x hx => ?_⟩
  rcases hx with ⟨z, hz, rfl⟩
  have hz0 : L z = 0 := hz
  have h := haff z
  rw [hz0, zero_add] at h
  exact h

/-- Restriction of `HasSympHalfRankLe r` to any linear subspace `V` preserves symplectic half-rank `≤ r`. -/
lemma hasSympHalfRankLe_restrict {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {r : ℕ} {f : E → ZMod 2}
    (hf : HasSympHalfRankLe r f) (V : Submodule (ZMod 2) E) :
    HasSympHalfRankLe r (fun z : V => f z.1) := by
  obtain ⟨hf2, B, hB, hrk⟩ := hf
  let BV : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => (B x.1).comp V.subtype
      map_add' := fun _ _ => LinearMap.ext fun _ => by change B (_ + _) _ = _; simp [map_add]
      map_smul' := fun _ _ => LinearMap.ext fun _ => by change B (_ • _) _ = _; simp [map_smul] }
  refine ⟨isDegLe_comp_linear V.subtype hf2, BV, fun x y => hB x.1 y.1, ?_⟩
  -- `range BV` is a linear image of `(B.comp V.subtype).range ≤ B.range`, so `finrank (range BV) ≤ finrank (range B)`!
  let res : (E →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun φ => φ.comp V.subtype
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  have hrg_le : LinearMap.range BV ≤ (LinearMap.range B).map res := by
    rintro ψ ⟨x, rfl⟩
    exact ⟨B x.1, ⟨x.1, rfl⟩, rfl⟩
  have hmap_le : finrank (ZMod 2) ((LinearMap.range B).map res) ≤ finrank (ZMod 2) (LinearMap.range B) :=
    Submodule.finrank_map_le res (LinearMap.range B)
  exact le_trans (Submodule.finrank_mono hrg_le) (le_trans hmap_le hrk)

/-- Any affine function (`IsDegLe 1`) has `HasSympHalfRankLe 0`. -/
lemma hasSympHalfRankLe_zero_of_isDegLe_one {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {f : E → ZMod 2} (hf : IsDegLe 1 f) : HasSympHalfRankLe 0 f := by
  obtain ⟨L, c, haff⟩ := (isDegLe_one_iff_affine f).mp hf
  have hpf0 : ∀ x y, polarForm f x y = 0 := (polarForm_eq_zero_iff_affine f).mpr ⟨L, c, haff⟩
  refine ⟨isDegLe_mono (by omega) hf, 0, fun x y => (hpf0 x y).symm, ?_⟩
  rw [LinearMap.range_zero, finrank_bot]

/-- **Two-Level Potential Peeling for `IsRankBoundedAbove3 r` (Unbounded Degree!):**
Starting from any subspace `V`, peels ALL gates exceeding degree 3 down to a subspace `W ≤ V` on
which every wire of `P` has `IsDegLe 3`, paying at most `(d₂(V) - d₂(W)) + r * (d₃(V) - d₃(W))`
in codimension! -/
private lemma peel_above3_rank_bounded {N m r : ℕ} (P : MCProgram N m)
    (hr : IsRankBoundedAbove3 r P) :
    ∀ (Φ : ℕ) (V : Submodule (ZMod 2) (Fin N → ZMod 2)),
      degQuotDimOn P 2 V + r * degQuotDimOn P 3 V = Φ →
      ∃ W : Submodule (ZMod 2) (Fin N → ZMod 2), W ≤ V ∧
        finrank (ZMod 2) V - finrank (ZMod 2) W + degQuotDimOn P 2 W + r * degQuotDimOn P 3 W ≤ Φ ∧
        ∀ i : Fin (N + m), IsDegLe 3 (fun x : W => P.wireZ2 i x.1) := by
  intro Φ
  induction Φ using Nat.strong_induction_on with
  | ind Φ ih =>
      intro V hΦ
      by_cases hall : ∀ i : Fin (N + m), IsDegLe 3 (fun x : V => P.wireZ2 i x.1)
      · exact ⟨V, le_refl V, by omega, hall⟩
      · -- Pick the FIRST gate `g₀ < m` whose wire fails `IsDegLe 3` on `V`!
        have hex_g : ∃ g : ℕ, ∃ hg : g < m, ¬ IsDegLe 3 (fun x : V => P.wireZ2 ⟨N + g, by omega⟩ x.1) := by
          push Not at hall
          obtain ⟨i, hi⟩ := hall
          by_cases hin : i.1 < N
          · exfalso; apply hi
            have hlin : (fun x : V => P.wireZ2 i x.1) = fun x => (coordLin ⟨i.1, hin⟩).comp V.subtype x := by
              funext x; exact mcProgram_input_wire_eq P ⟨i.1, hin⟩ x.1
            rw [hlin]; exact isDegLe_linear 3 (by omega) _
          · exact ⟨i.1 - N, by omega, by
              have heq : (⟨N + (i.1 - N), by omega⟩ : Fin (N + m)) = i := Fin.ext (by dsimp only; omega)
              rwa [heq]⟩
        classical
        let g₀ : ℕ := Nat.find hex_g
        have hg₀_spec : ∃ hg : g₀ < m, ¬ IsDegLe 3 (fun x : V => P.wireZ2 ⟨N + g₀, by omega⟩ x.1) :=
          Nat.find_spec hex_g
        obtain ⟨hg₀, hnot3_V⟩ := hg₀_spec
        have hprev_deg3 : ∀ j : Fin (N + g₀), IsDegLe 3 (fun x : V => P.wireZ2 ⟨j.1, by omega⟩ x.1) := by
          intro j
          by_cases hjn : j.1 < N
          · have hlin : (fun x : V => P.wireZ2 ⟨j.1, by omega⟩ x.1) =
                fun x => (coordLin ⟨j.1, hjn⟩).comp V.subtype x := by
              funext x; exact mcProgram_input_wire_eq P ⟨j.1, hjn⟩ x.1
            rw [hlin]; exact isDegLe_linear 3 (by omega) _
          · by_contra hnot
            have hlt : j.1 - N < g₀ := by omega
            have hmem : ∃ hg : j.1 - N < m, ¬ IsDegLe 3 (fun x : V => P.wireZ2 ⟨N + (j.1 - N), by omega⟩ x.1) :=
              ⟨by omega, by
                have heq : (⟨N + (j.1 - N), by omega⟩ : Fin (N + m)) = ⟨j.1, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rwa [heq]⟩
            exact Nat.find_min hex_g hlt hmem
        have hnot3_glob : ¬ IsDegLe 3 (P.wireZ2 ⟨N + g₀, by omega⟩) := fun h3 =>
          hnot3_V (isDegLe_comp_linear V.subtype h3)
        obtain ⟨L₁, L₂, hgate, hsymp⟩ := hr g₀ hg₀ hnot3_glob
        -- WLOG pick the bounded-rank operand `u_op` and the other operand `v_op`!
        have hex_cut : ∃ (K : Submodule (ZMod 2) (Fin N → ZMod 2)) (c : ZMod 2) (L_other : MCAffine (N + g₀)),
            K ≤ V ∧ finrank (ZMod 2) V - finrank (ZMod 2) K ≤ r + 1 ∧
            ∀ x : K, P.wireZ2 ⟨N + g₀, by omega⟩ x.1 =
              c * (boolToZ2 L_other.const +
                ∑ j : Fin (N + g₀), boolToZ2 (L_other.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) := by
          rcases hsymp with h1 | h2
          · obtain ⟨K_V, c, hcodimK, hconst⟩ := hasSympHalfRankLe_const_on_codim_le (hasSympHalfRankLe_restrict h1 V)
            let K : Submodule (ZMod 2) (Fin N → ZMod 2) := K_V.map V.subtype
            refine ⟨K, c, L₂, by rintro _ ⟨z, _, rfl⟩; exact z.2, ?_, fun x => ?_⟩
            · rw [Submodule.finrank_map_subtype_eq]; exact hcodimK
            · rcases x.2 with ⟨z, hz, hzx⟩
              have hzx' : z.1 = x.1 := hzx
              rw [← hzx', hgate z.1, hconst z hz]
          · obtain ⟨K_V, c, hcodimK, hconst⟩ := hasSympHalfRankLe_const_on_codim_le (hasSympHalfRankLe_restrict h2 V)
            let K : Submodule (ZMod 2) (Fin N → ZMod 2) := K_V.map V.subtype
            refine ⟨K, c, L₁, by rintro _ ⟨z, _, rfl⟩; exact z.2, ?_, fun x => ?_⟩
            · rw [Submodule.finrank_map_subtype_eq]; exact hcodimK
            · rcases x.2 with ⟨z, hz, hzx⟩
              have hzx' : z.1 = x.1 := hzx
              rw [← hzx', hgate z.1, hconst z hz, mul_comm]
        obtain ⟨K, c, L_other, hleK, hcodimK, hwg_K⟩ := hex_cut
        let v_op : V → ZMod 2 := fun z =>
          boolToZ2 L_other.const + ∑ j : Fin (N + g₀), boolToZ2 (L_other.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
        have hv_deg3 : IsDegLe 3 v_op :=
          isDegLe_affine_wire_comb P V (boolToZ2 L_other.const) (N + g₀) (by omega)
            (fun j => boolToZ2 (L_other.mask j)) hprev_deg3
        -- Drop #1: `degQuotDimOn P 3 K + 1 ≤ degQuotDimOn P 3 V` via `w_{g₀}`!
        have hdrop3 : degQuotDimOn P 3 K + 1 ≤ degQuotDimOn P 3 V := by
          refine degQuotDimOn_strict_drop_span P 3 hleK
            (fun z : V => P.wireZ2 ⟨N + g₀, by omega⟩ z.1)
            (Submodule.subset_span ⟨⟨N + g₀, by omega⟩, rfl⟩) hnot3_V ?_
          have hfn : (fun x : K => P.wireZ2 ⟨N + g₀, by omega⟩ (Submodule.inclusion hleK x).1) =
              fun x : K => c * v_op (Submodule.inclusion hleK x) := funext fun x => hwg_K x
          rw [hfn]
          exact isDegLe_smul c (isDegLe_comp_linear (Submodule.inclusion hleK) hv_deg3)
        -- Drop #2: `degQuotDimOn P 2 K + 1 ≤ degQuotDimOn P 2 V` via `h := w_{g₀} + c * v_op`!
        let h_diff : V → ZMod 2 := fun z => P.wireZ2 ⟨N + g₀, by omega⟩ z.1 + c * v_op z
        have hh_not2 : ¬ IsDegLe 2 h_diff := by
          intro hh2
          apply hnot3_V
          have heq : (fun z : V => P.wireZ2 ⟨N + g₀, by omega⟩ z.1) = fun z => h_diff z + c * v_op z := by
            funext z; dsimp only [h_diff]; rw [add_assoc, zmod2_add_self, add_zero]
          rw [heq]
          exact isDegLe_add (isDegLe_mono (by omega) hh2) (isDegLe_smul c hv_deg3)
        have hh_zero_K : IsDegLe 2 (fun x : K => h_diff (Submodule.inclusion hleK x)) := by
          have h0 : (fun x : K => h_diff (Submodule.inclusion hleK x)) = fun _ => 0 := by
            funext x; dsimp only [h_diff]; change P.wireZ2 ⟨N + g₀, by omega⟩ x.1 + c * v_op (Submodule.inclusion hleK x) = 0
            rw [hwg_K x]; exact zmod2_add_self _
          rw [h0]; exact isDegLe_const 2 0
        have hh_mem2 : Submodule.Quotient.mk (p := degLeSubmodule V 2) h_diff ∈
            Submodule.span (ZMod 2)
              (Set.range fun i : Fin (N + m) =>
                Submodule.Quotient.mk (p := degLeSubmodule V 2) (fun x : V => P.wireZ2 i x.1)) := by
          let c0 : ZMod 2 := c * boolToZ2 L_other.const
          let coeff : Fin (N + m) → ZMod 2 := fun i =>
            (if i.1 = N + g₀ then (1 : ZMod 2) else 0) +
            (if h : i.1 < N + g₀ then c * boolToZ2 (L_other.mask ⟨i.1, h⟩) else 0)
          have hcomb : h_diff = fun z : V => c0 + ∑ i : Fin (N + m), coeff i * P.wireZ2 i z.1 := by
            funext z; dsimp only [h_diff, v_op, c0]
            have h1 : ∑ i : Fin (N + m), coeff i * P.wireZ2 i z.1 =
                (∑ i : Fin (N + m), (if i.1 = N + g₀ then (1 : ZMod 2) else 0) * P.wireZ2 i z.1) +
                (∑ i : Fin (N + m), (if h : i.1 < N + g₀ then c * boolToZ2 (L_other.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by simp only [coeff]; ring
            rw [h1]
            have hleft : ∑ i : Fin (N + m), (if i.1 = N + g₀ then (1 : ZMod 2) else 0) * P.wireZ2 i z.1 =
                P.wireZ2 ⟨N + g₀, by omega⟩ z.1 := by
              have heq : ∀ i : Fin (N + m), (if i.1 = N + g₀ then (1 : ZMod 2) else 0) * P.wireZ2 i z.1 =
                  if i = ⟨N + g₀, by omega⟩ then P.wireZ2 i z.1 else 0 := fun i => by
                by_cases hi : i = ⟨N + g₀, by omega⟩
                · subst hi; simp
                · have hne : i.1 ≠ N + g₀ := fun h => hi (Fin.ext h)
                  simp [hi, hne]
              simp_rw [heq]; simp
            have hright : ∑ i : Fin (N + m), (if h : i.1 < N + g₀ then c * boolToZ2 (L_other.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1 =
                c * ∑ j : Fin (N + g₀), boolToZ2 (L_other.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 := by
              calc ∑ i : Fin (N + m), (if h : i.1 < N + g₀ then c * boolToZ2 (L_other.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1
                  = ∑ i ∈ Finset.univ.filter (fun i : Fin (N + m) => i.1 < N + g₀),
                      (if h : i.1 < N + g₀ then c * boolToZ2 (L_other.mask ⟨i.1, h⟩) else 0) * P.wireZ2 i z.1 := by
                    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [hi]
                _ = ∑ j : Fin (N + g₀), (c * boolToZ2 (L_other.mask j)) * P.wireZ2 ⟨j.1, by omega⟩ z.1 := by
                    refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
                    · intro _ _; exact Finset.mem_univ _
                    · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                    · intro j _; exact ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
                    · intro i hi; have hlt : i.1 < N + g₀ := (Finset.mem_filter.mp hi).2; simp [hlt]
                _ = c * ∑ j : Fin (N + g₀), boolToZ2 (L_other.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1 := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            rw [hleft, hright]; ring
          rw [hcomb]
          exact affine_wire_comb_mem_degQuot_span P V c0 coeff
        have hdrop2 : degQuotDimOn P 2 K + 1 ≤ degQuotDimOn P 2 V :=
          degQuotDimOn_strict_drop_span P 2 hleK h_diff hh_mem2 hh_not2 hh_zero_K
        have hΦ_drop : degQuotDimOn P 2 K + r * degQuotDimOn P 3 K + (r + 1) ≤ Φ := by
          have hr_mul : r * (degQuotDimOn P 3 K + 1) ≤ r * degQuotDimOn P 3 V :=
            Nat.mul_le_mul_left r hdrop3
          have hr_eq : r * (degQuotDimOn P 3 K + 1) = r * degQuotDimOn P 3 K + r := by ring
          omega
        obtain ⟨W, hleW, hcodimW, hallW⟩ :=
          ih (degQuotDimOn P 2 K + r * degQuotDimOn P 3 K) (by omega) K rfl
        have hK_le : finrank (ZMod 2) K ≤ finrank (ZMod 2) V := Submodule.finrank_mono hleK
        have hW_le : finrank (ZMod 2) W ≤ finrank (ZMod 2) K := Submodule.finrank_mono hleW
        exact ⟨W, le_trans hleW hleK, by omega, hallW⟩

/-- **`[FRONT B BREAKTHROUGH — BOUNDED-RANK DEGREE-4 / HIGHER-DEGREE BEYOND TRACK 12]`:**
For EVERY `n, r : ℕ` and EVERY unbounded-degree circuit `C` computing `f2MM n` satisfying
`IsRankBoundedAbove3 r C.program` (every wire exceeding degree 3 admits an equivalent factorization
through earlier wires with a quadratic factor of symplectic half-rank `≤ r`):
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{d_2(C) + r \cdot d_3(C)} \rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C). $$
Strictly improves Track 12's codimension budget `2 * d₂ + (r - 1) * d₃` for `r ≥ 1` and `d₃ < d₂`
(at rank multiplier `3150` vs `2`), saving a full factor of 2 on all degree-3 quotient wires and
breaking `1/2 → 1` whenever `r * d₃ = o(n²)` (in particular for fixed `r` and `d₃ = o(n²)`). -/
theorem track23_bounded_rank_deg4_beyond_track12 {n r : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hr : IsRankBoundedAbove3 r C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + r * degQuotDim C.program 3)) ≤
      3150 * C.mcSize := by
  obtain ⟨V_mid, _, hpot, hall3⟩ :=
    peel_above3_rank_bounded C.program hr (degQuotDim C.program 2 + r * degQuotDim C.program 3) ⊤ rfl
  obtain ⟨W, hleW, hcodimW, G, H, hspan⟩ :=
    deg3_non_erasure_one_cut_peeling C.program (degQuotDimOn C.program 2 V_mid) V_mid rfl hall3
  have htop_dim : finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) =
      n * n + n * n := by rw [finrank_top, Module.finrank_fin_fun]
  have hVmid_le : finrank (ZMod 2) V_mid ≤ n * n + n * n := by
    have := Submodule.finrank_le V_mid; rwa [Module.finrank_fin_fun] at this
  have hW_le : finrank (ZMod 2) W ≤ finrank (ZMod 2) V_mid := Submodule.finrank_mono hleW
  rw [htop_dim] at hpot
  have hcodim_tot : (n * n + n * n) - finrank (ZMod 2) W ≤
      degQuotDim C.program 2 + r * degQuotDim C.program 3 := by omega
  exact separable_polarForm_span_tensor_rank_le C hcomp W hcodim_tot G H hspan

/-- **`[UNBOUNDED-DEGREE AFFINE-STEPPED ABOVE 3 — FULL 1/2 → 1 BREAKTHROUGH]`:**
For EVERY `n : ℕ` and EVERY unbounded-degree circuit `C` computing `f2MM n` satisfying
`IsAffineSteppedAbove 3 C.program` (existential equivalent factorization with an affine factor):
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{d_2(C)} \rfloor}\right) \;\le\; 3150 \cdot \mathrm{mcSize}(C). $$
Zero extra codimension penalty from degree-`> 3` wires! -/
theorem track23_affine_stepped_above3_beyond_half {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hstep : IsAffineSteppedAbove 3 C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize := by
  have hr0 : IsRankBoundedAbove3 0 C.program := fun g hg hnot => by
    obtain ⟨L₁, L₂, hgate, h1 | h2⟩ := hstep g hg hnot
    · exact ⟨L₁, L₂, hgate, Or.inl (hasSympHalfRankLe_zero_of_isDegLe_one h1)⟩
    · exact ⟨L₁, L₂, hgate, Or.inr (hasSympHalfRankLe_zero_of_isDegLe_one h2)⟩
  simpa using track23_bounded_rank_deg4_beyond_track12 (r := 0) C hcomp hr0

/-- Peeling `IsAffineSteppedAbove 2` down to all-`IsDegLe 2` wires in `≤ degQuotDimOn P 2 V` cuts! -/
private lemma peel_above2_affine_stepped {N m : ℕ} (P : MCProgram N m)
    (hstep : IsAffineSteppedAbove 2 P) :
    ∀ (k : ℕ) (V : Submodule (ZMod 2) (Fin N → ZMod 2)),
      degQuotDimOn P 2 V = k →
      ∃ W : Submodule (ZMod 2) (Fin N → ZMod 2), W ≤ V ∧
        finrank (ZMod 2) V - finrank (ZMod 2) W ≤ k ∧
        ∀ i : Fin (N + m), IsDegLe 2 (fun x : W => P.wireZ2 i x.1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro V hk
      by_cases hall : ∀ i : Fin (N + m), IsDegLe 2 (fun x : V => P.wireZ2 i x.1)
      · exact ⟨V, le_refl V, by omega, hall⟩
      · have hex_g : ∃ g : ℕ, ∃ hg : g < m, ¬ IsDegLe 2 (fun x : V => P.wireZ2 ⟨N + g, by omega⟩ x.1) := by
          push Not at hall
          obtain ⟨i, hi⟩ := hall
          by_cases hin : i.1 < N
          · exfalso; apply hi
            have hlin : (fun x : V => P.wireZ2 i x.1) = fun x => (coordLin ⟨i.1, hin⟩).comp V.subtype x := by
              funext x; exact mcProgram_input_wire_eq P ⟨i.1, hin⟩ x.1
            rw [hlin]; exact isDegLe_linear 2 (by omega) _
          · exact ⟨i.1 - N, by omega, by
              have heq : (⟨N + (i.1 - N), by omega⟩ : Fin (N + m)) = i := Fin.ext (by dsimp only; omega)
              rwa [heq]⟩
        classical
        let g₀ : ℕ := Nat.find hex_g
        obtain ⟨hg₀, hnot2_V⟩ := Nat.find_spec hex_g
        have hprev_deg2 : ∀ j : Fin (N + g₀), IsDegLe 2 (fun x : V => P.wireZ2 ⟨j.1, by omega⟩ x.1) := by
          intro j
          by_cases hjn : j.1 < N
          · have hlin : (fun x : V => P.wireZ2 ⟨j.1, by omega⟩ x.1) =
                fun x => (coordLin ⟨j.1, hjn⟩).comp V.subtype x := by
              funext x; exact mcProgram_input_wire_eq P ⟨j.1, hjn⟩ x.1
            rw [hlin]; exact isDegLe_linear 2 (by omega) _
          · by_contra hnot
            have hlt : j.1 - N < g₀ := by omega
            have hmem : ∃ hg : j.1 - N < m, ¬ IsDegLe 2 (fun x : V => P.wireZ2 ⟨N + (j.1 - N), by omega⟩ x.1) :=
              ⟨by omega, by
                have heq : (⟨N + (j.1 - N), by omega⟩ : Fin (N + m)) = ⟨j.1, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rwa [heq]⟩
            exact Nat.find_min hex_g hlt hmem
        have hnot2_glob : ¬ IsDegLe 2 (P.wireZ2 ⟨N + g₀, by omega⟩) := fun h2 =>
          hnot2_V (isDegLe_comp_linear V.subtype h2)
        obtain ⟨L₁, L₂, hgate, haff⟩ := hstep g₀ hg₀ hnot2_glob
        have hex_cut : ∃ (K : Submodule (ZMod 2) (Fin N → ZMod 2)) (c : ZMod 2) (L_other : MCAffine (N + g₀)),
            K ≤ V ∧ finrank (ZMod 2) V - finrank (ZMod 2) K ≤ 1 ∧
            ∀ x : K, P.wireZ2 ⟨N + g₀, by omega⟩ x.1 =
              c * (boolToZ2 L_other.const +
                ∑ j : Fin (N + g₀), boolToZ2 (L_other.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) := by
          rcases haff with h1 | h2
          · obtain ⟨K_V, c, hcodimK, hconst⟩ :=
              hasSympHalfRankLe_const_on_codim_le (hasSympHalfRankLe_restrict (hasSympHalfRankLe_zero_of_isDegLe_one h1) V)
            let K : Submodule (ZMod 2) (Fin N → ZMod 2) := K_V.map V.subtype
            refine ⟨K, c, L₂, by rintro _ ⟨z, _, rfl⟩; exact z.2, ?_, fun x => ?_⟩
            · rw [Submodule.finrank_map_subtype_eq]; exact hcodimK
            · rcases x.2 with ⟨z, hz, hzx⟩; have hzx' : z.1 = x.1 := hzx; rw [← hzx', hgate z.1, hconst z hz]
          · obtain ⟨K_V, c, hcodimK, hconst⟩ :=
              hasSympHalfRankLe_const_on_codim_le (hasSympHalfRankLe_restrict (hasSympHalfRankLe_zero_of_isDegLe_one h2) V)
            let K : Submodule (ZMod 2) (Fin N → ZMod 2) := K_V.map V.subtype
            refine ⟨K, c, L₁, by rintro _ ⟨z, _, rfl⟩; exact z.2, ?_, fun x => ?_⟩
            · rw [Submodule.finrank_map_subtype_eq]; exact hcodimK
            · rcases x.2 with ⟨z, hz, hzx⟩; have hzx' : z.1 = x.1 := hzx; rw [← hzx', hgate z.1, hconst z hz, mul_comm]
        obtain ⟨K, c, L_other, hleK, hcodimK, hwg_K⟩ := hex_cut
        let v_op : V → ZMod 2 := fun z =>
          boolToZ2 L_other.const + ∑ j : Fin (N + g₀), boolToZ2 (L_other.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
        have hv_deg2 : IsDegLe 2 v_op :=
          isDegLe_affine_wire_comb P V (boolToZ2 L_other.const) (N + g₀) (by omega)
            (fun j => boolToZ2 (L_other.mask j)) hprev_deg2
        have hdrop2 : degQuotDimOn P 2 K + 1 ≤ degQuotDimOn P 2 V := by
          refine degQuotDimOn_strict_drop_span P 2 hleK
            (fun z : V => P.wireZ2 ⟨N + g₀, by omega⟩ z.1)
            (Submodule.subset_span ⟨⟨N + g₀, by omega⟩, rfl⟩) hnot2_V ?_
          have hfn : (fun x : K => P.wireZ2 ⟨N + g₀, by omega⟩ (Submodule.inclusion hleK x).1) =
              fun x : K => c * v_op (Submodule.inclusion hleK x) := funext fun x => hwg_K x
          rw [hfn]
          exact isDegLe_smul c (isDegLe_comp_linear (Submodule.inclusion hleK) hv_deg2)
        obtain ⟨W, hleW, hcodimW, hallW⟩ := ih (degQuotDimOn P 2 K) (by omega) K rfl
        have hK_le : finrank (ZMod 2) K ≤ finrank (ZMod 2) V := Submodule.finrank_mono hleK
        have hW_le : finrank (ZMod 2) W ≤ finrank (ZMod 2) K := Submodule.finrank_mono hleW
        exact ⟨W, le_trans hleW hleK, by omega, hallW⟩

/-- **Arbitrary-Depth Quadratic Wire Span (`2 * m` Separable Rank):**
If ALL wires of `P : MCProgram N m` are `IsDegLe 2` on a subspace `W`, then even if gates multiply
degree-2 operands together, four-fiber pigeonhole + `light_deg2_polarForm_rank_le_two` guarantees
every wire's `polarForm` on `W` lies in the span of `2 * m` separable products! -/
theorem deg2_all_wires_polarForm_span_two_mul_m {N m : ℕ} (P : MCProgram N m)
    (W : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hdeg2 : ∀ i : Fin (N + m), IsDegLe 2 (fun x : W => P.wireZ2 i x.1)) :
    ∃ (G H : Fin (2 * m) → W → ZMod 2),
      ∀ w : Fin (N + m), ∃ coeff : Fin (2 * m) → ZMod 2,
        ∀ x y : W, polarForm (fun z : W => P.wireZ2 w z.1) x y =
          ∑ r : Fin (2 * m), coeff r * (G r x * H r y) := by
  classical
  set d := finrank (ZMod 2) W
  let eW : W ≃ₗ[ZMod 2] (Fin d → ZMod 2) := (Module.finBasis (ZMod 2) W).equivFun
  have hgate_data : ∀ g : Fin m,
      ∃ (L₁ L₂ : MCAffine (N + g.1)) (a b : ZMod 2) (G_g H_g : Fin 2 → W → ZMod 2),
        (∀ x : Fin N → ZMod 2,
          P.wireZ2 ⟨N + g.1, by omega⟩ x =
            (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
            (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
        (∀ x y : W,
          polarForm (fun z : W =>
            ((boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + a) *
            ((boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) + b)) x y =
          ∑ r : Fin 2, G_g r x * H_g r y) := by
    intro g
    obtain ⟨L₁, L₂, hgate⟩ := mcProgram_gate_wire_eq_mul P g.1 g.isLt
    let u : W → ZMod 2 := fun z =>
      boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
    let v : W → ZMod 2 := fun z =>
      boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
    obtain ⟨a, b, hwt⟩ := exists_quarter_weight_fiber (fun t => u (eW.symm t)) (fun t => v (eW.symm t))
    let f : W → ZMod 2 := fun z => (u z + a) * (v z + b)
    have hf_deg2 : IsDegLe 2 f := by
      have hfn : f = fun z : W => P.wireZ2 ⟨N + g.1, by omega⟩ z.1 + b * u z + a * v z + a * b := by
        funext z; dsimp only [f]; rw [hgate z.1]; change (u z + a) * (v z + b) = u z * v z + b * u z + a * v z + a * b; ring
      rw [hfn]
      have hu2 : IsDegLe 2 u := isDegLe_affine_wire_comb P W (boolToZ2 L₁.const) (N + g.1) (by omega)
        (fun j => boolToZ2 (L₁.mask j)) (fun j => hdeg2 ⟨j.1, by omega⟩)
      have hv2 : IsDegLe 2 v := isDegLe_affine_wire_comb P W (boolToZ2 L₂.const) (N + g.1) (by omega)
        (fun j => boolToZ2 (L₂.mask j)) (fun j => hdeg2 ⟨j.1, by omega⟩)
      exact isDegLe_add (isDegLe_add (isDegLe_add (hdeg2 ⟨N + g.1, by omega⟩)
        (isDegLe_smul b hu2)) (isDegLe_smul a hv2)) (isDegLe_const 2 (a * b))
    have hf'_deg2 : IsDegLe 2 (fun t => (u (eW.symm t) + a) * (v (eW.symm t) + b)) :=
      isDegLe_comp_linear eW.symm.toLinearMap hf_deg2
    obtain ⟨G2, H2, hGH2⟩ := light_deg2_polarForm_rank_le_two hf'_deg2 hwt
    refine ⟨L₁, L₂, a, b, fun r z => G2 r (eW z), fun r z => H2 r (eW z), hgate, fun x y => ?_⟩
    have hfac : ∀ z : W, f z = (u (eW.symm (eW z)) + a) * (v (eW.symm (eW z)) + b) := fun z => by
      dsimp only [f]; rw [eW.symm_apply_apply]
    have hpf : polarForm f x y = polarForm (fun t => (u (eW.symm t) + a) * (v (eW.symm t) + b)) (eW x) (eW y) := by
      simp only [polarForm, hfac, map_add, map_zero]
    change polarForm f x y = _
    rw [hpf, hGH2 (eW x) (eW y)]
  choose L₁ L₂ a b Gg Hg hgate hpf using hgate_data
  let eIdx : Fin 2 × Fin m ≃ Fin (2 * m) := finProdFinEquiv
  let G : Fin (2 * m) → W → ZMod 2 := fun r => Gg (eIdx.symm r).2 (eIdx.symm r).1
  let H : Fin (2 * m) → W → ZMod 2 := fun r => Hg (eIdx.symm r).2 (eIdx.symm r).1
  refine ⟨G, H, ?_⟩
  have hwire_span : ∀ idx : ℕ, (hidx : idx < N + m) →
      ∃ coeff : Fin (2 * m) → ZMod 2,
        ∀ x y : W, polarForm (fun z : W => P.wireZ2 ⟨idx, hidx⟩ z.1) x y =
          ∑ r : Fin (2 * m), coeff r * (G r x * H r y) := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih_w =>
        intro hidx
        by_cases hin : idx < N
        · refine ⟨fun _ => 0, fun x y => ?_⟩
          have hlin : (fun z : W => P.wireZ2 ⟨idx, hidx⟩ z.1) =
              fun z => (coordLin ⟨idx, hin⟩).comp W.subtype z := by
            funext z; exact mcProgram_input_wire_eq P ⟨idx, hin⟩ z.1
          rw [hlin, polarForm_linear]; simp
        · let g : Fin m := ⟨idx - N, by omega⟩
          have hg_eq : N + g.1 = idx := by dsimp only [g]; omega
          have hprev : ∀ j : Fin (N + g.1), ∃ c : Fin (2 * m) → ZMod 2,
              ∀ x y : W, polarForm (fun z : W => P.wireZ2 ⟨j.1, by omega⟩ z.1) x y =
                ∑ r : Fin (2 * m), c r * (G r x * H r y) := fun j =>
            ih_w j.1 (by omega) (by omega)
          choose cprev hcprev using hprev
          let c_u : Fin (2 * m) → ZMod 2 := fun r =>
            ∑ j : Fin (N + g.1), boolToZ2 ((L₁ g).mask j) * cprev j r
          let c_v : Fin (2 * m) → ZMod 2 := fun r =>
            ∑ j : Fin (N + g.1), boolToZ2 ((L₂ g).mask j) * cprev j r
          let c_f : Fin (2 * m) → ZMod 2 := fun r => if (eIdx.symm r).2 = g then 1 else 0
          let coeff : Fin (2 * m) → ZMod 2 := fun r => c_f r + b g * c_u r + a g * c_v r
          refine ⟨coeff, fun x y => ?_⟩
          let u_g : W → ZMod 2 := fun z =>
            boolToZ2 (L₁ g).const + ∑ j : Fin (N + g.1), boolToZ2 ((L₁ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
          let v_g : W → ZMod 2 := fun z =>
            boolToZ2 (L₂ g).const + ∑ j : Fin (N + g.1), boolToZ2 ((L₂ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1
          let f_g : W → ZMod 2 := fun z => (u_g z + a g) * (v_g z + b g)
          have hpf_u : polarForm u_g x y = ∑ r : Fin (2 * m), c_u r * (G r x * H r y) := by
            have hsp : u_g = (fun _ : W => boolToZ2 (L₁ g).const) +
                (fun z : W => ∑ j : Fin (N + g.1), boolToZ2 ((L₁ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := rfl
            rw [hsp, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
            calc ∑ j : Fin (N + g.1),
                    polarForm (fun z : W => boolToZ2 ((L₁ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) x y
                = ∑ j : Fin (N + g.1),
                    boolToZ2 ((L₁ g).mask j) * ∑ r : Fin (2 * m), cprev j r * (G r x * H r y) :=
                  Finset.sum_congr rfl fun j _ => by rw [polarForm_smul_fn, hcprev j x y]
              _ = ∑ r : Fin (2 * m), c_u r * (G r x * H r y) := by
                  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun r _ => ?_
                  dsimp only [c_u]; rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun j _ => by ring
          have hpf_v : polarForm v_g x y = ∑ r : Fin (2 * m), c_v r * (G r x * H r y) := by
            have hsp : v_g = (fun _ : W => boolToZ2 (L₂ g).const) +
                (fun z : W => ∑ j : Fin (N + g.1), boolToZ2 ((L₂ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) := rfl
            rw [hsp, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
            calc ∑ j : Fin (N + g.1),
                    polarForm (fun z : W => boolToZ2 ((L₂ g).mask j) * P.wireZ2 ⟨j.1, by omega⟩ z.1) x y
                = ∑ j : Fin (N + g.1),
                    boolToZ2 ((L₂ g).mask j) * ∑ r : Fin (2 * m), cprev j r * (G r x * H r y) :=
                  Finset.sum_congr rfl fun j _ => by rw [polarForm_smul_fn, hcprev j x y]
              _ = ∑ r : Fin (2 * m), c_v r * (G r x * H r y) := by
                  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun r _ => ?_
                  dsimp only [c_v]; rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun j _ => by ring
          have hpf_f : polarForm f_g x y = ∑ r : Fin (2 * m), c_f r * (G r x * H r y) := by
            rw [hpf g x y, ← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
            symm
            calc ∑ q : Fin 2, ∑ g' : Fin m,
                    c_f (eIdx (q, g')) * (G (eIdx (q, g')) x * H (eIdx (q, g')) y)
                = ∑ q : Fin 2, ∑ g' : Fin m,
                    (if g' = g then (1 : ZMod 2) else 0) * (Gg g' q x * Hg g' q y) := by
                  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun g' _ => ?_
                  simp [c_f, G, H]
              _ = ∑ q : Fin 2, Gg g q x * Hg g q y := by
                  refine Finset.sum_congr rfl fun q _ => ?_
                  have : ∀ g' : Fin m, (if g' = g then (1 : ZMod 2) else 0) * (Gg g' q x * Hg g' q y) =
                      if g' = g then Gg g' q x * Hg g' q y else 0 := fun g' => by split_ifs <;> simp
                  simp_rw [this]; simp
          have hw_eq : (fun z : W => P.wireZ2 ⟨idx, hidx⟩ z.1) =
              fun z : W => f_g z + b g * u_g z + a g * v_g z + a g * b g := by
            funext z
            have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g.1, by omega⟩ := Fin.ext hg_eq.symm
            rw [hidx_eq, hgate g z.1]
            dsimp only [f_g, u_g, v_g]
            have hmul : (u_g z + a g) * (v_g z + b g) =
                u_g z * v_g z + b g * u_g z + a g * v_g z + a g * b g := by ring
            rw [hmul]
            calc u_g z * v_g z
                = u_g z * v_g z + (b g * u_g z + b g * u_g z) + (a g * v_g z + a g * v_g z) +
                  (a g * b g + a g * b g) := by simp [zmod2_add_self]
              _ = u_g z * v_g z + b g * u_g z + a g * v_g z + a g * b g + b g * u_g z + a g * v_g z + a g * b g := by ring
          rw [hw_eq]
          have hsp1 : (fun z : W => f_g z + b g * u_g z + a g * v_g z + a g * b g) =
              ((f_g + fun z => b g * u_g z) + fun z => a g * v_g z) + fun _ => a g * b g := rfl
          rw [hsp1, polarForm_add_fn, polarForm_const, add_zero, polarForm_add_fn, polarForm_add_fn,
            polarForm_smul_fn, polarForm_smul_fn, hpf_f, hpf_u, hpf_v]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by dsimp only [coeff]; ring
  exact fun w => hwire_span w.1 w.2

/-- **`[FACTOR-2 UPPER BOUND — ARBITRARY-DEPTH IsAffineSteppedAbove 2]`:**
For EVERY `n : ℕ` and EVERY arbitrary-depth `MCCircuit C` computing `f2MM n` satisfying
`IsAffineSteppedAbove 2 C.program` (every wire exceeding degree 2 admits an equivalent factorization
through earlier wires with an affine factor):
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{d_2(C)} \rfloor}\right) \;\le\; 2 \cdot \mathrm{mcSize}(C). $$
Combines 1-cut peeling to `IsDegLe 2` with the arbitrary-depth `light_deg2_polarForm_rank_le_two`
four-fiber bound (zero depth-1 restriction; proves a factor-`2` upper bound matching Track 19's
degree-2 rank multiplier, not optimality of the constant `2` for `MM` circuits). -/
theorem track23_affine_stepped_above2_sharp {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hstep : IsAffineSteppedAbove 2 C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 2 * C.mcSize := by
  obtain ⟨W, _, hcodimW, hall2⟩ :=
    peel_above2_affine_stepped C.program hstep (degQuotDim C.program 2) ⊤ rfl
  rw [finrank_top, Module.finrank_fin_fun] at hcodimW
  obtain ⟨G, H, hspan⟩ := deg2_all_wires_polarForm_span_two_mul_m C.program W hall2
  exact separable_polarForm_span_tensor_rank_le C hcomp W hcodimW G H hspan

end UnboundedDegreeAndDeg4

end MMBeyondHalfRM3.Proofs
