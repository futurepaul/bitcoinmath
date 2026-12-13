module

public import RhoFloor.Mul5ExactMC12Core

/-!
# Wave 36D — Mission 1: Unconditional 1-Slack Multiplicative Complexity Floors for `Mul₅,₆` (`MC ≥ 12`) & `Mul₆` (`MC ≥ 13`)

Promotes Sketch 38's 100% Zero-SAT algebraic 1-slack certificates for binary polynomial multiplication
`polyMulF2Asym 5 6 : 𝔽₂¹¹ → 𝔽₂¹⁰` and `polyMulF2 6 : 𝔽₂¹² → 𝔽₂¹¹` via a self-contained
`MulAsymOneSlackCert` engine built on `Mul5ExactMC12Core`, sharing the universal Case-1 polynomial annihilator
`Λ = 108` (`t²(1+t)²(1+t+t²)`) and `|quadsL| = 11`:

* **`polyMulF2_56_mc_ge_12` / `polyMulF2_56_b2_nonlinear_ge_12`:** `12 ≤ MC(Mul₅,₆)` & `12 ≤ C_{B₂}^{nl}(Mul₅,₆)`.
* **`polyMulF2_6_mc_ge_13` / `polyMulF2_6_b2_nonlinear_ge_13`:** `13 ≤ MC(Mul₆)` & `13 ≤ C_{B₂}^{nl}(Mul₆)`.

All finite checks use kernel-checked `decide +kernel` (ZERO `sorry`, ZERO `native_decide`, ZERO SAT).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace RhoFloor.Mul6OneSlackFloor

open scoped BigOperators Matrix
open RhoFloor.FullBasisGateElimFloor hiding z2_add_self
open RhoFloor.LayerSliceMCFloor
open RhoFloor.Mul5ExactMC12Core

/-! ## Section 0: Asymmetric `Mul_{na, nb}` One-Slack Certificate Engine -/

private theorem castAdd_ne_natAdd {na nb : ℕ} (i : Fin na) (j : Fin nb) :
    Fin.castAdd nb i ≠ Fin.natAdd na j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega


private theorem mulOutFun_eq_sum (na nb : ℕ) (r : Fin (na + nb - 1)) :
    mulOutFun na nb r =
      ∑ i : Fin na, ∑ j : Fin nb,
        (if i.val + j.val = r.val then (1 : ZMod 2) else 0) •
          monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j} : Finset (Fin (na + nb))) := by
  funext x
  simp only [mulOutFun, boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [monomialEvalZ2_pair (castAdd_ne_natAdd i j)]
  split_ifs <;> simp

private theorem mulQuadMask_eq_sum (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) :
    mulQuadMask na nb m =
      ∑ i : Fin na, ∑ j : Fin nb,
        hankelEntry na nb m i j •
          monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j} : Finset (Fin (na + nb))) := by
  funext x
  simp only [mulQuadMask, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [mulOutFun_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsingle : (∑ r : Fin (na + nb - 1),
      m r * ((if i.val + j.val = r.val then (1 : ZMod 2) else 0) *
        monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j} : Finset (Fin (na + nb))) x)) =
      hankelEntry na nb m i j *
        monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j} : Finset (Fin (na + nb))) x := by
    rw [Finset.sum_eq_single (⟨i.val + j.val, by omega⟩ : Fin (na + nb - 1))]
    · simp [hankelEntry]
    · intro r _ hr
      have hne : i.val + j.val ≠ r.val := fun h => hr (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact hsingle


private theorem mulQuadMask_mem_polySubspace (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) :
    mulQuadMask na nb m ∈ polySubspace (na + nb) 2 := by
  rw [mulQuadMask_eq_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (monomialEvalZ2_mem_polySubspace ?_)
  exact (Finset.card_le_two)

private theorem ambientSubspace_mulAsym_le_polySubspace (na nb : ℕ) :
    ambientSubspace (polyMulF2Asym na nb) ≤ polySubspace (na + nb) 2 := by
  apply sup_le (affineSubspace_le_polySubspace (by omega))
  apply Submodule.span_le.mpr
  rintro _ ⟨r, rfl⟩
  have heq : boolFunToZ2 (fun x => polyMulF2Asym na nb x r) = mulQuadMask na nb (Pi.single r 1) := by
    unfold mulQuadMask mulOutFun
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hs; simp [Pi.single_eq_of_ne hs]
    · intro h; exact absurd (Finset.mem_univ r) h
  dsimp only
  rw [heq]
  exact mulQuadMask_mem_polySubspace na nb _

private theorem mulQuadMask_mem_ambientSubspace (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) :
    mulQuadMask na nb m ∈ ambientSubspace (polyMulF2Asym na nb) := by
  unfold mulQuadMask
  refine Submodule.sum_mem _ fun r _ =>
    Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self r)))

private theorem ambientSubspace_mulAsym_decomp {na nb : ℕ} {f : F2Fun (na + nb)}
    (hf : f ∈ ambientSubspace (polyMulF2Asym na nb)) :
    ∃ (m : Fin (na + nb - 1) → ZMod 2) (a : F2Fun (na + nb)),
      a ∈ affineSubspace (na + nb) ∧ f = mulQuadMask na nb m + a := by
  rcases Submodule.mem_sup.mp hf with ⟨a, ha, q, hq, rfl⟩
  have hqm : ∃ m : Fin (na + nb - 1) → ZMod 2, q = mulQuadMask na nb m := by
    refine Submodule.span_induction (p := fun u _ => ∃ m, u = mulQuadMask na nb m) ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨r, rfl⟩
      refine ⟨Pi.single r 1, ?_⟩
      unfold mulQuadMask mulOutFun
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hs; simp [Pi.single_eq_of_ne hs]
      · intro h; exact absurd (Finset.mem_univ r) h
    · exact ⟨0, by simp [mulQuadMask]⟩
    · rintro u v _ _ ⟨mu, rfl⟩ ⟨mv, rfl⟩
      exact ⟨mu + mv, by simp [mulQuadMask, add_smul, Finset.sum_add_distrib]⟩
    · rintro c u _ ⟨mu, rfl⟩
      exact ⟨c • mu, by simp [mulQuadMask, Finset.smul_sum, smul_smul]⟩
  obtain ⟨m, rfl⟩ := hqm
  exact ⟨m, a, ha, add_comm a _⟩

private theorem mulQuadMask_add (na nb : ℕ) (m₁ m₂ : Fin (na + nb - 1) → ZMod 2) :
    mulQuadMask na nb m₁ + mulQuadMask na nb m₂ = mulQuadMask na nb (m₁ + m₂) := by
  simp [mulQuadMask, add_smul, Finset.sum_add_distrib]

private theorem mulQuadMask_zero (na nb : ℕ) :
    mulQuadMask na nb 0 = 0 := by
  simp [mulQuadMask]

/-- Exact 4-term bipartite degree-4 ANF formula for `mulQuadMask m₁ * mulQuadMask m₂`. -/
private theorem anfCoeffAt_mulQuadMask_mul_mulQuadMask {na nb : ℕ}
    (m₁ m₂ : Fin (na + nb - 1) → ZMod 2)
    {i₁ i₂ : Fin na} (hi : i₁ ≠ i₂) {j₁ j₂ : Fin nb} (hj : j₁ ≠ j₂) :
    anfCoeffAt ({Fin.castAdd nb i₁, Fin.castAdd nb i₂, Fin.natAdd na j₁, Fin.natAdd na j₂} :
        Finset (Fin (na + nb)))
      (mulQuadMask na nb m₁ * mulQuadMask na nb m₂) =
      hankelEntry na nb m₁ i₁ j₁ * hankelEntry na nb m₂ i₂ j₂ +
      hankelEntry na nb m₁ i₁ j₂ * hankelEntry na nb m₂ i₂ j₁ +
      hankelEntry na nb m₁ i₂ j₁ * hankelEntry na nb m₂ i₁ j₂ +
      hankelEntry na nb m₁ i₂ j₂ * hankelEntry na nb m₂ i₁ j₁ := by
  classical
  set S : Finset (Fin (na + nb)) :=
    {Fin.castAdd nb i₁, Fin.castAdd nb i₂, Fin.natAdd na j₁, Fin.natAdd na j₂}
  have hprod : mulQuadMask na nb m₁ * mulQuadMask na nb m₂ =
      ∑ i : Fin na, ∑ j : Fin nb, ∑ i' : Fin na, ∑ j' : Fin nb,
        (hankelEntry na nb m₁ i j * hankelEntry na nb m₂ i' j') •
          monomialEvalZ2
            ({Fin.castAdd nb i, Fin.natAdd na j, Fin.castAdd nb i', Fin.natAdd na j'} :
              Finset (Fin (na + nb))) := by
    rw [mulQuadMask_eq_sum, mulQuadMask_eq_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [smul_mul_smul_comm, monomialEvalZ2_mul]
    congr 2
    ext k; simp [or_left_comm]
  rw [hprod]
  simp only [map_sum, map_smul, smul_eq_mul, anfCoeffAt_monomialEvalZ2]
  have heq_iff : ∀ (i i' : Fin na) (j j' : Fin nb),
      ({Fin.castAdd nb i, Fin.natAdd na j, Fin.castAdd nb i', Fin.natAdd na j'} :
        Finset (Fin (na + nb))) = S ↔
      ((i = i₁ ∧ i' = i₂) ∨ (i = i₂ ∧ i' = i₁)) ∧ ((j = j₁ ∧ j' = j₂) ∨ (j = j₂ ∧ j' = j₁)) := by
    intro i i' j j'
    constructor
    · intro h
      have hmem : ∀ x, x ∈ ({Fin.castAdd nb i, Fin.natAdd na j, Fin.castAdd nb i', Fin.natAdd na j'} :
          Finset (Fin (na + nb))) ↔ x ∈ S := fun x => by rw [h]
      have ha1 := (hmem (Fin.castAdd nb i₁)).mpr (by simp [S])
      have ha2 := (hmem (Fin.castAdd nb i₂)).mpr (by simp [S])
      have hb1 := (hmem (Fin.natAdd na j₁)).mpr (by simp [S])
      have hb2 := (hmem (Fin.natAdd na j₂)).mpr (by simp [S])
      simp only [Finset.mem_insert, Finset.mem_singleton, castAdd_ne_natAdd,
        (castAdd_ne_natAdd _ _).symm, Fin.castAdd_inj, Fin.natAdd_inj, or_false, false_or] at ha1 ha2 hb1 hb2
      constructor
      · rcases ha1 with rfl | rfl <;> rcases ha2 with h2 | h2
        · exact absurd h2.symm hi
        · exact Or.inl ⟨rfl, h2.symm⟩
        · exact Or.inr ⟨h2.symm, rfl⟩
        · exact absurd h2.symm hi
      · rcases hb1 with rfl | rfl <;> rcases hb2 with h2 | h2
        · exact absurd h2.symm hj
        · exact Or.inl ⟨rfl, h2.symm⟩
        · exact Or.inr ⟨h2.symm, rfl⟩
        · exact absurd h2.symm hj
    · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        (ext k; simp [S, or_comm, or_left_comm])
  simp_rw [heq_iff]
  have hsum_pair : ∀ (i : Fin na) (j : Fin nb),
      (∑ i' : Fin na, ∑ j' : Fin nb,
        hankelEntry na nb m₁ i j * hankelEntry na nb m₂ i' j' *
          if ((i = i₁ ∧ i' = i₂) ∨ (i = i₂ ∧ i' = i₁)) ∧
             ((j = j₁ ∧ j' = j₂) ∨ (j = j₂ ∧ j' = j₁)) then (1 : ZMod 2) else 0) =
      if i = i₁ ∧ j = j₁ then hankelEntry na nb m₁ i₁ j₁ * hankelEntry na nb m₂ i₂ j₂
      else if i = i₁ ∧ j = j₂ then hankelEntry na nb m₁ i₁ j₂ * hankelEntry na nb m₂ i₂ j₁
      else if i = i₂ ∧ j = j₁ then hankelEntry na nb m₁ i₂ j₁ * hankelEntry na nb m₂ i₁ j₂
      else if i = i₂ ∧ j = j₂ then hankelEntry na nb m₁ i₂ j₂ * hankelEntry na nb m₂ i₁ j₁
      else 0 := by
    intro i j
    by_cases h1 : i = i₁
    · subst h1
      by_cases h2 : j = j₁
      · subst h2
        simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single i₂]
        · rw [Finset.sum_eq_single j₂]
          · simp
          · intro j' _ hj'; simp [hj, hj']
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ => by simp [hi, hi']
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases h3 : j = j₂
        · subst h3
          simp only [h2, and_false, ↓reduceIte, and_self]
          rw [Finset.sum_eq_single i₂]
          · rw [Finset.sum_eq_single j₁]
            · simp
            · intro j' _ hj'; simp [hj']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ => by simp [hi, hi']
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp [h2, h3]
    · by_cases h1' : i = i₂
      · subst h1'
        by_cases h2 : j = j₁
        · subst h2
          simp only [h1, false_and, ↓reduceIte, and_self]
          rw [Finset.sum_eq_single i₁]
          · rw [Finset.sum_eq_single j₂]
            · simp
            · intro j' _ hj'; simp [hj, hj']
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ => by simp [hi']
          · intro h; exact absurd (Finset.mem_univ _) h
        · by_cases h3 : j = j₂
          · subst h3
            simp only [h1, h2, false_and, and_false, ↓reduceIte, and_self]
            rw [Finset.sum_eq_single i₁]
            · rw [Finset.sum_eq_single j₁]
              · simp
              · intro j' _ hj'; simp [hj']
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro i' _ hi'; refine Finset.sum_eq_zero fun j' _ => by simp [hi']
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp [h2, h3]
      · simp [h1, h1']
  simp_rw [hsum_pair]
  rw [Finset.sum_eq_add i₁ i₂ hi]
  · rw [Finset.sum_eq_add j₁ j₂ hj, Finset.sum_eq_add j₁ j₂ hj]
    · simp [hi.symm, hj, hj.symm]; ring
    · rintro j _ ⟨hj1, hj2⟩; simp [hj1, hj2]
    · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun h => absurd (Finset.mem_univ _) h
    · rintro j _ ⟨hj1, hj2⟩; simp [hj1, hj2]
    · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun h => absurd (Finset.mem_univ _) h
  · rintro i _ ⟨hi1, hi2⟩; refine Finset.sum_eq_zero fun j _ => by simp [hi1, hi2]
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Exact 2-term A-side degree-3 ANF formula for `mulQuadMask m * linForm w`. -/
private theorem anfCoeffAt_mulQuadMask_mul_linForm_A {na nb : ℕ}
    (m : Fin (na + nb - 1) → ZMod 2) (w : Fin (na + nb) → ZMod 2)
    {i₁ i₂ : Fin na} (hi : i₁ ≠ i₂) (j₀ : Fin nb) :
    anfCoeffAt ({Fin.castAdd nb i₁, Fin.castAdd nb i₂, Fin.natAdd na j₀} : Finset (Fin (na + nb)))
      (mulQuadMask na nb m * linForm w) =
      hankelEntry na nb m i₁ j₀ * w (Fin.castAdd nb i₂) +
      hankelEntry na nb m i₂ j₀ * w (Fin.castAdd nb i₁) := by
  classical
  set S : Finset (Fin (na + nb)) := {Fin.castAdd nb i₁, Fin.castAdd nb i₂, Fin.natAdd na j₀}
  have hprod : mulQuadMask na nb m * linForm w =
      ∑ i : Fin na, ∑ j : Fin nb, ∑ k : Fin (na + nb),
        (hankelEntry na nb m i j * w k) •
          monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j, k} : Finset (Fin (na + nb))) := by
    rw [mulQuadMask_eq_sum, linForm_eq_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_smul_comm, monomialEvalZ2_mul]
    congr 2; ext t; simp [or_comm, or_left_comm]
  rw [hprod]
  simp only [map_sum, map_smul, smul_eq_mul, anfCoeffAt_monomialEvalZ2]
  have heq_iff : ∀ (i : Fin na) (j : Fin nb) (k : Fin (na + nb)),
      ({Fin.castAdd nb i, Fin.natAdd na j, k} : Finset (Fin (na + nb))) = S ↔
      j = j₀ ∧ ((i = i₁ ∧ k = Fin.castAdd nb i₂) ∨ (i = i₂ ∧ k = Fin.castAdd nb i₁)) := by
    intro i j k
    constructor
    · intro h
      have hmem : ∀ x, x ∈ ({Fin.castAdd nb i, Fin.natAdd na j, k} : Finset (Fin (na + nb))) ↔ x ∈ S :=
        fun x => by rw [h]
      have ha1 := (hmem (Fin.castAdd nb i₁)).mpr (by simp [S])
      have ha2 := (hmem (Fin.castAdd nb i₂)).mpr (by simp [S])
      have hja : j = j₀ := by
        have hmemj := (hmem (Fin.natAdd na j)).mp (by simp)
        simp only [S, Finset.mem_insert, Finset.mem_singleton, (castAdd_ne_natAdd _ _).symm,
          false_or] at hmemj
        exact Fin.ext (by have := congrArg Fin.val hmemj; simp at this; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, castAdd_ne_natAdd,
        Fin.castAdd_inj, false_or] at ha1 ha2
      refine ⟨hja, ?_⟩
      rcases ha1 with rfl | hk1
      · rcases ha2 with h12 | hk2
        · exact absurd h12.symm hi
        · exact Or.inl ⟨rfl, hk2.symm⟩
      · rcases ha2 with rfl | hk2
        · exact Or.inr ⟨rfl, hk1.symm⟩
        · exact absurd (Fin.castAdd_inj.mp (hk1.trans hk2.symm)) hi
    · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> (ext t; simp [S, or_comm, or_left_comm])
  simp_rw [heq_iff]
  rw [Finset.sum_eq_add i₁ i₂ hi]
  · rw [Finset.sum_eq_single j₀, Finset.sum_eq_single j₀]
    · rw [Finset.sum_eq_single (Fin.castAdd nb i₂), Finset.sum_eq_single (Fin.castAdd nb i₁)]
      · simp
      · intro k _ hk; simp [hi.symm, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; simp [hi, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj; refine Finset.sum_eq_zero fun k _ => by simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj; refine Finset.sum_eq_zero fun k _ => by simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rintro i _ ⟨hi1, hi2⟩; refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by simp [hi1, hi2]
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Exact 2-term B-side degree-3 ANF formula for `mulQuadMask m * linForm w`. -/
private theorem anfCoeffAt_mulQuadMask_mul_linForm_B {na nb : ℕ}
    (m : Fin (na + nb - 1) → ZMod 2) (w : Fin (na + nb) → ZMod 2)
    (i₀ : Fin na) {j₁ j₂ : Fin nb} (hj : j₁ ≠ j₂) :
    anfCoeffAt ({Fin.castAdd nb i₀, Fin.natAdd na j₁, Fin.natAdd na j₂} : Finset (Fin (na + nb)))
      (mulQuadMask na nb m * linForm w) =
      hankelEntry na nb m i₀ j₁ * w (Fin.natAdd na j₂) +
      hankelEntry na nb m i₀ j₂ * w (Fin.natAdd na j₁) := by
  classical
  set S : Finset (Fin (na + nb)) := {Fin.castAdd nb i₀, Fin.natAdd na j₁, Fin.natAdd na j₂}
  have hprod : mulQuadMask na nb m * linForm w =
      ∑ i : Fin na, ∑ j : Fin nb, ∑ k : Fin (na + nb),
        (hankelEntry na nb m i j * w k) •
          monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j, k} : Finset (Fin (na + nb))) := by
    rw [mulQuadMask_eq_sum, linForm_eq_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_smul_comm, monomialEvalZ2_mul]
    congr 2; ext t; simp [or_comm, or_left_comm]
  rw [hprod]
  simp only [map_sum, map_smul, smul_eq_mul, anfCoeffAt_monomialEvalZ2]
  have heq_iff : ∀ (i : Fin na) (j : Fin nb) (k : Fin (na + nb)),
      ({Fin.castAdd nb i, Fin.natAdd na j, k} : Finset (Fin (na + nb))) = S ↔
      i = i₀ ∧ ((j = j₁ ∧ k = Fin.natAdd na j₂) ∨ (j = j₂ ∧ k = Fin.natAdd na j₁)) := by
    intro i j k
    constructor
    · intro h
      have hmem : ∀ x, x ∈ ({Fin.castAdd nb i, Fin.natAdd na j, k} : Finset (Fin (na + nb))) ↔ x ∈ S :=
        fun x => by rw [h]
      have hb1 := (hmem (Fin.natAdd na j₁)).mpr (by simp [S])
      have hb2 := (hmem (Fin.natAdd na j₂)).mpr (by simp [S])
      have hia : i = i₀ := by
        have hmemi := (hmem (Fin.castAdd nb i)).mp (by simp)
        simp only [S, Finset.mem_insert, Finset.mem_singleton, castAdd_ne_natAdd,
          or_false, Fin.castAdd_inj] at hmemi
        exact hmemi
      have hnat_inj : ∀ {x y : Fin nb}, Fin.natAdd na x = Fin.natAdd na y → x = y := fun h =>
        Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton,
        (castAdd_ne_natAdd _ _).symm, false_or] at hb1 hb2
      refine ⟨hia, ?_⟩
      rcases hb1 with hb1' | hk1
      · have rfl1 := hnat_inj hb1'; subst rfl1
        rcases hb2 with hb2' | hk2
        · exact absurd (hnat_inj hb2').symm hj
        · exact Or.inl ⟨rfl, hk2.symm⟩
      · rcases hb2 with hb2' | hk2
        · have rfl2 := hnat_inj hb2'; subst rfl2
          exact Or.inr ⟨rfl, hk1.symm⟩
        · exact absurd (hnat_inj (hk1.trans hk2.symm)) hj
    · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> (ext t; simp [S, or_comm])
  simp_rw [heq_iff]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_add j₁ j₂ hj]
    · rw [Finset.sum_eq_single (Fin.natAdd na j₂), Finset.sum_eq_single (Fin.natAdd na j₁)]
      · simp
      · intro k _ hk; simp [hj.symm, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; simp [hj, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rintro j _ ⟨hj1, hj2⟩; refine Finset.sum_eq_zero fun k _ => by simp [hj1, hj2]
    · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro i _ hi; refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Pure-Algebraic Rank-1 Lemma (`mul_rank1_of_deg3_mul_lin_zero`):**
If `mulQuadMask na nb m * linForm w ∈ polySubspace (na + nb) 2` for some nonzero `w ≠ 0`, then
EVERY `2×2` Hankel minor of `m` vanishes! -/
private theorem mul_rank1_of_deg3_mul_lin_zero {na nb : ℕ}
    (m : Fin (na + nb - 1) → ZMod 2) (w : Fin (na + nb) → ZMod 2) (hw : w ≠ 0)
    (hdeg2 : mulQuadMask na nb m * linForm w ∈ polySubspace (na + nb) 2)
    (i₁ i₂ : Fin na) (j₁ j₂ : Fin nb) :
    hankelEntry na nb m i₁ j₁ * hankelEntry na nb m i₂ j₂ +
    hankelEntry na nb m i₁ j₂ * hankelEntry na nb m i₂ j₁ = 0 := by
  by_cases hi : i₁ = i₂
  · subst hi; rw [mul_comm (hankelEntry na nb m i₁ j₁)]; exact z2_add_self _
  by_cases hj : j₁ = j₂
  · subst hj; exact z2_add_self _
  have hA : ∀ (a b : Fin na) (j : Fin nb),
      hankelEntry na nb m a j * w (Fin.castAdd nb b) =
      hankelEntry na nb m b j * w (Fin.castAdd nb a) := by
    intro a b j
    by_cases hab : a = b
    · subst hab; rfl
    · have hcard : 2 < ({Fin.castAdd nb a, Fin.castAdd nb b, Fin.natAdd na j} :
          Finset (Fin (na + nb))).card := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · omega
        · simp [castAdd_ne_natAdd]
        · simp [hab, castAdd_ne_natAdd, Fin.castAdd_inj]
      have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hdeg2
      rw [anfCoeffAt_mulQuadMask_mul_linForm_A m w hab j] at h0
      have hadd := congrArg (· + hankelEntry na nb m b j * w (Fin.castAdd nb a)) h0
      simpa [add_assoc, z2_add_self] using hadd
  have hB : ∀ (i : Fin na) (a b : Fin nb),
      hankelEntry na nb m i a * w (Fin.natAdd na b) =
      hankelEntry na nb m i b * w (Fin.natAdd na a) := by
    intro i a b
    by_cases hab : a = b
    · subst hab; rfl
    · have hcard : 2 < ({Fin.castAdd nb i, Fin.natAdd na a, Fin.natAdd na b} :
          Finset (Fin (na + nb))).card := by
        have hnat_ne : Fin.natAdd na a ≠ Fin.natAdd na b := fun h =>
          hab (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · omega
        · simp [hnat_ne]
        · simp [castAdd_ne_natAdd]
      have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hdeg2
      rw [anfCoeffAt_mulQuadMask_mul_linForm_B m w i hab] at h0
      have hadd := congrArg (· + hankelEntry na nb m i b * w (Fin.natAdd na a)) h0
      simpa [add_assoc, z2_add_self] using hadd
  have hex : ∃ k : Fin (na + nb), w k = 1 := by
    by_contra hall
    push Not at hall
    apply hw; funext k
    rcases z2_eq_0_or_1 (w k) with h0 | h1
    · exact h0
    · exact absurd h1 (hall k)
  obtain ⟨k, hk⟩ := hex
  by_cases hlt : k.val < na
  · let i₀ : Fin na := ⟨k.val, hlt⟩
    have hkeq : k = Fin.castAdd nb i₀ := Fin.ext rfl
    have hk' : w (Fin.castAdd nb i₀) = 1 := hkeq ▸ hk
    have e1 := hA i₁ i₀ j₁; rw [hk', mul_one] at e1
    have e2 := hA i₂ i₀ j₂; rw [hk', mul_one] at e2
    have e3 := hA i₁ i₀ j₂; rw [hk', mul_one] at e3
    have e4 := hA i₂ i₀ j₁; rw [hk', mul_one] at e4
    rw [e1, e2, e3, e4]
    have hcomm : hankelEntry na nb m i₀ j₁ * w (Fin.castAdd nb i₁) *
        (hankelEntry na nb m i₀ j₂ * w (Fin.castAdd nb i₂)) =
        hankelEntry na nb m i₀ j₂ * w (Fin.castAdd nb i₁) *
        (hankelEntry na nb m i₀ j₁ * w (Fin.castAdd nb i₂)) := by ring
    rw [hcomm]; exact z2_add_self _
  · let j₀ : Fin nb := ⟨k.val - na, by omega⟩
    have hkeq : k = Fin.natAdd na j₀ := Fin.ext (by simp [j₀]; omega)
    have hk' : w (Fin.natAdd na j₀) = 1 := hkeq ▸ hk
    have e1 := hB i₁ j₁ j₀; rw [hk', mul_one] at e1
    have e2 := hB i₂ j₂ j₀; rw [hk', mul_one] at e2
    have e3 := hB i₁ j₂ j₀; rw [hk', mul_one] at e3
    have e4 := hB i₂ j₁ j₀; rw [hk', mul_one] at e4
    rw [e1, e2, e3, e4]
    have hcomm : hankelEntry na nb m i₁ j₀ * w (Fin.natAdd na j₁) *
        (hankelEntry na nb m i₂ j₀ * w (Fin.natAdd na j₂)) =
        hankelEntry na nb m i₁ j₀ * w (Fin.natAdd na j₂) *
        (hankelEntry na nb m i₂ j₀ * w (Fin.natAdd na j₁)) := by ring
    rw [hcomm]; exact z2_add_self _


private theorem altMat_mulQuadMask_AA {na nb : ℕ} (m : Fin (na + nb - 1) → ZMod 2)
    (i₁ i₂ : Fin na) :
    altMat (mulQuadMask na nb m) (Fin.castAdd nb i₁) (Fin.castAdd nb i₂) = 0 := by
  simp only [altMat, Matrix.of_apply, mulQuadMask_eq_sum, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [parallelogramFunctional_monomialPair (castAdd_ne_natAdd i j)]
  simp [castAdd_ne_natAdd]

private theorem altMat_mulQuadMask_BB {na nb : ℕ} (m : Fin (na + nb - 1) → ZMod 2)
    (j₁ j₂ : Fin nb) :
    altMat (mulQuadMask na nb m) (Fin.natAdd na j₁) (Fin.natAdd na j₂) = 0 := by
  simp only [altMat, Matrix.of_apply, mulQuadMask_eq_sum, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [parallelogramFunctional_monomialPair (castAdd_ne_natAdd i j)]
  simp [(castAdd_ne_natAdd _ _).symm]

private theorem altMat_mulQuadMask_AB {na nb : ℕ} (m : Fin (na + nb - 1) → ZMod 2)
    (i₀ : Fin na) (j₀ : Fin nb) :
    altMat (mulQuadMask na nb m) (Fin.castAdd nb i₀) (Fin.natAdd na j₀) =
      hankelEntry na nb m i₀ j₀ := by
  simp only [altMat, Matrix.of_apply, mulQuadMask_eq_sum, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · rw [parallelogramFunctional_monomialPair (castAdd_ne_natAdd i₀ j₀)]
      simp
    · intro j _ hj
      rw [parallelogramFunctional_monomialPair (castAdd_ne_natAdd i₀ j)]
      simp [hj.symm, castAdd_ne_natAdd]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [parallelogramFunctional_monomialPair (castAdd_ne_natAdd i j)]
    simp [hi.symm, castAdd_ne_natAdd]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem altMat_mulQuadMask_BA {na nb : ℕ} (m : Fin (na + nb - 1) → ZMod 2)
    (j₀ : Fin nb) (i₀ : Fin na) :
    altMat (mulQuadMask na nb m) (Fin.natAdd na j₀) (Fin.castAdd nb i₀) =
      hankelEntry na nb m i₀ j₀ := by
  rw [altMat_symm, altMat_mulQuadMask_AB]

private theorem ambientSubspace_mulAsym_finrank {na nb : ℕ} (hna : 1 ≤ na) (hnb : 1 ≤ nb) :
    Module.finrank (ZMod 2) (ambientSubspace (polyMulF2Asym na nb)) =
      (na + nb) + 1 + (na + nb - 1) := by
  let V := (Fin (na + nb - 1) → ZMod 2) × ZMod 2 × (Fin (na + nb) → ZMod 2)
  let φ : V →ₗ[ZMod 2] ambientSubspace (polyMulF2Asym na nb) :=
    { toFun := fun p =>
        ⟨mulQuadMask na nb p.1 + constFun p.2.1 + linForm p.2.2,
          Submodule.add_mem _ (Submodule.add_mem _ (mulQuadMask_mem_ambientSubspace na nb p.1)
            (Submodule.mem_sup_left (constFun_mem_affineSubspace p.2.1)))
            (Submodule.mem_sup_left (linForm_mem_affineSubspace p.2.2))⟩
      map_add' := fun p q => by
        apply Subtype.ext
        funext x
        change (mulQuadMask na nb (p.1 + q.1) + constFun (d := na + nb) (p.2.1 + q.2.1) + linForm (p.2.2 + q.2.2)) x =
          (mulQuadMask na nb p.1 + constFun (d := na + nb) p.2.1 + linForm p.2.2) x +
          (mulQuadMask na nb q.1 + constFun (d := na + nb) q.2.1 + linForm q.2.2) x
        simp only [Pi.add_apply, mulQuadMask, constFun, linForm, add_smul, add_mul,
          Finset.sum_add_distrib, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun r p => by
        apply Subtype.ext
        funext x
        change (mulQuadMask na nb (r • p.1) + constFun (d := na + nb) (r * p.2.1) + linForm (r • p.2.2)) x =
          r * (mulQuadMask na nb p.1 + constFun (d := na + nb) p.2.1 + linForm p.2.2) x
        simp only [Pi.add_apply, mulQuadMask, constFun, linForm, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc] }
  have hbij : Function.Bijective φ := by
    constructor
    · intro p q hpq
      have hfun : mulQuadMask na nb (p.1 + q.1) + constFun (d := na + nb) (p.2.1 + q.2.1) +
          linForm (p.2.2 + q.2.2) = 0 := by
        have hval := congrArg Subtype.val hpq
        funext x
        have hx : (mulQuadMask na nb p.1 + constFun (d := na + nb) p.2.1 + linForm p.2.2) x =
            (mulQuadMask na nb q.1 + constFun (d := na + nb) q.2.1 + linForm q.2.2) x := congrFun hval x
        have hadd := congrArg (· + (mulQuadMask na nb q.1 + constFun (d := na + nb) q.2.1 + linForm q.2.2) x) hx
        rw [z2_add_self] at hadd
        simp only [Pi.add_apply, mulQuadMask, constFun, linForm, add_smul, add_mul,
          Finset.sum_add_distrib, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hadd ⊢
        rw [← hadd]; ring
      have hm : p.1 + q.1 = 0 := by
        funext r
        have hpair : ∃ (i : Fin na) (j : Fin nb), i.val + j.val = r.val := by
          by_cases hlt : r.val < nb
          · exact ⟨⟨0, by omega⟩, ⟨r.val, hlt⟩, by simp⟩
          · exact ⟨⟨r.val - (nb - 1), by have := r.isLt; omega⟩, ⟨nb - 1, by omega⟩, by simp only []; omega⟩
        obtain ⟨i, j, hij⟩ := hpair
        have halt := congrArg (fun f => altMat f (Fin.castAdd nb i) (Fin.natAdd na j)) hfun
        rw [altMat_add, altMat_add, altMat_eq_zero_of_affine (constFun_mem_affineSubspace _),
          altMat_eq_zero_of_affine (linForm_mem_affineSubspace _)] at halt
        simp only [Matrix.add_apply, Matrix.zero_apply, add_zero, altMat_mulQuadMask_AB,
          hankelEntry] at halt
        have hreq : (⟨i.val + j.val, by omega⟩ : Fin (na + nb - 1)) = r := Fin.ext hij
        rw [hreq] at halt
        simpa [altMat] using halt
      rw [hm, mulQuadMask_zero, zero_add] at hfun
      have hc : p.2.1 + q.2.1 = 0 := by
        have h0 := congrFun hfun (fun _ => false)
        simpa [constFun, linForm, boolToZ2] using h0
      rw [hc] at hfun
      have hw : p.2.2 + q.2.2 = 0 := by
        funext k
        have hk := congrFun hfun (basisVec k)
        simp only [Pi.add_apply, constFun, linForm, zero_add, Pi.zero_apply, basisVec] at hk
        rw [Finset.sum_eq_single k] at hk
        · simpa [boolToZ2] using hk
        · intro j _ hjk; simp [hjk, boolToZ2]
        · intro h; exact absurd (Finset.mem_univ k) h
      have h1 : p.1 = q.1 := by
        funext r
        have := congrFun hm r
        have hadd := congrArg (· + q.1 r) this
        simpa [add_assoc, z2_add_self] using hadd
      have h2 : p.2.1 = q.2.1 := by
        have hadd := congrArg (· + q.2.1) hc
        simpa [add_assoc, z2_add_self] using hadd
      have h3 : p.2.2 = q.2.2 := by
        funext k
        have := congrFun hw k
        have hadd := congrArg (· + q.2.2 k) this
        simpa [add_assoc, z2_add_self] using hadd
      exact Prod.ext h1 (Prod.ext h2 h3)
    · rintro ⟨f, hf⟩
      obtain ⟨m, a, ha, rfl⟩ := ambientSubspace_mulAsym_decomp hf
      obtain ⟨c, w, rfl⟩ := affineSubspace_eq_const_add_linForm ha
      exact ⟨(m, c, w), by apply Subtype.ext; simp [φ, add_assoc]⟩
  have heq := (LinearEquiv.ofBijective φ hbij).finrank_eq
  rw [← heq]
  simp only [V, Module.finrank_prod, Module.finrank_pi, Module.finrank_self, Fintype.card_fin]
  omega


private theorem finrank_colSpace_altMat_ge_of_hankel_det_ne_zero {na nb k : ℕ}
    (m : Fin (na + nb - 1) → ZMod 2) (rs : Fin k → Fin na) (cs : Fin k → Fin nb)
    (hdet : (Matrix.of fun u v : Fin k => hankelEntry na nb m (rs u) (cs v)).det ≠ 0) :
    2 * k ≤ Module.finrank (ZMod 2) (colSpace (altMat (mulQuadMask na nb m))) := by
  let H : Matrix (Fin k) (Fin k) (ZMod 2) := Matrix.of fun u v => hankelEntry na nb m (rs u) (cs v)
  let idx : Fin k ⊕ Fin k → Fin (na + nb) := Sum.elim (Fin.castAdd nb ∘ rs) (Fin.natAdd na ∘ cs)
  have hsub : (altMat (mulQuadMask na nb m)).submatrix idx idx = Matrix.fromBlocks 0 H Hᵀ 0 := by
    ext x y
    cases x <;> cases y <;>
      simp [idx, H, Matrix.submatrix_apply, Matrix.fromBlocks, altMat_mulQuadMask_AA,
        altMat_mulQuadMask_BB, altMat_mulQuadMask_AB, altMat_mulQuadMask_BA]
  have hswap : ((altMat (mulQuadMask na nb m)).submatrix idx idx).submatrix
      (Equiv.sumComm (Fin k) (Fin k)) id = Matrix.fromBlocks Hᵀ 0 0 H := by
    rw [hsub]
    ext x y
    cases x <;> cases y <;> simp [Matrix.submatrix_apply, Matrix.fromBlocks]
  have hdet_swap :
      (((altMat (mulQuadMask na nb m)).submatrix idx idx).submatrix
        (Equiv.sumComm (Fin k) (Fin k)) id).det ≠ 0 := by
    rw [hswap, Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose]
    exact mul_ne_zero hdet hdet
  have hdet_full : ((altMat (mulQuadMask na nb m)).submatrix idx idx).det ≠ 0 := by
    intro h0
    rw [Matrix.det_permute (Equiv.sumComm (Fin k) (Fin k)), h0, mul_zero] at hdet_swap
    exact hdet_swap rfl
  have hge := finrank_colSpace_ge_of_submatrix_det_ne_zero (altMat (mulQuadMask na nb m)) idx idx hdet_full
  have hcard : Fintype.card (Fin k ⊕ Fin k) = 2 * k := by simp; omega
  rwa [hcard] at hge


/-- The 3 rational-place evaluation masks `C(0), C(∞), C(1)` in `Fin (na + nb - 1) → ZMod 2`. -/
def placeMaskC (na nb : ℕ) (p : Fin 3) : Fin (na + nb - 1) → ZMod 2 :=
  match p with
  | ⟨0, _⟩ => fun r => if r.val = 0 then 1 else 0
  | ⟨1, _⟩ => fun r => if r.val = na + nb - 2 then 1 else 0
  | ⟨2, _⟩ => fun _ => 1

/-- The 3 rational-place Hasse-derivative masks `C'(0), C'(∞), C'(1)` in `Fin (na + nb - 1) → ZMod 2`. -/
def placeMaskCp (na nb : ℕ) (p : Fin 3) : Fin (na + nb - 1) → ZMod 2 :=
  match p with
  | ⟨0, _⟩ => fun r => if r.val = 1 then 1 else 0
  | ⟨1, _⟩ => fun r => if r.val = na + nb - 3 then 1 else 0
  | ⟨2, _⟩ => fun r => if r.val % 2 = 1 then 1 else 0

/-- Linear combination in the 3-dim rational-place space `Q*`. -/
def qStarMask (na nb : ℕ) (α : Fin 3 → ZMod 2) : Fin (na + nb - 1) → ZMod 2 :=
  ∑ p : Fin 3, α p • placeMaskC na nb p

/-- Linear combination in the 3-dim Hasse-derivative space `Q' = span{C'(p)}`. -/
def qCpMask (na nb : ℕ) (β : Fin 3 → ZMod 2) : Fin (na + nb - 1) → ZMod 2 :=
  ∑ p : Fin 3, β p • placeMaskCp na nb p

/-- Linear combination in the 6-dim double-rational space `Q₆ = span{C(p), C'(p)}`. -/
def q6Mask (na nb : ℕ) (α β : Fin 3 → ZMod 2) : Fin (na + nb - 1) → ZMod 2 :=
  (∑ p : Fin 3, α p • placeMaskC na nb p) + (∑ p : Fin 3, β p • placeMaskCp na nb p)

/-- Rational-place linear forms `a_p, b_p, a'_p, b'_p` (`p ∈ {0, ∞, 1}`) on `Fin (na + nb)`. -/
def placeVecA (na nb : ℕ) (p : Fin 3) : Fin (na + nb) → ZMod 2 :=
  match p with
  | ⟨0, _⟩ => fun k => if k.val = 0 then 1 else 0
  | ⟨1, _⟩ => fun k => if k.val = na - 1 then 1 else 0
  | ⟨2, _⟩ => fun k => if k.val < na then 1 else 0

def placeVecB (na nb : ℕ) (p : Fin 3) : Fin (na + nb) → ZMod 2 :=
  match p with
  | ⟨0, _⟩ => fun k => if k.val = na then 1 else 0
  | ⟨1, _⟩ => fun k => if k.val = na + nb - 1 then 1 else 0
  | ⟨2, _⟩ => fun k => if na ≤ k.val then 1 else 0

def placeVecAp (na nb : ℕ) (p : Fin 3) : Fin (na + nb) → ZMod 2 :=
  match p with
  | ⟨0, _⟩ => fun k => if k.val = 1 then 1 else 0
  | ⟨1, _⟩ => fun k => if k.val = na - 2 then 1 else 0
  | ⟨2, _⟩ => fun k => if k.val < na ∧ k.val % 2 = 1 then 1 else 0

def placeVecBp (na nb : ℕ) (p : Fin 3) : Fin (na + nb) → ZMod 2 :=
  match p with
  | ⟨0, _⟩ => fun k => if k.val = na + 1 then 1 else 0
  | ⟨1, _⟩ => fun k => if k.val = na + nb - 2 then 1 else 0
  | ⟨2, _⟩ => fun k => if na ≤ k.val ∧ (k.val - na) % 2 = 1 then 1 else 0

/-- Rational subspace `V* = Aff ⊔ Q*` inside `F2Fun (na + nb)`. -/
def VstarSubspace (na nb : ℕ) : Submodule (ZMod 2) (F2Fun (na + nb)) :=
  affineSubspace (na + nb) ⊔
    Submodule.span (ZMod 2) (Set.range fun p : Fin 3 => mulQuadMask na nb (placeMaskC na nb p))

/-- Double-rational subspace `V₆ = Aff ⊔ Q₆` inside `F2Fun (na + nb)`. -/
def V6Subspace (na nb : ℕ) : Submodule (ZMod 2) (F2Fun (na + nb)) :=
  VstarSubspace na nb ⊔
    Submodule.span (ZMod 2) (Set.range fun p : Fin 3 => mulQuadMask na nb (placeMaskCp na nb p))



private theorem linForm_split_sum {na nb : ℕ} (u v : Fin (na + nb) → ZMod 2)
    (hu : ∀ j : Fin nb, u (Fin.natAdd na j) = 0)
    (hv : ∀ i : Fin na, v (Fin.castAdd nb i) = 0) :
    linForm u * linForm v =
      ∑ i : Fin na, ∑ j : Fin nb,
        (u (Fin.castAdd nb i) * v (Fin.natAdd na j)) •
          monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j} : Finset (Fin (na + nb))) := by
  funext x
  have h1 : linForm u x = ∑ i : Fin na, u (Fin.castAdd nb i) * boolToZ2 (x (Fin.castAdd nb i)) := by
    unfold linForm
    rw [Fin.sum_univ_add]
    have h0 : (∑ j : Fin nb, u (Fin.natAdd na j) * boolToZ2 (x (Fin.natAdd na j))) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hu j, zero_mul]
    rw [h0, add_zero]
  have h2 : linForm v x = ∑ j : Fin nb, v (Fin.natAdd na j) * boolToZ2 (x (Fin.natAdd na j)) := by
    unfold linForm
    rw [Fin.sum_univ_add]
    have h0 : (∑ i : Fin na, v (Fin.castAdd nb i) * boolToZ2 (x (Fin.castAdd nb i))) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hv i, zero_mul]
    rw [h0, zero_add]
  rw [Pi.mul_apply, h1, h2, Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [monomialEvalZ2_pair (castAdd_ne_natAdd i j)]
  ring

private theorem placeC_eq_mul {na nb : ℕ} (hna : 2 ≤ na) (hnb : 2 ≤ nb) (p : Fin 3) :
    mulQuadMask na nb (placeMaskC na nb p) =
      linForm (placeVecA na nb p) * linForm (placeVecB na nb p) := by
  rw [mulQuadMask_eq_sum, linForm_split_sum]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    fin_cases p
    · simp only [hankelEntry, placeMaskC, placeVecA, placeVecB, Fin.val_castAdd, Fin.val_natAdd]
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · have : i.val + j.val = 0 := by omega
        have : na + j.val = na := by omega
        simp_all
      · have : i.val + j.val ≠ 0 := by omega
        have : na + j.val ≠ na := by omega
        simp_all
      · have : i.val + j.val ≠ 0 := by omega
        simp_all
      · have : i.val + j.val ≠ 0 := by omega
        have : na + j.val ≠ na := by omega
        simp_all
    · simp only [hankelEntry, placeMaskC, placeVecA, placeVecB, Fin.val_castAdd, Fin.val_natAdd]
      have hi_le : i.val ≤ na - 1 := by omega
      have hj_le : j.val ≤ nb - 1 := by omega
      by_cases hi : i.val = na - 1 <;> by_cases hj : j.val = nb - 1
      · have : i.val + j.val = na + nb - 2 := by omega
        have : na + j.val = na + nb - 1 := by omega
        simp_all
      · have : i.val + j.val ≠ na + nb - 2 := by omega
        have : na + j.val ≠ na + nb - 1 := by omega
        simp_all
      · have : i.val + j.val ≠ na + nb - 2 := by omega
        simp_all
      · have : i.val + j.val ≠ na + nb - 2 := by omega
        have : na + j.val ≠ na + nb - 1 := by omega
        simp_all
    · simp only [hankelEntry, placeMaskC, placeVecA, placeVecB, Fin.val_castAdd, Fin.val_natAdd]
      have h1 : i.val < na := i.isLt
      have h2 : na ≤ na + j.val := by omega
      simp [h1, h2]
  · intro j; fin_cases p <;> simp [placeVecA] <;> omega
  · intro i; fin_cases p <;> simp [placeVecB] <;> omega

private theorem placeCp_eq_mul {na nb : ℕ} (hna : 2 ≤ na) (hnb : 2 ≤ nb) (p : Fin 3) :
    mulQuadMask na nb (placeMaskCp na nb p) =
      linForm (placeVecA na nb p) * linForm (placeVecBp na nb p) +
      linForm (placeVecAp na nb p) * linForm (placeVecB na nb p) := by
  rw [mulQuadMask_eq_sum, linForm_split_sum, linForm_split_sum]
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_smul]
    congr 1
    fin_cases p
    · simp only [hankelEntry, placeMaskCp, placeVecA, placeVecB, placeVecAp, placeVecBp,
        Fin.val_castAdd, Fin.val_natAdd]
      by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1 <;>
        by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;>
        first
        | omega
        | (have : (i.val + j.val = 1) ↔ (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) := by omega
           have : (na + j.val = na + 1) ↔ j.val = 1 := by omega
           have : (na + j.val = na) ↔ j.val = 0 := by omega
           simp_all)
    · simp only [hankelEntry, placeMaskCp, placeVecA, placeVecB, placeVecAp, placeVecBp,
        Fin.val_castAdd, Fin.val_natAdd]
      have hi_le : i.val ≤ na - 1 := by omega
      have hj_le : j.val ≤ nb - 1 := by omega
      by_cases hi1 : i.val = na - 1 <;> by_cases hi2 : i.val = na - 2 <;>
        by_cases hj1 : j.val = nb - 1 <;> by_cases hj2 : j.val = nb - 2 <;>
        first
        | omega
        | (have : (i.val + j.val = na + nb - 3) ↔
              (i.val = na - 1 ∧ j.val = nb - 2) ∨ (i.val = na - 2 ∧ j.val = nb - 1) := by omega
           have : (na + j.val = na + nb - 2) ↔ j.val = nb - 2 := by omega
           have : (na + j.val = na + nb - 1) ↔ j.val = nb - 1 := by omega
           simp_all)
    · simp only [hankelEntry, placeMaskCp, placeVecA, placeVecB, placeVecAp, placeVecBp,
        Fin.val_castAdd, Fin.val_natAdd]
      have hi : i.val < na := i.isLt
      have hj : na ≤ na + j.val := by omega
      simp only [Nat.add_sub_cancel_left]
      by_cases hio : i.val % 2 = 1 <;> by_cases hjo : j.val % 2 = 1
      · have : (i.val + j.val) % 2 ≠ 1 := by omega
        simp [hi, hj, hio, hjo, this]; decide
      · have : (i.val + j.val) % 2 = 1 := by omega
        simp [hi, hj, hio, hjo, this]
      · have : (i.val + j.val) % 2 = 1 := by omega
        simp [hi, hj, hio, hjo, this]
      · have : (i.val + j.val) % 2 ≠ 1 := by omega
        simp [hi, hj, hio, hjo, this]
  · intro j; fin_cases p <;> simp [placeVecAp] <;> omega
  · intro i; fin_cases p <;> simp [placeVecB] <;> omega
  · intro j; fin_cases p <;> simp [placeVecA] <;> omega
  · intro i; fin_cases p <;> simp [placeVecBp] <;> omega

private theorem placeC_mul_placeCp {na nb : ℕ} (hna : 2 ≤ na) (hnb : 2 ≤ nb) (p : Fin 3) :
    mulQuadMask na nb (placeMaskC na nb p) * mulQuadMask na nb (placeMaskCp na nb p) =
      linForm (placeVecAp na nb p + placeVecBp na nb p) * mulQuadMask na nb (placeMaskC na nb p) := by
  rw [placeC_eq_mul hna hnb p, placeCp_eq_mul hna hnb p, linForm_add]
  set a := linForm (placeVecA na nb p)
  set b := linForm (placeVecB na nb p)
  set a' := linForm (placeVecAp na nb p)
  set b' := linForm (placeVecBp na nb p)
  calc a * b * (a * b' + a' * b)
      = (a * a) * b * b' + a * (b * b) * a' := by ring
    _ = a * b * b' + a * b * a' := by rw [f2fun_mul_self a, f2fun_mul_self b]
    _ = (a' + b') * (a * b) := by ring

private theorem ratLin_mul_placeC {na nb : ℕ} (hna : 2 ≤ na) (hnb : 2 ≤ nb)
    (p : Fin 3) (cA cB : ZMod 2) :
    linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) *
      mulQuadMask na nb (placeMaskC na nb p) =
      (cA + cB) • mulQuadMask na nb (placeMaskC na nb p) := by
  rw [placeC_eq_mul hna hnb p, linForm_add, linForm_smul, linForm_smul]
  set a := linForm (placeVecA na nb p)
  set b := linForm (placeVecB na nb p)
  funext x
  simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have ha : a x * a x = a x := z2_mul_self (a x)
  have hb : b x * b x = b x := z2_mul_self (b x)
  calc (cA * a x + cB * b x) * (a x * b x)
      = cA * (a x * a x) * b x + cB * a x * (b x * b x) := by ring
    _ = cA * a x * b x + cB * a x * b x := by rw [ha, hb]
    _ = (cA + cB) * (a x * b x) := by ring

private theorem ratLin_mul_placeCp {na nb : ℕ} (hna : 2 ≤ na) (hnb : 2 ≤ nb)
    (p : Fin 3) (cA cB : ZMod 2) :
    ∃ (q : F2Fun (na + nb)) (w' : Fin (na + nb) → ZMod 2),
      q ∈ V6Subspace na nb ∧
      linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) *
        mulQuadMask na nb (placeMaskCp na nb p) =
        q + linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) * linForm w' +
        linForm (cA • placeVecAp na nb p + cB • placeVecBp na nb p) *
          mulQuadMask na nb (placeMaskC na nb p) := by
  rcases z2_eq_0_or_1 cA with rfl | rfl <;> rcases z2_eq_0_or_1 cB with rfl | rfl
  · refine ⟨0, 0, Submodule.zero_mem _, ?_⟩
    simp [linForm_zero]
  · refine ⟨0, placeVecAp na nb p, Submodule.zero_mem _, ?_⟩
    rw [placeC_eq_mul hna hnb p, placeCp_eq_mul hna hnb p]
    simp only [zero_smul, one_smul, zero_add]
    set a := linForm (placeVecA na nb p)
    set b := linForm (placeVecB na nb p)
    set a' := linForm (placeVecAp na nb p)
    set b' := linForm (placeVecBp na nb p)
    calc b * (a * b' + a' * b)
        = b * a * b' + a' * (b * b) := by ring
      _ = b * a * b' + a' * b := by rw [f2fun_mul_self b]
      _ = b * a' + b' * (a * b) := by ring
  · refine ⟨0, placeVecBp na nb p, Submodule.zero_mem _, ?_⟩
    rw [placeC_eq_mul hna hnb p, placeCp_eq_mul hna hnb p]
    simp only [zero_smul, one_smul, add_zero]
    set a := linForm (placeVecA na nb p)
    set b := linForm (placeVecB na nb p)
    set a' := linForm (placeVecAp na nb p)
    set b' := linForm (placeVecBp na nb p)
    calc a * (a * b' + a' * b)
        = (a * a) * b' + a' * (a * b) := by ring
      _ = 0 + a * b' + a' * (a * b) := by rw [f2fun_mul_self a, zero_add]
  · refine ⟨mulQuadMask na nb (placeMaskCp na nb p), 0,
      Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self p)), ?_⟩
    rw [placeC_eq_mul hna hnb p, placeCp_eq_mul hna hnb p]
    simp only [one_smul, linForm_add, linForm_zero, mul_zero, add_zero]
    set a := linForm (placeVecA na nb p)
    set b := linForm (placeVecB na nb p)
    set a' := linForm (placeVecAp na nb p)
    set b' := linForm (placeVecBp na nb p)
    calc (a + b) * (a * b' + a' * b)
        = (a * a) * b' + a' * (a * b) + b' * (a * b) + a' * (b * b) := by ring
      _ = a * b' + a' * (a * b) + b' * (a * b) + a' * b := by
            rw [f2fun_mul_self a, f2fun_mul_self b]
      _ = (a * b' + a' * b) + (a' + b') * (a * b) := by ring

private theorem Vstar_le_V6 (na nb : ℕ) : VstarSubspace na nb ≤ V6Subspace na nb := le_sup_left

private theorem V6_le_ambient (na nb : ℕ) :
    V6Subspace na nb ≤ ambientSubspace (polyMulF2Asym na nb) := by
  apply sup_le
  · apply sup_le le_sup_left
    apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    exact mulQuadMask_mem_ambientSubspace na nb _
  · apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    exact mulQuadMask_mem_ambientSubspace na nb _

private theorem z2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  have hadd := congrArg (· + b) h
  simpa [add_assoc, z2_add_self] using hadd

private theorem mulQuadMask_smul (na nb : ℕ) (r : ZMod 2) (m : Fin (na + nb - 1) → ZMod 2) :
    mulQuadMask na nb (r • m) = r • mulQuadMask na nb m := by
  funext x
  unfold mulQuadMask
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem mulQuadMask_qStar_mem_Vstar (na nb : ℕ) (α : Fin 3 → ZMod 2) :
    mulQuadMask na nb (qStarMask na nb α) ∈ VstarSubspace na nb := by
  have heq : mulQuadMask na nb (qStarMask na nb α) =
      ∑ p : Fin 3, α p • mulQuadMask na nb (placeMaskC na nb p) := by
    funext x
    unfold qStarMask mulQuadMask
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
  rw [heq]
  exact Submodule.sum_mem _ fun p _ =>
    Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self p)))

private theorem mulQuadMask_q6_mem_V6 (na nb : ℕ) (α β : Fin 3 → ZMod 2) :
    mulQuadMask na nb (q6Mask na nb α β) ∈ V6Subspace na nb := by
  have heq : mulQuadMask na nb (q6Mask na nb α β) =
      mulQuadMask na nb (qStarMask na nb α) +
        ∑ p : Fin 3, β p • mulQuadMask na nb (placeMaskCp na nb p) := by
    unfold q6Mask qStarMask
    rw [← mulQuadMask_add]
    congr 1
    funext x
    unfold mulQuadMask
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
  rw [heq]
  exact Submodule.add_mem _ (Vstar_le_V6 na nb (mulQuadMask_qStar_mem_Vstar na nb α))
    (Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self p))))

private theorem Vstar_decomp {na nb : ℕ} {f : F2Fun (na + nb)} (hf : f ∈ VstarSubspace na nb) :
    ∃ (α : Fin 3 → ZMod 2) (c : ZMod 2) (w : Fin (na + nb) → ZMod 2),
      f = mulQuadMask na nb (qStarMask na nb α) + constFun c + linForm w := by
  rcases Submodule.mem_sup.mp hf with ⟨a, ha, q, hq, rfl⟩
  obtain ⟨c, w, rfl⟩ := affineSubspace_eq_const_add_linForm ha
  have hqa : ∃ α : Fin 3 → ZMod 2, q = mulQuadMask na nb (qStarMask na nb α) := by
    refine Submodule.span_induction (p := fun u _ => ∃ α, u = mulQuadMask na nb (qStarMask na nb α))
      ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨p, rfl⟩
      refine ⟨Pi.single p 1, ?_⟩
      apply congrArg (mulQuadMask na nb)
      unfold qStarMask
      rw [Finset.sum_eq_single p]
      · simp
      · intro s _ hs; simp [Pi.single_eq_of_ne hs]
      · intro h; exact absurd (Finset.mem_univ p) h
    · exact ⟨0, by simp [qStarMask, mulQuadMask_zero]⟩
    · rintro u v _ _ ⟨α₁, rfl⟩ ⟨α₂, rfl⟩
      refine ⟨α₁ + α₂, ?_⟩
      rw [mulQuadMask_add]; apply congrArg (mulQuadMask na nb)
      unfold qStarMask; simp [add_smul, Finset.sum_add_distrib]
    · rintro r u _ ⟨α, rfl⟩
      refine ⟨r • α, ?_⟩
      rw [← mulQuadMask_smul]
      apply congrArg (mulQuadMask na nb)
      unfold qStarMask
      simp [Finset.smul_sum, smul_smul]
  obtain ⟨α, rfl⟩ := hqa
  exact ⟨α, c, w, by funext x; simp only [Pi.add_apply]; ring⟩

private theorem V6_decomp {na nb : ℕ} {f : F2Fun (na + nb)} (hf : f ∈ V6Subspace na nb) :
    ∃ (α β : Fin 3 → ZMod 2) (c : ZMod 2) (w : Fin (na + nb) → ZMod 2),
      f = mulQuadMask na nb (q6Mask na nb α β) + constFun c + linForm w := by
  rcases Submodule.mem_sup.mp hf with ⟨u, hu, q, hq, rfl⟩
  obtain ⟨α, c, w, rfl⟩ := Vstar_decomp hu
  have hqb : ∃ β : Fin 3 → ZMod 2, q = mulQuadMask na nb (qCpMask na nb β) := by
    refine Submodule.span_induction
      (p := fun v _ => ∃ β, v = mulQuadMask na nb (qCpMask na nb β))
      ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨p, rfl⟩
      refine ⟨Pi.single p 1, ?_⟩
      apply congrArg (mulQuadMask na nb)
      unfold qCpMask
      rw [Finset.sum_eq_single p]
      · simp
      · intro s _ hs; simp [Pi.single_eq_of_ne hs]
      · intro h; exact absurd (Finset.mem_univ p) h
    · exact ⟨0, by simp [qCpMask, mulQuadMask_zero]⟩
    · rintro u₁ u₂ _ _ ⟨β₁, rfl⟩ ⟨β₂, rfl⟩
      refine ⟨β₁ + β₂, ?_⟩
      rw [mulQuadMask_add]; apply congrArg (mulQuadMask na nb)
      unfold qCpMask; simp [add_smul, Finset.sum_add_distrib]
    · rintro r v _ ⟨β, rfl⟩
      refine ⟨r • β, ?_⟩
      rw [← mulQuadMask_smul]
      apply congrArg (mulQuadMask na nb)
      unfold qCpMask; simp [Finset.smul_sum, smul_smul]
  obtain ⟨β, rfl⟩ := hqb
  refine ⟨α, β, c, w, ?_⟩
  unfold q6Mask qStarMask qCpMask
  rw [← mulQuadMask_add]
  funext x; simp only [Pi.add_apply]; ring

/-- Elementary `GL₂(𝔽₂)` re-basising on a 2-plane in `ZMod 2`:
if `(r₁, r₂)` are two distinct elements of `{q₁, q₂, q₁ + q₂}`, then replacing `(u, v)` by
`(u', v')` with quadratic parts `(r₁, r₂)` shifts `u * v` by an element of `{0, u, v}`. -/
private theorem gl2_rebasis {d : ℕ} {Q : Type*} [AddCommGroup Q] [Module (ZMod 2) Q]
    (embed : Q →ₗ[ZMod 2] F2Fun d)
    (q₁ q₂ r₁ r₂ : Q) (ℓ₁ ℓ₂ : Fin d → ZMod 2)
    (hr₁ : r₁ = q₁ ∨ r₁ = q₂ ∨ r₁ = q₁ + q₂)
    (hr₂ : r₂ = q₁ ∨ r₂ = q₂ ∨ r₂ = q₁ + q₂)
    (hne : r₁ ≠ r₂) :
    ∃ (ℓ₁' ℓ₂' : Fin d → ZMod 2) (shift : F2Fun d),
      (shift = 0 ∨ shift = embed q₁ + linForm ℓ₁ ∨ shift = embed q₂ + linForm ℓ₂) ∧
      (embed q₁ + linForm ℓ₁) * (embed q₂ + linForm ℓ₂) =
        (embed r₁ + linForm ℓ₁') * (embed r₂ + linForm ℓ₂') + shift := by
  set u := embed q₁ + linForm ℓ₁
  set v := embed q₂ + linForm ℓ₂
  have huv : embed (q₁ + q₂) + linForm (ℓ₁ + ℓ₂) = u + v := by
    rw [map_add, linForm_add]; funext x; simp only [Pi.add_apply, u, v]; ring
  have h1 : u * (u + v) = u * v + u := by
    calc u * (u + v) = u * u + u * v := by ring
      _ = u + u * v := by rw [f2fun_mul_self u]
      _ = u * v + u := by ring
  have h2 : (u + v) * v = u * v + v := by
    calc (u + v) * v = u * v + v * v := by ring
      _ = u * v + v := by rw [f2fun_mul_self v]
  rcases hr₁ with rfl | rfl | rfl <;> rcases hr₂ with h | h | h
  · exact absurd h.symm hne
  · subst h; exact ⟨ℓ₁, ℓ₂, 0, Or.inl rfl, by simp [u, v]⟩
  · subst h
    refine ⟨ℓ₁, ℓ₁ + ℓ₂, u, Or.inr (Or.inl rfl), ?_⟩
    rw [huv, h1, add_assoc, f2fun_add_self u, add_zero]
  · subst h; exact ⟨ℓ₂, ℓ₁, 0, Or.inl rfl, by simp [u, v, mul_comm]⟩
  · exact absurd h.symm hne
  · subst h
    refine ⟨ℓ₂, ℓ₁ + ℓ₂, v, Or.inr (Or.inr rfl), ?_⟩
    rw [huv, mul_comm v (u + v), h2, add_assoc, f2fun_add_self v, add_zero]
  · subst h
    refine ⟨ℓ₁ + ℓ₂, ℓ₁, u, Or.inr (Or.inl rfl), ?_⟩
    rw [huv, mul_comm (u + v) u, h1, add_assoc, f2fun_add_self u, add_zero]
  · subst h
    refine ⟨ℓ₁ + ℓ₂, ℓ₂, v, Or.inr (Or.inr rfl), ?_⟩
    rw [huv, h2, add_assoc, f2fun_add_self v, add_zero]
  · exact absurd h.symm hne

/-- The 4-way structural classification of normalized Type-L degree-4 matching pairs `(α₁, α₂)` in `Q*`
and `(γ₁, δ₁, γ₂, δ₂)` in `Q₆`. -/
def TypeLMatched (α₁ α₂ γ₁ δ₁ γ₂ δ₂ : Fin 3 → ZMod 2) : Prop :=
  -- A1: q₁ = 0, q₃ = 0
  (α₁ = 0 ∧ γ₁ = 0 ∧ δ₁ = 0) ∨
  -- A2: q₁ = 0, span{q₃, q₄} = span{C(p), C'(p)}
  (α₁ = 0 ∧ ∃ p : Fin 3,
    ((Pi.single p 1, (0 : Fin 3 → ZMod 2)) = (γ₁, δ₁) ∨
     (Pi.single p 1, (0 : Fin 3 → ZMod 2)) = (γ₂, δ₂) ∨
     (Pi.single p 1, (0 : Fin 3 → ZMod 2)) = (γ₁ + γ₂, δ₁ + δ₂)) ∧
    (((0 : Fin 3 → ZMod 2), Pi.single p 1) = (γ₁, δ₁) ∨
     ((0 : Fin 3 → ZMod 2), Pi.single p 1) = (γ₂, δ₂) ∨
     ((0 : Fin 3 → ZMod 2), Pi.single p 1) = (γ₁ + γ₂, δ₁ + δ₂))) ∨
  -- B1: q₁, q₂ indep, span{q₃, q₄} = span{q₁, q₂}
  (α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ α₁ ≠ α₂ ∧
    ((α₁, (0 : Fin 3 → ZMod 2)) = (γ₁, δ₁) ∨
     (α₁, (0 : Fin 3 → ZMod 2)) = (γ₂, δ₂) ∨
     (α₁, (0 : Fin 3 → ZMod 2)) = (γ₁ + γ₂, δ₁ + δ₂)) ∧
    ((α₂, (0 : Fin 3 → ZMod 2)) = (γ₁, δ₁) ∨
     (α₂, (0 : Fin 3 → ZMod 2)) = (γ₂, δ₂) ∨
     (α₂, (0 : Fin 3 → ZMod 2)) = (γ₁ + γ₂, δ₁ + δ₂))) ∨
  -- B2: q₁, q₂ indep, ∃ p and x ∈ span{q₁, q₂} \ {0, C(p)} with span{q₃, q₄} = span{C(p), x + C'(p)}
  (α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ α₁ ≠ α₂ ∧ ∃ (p : Fin 3) (x : Fin 3 → ZMod 2),
    x ≠ Pi.single p 1 ∧
    (Pi.single p 1 = α₁ ∨ Pi.single p 1 = α₂ ∨ Pi.single p 1 = α₁ + α₂) ∧
    (x = α₁ ∨ x = α₂ ∨ x = α₁ + α₂) ∧
    ((Pi.single p 1, (0 : Fin 3 → ZMod 2)) = (γ₁, δ₁) ∨
     (Pi.single p 1, (0 : Fin 3 → ZMod 2)) = (γ₂, δ₂) ∨
     (Pi.single p 1, (0 : Fin 3 → ZMod 2)) = (γ₁ + γ₂, δ₁ + δ₂)) ∧
    ((x, Pi.single p 1) = (γ₁, δ₁) ∨
     (x, Pi.single p 1) = (γ₂, δ₂) ∨
     (x, Pi.single p 1) = (γ₁ + γ₂, δ₁ + δ₂)))

/-- Self-contained algebraic certificate for **Theorem 1B (1-Slack Multiplicative Closure)** on
`polyMulF2Asym na nb`, unconditionally yielding `MC(Mul_{na, nb}) ≥ (na + nb - 1) + 2 = na + nb + 1`! -/
structure MulAsymOneSlackCert (na nb : ℕ) : Prop where
  hna : 2 ≤ na
  hnb : 2 ≤ nb
  hNotQ6 : ∃ r₀ : Fin (na + nb - 1), ∀ α β : Fin 3 → ZMod 2, q6Mask na nb α β ≠ Pi.single r₀ 1
  hMinors2 : ∀ m : Fin (na + nb - 1) → ZMod 2,
    (∀ α : Fin 3 → ZMod 2, m ≠ qStarMask na nb α) →
    ∃ (rs : Fin 2 → Fin na) (cs : Fin 2 → Fin nb),
      (Matrix.of fun u v => hankelEntry na nb m (rs u) (cs v)).det ≠ 0
  hCase1 : ∀ (g : F2Fun (na + nb)),
    g ∈ polySubspace (na + nb) 2 →
    g ∉ ambientSubspace (polyMulF2Asym na nb) →
    HasAltRankLe 2 (altMat g) →
    ∃ Λ : Fin (na + nb - 1) → ZMod 2, Λ ≠ 0 ∧
      ∀ m : Fin (na + nb - 1) → ZMod 2,
        (HasAltRankLe 2 (altMat (mulQuadMask na nb m)) ∨
         HasAltRankLe 2 (altMat (mulQuadMask na nb m + g))) →
        dotProduct Λ m = 0
  hTypeF_deg4 : ∀ (m : Fin (na + nb - 1) → ZMod 2) (α β : Fin 3 → ZMod 2),
    (∀ α' β', m ≠ q6Mask na nb α' β') →
    q6Mask na nb α β ≠ 0 →
    ∃ (i₁ i₂ : Fin na) (j₁ j₂ : Fin nb), i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
      hankelEntry na nb m i₁ j₁ * hankelEntry na nb (q6Mask na nb α β) i₂ j₂ +
      hankelEntry na nb m i₁ j₂ * hankelEntry na nb (q6Mask na nb α β) i₂ j₁ +
      hankelEntry na nb m i₂ j₁ * hankelEntry na nb (q6Mask na nb α β) i₁ j₂ +
      hankelEntry na nb m i₂ j₂ * hankelEntry na nb (q6Mask na nb α β) i₁ j₁ ≠ 0
  hTypeL_deg4 : ∀ (α₁ α₂ γ₁ δ₁ γ₂ δ₂ : Fin 3 → ZMod 2),
    (α₁ = 0 ∨ (α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ α₁ ≠ α₂)) →
    ((γ₁ = 0 ∧ δ₁ = 0) ∨ ((γ₁, δ₁) ≠ (0, 0) ∧ (γ₂, δ₂) ≠ (0, 0) ∧ (γ₁, δ₁) ≠ (γ₂, δ₂))) →
    (∀ (i₁ i₂ : Fin na) (j₁ j₂ : Fin nb), i₁ ≠ i₂ → j₁ ≠ j₂ →
      hankelEntry na nb (qStarMask na nb α₁) i₁ j₁ * hankelEntry na nb (qStarMask na nb α₂) i₂ j₂ +
      hankelEntry na nb (qStarMask na nb α₁) i₁ j₂ * hankelEntry na nb (qStarMask na nb α₂) i₂ j₁ +
      hankelEntry na nb (qStarMask na nb α₁) i₂ j₁ * hankelEntry na nb (qStarMask na nb α₂) i₁ j₂ +
      hankelEntry na nb (qStarMask na nb α₁) i₂ j₂ * hankelEntry na nb (qStarMask na nb α₂) i₁ j₁ =
      hankelEntry na nb (q6Mask na nb γ₁ δ₁) i₁ j₁ * hankelEntry na nb (q6Mask na nb γ₂ δ₂) i₂ j₂ +
      hankelEntry na nb (q6Mask na nb γ₁ δ₁) i₁ j₂ * hankelEntry na nb (q6Mask na nb γ₂ δ₂) i₂ j₁ +
      hankelEntry na nb (q6Mask na nb γ₁ δ₁) i₂ j₁ * hankelEntry na nb (q6Mask na nb γ₂ δ₂) i₁ j₂ +
      hankelEntry na nb (q6Mask na nb γ₁ δ₁) i₂ j₂ * hankelEntry na nb (q6Mask na nb γ₂ δ₂) i₁ j₁) →
    TypeLMatched α₁ α₂ γ₁ δ₁ γ₂ δ₂
  hTypeL_deg3 : ∀ (L : Fin 3 → Fin (na + nb) → ZMod 2) (L₃ : Fin (na + nb) → ZMod 2)
    (β : Fin 3 → ZMod 2),
    ((∑ p : Fin 3, linForm (L p) * mulQuadMask na nb (placeMaskC na nb p)) +
      linForm L₃ * mulQuadMask na nb (∑ p : Fin 3, β p • placeMaskCp na nb p)) ∈
      polySubspace (na + nb) 2 →
    (β = 0 → ∀ p : Fin 3, ∃ cA cB : ZMod 2, L p = cA • placeVecA na nb p + cB • placeVecB na nb p) ∧
    (∀ p : Fin 3, β = Pi.single p 1 → ∃ cA cB : ZMod 2,
      L₃ = cA • placeVecA na nb p + cB • placeVecB na nb p) ∧
    (β ≠ 0 → (∀ p : Fin 3, β ≠ Pi.single p 1) → L₃ = 0)
  hTypeL_rat_no_rk4 : ∀ (m : Fin (na + nb - 1) → ZMod 2) (p : Fin 3) (cA cB : ZMod 2),
    (∀ α β, m ≠ q6Mask na nb α β) →
    HasAltRankLe 4 (altMat (mulQuadMask na nb m)) →
    (cA • placeVecA na nb p + cB • placeVecB na nb p) ≠ 0 →
    (cA • placeVecA na nb p + cB • placeVecB na nb p) ∉ colSpace (altMat (mulQuadMask na nb m))

private theorem mulQuadMask_mem_Vstar_of_rk2 {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    (m : Fin (na + nb - 1) → ZMod 2) (hrk : HasAltRankLe 2 (altMat (mulQuadMask na nb m))) :
    ∃ α : Fin 3 → ZMod 2, m = qStarMask na nb α := by
  by_contra hnot
  push Not at hnot
  obtain ⟨rs, cs, hdet⟩ := cert.hMinors2 m hnot
  have hge := finrank_colSpace_altMat_ge_of_hankel_det_ne_zero m rs cs hdet
  unfold HasAltRankLe at hrk
  omega

private theorem mulAsym_zeroSlack_closed {na nb : ℕ} (cert : MulAsymOneSlackCert na nb) :
    IsMulClosedIn (ambientSubspace (polyMulF2Asym na nb)) (VstarSubspace na nb) := by
  have hle : VstarSubspace na nb ≤ polySubspace (na + nb) 2 :=
    ((Vstar_le_V6 na nb).trans (V6_le_ambient na nb)).trans (ambientSubspace_mulAsym_le_polySubspace na nb)
  intro u hu v hv huvA
  rcases quad_prod_rigidity u v (hle hu) (hle hv) (ambientSubspace_mulAsym_le_polySubspace na nb huvA) with
    ⟨a, b, ha, hb, heq⟩ | ⟨α, β, c, heq⟩
  · obtain ⟨m, aff, haff, hdeq⟩ := ambientSubspace_mulAsym_decomp huvA
    have halt : altMat (mulQuadMask na nb m) = altMat (a * b) := by
      rw [← heq, hdeq, altMat_add, altMat_eq_zero_of_affine haff, add_zero]
    have hrk : HasAltRankLe 2 (altMat (mulQuadMask na nb m)) := by
      rw [halt]; exact hasAltRankLe_aff_mul_aff ha hb
    obtain ⟨α, rfl⟩ := mulQuadMask_mem_Vstar_of_rk2 cert m hrk
    rw [hdeq]
    exact Submodule.add_mem _ (mulQuadMask_qStar_mem_Vstar na nb α) (Submodule.mem_sup_left haff)
  · rw [heq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ α hu)
      (Submodule.smul_mem _ β hv))
      (Submodule.smul_mem _ c (Submodule.mem_sup_left (one_mem_affineSubspace (na + nb))))

private theorem mulAsym_not_ambient_le_V6 {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    {g : F2Fun (na + nb)} (hg : g ∉ ambientSubspace (polyMulF2Asym na nb)) :
    ¬ ambientSubspace (polyMulF2Asym na nb) ≤ V6Subspace na nb ⊔ Submodule.span (ZMod 2) {g} := by
  intro hle
  obtain ⟨r₀, hr₀⟩ := cert.hNotQ6
  have hmem : mulQuadMask na nb (Pi.single r₀ 1) ∈
      V6Subspace na nb ⊔ Submodule.span (ZMod 2) {g} :=
    hle (mulQuadMask_mem_ambientSubspace na nb _)
  rcases Submodule.mem_sup.mp hmem with ⟨v₆, hv₆, sg, hsg, heq⟩
  rcases Submodule.mem_span_singleton.mp hsg with ⟨c, rfl⟩
  rcases z2_eq_0_or_1 c with rfl | rfl
  · rw [zero_smul, add_zero] at heq
    obtain ⟨α, β, cc, ww, hdec⟩ := V6_decomp hv₆
    rw [hdec] at heq
    have hdiff : mulQuadMask na nb (q6Mask na nb α β + Pi.single r₀ 1) + constFun cc + linForm ww = 0 := by
      rw [← mulQuadMask_add]
      have hadd := congrArg (· + mulQuadMask na nb (Pi.single r₀ 1)) heq
      rw [f2fun_add_self] at hadd
      funext x
      have hx := congrFun hadd x
      simp only [Pi.add_apply, Pi.zero_apply] at hx ⊢
      rw [← hx]; ring
    apply hr₀ α β
    funext r
    have hna : 1 ≤ na := by have := cert.hna; omega
    have hnb : 1 ≤ nb := by have := cert.hnb; omega
    have hpair : ∃ (i : Fin na) (j : Fin nb), i.val + j.val = r.val := by
      by_cases hlt : r.val < nb
      · exact ⟨⟨0, by omega⟩, ⟨r.val, hlt⟩, by simp⟩
      · exact ⟨⟨r.val - (nb - 1), by have := r.isLt; omega⟩, ⟨nb - 1, by omega⟩, by simp only []; omega⟩
    obtain ⟨i, j, hij⟩ := hpair
    have halt := congrArg (fun f => altMat f (Fin.castAdd nb i) (Fin.natAdd na j)) hdiff
    rw [altMat_add, altMat_add, altMat_eq_zero_of_affine (constFun_mem_affineSubspace _),
      altMat_eq_zero_of_affine (linForm_mem_affineSubspace _)] at halt
    simp only [Matrix.add_apply, Matrix.zero_apply, add_zero, altMat_mulQuadMask_AB,
      hankelEntry] at halt
    have hreq : (⟨i.val + j.val, by omega⟩ : Fin (na + nb - 1)) = r := Fin.ext hij
    rw [hreq] at halt
    have h0 : q6Mask na nb α β r + Pi.single (M := fun _ => ZMod 2) r₀ 1 r = 0 := by
      simpa [altMat] using halt
    have hadd := congrArg (· + Pi.single (M := fun _ => ZMod 2) r₀ 1 r) h0
    simpa [add_assoc, z2_add_self] using hadd
  · rw [one_smul] at heq
    have hgA : g ∈ ambientSubspace (polyMulF2Asym na nb) := by
      have hsum : g = mulQuadMask na nb (Pi.single r₀ 1) + v₆ := by
        have hadd := congrArg (· + v₆) heq
        funext x
        have hx := congrFun hadd x
        simp only [Pi.add_apply] at hx ⊢
        calc g x = v₆ x + g x + v₆ x := by rw [add_comm (v₆ x) (g x), add_assoc, z2_add_self, add_zero]
          _ = mulQuadMask na nb (Pi.single r₀ 1) x + v₆ x := hx
      rw [hsum]
      exact Submodule.add_mem _ (mulQuadMask_mem_ambientSubspace na nb _) (V6_le_ambient na nb hv₆)
    exact hg hgA

private theorem mulAsym_case1_oneSlack {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    {u v : F2Fun (na + nb)} (hu : u ∈ VstarSubspace na nb) (hv : v ∈ VstarSubspace na nb)
    (hg_notA : u * v ∉ ambientSubspace (polyMulF2Asym na nb))
    (hg_deg2 : u * v ∈ polySubspace (na + nb) 2) :
    ∃ W : Submodule (ZMod 2) (F2Fun (na + nb)),
      VstarSubspace na nb ⊔ Submodule.span (ZMod 2) {u * v} ≤ W ∧
      IsMulClosedIn (ambientSubspace (polyMulF2Asym na nb) ⊔ Submodule.span (ZMod 2) {u * v}) W ∧
      ¬ ambientSubspace (polyMulF2Asym na nb) ≤ W := by
  set g := u * v
  set A := ambientSubspace (polyMulF2Asym na nb)
  set Ag := A ⊔ Submodule.span (ZMod 2) {g}
  have hV_p2 : VstarSubspace na nb ≤ polySubspace (na + nb) 2 :=
    ((Vstar_le_V6 na nb).trans (V6_le_ambient na nb)).trans (ambientSubspace_mulAsym_le_polySubspace na nb)
  have hg_prod : ∃ a b : F2Fun (na + nb), a ∈ affineSubspace (na + nb) ∧ b ∈ affineSubspace (na + nb) ∧ g = a * b := by
    rcases quad_prod_rigidity u v (hV_p2 hu) (hV_p2 hv) hg_deg2 with h | ⟨α, β, c, heq⟩
    · exact h
    · exfalso; apply hg_notA
      apply (Vstar_le_V6 na nb).trans (V6_le_ambient na nb)
      change u * v ∈ VstarSubspace na nb
      rw [heq]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ α hu)
        (Submodule.smul_mem _ β hv))
        (Submodule.smul_mem _ c (Submodule.mem_sup_left (one_mem_affineSubspace (na + nb))))
  obtain ⟨ga, gb, hga, hgb, hgeq⟩ := hg_prod
  have hgrk2 : HasAltRankLe 2 (altMat g) := by rw [hgeq]; exact hasAltRankLe_aff_mul_aff hga hgb
  obtain ⟨Λ, hΛne, hΛkill⟩ := cert.hCase1 g hg_deg2 hg_notA hgrk2
  refine ⟨rk2Closure Ag, ?_, ?_, ?_⟩
  · apply sup_le
    · apply sup_le le_sup_left
      apply Submodule.span_le.mpr
      rintro _ ⟨p, rfl⟩
      refine Submodule.mem_sup_right (Submodule.subset_span ⟨?_, linForm (placeVecA na nb p),
        linForm (placeVecB na nb p), linForm_mem_affineSubspace _, linForm_mem_affineSubspace _,
        placeC_eq_mul cert.hna cert.hnb p⟩)
      exact Submodule.mem_sup_left (mulQuadMask_mem_ambientSubspace na nb _)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_sup_right (Submodule.subset_span
        ⟨Submodule.mem_sup_right (Submodule.subset_span rfl), ga, gb, hga, hgb, hgeq⟩)
  · apply rk2Closure_isMulClosedIn (le_sup_left.trans le_sup_left)
    apply sup_le (ambientSubspace_mulAsym_le_polySubspace na nb)
    rw [Submodule.span_singleton_le_iff_mem]; exact hg_deg2
  · -- Show `rk2Closure Ag ≤ H_Λ ⊔ span {g}`, so `¬ A ≤ rk2Closure Ag`.
    let HΛ : Submodule (ZMod 2) (F2Fun (na + nb)) :=
      affineSubspace (na + nb) ⊔
        Submodule.span (ZMod 2) { f : F2Fun (na + nb) | ∃ m, f = mulQuadMask na nb m ∧ dotProduct Λ m = 0 }
    have hW_le : rk2Closure Ag ≤ HΛ ⊔ Submodule.span (ZMod 2) {g} := by
      apply sup_le (le_sup_left.trans le_sup_left)
      apply Submodule.span_le.mpr
      rintro f ⟨hfAg, a, b, ha, hb, rfl⟩
      rcases Submodule.mem_sup.mp hfAg with ⟨fA, hfA, sg, hsg, hfeq⟩
      obtain ⟨m, aff, haff, rfl⟩ := ambientSubspace_mulAsym_decomp hfA
      rcases Submodule.mem_span_singleton.mp hsg with ⟨c, rfl⟩
      have hdot : dotProduct Λ m = 0 := by
        apply hΛkill m
        rcases z2_eq_0_or_1 c with rfl | rfl
        · left
          rw [zero_smul, add_zero] at hfeq
          have halt : altMat (mulQuadMask na nb m) = altMat (a * b) := by
            rw [← hfeq, altMat_add, altMat_eq_zero_of_affine haff, add_zero]
          rw [halt]; exact hasAltRankLe_aff_mul_aff ha hb
        · right
          rw [one_smul] at hfeq
          have halt : altMat (mulQuadMask na nb m + g) = altMat (a * b) := by
            have hsum : mulQuadMask na nb m + g = a * b + aff := by
              have hadd := congrArg (· + aff) hfeq
              funext x
              have hx := congrFun hadd x
              simp only [Pi.add_apply] at hx ⊢
              calc mulQuadMask na nb m x + g x =
                    mulQuadMask na nb m x + aff x + g x + aff x := by
                      rw [add_assoc (mulQuadMask na nb m x), add_comm (aff x) (g x), ← add_assoc,
                        add_assoc _ (aff x) (aff x), z2_add_self, add_zero]
                _ = (a * b) x + aff x := hx
            rw [hsum, altMat_add, altMat_eq_zero_of_affine haff, add_zero]
          rw [halt]; exact hasAltRankLe_aff_mul_aff ha hb
      rw [← hfeq]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.add_mem _
          (Submodule.mem_sup_right (Submodule.subset_span ⟨m, rfl, hdot⟩))
          (Submodule.mem_sup_left haff)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.subset_span rfl)))
    intro hAle
    have hA_HΛ : A ≤ HΛ ⊔ Submodule.span (ZMod 2) {g} := hAle.trans hW_le
    have hHΛ_le_A : HΛ ≤ A := by
      apply sup_le le_sup_left
      apply Submodule.span_le.mpr
      rintro _ ⟨m, rfl, _⟩
      exact mulQuadMask_mem_ambientSubspace na nb m
    have hex : ∃ r₀ : Fin (na + nb - 1), Λ r₀ = 1 := by
      by_contra hall; push Not at hall
      apply hΛne; funext r
      rcases z2_eq_0_or_1 (Λ r) with h0 | h1
      · exact h0
      · exact absurd h1 (hall r)
    obtain ⟨r₀, hr₀⟩ := hex
    have hmem : mulQuadMask na nb (Pi.single r₀ 1) ∈ HΛ ⊔ Submodule.span (ZMod 2) {g} :=
      hA_HΛ (mulQuadMask_mem_ambientSubspace na nb _)
    rcases Submodule.mem_sup.mp hmem with ⟨h, hh, sg, hsg, heq⟩
    rcases Submodule.mem_span_singleton.mp hsg with ⟨c, rfl⟩
    rcases z2_eq_0_or_1 c with rfl | rfl
    · rw [zero_smul, add_zero] at heq
      -- Every element of `HΛ` has `dotProduct Λ m = 0`, contradicting `Λ r₀ = 1`.
      have hHΛ_dot : ∀ f ∈ HΛ, ∃ m a, a ∈ affineSubspace (na + nb) ∧ f = mulQuadMask na nb m + a ∧ dotProduct Λ m = 0 := by
        intro f hf
        rcases Submodule.mem_sup.mp hf with ⟨a, ha, q, hq, rfl⟩
        have hq' : ∃ m, q = mulQuadMask na nb m ∧ dotProduct Λ m = 0 := by
          refine Submodule.span_induction
            (p := fun v _ => ∃ m, v = mulQuadMask na nb m ∧ dotProduct Λ m = 0) ?_ ?_ ?_ ?_ hq
          · rintro _ ⟨m, rfl, hm⟩; exact ⟨m, rfl, hm⟩
          · exact ⟨0, (mulQuadMask_zero na nb).symm, by simp [dotProduct]⟩
          · rintro u₁ u₂ _ _ ⟨m₁, rfl, h1⟩ ⟨m₂, rfl, h2⟩
            exact ⟨m₁ + m₂, mulQuadMask_add na nb m₁ m₂, by rw [dotProduct_add, h1, h2, add_zero]⟩
          · rintro r v _ ⟨m, rfl, hm⟩
            refine ⟨r • m, ?_, by rw [dotProduct_smul, hm, smul_zero]⟩
            unfold mulQuadMask; simp [Finset.smul_sum, smul_smul]
        obtain ⟨m, rfl, hm⟩ := hq'
        exact ⟨m, a, ha, add_comm a _, hm⟩
      obtain ⟨m, a, ha, hmeq, hmdot⟩ := hHΛ_dot h hh
      rw [hmeq] at heq
      have hmeq' : m = Pi.single r₀ 1 := by
        have hna : 1 ≤ na := by have := cert.hna; omega
        have hnb : 1 ≤ nb := by have := cert.hnb; omega
        funext r
        have hpair : ∃ (i : Fin na) (j : Fin nb), i.val + j.val = r.val := by
          by_cases hlt : r.val < nb
          · exact ⟨⟨0, by omega⟩, ⟨r.val, hlt⟩, by simp⟩
          · exact ⟨⟨r.val - (nb - 1), by have := r.isLt; omega⟩, ⟨nb - 1, by omega⟩, by simp only []; omega⟩
        obtain ⟨i, j, hij⟩ := hpair
        have halt := congrArg (fun f => altMat f (Fin.castAdd nb i) (Fin.natAdd na j)) heq
        rw [altMat_add, altMat_eq_zero_of_affine ha] at halt
        simp only [Matrix.add_apply, Matrix.zero_apply, add_zero, altMat_mulQuadMask_AB,
          hankelEntry] at halt
        have hreq : (⟨i.val + j.val, by omega⟩ : Fin (na + nb - 1)) = r := Fin.ext hij
        rw [hreq] at halt; exact halt
      rw [hmeq'] at hmdot
      have hdot1 : dotProduct Λ (Pi.single r₀ 1) = Λ r₀ := by
        unfold dotProduct
        rw [Finset.sum_eq_single r₀]
        · simp
        · intro r _ hr; simp [Pi.single_eq_of_ne hr]
        · intro h; exact absurd (Finset.mem_univ r₀) h
      rw [hdot1, hr₀] at hmdot
      exact absurd hmdot (by decide)
    · rw [one_smul] at heq
      have hgA : g ∈ A := by
        have hsum : g = mulQuadMask na nb (Pi.single r₀ 1) + h := by
          have hadd := congrArg (· + h) heq
          funext x
          have hx := congrFun hadd x
          simp only [Pi.add_apply] at hx ⊢
          calc g x = h x + g x + h x := by rw [add_comm (h x) (g x), add_assoc, z2_add_self, add_zero]
            _ = mulQuadMask na nb (Pi.single r₀ 1) x + h x := hx
        rw [hsum]
        exact Submodule.add_mem _ (mulQuadMask_mem_ambientSubspace na nb _) (hHΛ_le_A hh)
      exact hg_notA hgA

private theorem mul_polySubspace_le_add {d k₁ k₂ k₃ : ℕ} (hk : k₁ + k₂ ≤ k₃) {f g : F2Fun d}
    (hf : f ∈ polySubspace d k₁) (hg : g ∈ polySubspace d k₂) :
    f * g ∈ polySubspace d k₃ := by
  refine Submodule.span_induction
    (p := fun u _ => u * g ∈ polySubspace d k₃) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    refine Submodule.span_induction
      (p := fun v _ => monomialEvalZ2 S * v ∈ polySubspace d k₃) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨T, hT, rfl⟩
      rw [monomialEvalZ2_mul]
      exact monomialEvalZ2_mem_polySubspace ((Finset.card_union_le S T).trans (by omega))
    · simp
    · intro v₁ v₂ _ _ h1 h2; rw [mul_add]; exact Submodule.add_mem _ h1 h2
    · intro r v _ hv; rw [mul_smul_comm]; exact Submodule.smul_mem _ r hv
  · simp
  · intro u₁ u₂ _ _ h1 h2; rw [add_mul]; exact Submodule.add_mem _ h1 h2
  · intro r u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu

private theorem polySubspace_mono {d k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    polySubspace d k₁ ≤ polySubspace d k₂ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨S, hS, rfl⟩
  exact monomialEvalZ2_mem_polySubspace (hS.trans hk)

/-- **Type-F Closure Lemma:** if `(x₀ + g) * y₀ = f ∈ A_F` (`x₀, y₀ ∈ V₆`, `g ∉ A_F`), then `f ∈ V₆`! -/
private theorem mulAsym_typeF_mem_V6 {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    {g x₀ y₀ f : F2Fun (na + nb)}
    (hg_notA : g ∉ ambientSubspace (polyMulF2Asym na nb))
    (hx₀ : x₀ ∈ V6Subspace na nb) (hy₀ : y₀ ∈ V6Subspace na nb)
    (hfA : f ∈ ambientSubspace (polyMulF2Asym na nb))
    (hprod : (x₀ + g) * y₀ = f) :
    f ∈ V6Subspace na nb := by
  have hkill : f * (y₀ + 1) = 0 := by
    rw [← hprod]
    calc (x₀ + g) * y₀ * (y₀ + 1)
        = (x₀ + g) * (y₀ * y₀ + y₀) := by ring
      _ = (x₀ + g) * (y₀ + y₀) := by rw [f2fun_mul_self y₀]
      _ = (x₀ + g) * 0 := by rw [f2fun_add_self y₀]
      _ = 0 := mul_zero _
  obtain ⟨fm, faff, hfaff, hfeq⟩ := ambientSubspace_mulAsym_decomp hfA
  have hy1 : y₀ + 1 ∈ V6Subspace na nb :=
    Submodule.add_mem _ hy₀ (Vstar_le_V6 na nb (Submodule.mem_sup_left (one_mem_affineSubspace _)))
  obtain ⟨α, β, c, w, hy1eq⟩ := V6_decomp hy1
  by_cases hq : q6Mask na nb α β ≠ 0
  · -- Degree-4 separation on `mulQuadMask fm * mulQuadMask (q6Mask α β)`.
    have hdeg3 : mulQuadMask na nb fm * mulQuadMask na nb (q6Mask na nb α β) ∈
        polySubspace (na + nb) 3 := by
      have hexpand : mulQuadMask na nb fm * mulQuadMask na nb (q6Mask na nb α β) =
          f * (y₀ + 1) +
            mulQuadMask na nb fm * (constFun c + linForm w) +
            faff * (y₀ + 1) := by
        rw [hfeq, hy1eq]
        funext x
        simp only [Pi.mul_apply, Pi.add_apply]
        have h2 : ∀ a : ZMod 2, a + a = 0 := z2_add_self
        have hstep :
            (mulQuadMask na nb fm x + faff x) *
              (mulQuadMask na nb (q6Mask na nb α β) x + constFun c x + linForm w x) +
            mulQuadMask na nb fm x * (constFun c x + linForm w x) +
            faff x * (mulQuadMask na nb (q6Mask na nb α β) x + constFun c x + linForm w x) =
            mulQuadMask na nb fm x * mulQuadMask na nb (q6Mask na nb α β) x +
            (mulQuadMask na nb fm x * (constFun c x + linForm w x) +
              mulQuadMask na nb fm x * (constFun c x + linForm w x)) +
            (faff x * (mulQuadMask na nb (q6Mask na nb α β) x + constFun c x + linForm w x) +
              faff x * (mulQuadMask na nb (q6Mask na nb α β) x + constFun c x + linForm w x)) := by ring
        rw [hstep, h2, h2, add_zero, add_zero]
      rw [hexpand, hkill, zero_add]
      refine Submodule.add_mem _ ?_ ?_
      · exact mul_polySubspace_le_add (by omega) (mulQuadMask_mem_polySubspace na nb fm)
          (affineSubspace_le_polySubspace le_rfl (Submodule.add_mem _
            (constFun_mem_affineSubspace c) (linForm_mem_affineSubspace w)))
      · have hy1_p2 : y₀ + 1 ∈ polySubspace (na + nb) 2 :=
          ambientSubspace_mulAsym_le_polySubspace na nb (V6_le_ambient na nb hy1)
        exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl hfaff) hy1_p2
    have hfm_q6 : ∃ α' β', fm = q6Mask na nb α' β' := by
      by_contra hnot
      push Not at hnot
      obtain ⟨i₁, i₂, j₁, j₂, hi, hj, hne⟩ := cert.hTypeF_deg4 fm α β hnot hq
      have hcard : 3 < ({Fin.castAdd nb i₁, Fin.castAdd nb i₂, Fin.natAdd na j₁, Fin.natAdd na j₂} :
          Finset (Fin (na + nb))).card := by
        have hnat_ne : Fin.natAdd na j₁ ≠ Fin.natAdd na j₂ := fun h =>
          hj (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
        · omega
        · simp [hnat_ne]
        · simp [castAdd_ne_natAdd]
        · simp [hi, castAdd_ne_natAdd, Fin.castAdd_inj]
      have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hdeg3
      rw [anfCoeffAt_mulQuadMask_mul_mulQuadMask fm (q6Mask na nb α β) hi hj] at h0
      exact hne h0
    obtain ⟨α', β', rfl⟩ := hfm_q6
    rw [hfeq]
    exact Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb α' β')
      (Vstar_le_V6 na nb (Submodule.mem_sup_left hfaff))
  · push Not at hq
    rw [hq, mulQuadMask_zero, zero_add] at hy1eq
    by_cases hw : w ≠ 0
    · -- `mulQuadMask fm * linForm w ∈ polySubspace d 2` → rank-1 Hankel → `fm ∈ Q* ≤ Q_6`!
      have hdeg2 : mulQuadMask na nb fm * linForm w ∈ polySubspace (na + nb) 2 := by
        have hexpand : mulQuadMask na nb fm * linForm w =
            f * (y₀ + 1) + mulQuadMask na nb fm * constFun c + faff * (y₀ + 1) := by
          rw [hfeq, hy1eq]
          funext x
          simp only [Pi.mul_apply, Pi.add_apply]
          have h2 : ∀ a : ZMod 2, a + a = 0 := z2_add_self
          have hstep :
              (mulQuadMask na nb fm x + faff x) * (constFun c x + linForm w x) +
              mulQuadMask na nb fm x * constFun c x +
              faff x * (constFun c x + linForm w x) =
              mulQuadMask na nb fm x * linForm w x +
              (mulQuadMask na nb fm x * constFun c x + mulQuadMask na nb fm x * constFun c x) +
              (faff x * (constFun c x + linForm w x) + faff x * (constFun c x + linForm w x)) := by ring
          rw [hstep, h2, h2, add_zero, add_zero]
        rw [hexpand, hkill, zero_add]
        refine Submodule.add_mem _ ?_ ?_
        · have hsmul : mulQuadMask na nb fm * constFun c = c • mulQuadMask na nb fm := by
            funext x; simp [constFun, mul_comm]
          rw [hsmul]
          exact Submodule.smul_mem _ c (mulQuadMask_mem_polySubspace na nb fm)
        · have hy1_aff : y₀ + 1 ∈ affineSubspace (na + nb) := by
            rw [hy1eq]
            exact Submodule.add_mem _ (constFun_mem_affineSubspace c) (linForm_mem_affineSubspace w)
          exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl hfaff)
            (affineSubspace_le_polySubspace le_rfl hy1_aff)
      have hfm_qstar : ∃ α' : Fin 3 → ZMod 2, fm = qStarMask na nb α' := by
        by_contra hnot; push Not at hnot
        obtain ⟨rs, cs, hdet⟩ := cert.hMinors2 fm hnot
        have hdet0 : (Matrix.of fun u v : Fin 2 => hankelEntry na nb fm (rs u) (cs v)).det = 0 := by
          rw [Matrix.det_fin_two]
          simp only [Matrix.of_apply]
          have hsub : hankelEntry na nb fm (rs 0) (cs 0) * hankelEntry na nb fm (rs 1) (cs 1) -
              hankelEntry na nb fm (rs 0) (cs 1) * hankelEntry na nb fm (rs 1) (cs 0) =
              hankelEntry na nb fm (rs 0) (cs 0) * hankelEntry na nb fm (rs 1) (cs 1) +
              hankelEntry na nb fm (rs 0) (cs 1) * hankelEntry na nb fm (rs 1) (cs 0) := by
            have hneg : ∀ a : ZMod 2, -a = a := fun a => by rcases z2_eq_0_or_1 a with rfl | rfl <;> decide
            rw [sub_eq_add_neg, hneg]
          rw [hsub]
          exact mul_rank1_of_deg3_mul_lin_zero fm w hw hdeg2 (rs 0) (rs 1) (cs 0) (cs 1)
        exact hdet hdet0
      obtain ⟨α', rfl⟩ := hfm_qstar
      rw [hfeq]
      exact Submodule.add_mem _ (Vstar_le_V6 na nb (mulQuadMask_qStar_mem_Vstar na nb α'))
        (Vstar_le_V6 na nb (Submodule.mem_sup_left hfaff))
    · push Not at hw
      rw [hw, linForm_zero, add_zero] at hy1eq
      rcases z2_eq_0_or_1 c with rfl | rfl
      · -- `y₀ + 1 = 0` ⇒ `y₀ = 1` ⇒ `x₀ + g = f` ⇒ `g ∈ A_F`, contradiction!
        have hy1_1 : y₀ = 1 := by
          have hadd := congrArg (· + (1 : F2Fun (na + nb))) hy1eq
          funext x
          have hx := congrFun hadd x
          simp only [Pi.add_apply, Pi.one_apply, constFun, zero_add] at hx ⊢
          calc y₀ x = y₀ x + 1 + 1 := by rw [add_assoc, z2_add_self, add_zero]
            _ = 1 := hx
        rw [hy1_1, mul_one] at hprod
        have hgA : g ∈ ambientSubspace (polyMulF2Asym na nb) := by
          have hsum : g = f + x₀ := by
            have hadd := congrArg (· + x₀) hprod
            funext x
            have hx := congrFun hadd x
            simp only [Pi.add_apply] at hx ⊢
            calc g x = x₀ x + g x + x₀ x := by rw [add_comm (x₀ x) (g x), add_assoc, z2_add_self, add_zero]
              _ = f x + x₀ x := hx
          rw [hsum]
          exact Submodule.add_mem _ hfA (V6_le_ambient na nb hx₀)
        exact absurd hgA hg_notA
      · -- `y₀ + 1 = 1` ⇒ `y₀ = 0` ⇒ `f = 0 ∈ V₆`!
        have hy0 : y₀ = 0 := by
          have hadd := congrArg (· + (1 : F2Fun (na + nb))) hy1eq
          funext x
          have hx := congrFun hadd x
          simp only [Pi.add_apply, Pi.one_apply, constFun, Pi.zero_apply] at hx ⊢
          calc y₀ x = y₀ x + 1 + 1 := by rw [add_assoc, z2_add_self, add_zero]
            _ = 1 + 1 := hx
            _ = 0 := z2_add_self 1
        rw [hy0, mul_zero] at hprod
        rw [← hprod]
        exact Submodule.zero_mem _

/-- Helper: if `f + v₆ = linForm m * linForm ℓ_a + linForm ℓ_b * linForm ℓ_c` for a rational linear
vector `m = cA • placeVecA p + cB • placeVecB p` and `f ∈ A_F`, `v₆ ∈ V₆`, then `f ∈ V₆`! -/
private theorem mulAsym_typeL_finish {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    {f v₆ : F2Fun (na + nb)} (hfA : f ∈ ambientSubspace (polyMulF2Asym na nb))
    (hv₆ : v₆ ∈ V6Subspace na nb)
    (p : Fin 3) (cA cB : ZMod 2) (ℓa ℓb ℓc : Fin (na + nb) → ZMod 2)
    (heq : f + v₆ = linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) * linForm ℓa +
      linForm ℓb * linForm ℓc) :
    f ∈ V6Subspace na nb := by
  have hfvA : f + v₆ ∈ ambientSubspace (polyMulF2Asym na nb) :=
    Submodule.add_mem _ hfA (V6_le_ambient na nb hv₆)
  obtain ⟨fm, faff, hfaff, hdec⟩ := ambientSubspace_mulAsym_decomp hfvA
  have hfv_V6 : f + v₆ ∈ V6Subspace na nb := by
    by_cases hq6 : ∃ α β, fm = q6Mask na nb α β
    · obtain ⟨α, β, rfl⟩ := hq6
      rw [hdec]
      exact Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb α β)
        (Vstar_le_V6 na nb (Submodule.mem_sup_left hfaff))
    · exfalso
      push Not at hq6
      have hnotQstar : ∀ α : Fin 3 → ZMod 2, fm ≠ qStarMask na nb α := by
        intro α h; exact hq6 α 0 (by simpa [q6Mask, qStarMask] using h)
      obtain ⟨rs, cs, hdet⟩ := cert.hMinors2 fm hnotQstar
      have hge4 : 4 ≤ Module.finrank (ZMod 2) (colSpace (altMat (mulQuadMask na nb fm))) :=
        finrank_colSpace_altMat_ge_of_hankel_det_ne_zero fm rs cs hdet
      have halt : altMat (mulQuadMask na nb fm) =
          altMat (linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) * linForm ℓa +
            linForm ℓb * linForm ℓc) := by
        rw [← heq, hdec, altMat_add, altMat_eq_zero_of_affine hfaff, add_zero]
      have hrk4 : HasAltRankLe 4 (altMat (mulQuadMask na nb fm)) := by
        rw [halt, altMat_add]
        exact hasAltRankLe_add
          (hasAltRankLe_aff_mul_aff (linForm_mem_affineSubspace _) (linForm_mem_affineSubspace _))
          (hasAltRankLe_aff_mul_aff (linForm_mem_affineSubspace _) (linForm_mem_affineSubspace _))
      obtain ⟨hm_ne, hm_mem⟩ := mem_colSpace_and_ne_zero_of_eq_sum_two_prods halt hge4
      exact cert.hTypeL_rat_no_rk4 fm p cA cB hq6 hrk4 hm_ne hm_mem
  have hf_eq : f = (f + v₆) + v₆ := by rw [add_assoc, f2fun_add_self v₆, add_zero]
  rw [hf_eq]
  exact Submodule.add_mem _ hfv_V6 hv₆

/-- Helper: if `∑_p linForm (L p) * C(p) ∈ polySubspace d 2` (`pm = 0`), then it belongs to `Vstar ≤ V₆`
AND every `L p` is rational! -/
private theorem mulAsym_deg3_pm0_collapse {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    (L : Fin 3 → Fin (na + nb) → ZMod 2)
    (hp2 : (∑ p : Fin 3, linForm (L p) * mulQuadMask na nb (placeMaskC na nb p)) ∈
      polySubspace (na + nb) 2) :
    (∀ p : Fin 3, ∃ cA cB : ZMod 2, L p = cA • placeVecA na nb p + cB • placeVecB na nb p) ∧
    (∑ p : Fin 3, linForm (L p) * mulQuadMask na nb (placeMaskC na nb p)) ∈ V6Subspace na nb := by
  have hp2' : (∑ p : Fin 3, linForm (L p) * mulQuadMask na nb (placeMaskC na nb p)) +
      linForm 0 * mulQuadMask na nb (∑ p : Fin 3, (0 : ZMod 2) • placeMaskCp na nb p) ∈
      polySubspace (na + nb) 2 := by
    simpa [linForm_zero] using hp2
  have hrat := (cert.hTypeL_deg3 L 0 0 hp2').1 rfl
  refine ⟨hrat, ?_⟩
  refine Submodule.sum_mem _ fun p _ => ?_
  obtain ⟨cA, cB, hLp⟩ := hrat p
  rw [hLp, ratLin_mul_placeC cert.hna cert.hnb p cA cB]
  exact Submodule.smul_mem _ _
    (Vstar_le_V6 na nb (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self p))))

/-- Helper: handle a single-place `C'(p)` cubic term `(∑_r linForm (L r) * C(r)) + linForm L₃ * C'(p) + Q₂ = f'`! -/
private theorem mulAsym_typeL_single_Cp {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    {f : F2Fun (na + nb)} (hfA : f ∈ ambientSubspace (polyMulF2Asym na nb))
    (p : Fin 3) (L : Fin 3 → Fin (na + nb) → ZMod 2) (L₃ ℓ₁ ℓ₂ ℓ₄ : Fin (na + nb) → ZMod 2)
    (v₆ : F2Fun (na + nb)) (hv₆ : v₆ ∈ V6Subspace na nb)
    (heq : f + v₆ = (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) +
      linForm L₃ * mulQuadMask na nb (placeMaskCp na nb p) +
      linForm ℓ₁ * linForm ℓ₂ + linForm L₃ * linForm ℓ₄) :
    f ∈ V6Subspace na nb := by
  have hcubic_p2 :
      (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) +
        linForm L₃ * mulQuadMask na nb (∑ r : Fin 3, (Pi.single (M := fun _ => ZMod 2) p 1 r) • placeMaskCp na nb r) ∈
      polySubspace (na + nb) 2 := by
    have hsum_single : (∑ r : Fin 3, (Pi.single (M := fun _ => ZMod 2) p 1 r) • placeMaskCp na nb r) =
        placeMaskCp na nb p := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro h; exact absurd (Finset.mem_univ p) h
    rw [hsum_single]
    have hrew : (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) +
        linForm L₃ * mulQuadMask na nb (placeMaskCp na nb p) =
        (f + v₆) + linForm ℓ₁ * linForm ℓ₂ + linForm L₃ * linForm ℓ₄ := by
      rw [heq]
      funext x; simp only [Pi.add_apply]
      have h2 := z2_add_self
      set S := (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) x
      set T := (linForm L₃ * mulQuadMask na nb (placeMaskCp na nb p)) x
      set Q1 := (linForm ℓ₁ * linForm ℓ₂) x
      set Q2 := (linForm L₃ * linForm ℓ₄) x
      calc S + T
          = S + T + (Q1 + Q1) + (Q2 + Q2) := by rw [h2 Q1, h2 Q2, add_zero, add_zero]
        _ = (S + T + Q1 + Q2) + Q1 + Q2 := by ring
    rw [hrew]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact ambientSubspace_mulAsym_le_polySubspace na nb
        (Submodule.add_mem _ hfA (V6_le_ambient na nb hv₆))
    · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
    · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
  obtain ⟨cA, cB, hL₃⟩ := (cert.hTypeL_deg3 L L₃ (Pi.single p 1) hcubic_p2).2.1 p rfl
  obtain ⟨qp, w', hqp, hred⟩ := ratLin_mul_placeCp cert.hna cert.hnb p cA cB
  rw [hL₃, hred] at heq
  let L' : Fin 3 → Fin (na + nb) → ZMod 2 := fun r =>
    L r + if r = p then cA • placeVecAp na nb p + cB • placeVecBp na nb p else 0
  have hsumL' :
      (∑ r : Fin 3, linForm (L' r) * mulQuadMask na nb (placeMaskC na nb r)) =
      (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) +
        linForm (cA • placeVecAp na nb p + cB • placeVecBp na nb p) *
          mulQuadMask na nb (placeMaskC na nb p) := by
    simp only [L', linForm_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single p]
    · simp only [↓reduceIte, linForm_add, add_mul]
    · intro r _ hr; simp [hr, linForm_zero]
    · intro h; exact absurd (Finset.mem_univ p) h
  have hL'_p2 : (∑ r : Fin 3, linForm (L' r) * mulQuadMask na nb (placeMaskC na nb r)) ∈
      polySubspace (na + nb) 2 := by
    have hrew : (∑ r : Fin 3, linForm (L' r) * mulQuadMask na nb (placeMaskC na nb r)) =
        (f + v₆) + qp + linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) * linForm (w' + ℓ₄) +
        linForm ℓ₁ * linForm ℓ₂ := by
      rw [heq, hsumL', linForm_add w' ℓ₄]
      funext x; simp only [Pi.add_apply, Pi.mul_apply]
      have h2 := z2_add_self
      set S := (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) x
      set m := linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) x
      set m' := linForm (cA • placeVecAp na nb p + cB • placeVecBp na nb p) x *
          mulQuadMask na nb (placeMaskC na nb p) x
      set Q1 := linForm ℓ₁ x * linForm ℓ₂ x
      calc S + m'
          = S + m' + (qp x + qp x) + (m * linForm w' x + m * linForm w' x) +
            (m * linForm ℓ₄ x + m * linForm ℓ₄ x) + (Q1 + Q1) := by
              rw [h2, h2, h2, h2, add_zero, add_zero, add_zero, add_zero]
        _ = (S + (qp x + m * linForm w' x + m') + Q1 + m * linForm ℓ₄ x) + qp x +
            m * (linForm w' x + linForm ℓ₄ x) + Q1 := by ring
    rw [hrew]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact ambientSubspace_mulAsym_le_polySubspace na nb
        (Submodule.add_mem _ hfA (V6_le_ambient na nb hv₆))
    · exact ambientSubspace_mulAsym_le_polySubspace na nb (V6_le_ambient na nb hqp)
    · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
    · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
  have hsumL'_V6 : (∑ r : Fin 3, linForm (L' r) * mulQuadMask na nb (placeMaskC na nb r)) ∈
      V6Subspace na nb := (mulAsym_deg3_pm0_collapse cert L' hL'_p2).2
  set v₆' := v₆ + qp + ∑ r : Fin 3, linForm (L' r) * mulQuadMask na nb (placeMaskC na nb r)
  have hv₆' : v₆' ∈ V6Subspace na nb :=
    Submodule.add_mem _ (Submodule.add_mem _ hv₆ hqp) hsumL'_V6
  apply mulAsym_typeL_finish cert hfA hv₆' p cA cB (w' + ℓ₄) ℓ₁ ℓ₂
  rw [linForm_add w' ℓ₄]
  have hadd := congrArg (· + qp + ∑ r : Fin 3, linForm (L' r) * mulQuadMask na nb (placeMaskC na nb r)) heq
  rw [hsumL'] at hadd
  funext x
  have hx := congrFun hadd x
  simp only [Pi.add_apply, Pi.mul_apply, v₆'] at hx ⊢
  have h2 := z2_add_self
  calc f x + (v₆ x + qp x + (∑ r : Fin 3, linForm (L' r) * mulQuadMask na nb (placeMaskC na nb r)) x)
      = (f x + v₆ x) + qp x + ((∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) x +
          linForm (cA • placeVecAp na nb p + cB • placeVecBp na nb p) x *
            mulQuadMask na nb (placeMaskC na nb p) x) := by rw [hsumL']; simp only [Pi.add_apply, Pi.mul_apply]; ring
    _ = ((∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) x +
          (qp x + linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) x * linForm w' x +
            linForm (cA • placeVecAp na nb p + cB • placeVecBp na nb p) x *
              mulQuadMask na nb (placeMaskC na nb p) x) +
          linForm ℓ₁ x * linForm ℓ₂ x +
          linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) x * linForm ℓ₄ x) +
          qp x + ((∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) x +
          linForm (cA • placeVecAp na nb p + cB • placeVecBp na nb p) x *
            mulQuadMask na nb (placeMaskC na nb p) x) := hx
    _ = linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) x * (linForm w' x + linForm ℓ₄ x) +
          linForm ℓ₁ x * linForm ℓ₂ x +
          ((∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) x +
           (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) x) +
          (qp x + qp x) +
          (linForm (cA • placeVecAp na nb p + cB • placeVecBp na nb p) x *
              mulQuadMask na nb (placeMaskC na nb p) x +
           linForm (cA • placeVecAp na nb p + cB • placeVecBp na nb p) x *
              mulQuadMask na nb (placeMaskC na nb p) x) := by ring
    _ = linForm (cA • placeVecA na nb p + cB • placeVecB na nb p) x * (linForm w' x + linForm ℓ₄ x) +
          linForm ℓ₁ x * linForm ℓ₂ x := by rw [h2, h2, h2, add_zero, add_zero, add_zero]

/-- **Type-L Closure Lemma:** if `u * v + x₀ * y₀ = f ∈ A_F` (`u, v ∈ V*`, `x₀, y₀ ∈ V₆`,
`u * v ∉ polySubspace d 2`), then `f ∈ V₆`! -/
private theorem mulAsym_typeL_mem_V6 {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    {u v x₀ y₀ f : F2Fun (na + nb)}
    (hu : u ∈ VstarSubspace na nb) (hv : v ∈ VstarSubspace na nb)
    (hx₀ : x₀ ∈ V6Subspace na nb) (hy₀ : y₀ ∈ V6Subspace na nb)
    (hfA : f ∈ ambientSubspace (polyMulF2Asym na nb))
    (hg_notp2 : u * v ∉ polySubspace (na + nb) 2)
    (hsum : u * v + x₀ * y₀ = f) :
    f ∈ V6Subspace na nb := by
  -- Step 1: Strip constants from u, v, x₀, y₀ (shifting `f` by an element of `V₆`).
  obtain ⟨α₁, c₁, w₁, hu_eq⟩ := Vstar_decomp hu
  obtain ⟨α₂, c₂, w₂, hv_eq⟩ := Vstar_decomp hv
  obtain ⟨γ₁, δ₁, c₃, w₃, hx_eq⟩ := V6_decomp hx₀
  obtain ⟨γ₂, δ₂, c₄, w₄, hy_eq⟩ := V6_decomp hy₀
  let u' := mulQuadMask na nb (qStarMask na nb α₁) + linForm w₁
  let v' := mulQuadMask na nb (qStarMask na nb α₂) + linForm w₂
  let x' := mulQuadMask na nb (q6Mask na nb γ₁ δ₁) + linForm w₃
  let y' := mulQuadMask na nb (q6Mask na nb γ₂ δ₂) + linForm w₄
  have hu'V : u' ∈ V6Subspace na nb :=
    Submodule.add_mem _ (Vstar_le_V6 na nb (mulQuadMask_qStar_mem_Vstar na nb α₁))
      (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace w₁)))
  have hv'V : v' ∈ V6Subspace na nb :=
    Submodule.add_mem _ (Vstar_le_V6 na nb (mulQuadMask_qStar_mem_Vstar na nb α₂))
      (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace w₂)))
  have hx'V : x' ∈ V6Subspace na nb :=
    Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb γ₁ δ₁)
      (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace w₃)))
  have hy'V : y' ∈ V6Subspace na nb :=
    Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb γ₂ δ₂)
      (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace w₄)))
  have hconst_prod : ∀ (A B : F2Fun (na + nb)) (ca cb : ZMod 2),
      (A + constFun ca) * (B + constFun cb) = A * B + (ca • B + cb • A + constFun (ca * cb)) := by
    intro A B ca cb; funext z; simp [constFun]; ring
  have hsh1 : u * v = u' * v' + (c₁ • v' + c₂ • u' + constFun (c₁ * c₂)) := by
    have hu' : u = u' + constFun c₁ := by rw [hu_eq]; funext z; simp only [Pi.add_apply, u']; ring
    have hv' : v = v' + constFun c₂ := by rw [hv_eq]; funext z; simp only [Pi.add_apply, v']; ring
    rw [hu', hv', hconst_prod]
  have hsh2 : x₀ * y₀ = x' * y' + (c₃ • y' + c₄ • x' + constFun (c₃ * c₄)) := by
    have hx' : x₀ = x' + constFun c₃ := by rw [hx_eq]; funext z; simp only [Pi.add_apply, x']; ring
    have hy' : y₀ = y' + constFun c₄ := by rw [hy_eq]; funext z; simp only [Pi.add_apply, y']; ring
    rw [hx', hy', hconst_prod]
  let s_const : F2Fun (na + nb) :=
    (c₁ • v' + c₂ • u' + constFun (c₁ * c₂)) + (c₃ • y' + c₄ • x' + constFun (c₃ * c₄))
  have hs_const_V : s_const ∈ V6Subspace na nb :=
    Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hv'V) (Submodule.smul_mem _ _ hu'V))
        (Vstar_le_V6 na nb (Submodule.mem_sup_left (constFun_mem_affineSubspace _))))
      (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hy'V) (Submodule.smul_mem _ _ hx'V))
        (Vstar_le_V6 na nb (Submodule.mem_sup_left (constFun_mem_affineSubspace _))))
  have huv'_notp2 : u' * v' ∉ polySubspace (na + nb) 2 := by
    intro hp2
    apply hg_notp2
    rw [hsh1]
    exact Submodule.add_mem _ hp2
      (ambientSubspace_mulAsym_le_polySubspace na nb (V6_le_ambient na nb
        (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hv'V) (Submodule.smul_mem _ _ hu'V))
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (constFun_mem_affineSubspace _))))))
  -- Step 2: Normalize `(α₁, α₂)` and `((γ₁, δ₁), (γ₂, δ₂))` via swap / shear.
  have hnorm_Qstar : ∃ (a₁ a₂ : Fin 3 → ZMod 2) (l₁ l₂ : Fin (na + nb) → ZMod 2) (shA : F2Fun (na + nb)),
      (a₁ = 0 ∨ (a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₁ ≠ a₂)) ∧ shA ∈ V6Subspace na nb ∧
      u' * v' = (mulQuadMask na nb (qStarMask na nb a₁) + linForm l₁) *
                (mulQuadMask na nb (qStarMask na nb a₂) + linForm l₂) + shA := by
    by_cases h1 : α₁ = 0
    · exact ⟨α₁, α₂, w₁, w₂, 0, Or.inl h1, Submodule.zero_mem _, by simp [u', v']⟩
    · by_cases h2 : α₂ = 0
      · exact ⟨α₂, α₁, w₂, w₁, 0, Or.inl h2, Submodule.zero_mem _, by simp [u', v', mul_comm]⟩
      · by_cases h12 : α₁ = α₂
        · refine ⟨0, α₂, w₁ + w₂, w₂, v', Or.inl rfl, hv'V, ?_⟩
          have hsum_uv : mulQuadMask na nb (qStarMask na nb 0) + linForm (w₁ + w₂) = u' + v' := by
            dsimp only [u', v']
            rw [h12, linForm_add]
            have hq0 : qStarMask na nb 0 = 0 := by simp [qStarMask]
            rw [hq0, mulQuadMask_zero, zero_add]
            funext z
            simp only [Pi.add_apply]
            have h2 := z2_add_self (mulQuadMask na nb (qStarMask na nb α₂) z)
            calc linForm w₁ z + linForm w₂ z
                = (mulQuadMask na nb (qStarMask na nb α₂) z + mulQuadMask na nb (qStarMask na nb α₂) z) +
                    (linForm w₁ z + linForm w₂ z) := by rw [h2, zero_add]
              _ = (mulQuadMask na nb (qStarMask na nb α₂) z + linForm w₁ z) +
                    (mulQuadMask na nb (qStarMask na nb α₂) z + linForm w₂ z) := by ring
          rw [hsum_uv]
          calc u' * v' = u' * v' + (v' + v') := by rw [f2fun_add_self v', add_zero]
            _ = (u' * v' + v' * v') + v' := by rw [f2fun_mul_self v']; ring
            _ = (u' + v') * v' + v' := by ring
        · exact ⟨α₁, α₂, w₁, w₂, 0, Or.inr ⟨h1, h2, h12⟩, Submodule.zero_mem _, by simp [u', v']⟩
  have hnorm_Q6 : ∃ (g₁ d₁ g₂ d₂ : Fin 3 → ZMod 2) (l₃ l₄ : Fin (na + nb) → ZMod 2) (shB : F2Fun (na + nb)),
      ((g₁ = 0 ∧ d₁ = 0) ∨ ((g₁, d₁) ≠ (0, 0) ∧ (g₂, d₂) ≠ (0, 0) ∧ (g₁, d₁) ≠ (g₂, d₂))) ∧
      shB ∈ V6Subspace na nb ∧
      x' * y' = (mulQuadMask na nb (q6Mask na nb g₁ d₁) + linForm l₃) *
                (mulQuadMask na nb (q6Mask na nb g₂ d₂) + linForm l₄) + shB := by
    by_cases h1 : (γ₁, δ₁) = (0, 0)
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      exact ⟨0, 0, γ₂, δ₂, w₃, w₄, 0, Or.inl ⟨rfl, rfl⟩, Submodule.zero_mem _, by simp [x', y']⟩
    · by_cases h2 : (γ₂, δ₂) = (0, 0)
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨0, 0, γ₁, δ₁, w₄, w₃, 0, Or.inl ⟨rfl, rfl⟩, Submodule.zero_mem _, by simp [x', y', mul_comm]⟩
      · by_cases h12 : (γ₁, δ₁) = (γ₂, δ₂)
        · rcases Prod.mk.inj h12 with ⟨rfl, rfl⟩
          refine ⟨0, 0, γ₁, δ₁, w₃ + w₄, w₄, y', Or.inl ⟨rfl, rfl⟩, hy'V, ?_⟩
          have hsum_xy : mulQuadMask na nb (q6Mask na nb 0 0) + linForm (w₃ + w₄) = x' + y' := by
            dsimp only [x', y']
            rw [linForm_add]
            have hq0 : q6Mask na nb 0 0 = 0 := by simp [q6Mask]
            rw [hq0, mulQuadMask_zero, zero_add]
            funext z; simp only [Pi.add_apply]
            have h2 := z2_add_self (mulQuadMask na nb (q6Mask na nb γ₁ δ₁) z)
            calc linForm w₃ z + linForm w₄ z
                = (mulQuadMask na nb (q6Mask na nb γ₁ δ₁) z + mulQuadMask na nb (q6Mask na nb γ₁ δ₁) z) +
                    (linForm w₃ z + linForm w₄ z) := by rw [h2, zero_add]
              _ = (mulQuadMask na nb (q6Mask na nb γ₁ δ₁) z + linForm w₃ z) +
                    (mulQuadMask na nb (q6Mask na nb γ₁ δ₁) z + linForm w₄ z) := by ring
          rw [hsum_xy]
          calc x' * y' = x' * y' + (y' + y') := by rw [f2fun_add_self y', add_zero]
            _ = (x' * y' + y' * y') + y' := by rw [f2fun_mul_self y']; ring
            _ = (x' + y') * y' + y' := by ring
        · exact ⟨γ₁, δ₁, γ₂, δ₂, w₃, w₄, 0, Or.inr ⟨h1, h2, h12⟩, Submodule.zero_mem _, by simp [x', y']⟩
  obtain ⟨a₁, a₂, l₁, l₂, shA, ha_norm, hshA_V, hshA_eq⟩ := hnorm_Qstar
  obtain ⟨g₁, d₁, g₂, d₂, l₃, l₄, shB, hg_norm, hshB_V, hshB_eq⟩ := hnorm_Q6
  set U := mulQuadMask na nb (qStarMask na nb a₁) + linForm l₁
  set V := mulQuadMask na nb (qStarMask na nb a₂) + linForm l₂
  set X := mulQuadMask na nb (q6Mask na nb g₁ d₁) + linForm l₃
  set Y := mulQuadMask na nb (q6Mask na nb g₂ d₂) + linForm l₄
  set sh0 := s_const + shA + shB
  have hsh0_V : sh0 ∈ V6Subspace na nb := Submodule.add_mem _ (Submodule.add_mem _ hs_const_V hshA_V) hshB_V
  have hUV_notp2 : U * V ∉ polySubspace (na + nb) 2 := by
    intro hp2; apply huv'_notp2
    rw [hshA_eq]
    exact Submodule.add_mem _ hp2 (ambientSubspace_mulAsym_le_polySubspace na nb (V6_le_ambient na nb hshA_V))
  have hUVXY : f + sh0 = U * V + X * Y := by
    rw [← hsum, hsh1, hsh2, hshA_eq, hshB_eq]
    funext z; simp only [Pi.add_apply, sh0, s_const]
    have h2 := z2_add_self
    have hcancel : ∀ p q : ZMod 2, p + q + q = p := fun p q => by rw [add_assoc, h2, add_zero]
    ring_nf
    simp [show (2 : ZMod 2) = 0 by decide]
  -- Step 3: Extract bipartite deg-4 matching `deg4(a₁, a₂) = deg4((g₁,d₁), (g₂,d₂))`!
  have hdeg4 : ∀ (i₁ i₂ : Fin na) (j₁ j₂ : Fin nb), i₁ ≠ i₂ → j₁ ≠ j₂ →
      hankelEntry na nb (qStarMask na nb a₁) i₁ j₁ * hankelEntry na nb (qStarMask na nb a₂) i₂ j₂ +
      hankelEntry na nb (qStarMask na nb a₁) i₁ j₂ * hankelEntry na nb (qStarMask na nb a₂) i₂ j₁ +
      hankelEntry na nb (qStarMask na nb a₁) i₂ j₁ * hankelEntry na nb (qStarMask na nb a₂) i₁ j₂ +
      hankelEntry na nb (qStarMask na nb a₁) i₂ j₂ * hankelEntry na nb (qStarMask na nb a₂) i₁ j₁ =
      hankelEntry na nb (q6Mask na nb g₁ d₁) i₁ j₁ * hankelEntry na nb (q6Mask na nb g₂ d₂) i₂ j₂ +
      hankelEntry na nb (q6Mask na nb g₁ d₁) i₁ j₂ * hankelEntry na nb (q6Mask na nb g₂ d₂) i₂ j₁ +
      hankelEntry na nb (q6Mask na nb g₁ d₁) i₂ j₁ * hankelEntry na nb (q6Mask na nb g₂ d₂) i₁ j₂ +
      hankelEntry na nb (q6Mask na nb g₁ d₁) i₂ j₂ * hankelEntry na nb (q6Mask na nb g₂ d₂) i₁ j₁ := by
    intro i₁ i₂ j₁ j₂ hi hj
    have hq4_p3 : mulQuadMask na nb (qStarMask na nb a₁) * mulQuadMask na nb (qStarMask na nb a₂) +
        mulQuadMask na nb (q6Mask na nb g₁ d₁) * mulQuadMask na nb (q6Mask na nb g₂ d₂) ∈
        polySubspace (na + nb) 3 := by
      have hrew : mulQuadMask na nb (qStarMask na nb a₁) * mulQuadMask na nb (qStarMask na nb a₂) +
          mulQuadMask na nb (q6Mask na nb g₁ d₁) * mulQuadMask na nb (q6Mask na nb g₂ d₂) =
          (f + sh0) +
          (mulQuadMask na nb (qStarMask na nb a₁) * linForm l₂ +
            linForm l₁ * mulQuadMask na nb (qStarMask na nb a₂) + linForm l₁ * linForm l₂) +
          (mulQuadMask na nb (q6Mask na nb g₁ d₁) * linForm l₄ +
            linForm l₃ * mulQuadMask na nb (q6Mask na nb g₂ d₂) + linForm l₃ * linForm l₄) := by
        rw [hUVXY]
        funext z; simp only [Pi.add_apply, Pi.mul_apply, U, V, X, Y]
        ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
      rw [hrew]
      have h23 : polySubspace (na + nb) 2 ≤ polySubspace (na + nb) 3 := polySubspace_mono (by omega)
      have h1_p1 : ∀ w, linForm w ∈ polySubspace (na + nb) 1 :=
        fun w => affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace w)
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact h23 (ambientSubspace_mulAsym_le_polySubspace na nb
          (Submodule.add_mem _ hfA (V6_le_ambient na nb hsh0_V)))
      · refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact mul_polySubspace_le_add (by omega) (mulQuadMask_mem_polySubspace na nb _) (h1_p1 l₂)
        · rw [mul_comm]; exact mul_polySubspace_le_add (by omega) (mulQuadMask_mem_polySubspace na nb _) (h1_p1 l₁)
        · exact mul_polySubspace_le_add (by omega) (h1_p1 l₁) (h1_p1 l₂)
      · refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact mul_polySubspace_le_add (by omega) (mulQuadMask_mem_polySubspace na nb _) (h1_p1 l₄)
        · rw [mul_comm]; exact mul_polySubspace_le_add (by omega) (mulQuadMask_mem_polySubspace na nb _) (h1_p1 l₃)
        · exact mul_polySubspace_le_add (by omega) (h1_p1 l₃) (h1_p1 l₄)
    have hcard : 3 < ({Fin.castAdd nb i₁, Fin.castAdd nb i₂, Fin.natAdd na j₁, Fin.natAdd na j₂} :
        Finset (Fin (na + nb))).card := by
      have hnat_ne : Fin.natAdd na j₁ ≠ Fin.natAdd na j₂ := fun h =>
        hj (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
      · omega
      · simp [hnat_ne]
      · simp [castAdd_ne_natAdd]
      · simp [hi, castAdd_ne_natAdd, Fin.castAdd_inj]
    have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace hcard hq4_p3
    rw [map_add, anfCoeffAt_mulQuadMask_mul_mulQuadMask _ _ hi hj,
      anfCoeffAt_mulQuadMask_mul_mulQuadMask _ _ hi hj] at h0
    exact z2_eq_of_add_eq_zero h0
  -- Linear embeddings for `gl2_rebasis` on `Q*` and `Q₆`.
  let embQstar : (Fin 3 → ZMod 2) →ₗ[ZMod 2] F2Fun (na + nb) :=
    { toFun := fun α => mulQuadMask na nb (qStarMask na nb α)
      map_add' := fun α β => by
        rw [mulQuadMask_add]; apply congrArg (mulQuadMask na nb); unfold qStarMask; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r α => by
        dsimp only [RingHom.id_apply]
        rw [← mulQuadMask_smul]; apply congrArg (mulQuadMask na nb)
        unfold qStarMask; simp [Finset.smul_sum, smul_smul] }
  let embQ6 : ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) →ₗ[ZMod 2] F2Fun (na + nb) :=
    { toFun := fun p => mulQuadMask na nb (q6Mask na nb p.1 p.2)
      map_add' := fun p q => by
        rw [mulQuadMask_add]; apply congrArg (mulQuadMask na nb)
        unfold q6Mask; simp [add_smul, Finset.sum_add_distrib]; abel
      map_smul' := fun r p => by
        dsimp only [RingHom.id_apply]
        rw [← mulQuadMask_smul]; apply congrArg (mulQuadMask na nb)
        unfold q6Mask; simp [smul_add, Finset.smul_sum, smul_smul] }
  have hQstar_sum : ∀ (w : Fin (na + nb) → ZMod 2) (α : Fin 3 → ZMod 2),
      linForm w * mulQuadMask na nb (qStarMask na nb α) =
        ∑ p : Fin 3, linForm (α p • w) * mulQuadMask na nb (placeMaskC na nb p) := by
    intro w α
    have hq : mulQuadMask na nb (qStarMask na nb α) =
        ∑ p : Fin 3, α p • mulQuadMask na nb (placeMaskC na nb p) := by
      funext z; unfold qStarMask mulQuadMask
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
    rw [hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [linForm_smul, smul_mul_assoc, mul_smul_comm]
  -- Step 4: Branch on the 4 exhaustive cases of `cert.hTypeL_deg4`!
  rcases cert.hTypeL_deg4 a₁ a₂ g₁ d₁ g₂ d₂ ha_norm hg_norm hdeg4 with
    ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, p, hp1, hp2⟩ |
    ⟨ha1, ha2, ha12, hb1, hb2⟩ |
    ⟨ha1, ha2, ha12, p, x, hx_ne, hp_inA, hx_inA, hp_inB, hx_inB⟩
  · -- **Branch A1 (`a₁ = 0, g₁ = 0, d₁ = 0`):**
    have ha2_ne : a₂ ≠ 0 := by
      intro h0; apply hUV_notp2
      simp only [U, V, h0, qStarMask, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
        mulQuadMask_zero, zero_add]
      exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
    let L : Fin 3 → Fin (na + nb) → ZMod 2 := fun r => a₂ r • l₁ + g₂ r • l₃
    have hexpand : f + sh0 =
        (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) +
        linForm l₃ * mulQuadMask na nb (∑ r : Fin 3, d₂ r • placeMaskCp na nb r) +
        linForm l₁ * linForm l₂ + linForm l₃ * linForm l₄ := by
      rw [hUVXY]
      have hU : U = linForm l₁ := by simp [U, qStarMask, mulQuadMask_zero]
      have hX : X = linForm l₃ := by simp [X, q6Mask, mulQuadMask_zero]
      have hY : Y = mulQuadMask na nb (qStarMask na nb g₂) +
          mulQuadMask na nb (∑ r : Fin 3, d₂ r • placeMaskCp na nb r) + linForm l₄ := by
        simp only [Y, q6Mask, qStarMask, ← mulQuadMask_add]
      rw [hU, hX, hY]
      simp only [V, L, linForm_add, add_mul, Finset.sum_add_distrib, ← hQstar_sum]
      ring
    by_cases hd0 : d₂ = 0
    · -- `d₂ = 0`: `pm = 0` collapse!
      rw [hd0] at hexpand
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, mulQuadMask_zero, mul_zero,
        add_zero] at hexpand
      have hL_p2 : (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) ∈
          polySubspace (na + nb) 2 := by
        have hrew : (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) =
            (f + sh0) + linForm l₁ * linForm l₂ + linForm l₃ * linForm l₄ := by
          rw [hexpand]; funext z; simp only [Pi.add_apply]
          ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
        rw [hrew]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
        · exact ambientSubspace_mulAsym_le_polySubspace na nb
            (Submodule.add_mem _ hfA (V6_le_ambient na nb hsh0_V))
        · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
            (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
            (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
      obtain ⟨hL_rat, hL_V6⟩ := mulAsym_deg3_pm0_collapse cert L hL_p2
      have hex_p : ∃ p : Fin 3, a₂ p = 1 := by
        by_contra hall; push Not at hall
        apply ha2_ne; funext r
        rcases z2_eq_0_or_1 (a₂ r) with h0 | h1
        · exact h0
        · exact absurd h1 (hall r)
      obtain ⟨p, hp⟩ := hex_p
      obtain ⟨cA, cB, hLp⟩ := hL_rat p
      set sh1 := sh0 + ∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)
      have hsh1_V : sh1 ∈ V6Subspace na nb := Submodule.add_mem _ hsh0_V hL_V6
      have hquad : f + sh1 = linForm l₁ * linForm l₂ + linForm l₃ * linForm l₄ := by
        have hadd := congrArg (· + ∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) hexpand
        funext z; have hz := congrFun hadd z
        simp only [Pi.add_apply, sh1] at hz ⊢
        have h2 := z2_add_self
        calc f z + (sh0 z + (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) z)
            = (f z + sh0 z) + (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) z := by ring
          _ = _ := hz
          _ = linForm l₁ z * linForm l₂ z + linForm l₃ z * linForm l₄ z +
              ((∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) z +
               (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) z) := by
                simp only [Pi.mul_apply]; ring
          _ = linForm l₁ z * linForm l₂ z + linForm l₃ z * linForm l₄ z := by rw [h2, add_zero]
      rcases z2_eq_0_or_1 (g₂ p) with hg2p | hg2p
      · -- `L p = l₁` is rational!
        have hl1 : l₁ = cA • placeVecA na nb p + cB • placeVecB na nb p := by
          simpa [L, hp, hg2p] using hLp
        rw [hl1] at hquad
        exact mulAsym_typeL_finish cert hfA hsh1_V p cA cB l₂ l₃ l₄ hquad
      · -- `L p = l₁ + l₃` is rational ⇒ `l₁*l₂ + l₃*l₄ = (l₁+l₃)*l₄ + l₁*(l₂+l₄)`!
        have hl13 : l₁ + l₃ = cA • placeVecA na nb p + cB • placeVecB na nb p := by
          simpa [L, hp, hg2p] using hLp
        apply mulAsym_typeL_finish cert hfA hsh1_V p cA cB l₄ l₁ (l₂ + l₄)
        rw [hquad, ← hl13, linForm_add, linForm_add]
        funext z; simp only [Pi.add_apply, Pi.mul_apply]
        ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
    · by_cases hd1 : ∃ p : Fin 3, d₂ = Pi.single p 1
      · obtain ⟨p, rfl⟩ := hd1
        have hsum_single : (∑ r : Fin 3, (Pi.single (M := fun _ => ZMod 2) p 1 r) • placeMaskCp na nb r) =
            placeMaskCp na nb p := by
          rw [Finset.sum_eq_single p]
          · simp
          · intro r _ hr; simp [Pi.single_eq_of_ne hr]
          · intro h; exact absurd (Finset.mem_univ p) h
        rw [hsum_single] at hexpand
        exact mulAsym_typeL_single_Cp cert hfA p L l₃ l₁ l₂ l₄ sh0 hsh0_V hexpand
      · -- `d₂` has weight `≥ 2`: `l₃ = 0` ⇒ `X = 0` ⇒ `U * V = f + sh0 ∈ polySubspace d 2`, contradiction!
        push Not at hd1
        have hcubic_p2 :
            (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) +
              linForm l₃ * mulQuadMask na nb (∑ r : Fin 3, d₂ r • placeMaskCp na nb r) ∈
            polySubspace (na + nb) 2 := by
          have hrew : (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) +
              linForm l₃ * mulQuadMask na nb (∑ r : Fin 3, d₂ r • placeMaskCp na nb r) =
              (f + sh0) + linForm l₁ * linForm l₂ + linForm l₃ * linForm l₄ := by
            rw [hexpand]; funext z; simp only [Pi.add_apply]
            ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
          rw [hrew]
          refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
          · exact ambientSubspace_mulAsym_le_polySubspace na nb
              (Submodule.add_mem _ hfA (V6_le_ambient na nb hsh0_V))
          · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
              (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
          · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
              (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
        have hl3_0 : l₃ = 0 := (cert.hTypeL_deg3 L l₃ d₂ hcubic_p2).2.2 hd0 hd1
        have hX0 : X = 0 := by simp [X, hl3_0, q6Mask, mulQuadMask_zero, linForm_zero]
        rw [hX0, zero_mul, add_zero] at hUVXY
        exact absurd (hUVXY ▸ ambientSubspace_mulAsym_le_polySubspace na nb
          (Submodule.add_mem _ hfA (V6_le_ambient na nb hsh0_V))) hUV_notp2
  · -- **Branch A2 (`a₁ = 0`, `span{q₃, q₄} = span{C(p), C'(p)}`):**
    have hne : (Pi.single p (1 : ZMod 2), (0 : Fin 3 → ZMod 2)) ≠ ((0 : Fin 3 → ZMod 2), Pi.single p 1) := by
      intro h; have h1 := congrFun (Prod.mk.inj h).1 p; simp at h1
    obtain ⟨l₃', l₄', shR, hshR_cases, hre⟩ :=
      gl2_rebasis embQ6 (g₁, d₁) (g₂, d₂) (Pi.single p 1, 0) (0, Pi.single p 1) l₃ l₄ hp1 hp2 hne
    have hshR_V : shR ∈ V6Subspace na nb := by
      rcases hshR_cases with rfl | rfl | rfl
      · exact Submodule.zero_mem _
      · exact Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb g₁ d₁)
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace l₃)))
      · exact Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb g₂ d₂)
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace l₄)))
    have hC_p : embQ6 (Pi.single p 1, 0) = mulQuadMask na nb (placeMaskC na nb p) := by
      change mulQuadMask na nb (q6Mask na nb (Pi.single p 1) 0) = _
      apply congrArg (mulQuadMask na nb); unfold q6Mask; simp [Finset.sum_eq_single p]
    have hCp_p : embQ6 (0, Pi.single p 1) = mulQuadMask na nb (placeMaskCp na nb p) := by
      change mulQuadMask na nb (q6Mask na nb 0 (Pi.single p 1)) = _
      apply congrArg (mulQuadMask na nb); unfold q6Mask; simp [Finset.sum_eq_single p]
    rw [hC_p, hCp_p] at hre
    let L : Fin 3 → Fin (na + nb) → ZMod 2 := fun r =>
      a₂ r • l₁ + if r = p then placeVecAp na nb p + placeVecBp na nb p + l₄' else 0
    have hL_sum : (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) =
        linForm l₁ * mulQuadMask na nb (qStarMask na nb a₂) +
        linForm (placeVecAp na nb p + placeVecBp na nb p + l₄') *
          mulQuadMask na nb (placeMaskC na nb p) := by
      simp only [L, linForm_add, add_mul, Finset.sum_add_distrib, ← hQstar_sum]
      congr 1
      rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte, linForm_add, add_mul]
      · intro r _ hr; simp [hr, linForm_zero]
      · intro h; exact absurd (Finset.mem_univ p) h
    apply mulAsym_typeL_single_Cp cert hfA p L l₃' l₁ l₂ l₄' (sh0 + shR) (Submodule.add_mem _ hsh0_V hshR_V)
    rw [hL_sum, ← add_assoc, hUVXY]
    have hU : U = linForm l₁ := by simp [U, qStarMask, mulQuadMask_zero]
    have hXY : X * Y = (mulQuadMask na nb (placeMaskC na nb p) + linForm l₃') *
        (mulQuadMask na nb (placeMaskCp na nb p) + linForm l₄') + shR := hre
    rw [hU, hXY]
    have hmul : (mulQuadMask na nb (placeMaskC na nb p) + linForm l₃') *
        (mulQuadMask na nb (placeMaskCp na nb p) + linForm l₄') =
        linForm (placeVecAp na nb p + placeVecBp na nb p + l₄') *
          mulQuadMask na nb (placeMaskC na nb p) +
        linForm l₃' * mulQuadMask na nb (placeMaskCp na nb p) +
        linForm l₃' * linForm l₄' := by
      rw [linForm_add]
      calc (mulQuadMask na nb (placeMaskC na nb p) + linForm l₃') *
            (mulQuadMask na nb (placeMaskCp na nb p) + linForm l₄')
          = mulQuadMask na nb (placeMaskC na nb p) * mulQuadMask na nb (placeMaskCp na nb p) +
            linForm l₄' * mulQuadMask na nb (placeMaskC na nb p) +
            linForm l₃' * mulQuadMask na nb (placeMaskCp na nb p) +
            linForm l₃' * linForm l₄' := by ring
        _ = _ := by rw [placeC_mul_placeCp cert.hna cert.hnb p]; ring
    rw [hmul]
    funext z; simp only [Pi.add_apply, Pi.mul_apply, V]
    ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
  · -- **Branch B1 (`a₁, a₂` indep, `span{q₃, q₄} = span{a₁, a₂}`):**
    have hne : (a₁, (0 : Fin 3 → ZMod 2)) ≠ (a₂, (0 : Fin 3 → ZMod 2)) := fun h =>
      ha12 (Prod.mk.inj h).1
    obtain ⟨l₃', l₄', shR, hshR_cases, hre⟩ :=
      gl2_rebasis embQ6 (g₁, d₁) (g₂, d₂) (a₁, 0) (a₂, 0) l₃ l₄ hb1 hb2 hne
    have hshR_V : shR ∈ V6Subspace na nb := by
      rcases hshR_cases with rfl | rfl | rfl
      · exact Submodule.zero_mem _
      · exact Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb g₁ d₁)
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace l₃)))
      · exact Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb g₂ d₂)
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace l₄)))
    have hA1 : embQ6 (a₁, 0) = mulQuadMask na nb (qStarMask na nb a₁) := by
      change mulQuadMask na nb (q6Mask na nb a₁ 0) = _; simp [q6Mask, qStarMask]
    have hA2 : embQ6 (a₂, 0) = mulQuadMask na nb (qStarMask na nb a₂) := by
      change mulQuadMask na nb (q6Mask na nb a₂ 0) = _; simp [q6Mask, qStarMask]
    rw [hA1, hA2] at hre
    let L : Fin 3 → Fin (na + nb) → ZMod 2 := fun r => a₁ r • (l₂ + l₄') + a₂ r • (l₁ + l₃')
    have hL_eq : f + (sh0 + shR) =
        (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) +
        linForm l₁ * linForm l₂ + linForm l₃' * linForm l₄' := by
      rw [← add_assoc, hUVXY]
      have hXY : X * Y = (mulQuadMask na nb (qStarMask na nb a₁) + linForm l₃') *
          (mulQuadMask na nb (qStarMask na nb a₂) + linForm l₄') + shR := hre
      rw [hXY]
      simp only [L, linForm_add, add_mul, Finset.sum_add_distrib, ← hQstar_sum]
      funext z; simp only [Pi.add_apply, Pi.mul_apply, U, V]
      ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
    have hL_p2 : (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) ∈
        polySubspace (na + nb) 2 := by
      have hrew : (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) =
          (f + (sh0 + shR)) + linForm l₁ * linForm l₂ + linForm l₃' * linForm l₄' := by
        rw [hL_eq]; funext z; simp only [Pi.add_apply]
        ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
      rw [hrew]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact ambientSubspace_mulAsym_le_polySubspace na nb
          (Submodule.add_mem _ hfA (V6_le_ambient na nb (Submodule.add_mem _ hsh0_V hshR_V)))
      · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
          (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
      · exact mul_polySubspace_le_add (by omega) (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
          (affineSubspace_le_polySubspace le_rfl (linForm_mem_affineSubspace _))
    obtain ⟨hL_rat, hL_V6⟩ := mulAsym_deg3_pm0_collapse cert L hL_p2
    set sh1 := (sh0 + shR) + ∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)
    have hsh1_V : sh1 ∈ V6Subspace na nb := Submodule.add_mem _ (Submodule.add_mem _ hsh0_V hshR_V) hL_V6
    have hquad : f + sh1 = linForm l₁ * linForm l₂ + linForm l₃' * linForm l₄' := by
      have hadd := congrArg (· + ∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) hL_eq
      funext z; have hz := congrFun hadd z
      simp only [Pi.add_apply, sh1] at hz ⊢
      have h2 := z2_add_self
      calc f z + (sh0 z + shR z + (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) z)
          = f z + (sh0 z + shR z) + (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) z := by ring
        _ = _ := hz
        _ = linForm l₁ z * linForm l₂ z + linForm l₃' z * linForm l₄' z +
            ((∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) z +
             (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) z) := by
              simp only [Pi.mul_apply]; ring
        _ = linForm l₁ z * linForm l₂ z + linForm l₃' z * linForm l₄' z := by rw [h2, add_zero]
    -- Since `a₁ ≠ a₂`, there exists `p : Fin 3` where `a₁ p ≠ a₂ p`!
    have hex_diff : ∃ p : Fin 3, a₁ p ≠ a₂ p := by
      by_contra hall; push Not at hall
      exact ha12 (funext hall)
    obtain ⟨p, hdiff⟩ := hex_diff
    obtain ⟨cA, cB, hLp⟩ := hL_rat p
    rcases z2_eq_0_or_1 (a₁ p) with h1 | h1 <;> rcases z2_eq_0_or_1 (a₂ p) with h2 | h2
    · exact absurd (h1.trans h2.symm) hdiff
    · -- `L p = l₁ + l₃'` is rational!
      have hl13 : l₁ + l₃' = cA • placeVecA na nb p + cB • placeVecB na nb p := by
        simpa [L, h1, h2] using hLp
      apply mulAsym_typeL_finish cert hfA hsh1_V p cA cB l₄' l₁ (l₂ + l₄')
      rw [hquad, ← hl13, linForm_add, linForm_add]
      funext z; simp only [Pi.add_apply, Pi.mul_apply]
      ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
    · -- `L p = l₂ + l₄'` is rational!
      have hl24 : l₂ + l₄' = cA • placeVecA na nb p + cB • placeVecB na nb p := by
        simpa [L, h1, h2] using hLp
      apply mulAsym_typeL_finish cert hfA hsh1_V p cA cB l₃' (l₁ + l₃') l₂
      rw [hquad, ← hl24, linForm_add, linForm_add]
      funext z; simp only [Pi.add_apply, Pi.mul_apply]
      ring_nf; simp [show (2 : ZMod 2) = 0 by decide]
    · exact absurd (h1.trans h2.symm) hdiff
  · -- **Branch B2 (`q₁ = q₃ = C(p)`, `q₂ = x`, `q₄ = x + C'(p)`):**
    obtain ⟨l₁', l₂', shRA, hshRA_cases, hreA⟩ :=
      gl2_rebasis embQstar a₁ a₂ (Pi.single p 1) x l₁ l₂ hp_inA hx_inA hx_ne.symm
    have hneB : (Pi.single p (1 : ZMod 2), (0 : Fin 3 → ZMod 2)) ≠ (x, Pi.single p 1) := by
      intro h; have h1 := congrFun (Prod.mk.inj h).2 p; simp at h1
    obtain ⟨l₃', l₄', shRB, hshRB_cases, hreB⟩ :=
      gl2_rebasis embQ6 (g₁, d₁) (g₂, d₂) (Pi.single p 1, 0) (x, Pi.single p 1) l₃ l₄ hp_inB hx_inB hneB
    have hshRA_V : shRA ∈ V6Subspace na nb := by
      rcases hshRA_cases with rfl | rfl | rfl
      · exact Submodule.zero_mem _
      · exact Submodule.add_mem _ (Vstar_le_V6 na nb (mulQuadMask_qStar_mem_Vstar na nb a₁))
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace l₁)))
      · exact Submodule.add_mem _ (Vstar_le_V6 na nb (mulQuadMask_qStar_mem_Vstar na nb a₂))
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace l₂)))
    have hshRB_V : shRB ∈ V6Subspace na nb := by
      rcases hshRB_cases with rfl | rfl | rfl
      · exact Submodule.zero_mem _
      · exact Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb g₁ d₁)
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace l₃)))
      · exact Submodule.add_mem _ (mulQuadMask_q6_mem_V6 na nb g₂ d₂)
          (Vstar_le_V6 na nb (Submodule.mem_sup_left (linForm_mem_affineSubspace l₄)))
    have hA_Cp : embQstar (Pi.single p 1) = mulQuadMask na nb (placeMaskC na nb p) := by
      change mulQuadMask na nb (qStarMask na nb (Pi.single p 1)) = _
      apply congrArg (mulQuadMask na nb); unfold qStarMask; simp
    have hB_Cp : embQ6 (Pi.single p 1, 0) = mulQuadMask na nb (placeMaskC na nb p) := by
      change mulQuadMask na nb (q6Mask na nb (Pi.single p 1) 0) = _
      apply congrArg (mulQuadMask na nb); unfold q6Mask; simp [Finset.sum_eq_single p]
    have hB_xCp : embQ6 (x, Pi.single p 1) =
        mulQuadMask na nb (qStarMask na nb x) + mulQuadMask na nb (placeMaskCp na nb p) := by
      change mulQuadMask na nb (q6Mask na nb x (Pi.single p 1)) = _
      unfold q6Mask qStarMask
      rw [← mulQuadMask_add]; congr 1
      apply congrArg (mulQuadMask na nb)
      rw [Finset.sum_eq_single p]
      · simp
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro h; exact absurd (Finset.mem_univ p) h
    rw [hA_Cp] at hreA
    rw [hB_Cp, hB_xCp] at hreB
    let L : Fin 3 → Fin (na + nb) → ZMod 2 := fun r =>
      x r • (l₁' + l₃') + if r = p then placeVecAp na nb p + placeVecBp na nb p + l₂' + l₄' else 0
    have hL_sum : (∑ r : Fin 3, linForm (L r) * mulQuadMask na nb (placeMaskC na nb r)) =
        linForm (l₁' + l₃') * mulQuadMask na nb (qStarMask na nb x) +
        linForm (placeVecAp na nb p + placeVecBp na nb p + l₂' + l₄') *
          mulQuadMask na nb (placeMaskC na nb p) := by
      simp only [L, linForm_add, add_mul, Finset.sum_add_distrib, ← hQstar_sum]
      congr 1
      rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte, linForm_add, add_mul]
      · intro r _ hr; simp [hr, linForm_zero]
      · intro h; exact absurd (Finset.mem_univ p) h
    apply mulAsym_typeL_single_Cp cert hfA p L l₃' l₁' l₂' l₄' (sh0 + shRA + shRB)
      (Submodule.add_mem _ (Submodule.add_mem _ hsh0_V hshRA_V) hshRB_V)
    rw [hL_sum]
    have hUV : U * V = (mulQuadMask na nb (placeMaskC na nb p) + linForm l₁') *
        (mulQuadMask na nb (qStarMask na nb x) + linForm l₂') + shRA := hreA
    have hXY : X * Y = (mulQuadMask na nb (placeMaskC na nb p) + linForm l₃') *
        (mulQuadMask na nb (qStarMask na nb x) + mulQuadMask na nb (placeMaskCp na nb p) + linForm l₄') +
        shRB := hreB
    have hcomb : f + (sh0 + shRA + shRB) = (U * V + shRA) + (X * Y + shRB) := by
      rw [← add_assoc, ← add_assoc, hUVXY]
      funext z; simp only [Pi.add_apply]; ring
    rw [hcomb, hUV, hXY]
    have hprod_cancel :
        (mulQuadMask na nb (placeMaskC na nb p) + linForm l₁') *
          (mulQuadMask na nb (qStarMask na nb x) + linForm l₂') +
        (mulQuadMask na nb (placeMaskC na nb p) + linForm l₃') *
          (mulQuadMask na nb (qStarMask na nb x) + mulQuadMask na nb (placeMaskCp na nb p) + linForm l₄') =
        linForm (l₁' + l₃') * mulQuadMask na nb (qStarMask na nb x) +
        linForm (placeVecAp na nb p + placeVecBp na nb p + l₂' + l₄') *
          mulQuadMask na nb (placeMaskC na nb p) +
        linForm l₃' * mulQuadMask na nb (placeMaskCp na nb p) +
        linForm l₁' * linForm l₂' + linForm l₃' * linForm l₄' := by
      have hCCp := placeC_mul_placeCp cert.hna cert.hnb p
      rw [linForm_add] at hCCp
      rw [linForm_add, linForm_add, linForm_add, linForm_add]
      funext z
      have hCCpz := congrFun hCCp z
      simp only [Pi.add_apply, Pi.mul_apply] at hCCpz ⊢
      have heq1 :
          (mulQuadMask na nb (placeMaskC na nb p) z + linForm l₁' z) *
            (mulQuadMask na nb (qStarMask na nb x) z + linForm l₂' z) +
          (mulQuadMask na nb (placeMaskC na nb p) z + linForm l₃' z) *
            (mulQuadMask na nb (qStarMask na nb x) z + mulQuadMask na nb (placeMaskCp na nb p) z +
              linForm l₄' z) =
          (linForm l₁' z + linForm l₃' z) * mulQuadMask na nb (qStarMask na nb x) z +
          mulQuadMask na nb (placeMaskC na nb p) z * mulQuadMask na nb (placeMaskCp na nb p) z +
          (linForm l₂' z + linForm l₄' z) * mulQuadMask na nb (placeMaskC na nb p) z +
          linForm l₃' z * mulQuadMask na nb (placeMaskCp na nb p) z +
          linForm l₁' z * linForm l₂' z + linForm l₃' z * linForm l₄' z +
          (2 : ZMod 2) * (mulQuadMask na nb (placeMaskC na nb p) z *
            mulQuadMask na nb (qStarMask na nb x) z) := by ring
      rw [heq1, hCCpz, show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero]
      ring
    funext z
    have hpc := congrFun hprod_cancel z
    simp only [Pi.add_apply, Pi.mul_apply] at hpc ⊢
    have h2 := z2_add_self
    calc _ = ((mulQuadMask na nb (placeMaskC na nb p) + linForm l₁') *
                (mulQuadMask na nb (qStarMask na nb x) + linForm l₂') +
              (mulQuadMask na nb (placeMaskC na nb p) + linForm l₃') *
                (mulQuadMask na nb (qStarMask na nb x) + mulQuadMask na nb (placeMaskCp na nb p) +
                  linForm l₄')) z + (shRA z + shRA z) + (shRB z + shRB z) := by
                simp only [Pi.add_apply, Pi.mul_apply]; ring
      _ = _ := by rw [h2, h2, add_zero, add_zero]; simp only [Pi.add_apply, Pi.mul_apply]; exact hpc

private theorem mulAsym_case2_oneSlack {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    {u v : F2Fun (na + nb)} (hu : u ∈ VstarSubspace na nb) (hv : v ∈ VstarSubspace na nb)
    (hg_notA : u * v ∉ ambientSubspace (polyMulF2Asym na nb))
    (hg_notp2 : u * v ∉ polySubspace (na + nb) 2) :
    ∃ W : Submodule (ZMod 2) (F2Fun (na + nb)),
      VstarSubspace na nb ⊔ Submodule.span (ZMod 2) {u * v} ≤ W ∧
      IsMulClosedIn (ambientSubspace (polyMulF2Asym na nb) ⊔ Submodule.span (ZMod 2) {u * v}) W ∧
      ¬ ambientSubspace (polyMulF2Asym na nb) ≤ W := by
  set g := u * v
  set W := V6Subspace na nb ⊔ Submodule.span (ZMod 2) {g}
  refine ⟨W, sup_le_sup_right (Vstar_le_V6 na nb) _, ?_, mulAsym_not_ambient_le_V6 cert hg_notA⟩
  intro x hx y hy hxy
  rcases Submodule.mem_sup.mp hx with ⟨x₀, hx₀, sx, hsx, rfl⟩
  rcases Submodule.mem_span_singleton.mp hsx with ⟨α, rfl⟩
  rcases Submodule.mem_sup.mp hy with ⟨y₀, hy₀, sy, hsy, rfl⟩
  rcases Submodule.mem_span_singleton.mp hsy with ⟨β, rfl⟩
  rcases Submodule.mem_sup.mp hxy with ⟨f, hfA, sf, hsf, hfeq⟩
  rcases Submodule.mem_span_singleton.mp hsf with ⟨γ, rfl⟩
  have hmem_of_fV6 : f ∈ V6Subspace na nb → f + γ • g ∈ W := fun hfV =>
    Submodule.add_mem _ (Submodule.mem_sup_left hfV)
      (Submodule.mem_sup_right (Submodule.smul_mem _ γ (Submodule.subset_span rfl)))
  rw [← hfeq]
  apply hmem_of_fV6
  rcases z2_eq_0_or_1 α with rfl | rfl <;> rcases z2_eq_0_or_1 β with rfl | rfl
  · -- `α = 0, β = 0`: `x₀ * y₀ = f + γ • g`.
    simp only [zero_smul, add_zero] at hfeq
    rcases z2_eq_0_or_1 γ with rfl | rfl
    · -- `γ = 0`: `f = x₀ * y₀ ∈ A_F` (`quad_prod_rigidity` + `hMinors2`!).
      rw [zero_smul, add_zero] at hfeq
      have hV6_p2 : V6Subspace na nb ≤ polySubspace (na + nb) 2 :=
        (V6_le_ambient na nb).trans (ambientSubspace_mulAsym_le_polySubspace na nb)
      rcases quad_prod_rigidity x₀ y₀ (hV6_p2 hx₀) (hV6_p2 hy₀)
          (hfeq ▸ ambientSubspace_mulAsym_le_polySubspace na nb hfA) with
        ⟨a, b, ha, hb, heq⟩ | ⟨c₁, c₂, c₃, heq⟩
      · obtain ⟨m, aff, haff, hdeq⟩ := ambientSubspace_mulAsym_decomp hfA
        have halt : altMat (mulQuadMask na nb m) = altMat (a * b) := by
          rw [← heq, ← hfeq, hdeq, altMat_add, altMat_eq_zero_of_affine haff, add_zero]
        have hrk : HasAltRankLe 2 (altMat (mulQuadMask na nb m)) := by
          rw [halt]; exact hasAltRankLe_aff_mul_aff ha hb
        obtain ⟨α', rfl⟩ := mulQuadMask_mem_Vstar_of_rk2 cert m hrk
        rw [hdeq]
        exact Submodule.add_mem _ (Vstar_le_V6 na nb (mulQuadMask_qStar_mem_Vstar na nb α'))
          (Vstar_le_V6 na nb (Submodule.mem_sup_left haff))
      · rw [hfeq, heq]
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ c₁ hx₀)
          (Submodule.smul_mem _ c₂ hy₀))
          (Submodule.smul_mem _ c₃ (Vstar_le_V6 na nb (Submodule.mem_sup_left (one_mem_affineSubspace _))))
    · -- `γ = 1`: `u * v + x₀ * y₀ = f ∈ A_F` (**Type L**!).
      rw [one_smul] at hfeq
      have hsum : u * v + x₀ * y₀ = f := by
        have hadd := congrArg (· + g) hfeq
        funext z; have hz := congrFun hadd z
        simp only [Pi.add_apply, g] at hz ⊢
        calc (u * v) z + (x₀ * y₀) z = (x₀ * y₀) z + (u * v) z := by ring
          _ = f z + (u * v) z + (u * v) z := hz.symm
          _ = f z := by rw [add_assoc, z2_add_self, add_zero]
      exact mulAsym_typeL_mem_V6 cert hu hv hx₀ hy₀ hfA hg_notp2 hsum
  · -- `α = 0, β = 1`: `x₀ * (y₀ + g) = f + γ • g` (**Type F**!).
    simp only [zero_smul, add_zero, one_smul] at hfeq
    rcases z2_eq_0_or_1 γ with rfl | rfl
    · rw [zero_smul, add_zero] at hfeq
      rw [mul_comm] at hfeq
      exact mulAsym_typeF_mem_V6 cert hg_notA hy₀ hx₀ hfA hfeq.symm
    · rw [one_smul] at hfeq
      have hred : (y₀ + g) * (x₀ + 1) = f + y₀ := by
        calc (y₀ + g) * (x₀ + 1) = x₀ * (y₀ + g) + (y₀ + g) := by ring
          _ = (f + g) + (y₀ + g) := by rw [← hfeq]
          _ = f + y₀ + (g + g) := by ring
          _ = f + y₀ := by rw [f2fun_add_self g, add_zero]
      have hfyV : f + y₀ ∈ V6Subspace na nb :=
        mulAsym_typeF_mem_V6 cert hg_notA hy₀
          (Submodule.add_mem _ hx₀ (Vstar_le_V6 na nb (Submodule.mem_sup_left (one_mem_affineSubspace _))))
          (Submodule.add_mem _ hfA (V6_le_ambient na nb hy₀)) hred
      have hf_eq : f = (f + y₀) + y₀ := by rw [add_assoc, f2fun_add_self y₀, add_zero]
      rw [hf_eq]; exact Submodule.add_mem _ hfyV hy₀
  · -- `α = 1, β = 0`: `(x₀ + g) * y₀ = f + γ • g` (**Type F**!).
    simp only [zero_smul, add_zero, one_smul] at hfeq
    rcases z2_eq_0_or_1 γ with rfl | rfl
    · rw [zero_smul, add_zero] at hfeq
      exact mulAsym_typeF_mem_V6 cert hg_notA hx₀ hy₀ hfA hfeq.symm
    · rw [one_smul] at hfeq
      have hred : (x₀ + g) * (y₀ + 1) = f + x₀ := by
        calc (x₀ + g) * (y₀ + 1) = (x₀ + g) * y₀ + (x₀ + g) := by ring
          _ = (f + g) + (x₀ + g) := by rw [← hfeq]
          _ = f + x₀ + (g + g) := by ring
          _ = f + x₀ := by rw [f2fun_add_self g, add_zero]
      have hfxV : f + x₀ ∈ V6Subspace na nb :=
        mulAsym_typeF_mem_V6 cert hg_notA hx₀
          (Submodule.add_mem _ hy₀ (Vstar_le_V6 na nb (Submodule.mem_sup_left (one_mem_affineSubspace _))))
          (Submodule.add_mem _ hfA (V6_le_ambient na nb hx₀)) hred
      have hf_eq : f = (f + x₀) + x₀ := by rw [add_assoc, f2fun_add_self x₀, add_zero]
      rw [hf_eq]; exact Submodule.add_mem _ hfxV hx₀
  · -- `α = 1, β = 1`: `(x₀ + g) * (y₀ + g) = (x₀ + g) * (x₀ + y₀ + 1)` (**Type F**!).
    simp only [one_smul] at hfeq
    have hdiag : (x₀ + g) * (y₀ + g) = (x₀ + g) * (x₀ + y₀ + 1) := by
      calc (x₀ + g) * (y₀ + g) = x₀ * y₀ + x₀ * g + g * y₀ + g * g := by ring
        _ = x₀ * y₀ + x₀ * g + g * y₀ + g := by rw [f2fun_mul_self g]
        _ = x₀ * x₀ + x₀ + x₀ * y₀ + x₀ * g + g * y₀ + g := by
              rw [f2fun_mul_self x₀, f2fun_add_self x₀, zero_add]
        _ = (x₀ + g) * (x₀ + y₀ + 1) := by ring
    rw [hdiag] at hfeq
    have hxy1_V : x₀ + y₀ + 1 ∈ V6Subspace na nb :=
      Submodule.add_mem _ (Submodule.add_mem _ hx₀ hy₀)
        (Vstar_le_V6 na nb (Submodule.mem_sup_left (one_mem_affineSubspace _)))
    rcases z2_eq_0_or_1 γ with rfl | rfl
    · rw [zero_smul, add_zero] at hfeq
      exact mulAsym_typeF_mem_V6 cert hg_notA hx₀ hxy1_V hfA hfeq.symm
    · rw [one_smul] at hfeq
      have hred : (x₀ + g) * (x₀ + y₀) = f + x₀ := by
        have h1 : x₀ + y₀ = (x₀ + y₀ + 1) + 1 := by
          rw [add_assoc, f2fun_add_self (1 : F2Fun (na + nb)), add_zero]
        rw [h1]
        calc (x₀ + g) * (x₀ + y₀ + 1 + 1) = (x₀ + g) * (x₀ + y₀ + 1) + (x₀ + g) := by ring
          _ = (f + g) + (x₀ + g) := by rw [← hfeq]
          _ = f + x₀ + (g + g) := by ring
          _ = f + x₀ := by rw [f2fun_add_self g, add_zero]
      have hfxV : f + x₀ ∈ V6Subspace na nb :=
        mulAsym_typeF_mem_V6 cert hg_notA hx₀ (Submodule.add_mem _ hx₀ hy₀)
          (Submodule.add_mem _ hfA (V6_le_ambient na nb hx₀)) hred
      have hf_eq : f = (f + x₀) + x₀ := by rw [add_assoc, f2fun_add_self x₀, add_zero]
      rw [hf_eq]; exact Submodule.add_mem _ hfxV hx₀

/-- **Unified 1-Slack Multiplicative Complexity Floor (`mulAsym_mc_ge_r1_add_two`):**
Any `MulAsymOneSlackCert na nb` unconditionally proves `na + nb + 1 ≤ C.mcSize` (i.e. `r₁ + 2 ≤ MC`)
for EVERY unrestricted-depth `MCCircuit (na + nb) (na + nb - 1)` computing `polyMulF2Asym na nb`! -/
theorem mulAsym_mc_ge_r1_add_two {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    (C : MCCircuit (na + nb) (na + nb - 1))
    (hC : ∀ x, C.eval x = polyMulF2Asym na nb x) :
    (na + nb - 1) + 2 ≤ C.mcSize := by
  have hProper : ¬ ambientSubspace (polyMulF2Asym na nb) ≤ VstarSubspace na nb := by
    intro hle
    have hnot := mulAsym_not_ambient_le_V6 cert (g := fun _ => 0)
    -- Directly use `cert.hNotQ6`:
    obtain ⟨r₀, hr₀⟩ := cert.hNotQ6
    have hmem : mulQuadMask na nb (Pi.single r₀ 1) ∈ VstarSubspace na nb :=
      hle (mulQuadMask_mem_ambientSubspace na nb _)
    obtain ⟨α, c, w, heq⟩ := Vstar_decomp hmem
    apply hr₀ α 0
    have hna : 1 ≤ na := by have := cert.hna; omega
    have hnb : 1 ≤ nb := by have := cert.hnb; omega
    funext r
    have hpair : ∃ (i : Fin na) (j : Fin nb), i.val + j.val = r.val := by
      by_cases hlt : r.val < nb
      · exact ⟨⟨0, by omega⟩, ⟨r.val, hlt⟩, by simp⟩
      · exact ⟨⟨r.val - (nb - 1), by have := r.isLt; omega⟩, ⟨nb - 1, by omega⟩, by simp only []; omega⟩
    obtain ⟨i, j, hij⟩ := hpair
    have halt := congrArg (fun f => altMat f (Fin.castAdd nb i) (Fin.natAdd na j)) heq
    rw [altMat_add, altMat_add, altMat_eq_zero_of_affine (constFun_mem_affineSubspace _),
      altMat_eq_zero_of_affine (linForm_mem_affineSubspace _)] at halt
    simp only [Matrix.add_apply, Matrix.zero_apply, add_zero, altMat_mulQuadMask_AB,
      hankelEntry] at halt
    have hreq : (⟨i.val + j.val, by omega⟩ : Fin (na + nb - 1)) = r := Fin.ext hij
    rw [hreq] at halt
    simpa [q6Mask, qStarMask] using halt.symm
  refine mc_ge_of_oneSlack_closure (polyMulF2Asym na nb) (VstarSubspace na nb)
    le_sup_left (mulAsym_zeroSlack_closed cert) hProper
    (ambientSubspace_mulAsym_finrank (by have := cert.hna; omega) (by have := cert.hnb; omega))
    ?_ C hC
  intro u hu v hv huv_notA
  by_cases hp2 : u * v ∈ polySubspace (na + nb) 2
  · exact mulAsym_case1_oneSlack cert hu hv huv_notA hp2
  · exact mulAsym_case2_oneSlack cert hu hv huv_notA hp2

/-- Full-`B₂` transfer of `mulAsym_mc_ge_r1_add_two`. -/
theorem mulAsym_b2_nonlinear_ge_r1_add_two {na nb : ℕ} (cert : MulAsymOneSlackCert na nb)
    (C : B2Circuit (na + nb) (na + nb - 1))
    (hC : ∀ x, C.eval x = polyMulF2Asym na nb x) :
    (na + nb - 1) + 2 ≤ C.nonlinearGateCount := by
  let M : MCCircuit (na + nb) (na + nb - 1) := b2Circuit_to_mcCircuit C
  have hM : ∀ x, M.eval x = polyMulF2Asym na nb x := fun x =>
    (b2Circuit_to_mcCircuit_eval C x).trans (hC x)
  have h := mulAsym_mc_ge_r1_add_two cert M hM
  rwa [b2Circuit_to_mcCircuit_mcSize] at h




/-! ## Section 1: Self-Contained Bitmask & ANF Witness Bridges -/

-- uses Mul5ExactMC12Core.z2_eq_0_or_1

private theorem z2_add_self_6 (a : ZMod 2) : a + a = 0 := by
  rcases z2_eq_0_or_1 a with rfl | rfl <;> decide

private theorem z2_mul_self_6 (a : ZMod 2) : a * a = a := by
  rcases z2_eq_0_or_1 a with rfl | rfl <;> decide

private theorem z2_eq_of_add_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  rcases z2_eq_0_or_1 a with rfl | rfl <;> rcases z2_eq_0_or_1 b with rfl | rfl <;> first | rfl | exact absurd h (by decide)

private theorem boolToZ2_inj_6 {a b : Bool} (h : boolToZ2 a = boolToZ2 b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem castAdd_ne_natAdd_6 {na nb : ℕ} (i : Fin na) (j : Fin nb) :
    Fin.castAdd nb i ≠ Fin.natAdd na j := by
  intro h; have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega

private theorem monomialEvalZ2_singleton_6 {d : ℕ} (k : Fin d) (x : Fin d → Bool) :
    monomialEvalZ2 ({k} : Finset (Fin d)) x = boolToZ2 (x k) := by
  simp [monomialEvalZ2]

private theorem monomialEvalZ2_pair_6 {d : ℕ} {a b : Fin d} (hab : a ≠ b) (x : Fin d → Bool) :
    monomialEvalZ2 ({a, b} : Finset (Fin d)) x = boolToZ2 (x a) * boolToZ2 (x b) := by
  simp [monomialEvalZ2, hab]

private theorem monomialEvalZ2_mul_6 {d : ℕ} (S T : Finset (Fin d)) :
    monomialEvalZ2 S * monomialEvalZ2 T = monomialEvalZ2 (S ∪ T) := by
  classical
  funext x
  simp only [Pi.mul_apply, monomialEvalZ2]
  rw [← Finset.prod_union_inter]
  have hsq : (∏ i ∈ S ∩ T, boolToZ2 (x i)) * (∏ i ∈ S ∩ T, boolToZ2 (x i)) =
      ∏ i ∈ S ∩ T, boolToZ2 (x i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => z2_mul_self_6 _
  have hsub : S ∩ T ⊆ S ∪ T := Finset.inter_subset_left.trans Finset.subset_union_left
  rw [← Finset.prod_sdiff hsub]
  calc (∏ i ∈ (S ∪ T) \ (S ∩ T), boolToZ2 (x i)) * (∏ i ∈ S ∩ T, boolToZ2 (x i)) *
        (∏ i ∈ S ∩ T, boolToZ2 (x i))
      = (∏ i ∈ (S ∪ T) \ (S ∩ T), boolToZ2 (x i)) *
          ((∏ i ∈ S ∩ T, boolToZ2 (x i)) * (∏ i ∈ S ∩ T, boolToZ2 (x i))) := by ring
    _ = (∏ i ∈ (S ∪ T) \ (S ∩ T), boolToZ2 (x i)) * (∏ i ∈ S ∩ T, boolToZ2 (x i)) := by rw [hsq]

private theorem anfCoeffAt_eq_zero_of_mem_polySubspace_6 {k d : ℕ} {S : Finset (Fin k)}
    (hS : d < S.card) {f : F2Fun k} (hf : f ∈ polySubspace k d) :
    anfCoeffAt S f = 0 :=
  anfCoeffAt_eq_zero_of_mem_polySubspace hS hf

private theorem anfCoeffAt_monomialEvalZ2_6 {d : ℕ} (S T : Finset (Fin d)) :
    anfCoeffAt S (monomialEvalZ2 T) = if T = S then 1 else 0 := by
  classical
  by_cases hsub : T ⊆ S
  · by_cases heq : T = S
    · subst heq
      simp only [↓reduceIte]
      change ∑ x ∈ f2Cube T, ∏ i ∈ T, boolToZ2 (x i) = 1
      let ind : Fin d → Bool := fun j => decide (j ∈ T)
      have hind_mem : ind ∈ f2Cube T := by simp [f2Cube, ind]
      rw [Finset.sum_eq_single ind]
      · refine Finset.prod_eq_one fun i hi => by simp [ind, hi, boolToZ2]
      · intro x hx hne
        have hex : ∃ i ∈ T, x i = false := by
          by_contra hall; push Not at hall; apply hne; funext j
          by_cases hj : j ∈ T
          · cases hxj : x j
            · exact absurd hxj (hall j hj)
            · simp [ind, hj]
          · have hfalse : x j = false := (Finset.mem_filter.mp hx).2 j hj
            simp [ind, hj, hfalse]
        obtain ⟨i, hi, hxi⟩ := hex
        exact Finset.prod_eq_zero hi (by simp [hxi, boolToZ2])
      · intro hnot; exact absurd hind_mem hnot
    · simp only [heq, ↓reduceIte]
      have hssub : T ⊂ S := lt_of_le_of_ne hsub heq
      obtain ⟨j, hjS, hjT⟩ := Finset.exists_of_ssubset hssub
      have hfun : monomialEvalZ2 T = boolFunToZ2 (f2ToBool (monomialEvalZ2 T)) :=
        (boolFunToZ2_f2ToBool _).symm
      rw [hfun, anfCoeffAt_boolFunToZ2]
      refine f2MonomialCoeff_of_indep _ S hjS fun x => ?_
      apply boolToZ2_inj_6
      rw [show boolToZ2 (f2ToBool (monomialEvalZ2 T) (Function.update x j false)) =
            monomialEvalZ2 T (Function.update x j false) from
              congrFun (boolFunToZ2_f2ToBool (monomialEvalZ2 T)) _,
          show boolToZ2 (f2ToBool (monomialEvalZ2 T) (Function.update x j true)) =
            monomialEvalZ2 T (Function.update x j true) from
              congrFun (boolFunToZ2_f2ToBool (monomialEvalZ2 T)) _]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hij : i ≠ j := fun h => hjT (h ▸ hi)
      simp [Function.update_of_ne hij]
  · have hne : T ≠ S := fun h => hsub (h ▸ Finset.Subset.refl _)
    simp only [hne, ↓reduceIte]
    obtain ⟨j, hjT, hjS⟩ := Finset.not_subset.mp hsub
    change ∑ x ∈ f2Cube S, ∏ i ∈ T, boolToZ2 (x i) = 0
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxj : x j = false := (Finset.mem_filter.mp hx).2 j hjS
    exact Finset.prod_eq_zero hjT (by simp [hxj, boolToZ2])

private theorem mulOutFun_eq_sum_6 (na nb : ℕ) (r : Fin (na + nb - 1)) :
    mulOutFun na nb r =
      ∑ i : Fin na, ∑ j : Fin nb,
        (if i.val + j.val = r.val then (1 : ZMod 2) else 0) •
          monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j} : Finset (Fin (na + nb))) := by
  funext x
  simp only [mulOutFun, boolFunToZ2, polyMulF2Asym, boolToZ2_z2ToBool, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [monomialEvalZ2_pair_6 (castAdd_ne_natAdd_6 i j)]
  split_ifs <;> simp

private theorem mulQuadMask_eq_sum_6 (na nb : ℕ) (m : Fin (na + nb - 1) → ZMod 2) :
    mulQuadMask na nb m =
      ∑ i : Fin na, ∑ j : Fin nb,
        hankelEntry na nb m i j •
          monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j} : Finset (Fin (na + nb))) := by
  funext x
  simp only [mulQuadMask, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [mulOutFun_eq_sum_6, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (⟨i.val + j.val, by omega⟩ : Fin (na + nb - 1))]
  · simp [hankelEntry]
  · intro r _ hr
    have hne : i.val + j.val ≠ r.val := fun h => hr (Fin.ext h.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem linForm_eq_sum_6 {d : ℕ} (w : Fin d → ZMod 2) :
    linForm w = ∑ k : Fin d, w k • monomialEvalZ2 ({k} : Finset (Fin d)) := by
  funext x; simp [linForm, monomialEvalZ2_singleton_6]

private theorem anfCoeffAt_mulQuadMask_mul_linForm_A_6 {na nb : ℕ}
    (m : Fin (na + nb - 1) → ZMod 2) (w : Fin (na + nb) → ZMod 2)
    {i₁ i₂ : Fin na} (hi : i₁ ≠ i₂) (j₀ : Fin nb) :
    anfCoeffAt ({Fin.castAdd nb i₁, Fin.castAdd nb i₂, Fin.natAdd na j₀} : Finset (Fin (na + nb)))
      (mulQuadMask na nb m * linForm w) =
      hankelEntry na nb m i₁ j₀ * w (Fin.castAdd nb i₂) +
      hankelEntry na nb m i₂ j₀ * w (Fin.castAdd nb i₁) := by
  classical
  set S : Finset (Fin (na + nb)) := {Fin.castAdd nb i₁, Fin.castAdd nb i₂, Fin.natAdd na j₀}
  have hprod : mulQuadMask na nb m * linForm w =
      ∑ i : Fin na, ∑ j : Fin nb, ∑ k : Fin (na + nb),
        (hankelEntry na nb m i j * w k) •
          monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j, k} : Finset (Fin (na + nb))) := by
    rw [mulQuadMask_eq_sum_6, linForm_eq_sum_6]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_smul_comm, monomialEvalZ2_mul_6]
    congr 2; ext t; simp [or_comm, or_left_comm]
  rw [hprod]
  simp only [map_sum, map_smul, smul_eq_mul, anfCoeffAt_monomialEvalZ2_6]
  have heq_iff : ∀ (i : Fin na) (j : Fin nb) (k : Fin (na + nb)),
      ({Fin.castAdd nb i, Fin.natAdd na j, k} : Finset (Fin (na + nb))) = S ↔
      j = j₀ ∧ ((i = i₁ ∧ k = Fin.castAdd nb i₂) ∨ (i = i₂ ∧ k = Fin.castAdd nb i₁)) := by
    intro i j k; constructor
    · intro h
      have hmem : ∀ x, x ∈ ({Fin.castAdd nb i, Fin.natAdd na j, k} : Finset (Fin (na + nb))) ↔ x ∈ S :=
        fun x => by rw [h]
      have ha1 := (hmem (Fin.castAdd nb i₁)).mpr (by simp [S])
      have ha2 := (hmem (Fin.castAdd nb i₂)).mpr (by simp [S])
      have hja : j = j₀ := by
        have hmemj := (hmem (Fin.natAdd na j)).mp (by simp)
        simp only [S, Finset.mem_insert, Finset.mem_singleton, (castAdd_ne_natAdd_6 _ _).symm,
          false_or] at hmemj
        exact Fin.ext (by have := congrArg Fin.val hmemj; simp at this; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, castAdd_ne_natAdd_6,
        Fin.castAdd_inj, false_or] at ha1 ha2
      refine ⟨hja, ?_⟩
      rcases ha1 with rfl | hk1
      · rcases ha2 with h12 | hk2
        · exact absurd h12.symm hi
        · exact Or.inl ⟨rfl, hk2.symm⟩
      · rcases ha2 with rfl | hk2
        · exact Or.inr ⟨rfl, hk1.symm⟩
        · exact absurd (Fin.castAdd_inj.mp (hk1.trans hk2.symm)) hi
    · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> (ext t; simp [S, or_comm, or_left_comm])
  simp_rw [heq_iff]
  rw [Finset.sum_eq_add i₁ i₂ hi]
  · rw [Finset.sum_eq_single j₀, Finset.sum_eq_single j₀]
    · rw [Finset.sum_eq_single (Fin.castAdd nb i₂), Finset.sum_eq_single (Fin.castAdd nb i₁)]
      · simp
      · intro k _ hk; simp [hi.symm, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; simp [hi, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj; refine Finset.sum_eq_zero fun k _ => by simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj; refine Finset.sum_eq_zero fun k _ => by simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rintro i _ ⟨hi1, hi2⟩; refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by simp [hi1, hi2]
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun h => absurd (Finset.mem_univ _) h

private theorem anfCoeffAt_mulQuadMask_mul_linForm_B_6 {na nb : ℕ}
    (m : Fin (na + nb - 1) → ZMod 2) (w : Fin (na + nb) → ZMod 2)
    (i₀ : Fin na) {j₁ j₂ : Fin nb} (hj : j₁ ≠ j₂) :
    anfCoeffAt ({Fin.castAdd nb i₀, Fin.natAdd na j₁, Fin.natAdd na j₂} : Finset (Fin (na + nb)))
      (mulQuadMask na nb m * linForm w) =
      hankelEntry na nb m i₀ j₁ * w (Fin.natAdd na j₂) +
      hankelEntry na nb m i₀ j₂ * w (Fin.natAdd na j₁) := by
  classical
  set S : Finset (Fin (na + nb)) := {Fin.castAdd nb i₀, Fin.natAdd na j₁, Fin.natAdd na j₂}
  have hprod : mulQuadMask na nb m * linForm w =
      ∑ i : Fin na, ∑ j : Fin nb, ∑ k : Fin (na + nb),
        (hankelEntry na nb m i j * w k) •
          monomialEvalZ2 ({Fin.castAdd nb i, Fin.natAdd na j, k} : Finset (Fin (na + nb))) := by
    rw [mulQuadMask_eq_sum_6, linForm_eq_sum_6]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_smul_comm, monomialEvalZ2_mul_6]
    congr 2; ext t; simp [or_comm, or_left_comm]
  rw [hprod]
  simp only [map_sum, map_smul, smul_eq_mul, anfCoeffAt_monomialEvalZ2_6]
  have heq_iff : ∀ (i : Fin na) (j : Fin nb) (k : Fin (na + nb)),
      ({Fin.castAdd nb i, Fin.natAdd na j, k} : Finset (Fin (na + nb))) = S ↔
      i = i₀ ∧ ((j = j₁ ∧ k = Fin.natAdd na j₂) ∨ (j = j₂ ∧ k = Fin.natAdd na j₁)) := by
    intro i j k; constructor
    · intro h
      have hmem : ∀ x, x ∈ ({Fin.castAdd nb i, Fin.natAdd na j, k} : Finset (Fin (na + nb))) ↔ x ∈ S :=
        fun x => by rw [h]
      have hb1 := (hmem (Fin.natAdd na j₁)).mpr (by simp [S])
      have hb2 := (hmem (Fin.natAdd na j₂)).mpr (by simp [S])
      have hia : i = i₀ := by
        have hmemi := (hmem (Fin.castAdd nb i)).mp (by simp)
        simp only [S, Finset.mem_insert, Finset.mem_singleton, castAdd_ne_natAdd_6,
          or_false] at hmemi
        exact Fin.castAdd_inj.mp hmemi
      have hnat_inj : ∀ {x y : Fin nb}, Fin.natAdd na x = Fin.natAdd na y → x = y := fun h =>
        Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, (castAdd_ne_natAdd_6 _ _).symm,
        false_or] at hb1 hb2
      refine ⟨hia, ?_⟩
      rcases hb1 with hb1' | hk1
      · have rfl1 := hnat_inj hb1'; subst rfl1
        rcases hb2 with hb2' | hk2
        · exact absurd (hnat_inj hb2').symm hj
        · exact Or.inl ⟨rfl, hk2.symm⟩
      · rcases hb2 with hb2' | hk2
        · have rfl2 := hnat_inj hb2'; subst rfl2
          exact Or.inr ⟨rfl, hk1.symm⟩
        · exact absurd (hnat_inj (hk1.trans hk2.symm)) hj
    · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> (ext t; simp [S, or_comm])
  simp_rw [heq_iff]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_add j₁ j₂ hj]
    · rw [Finset.sum_eq_single (Fin.natAdd na j₂), Finset.sum_eq_single (Fin.natAdd na j₁)]
      · simp
      · intro k _ hk; simp [hj.symm, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; simp [hj, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rintro j _ ⟨hj1, hj2⟩; refine Finset.sum_eq_zero fun k _ => by simp [hj1, hj2]
    · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro i _ hi; refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by simp [hi]
  · exact fun h => absurd (Finset.mem_univ _) h

private theorem altMat_add_6 {d : ℕ} (f g : F2Fun d) : altMat (f + g) = altMat f + altMat g := by
  ext i j; simp [altMat]

private theorem altMat_symm_6 {d : ℕ} (f : F2Fun d) (i j : Fin d) : altMat f i j = altMat f j i := by
  simp only [altMat, Matrix.of_apply, parallelogramFunctional,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hbv : basisVec2 i j = basisVec2 j i := by funext k; simp [basisVec2, Bool.xor_comm]
  rw [hbv]; ring

private theorem parallelogramFunctional_monomialPair_6 {d : ℕ} {p q : Fin d} (hpq : p ≠ q)
    (a b : Fin d) :
    parallelogramFunctional a b
      (monomialEvalZ2 ({p, q} : Finset (Fin d))) =
      if (a = p ∧ b = q) ∨ (a = q ∧ b = p) then 1 else 0 := by
  simp only [parallelogramFunctional, LinearMap.coe_mk, AddHom.coe_mk,
    monomialEvalZ2_pair_6 hpq, basisVec, basisVec2]
  by_cases hpa : p = a <;> by_cases hqa : q = a <;> by_cases hpb : p = b <;> by_cases hqb : q = b
  all_goals
    try subst hpa
    try subst hqa
    try subst hpb
    try subst hqb
    try exact absurd rfl hpq
  all_goals
    simp_all [Ne.symm, boolToZ2]

private theorem altMat_mulQuadMask_AA_6 {na nb : ℕ} (m : Fin (na + nb - 1) → ZMod 2)
    (i₁ i₂ : Fin na) :
    altMat (mulQuadMask na nb m) (Fin.castAdd nb i₁) (Fin.castAdd nb i₂) = 0 := by
  simp only [altMat, Matrix.of_apply, mulQuadMask_eq_sum_6, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [parallelogramFunctional_monomialPair_6 (castAdd_ne_natAdd_6 i j)]
  simp [castAdd_ne_natAdd_6]

private theorem altMat_mulQuadMask_BB_6 {na nb : ℕ} (m : Fin (na + nb - 1) → ZMod 2)
    (j₁ j₂ : Fin nb) :
    altMat (mulQuadMask na nb m) (Fin.natAdd na j₁) (Fin.natAdd na j₂) = 0 := by
  simp only [altMat, Matrix.of_apply, mulQuadMask_eq_sum_6, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [parallelogramFunctional_monomialPair_6 (castAdd_ne_natAdd_6 i j)]
  simp [(castAdd_ne_natAdd_6 _ _).symm]

private theorem altMat_mulQuadMask_AB_6 {na nb : ℕ} (m : Fin (na + nb - 1) → ZMod 2)
    (i₀ : Fin na) (j₀ : Fin nb) :
    altMat (mulQuadMask na nb m) (Fin.castAdd nb i₀) (Fin.natAdd na j₀) =
      hankelEntry na nb m i₀ j₀ := by
  simp only [altMat, Matrix.of_apply, mulQuadMask_eq_sum_6, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · rw [parallelogramFunctional_monomialPair_6 (castAdd_ne_natAdd_6 i₀ j₀)]; simp
    · intro j _ hj; rw [parallelogramFunctional_monomialPair_6 (castAdd_ne_natAdd_6 i₀ j)]
      simp [hj.symm, castAdd_ne_natAdd_6]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi; refine Finset.sum_eq_zero fun j _ => ?_
    rw [parallelogramFunctional_monomialPair_6 (castAdd_ne_natAdd_6 i j)]
    simp [hi.symm, castAdd_ne_natAdd_6]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem altMat_mulQuadMask_BA_6 {na nb : ℕ} (m : Fin (na + nb - 1) → ZMod 2)
    (j₀ : Fin nb) (i₀ : Fin na) :
    altMat (mulQuadMask na nb m) (Fin.natAdd na j₀) (Fin.castAdd nb i₀) =
      hankelEntry na nb m i₀ j₀ := by
  rw [altMat_symm_6, altMat_mulQuadMask_AB_6]

private theorem colSpace_add_le_6 {d : ℕ} (M N : Matrix (Fin d) (Fin d) (ZMod 2)) :
    colSpace (M + N) ≤ colSpace M ⊔ colSpace N := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  have hcol : (fun i : Fin d => (M + N) i j) = (fun i => M i j) + (fun i => N i j) := rfl
  dsimp only; rw [SetLike.mem_coe, hcol]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self j)))
    (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self j)))

private theorem hasAltRankLe_add_6 {d k₁ k₂ : ℕ} {M N : Matrix (Fin d) (Fin d) (ZMod 2)}
    (h1 : HasAltRankLe k₁ M) (h2 : HasAltRankLe k₂ N) :
    HasAltRankLe (k₁ + k₂) (M + N) := by
  unfold HasAltRankLe at h1 h2 ⊢
  have hle := Submodule.finrank_mono (colSpace_add_le_6 M N)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (colSpace M) (colSpace N)
  omega

private theorem finrank_colSpace_ge_of_submatrix_det_ne_zero_6 {d : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin d) (Fin d) (ZMod 2)) (r c : ι → Fin d)
    (hdet : (M.submatrix r c).det ≠ 0) :
    Fintype.card ι ≤ Module.finrank (ZMod 2) (colSpace M) := by
  let cols : ι → Fin d → ZMod 2 := fun j i => M i (c j)
  have hli : LinearIndependent (ZMod 2) cols := by
    rw [Fintype.linearIndependent_iff]
    intro α hα
    have hmul : (M.submatrix r c) *ᵥ α = 0 := by
      funext u; have hu := congrFun hα (r u)
      simpa [Matrix.mulVec, dotProduct, cols, Matrix.submatrix_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm] using hu
    have hisUnit : IsUnit (M.submatrix r c).det := isUnit_iff_ne_zero.mpr hdet
    have hinv : (M.submatrix r c)⁻¹ *ᵥ ((M.submatrix r c) *ᵥ α) = α := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hisUnit, Matrix.one_mulVec]
    rw [hmul, Matrix.mulVec_zero] at hinv
    intro i; exact congrFun hinv.symm i
  have hspan_le : Submodule.span (ZMod 2) (Set.range cols) ≤ colSpace M := by
    apply Submodule.span_le.mpr; rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨c j, rfl⟩
  have hcard : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range cols)) = Fintype.card ι :=
    finrank_span_eq_card hli
  rw [← hcard]; exact Submodule.finrank_mono hspan_le

private theorem finrank_colSpace_altMat_ge_of_hankel_det_ne_zero_6 {na nb k : ℕ}
    (m : Fin (na + nb - 1) → ZMod 2) (rs : Fin k → Fin na) (cs : Fin k → Fin nb)
    (hdet : (Matrix.of fun u v : Fin k => hankelEntry na nb m (rs u) (cs v)).det ≠ 0) :
    2 * k ≤ Module.finrank (ZMod 2) (colSpace (altMat (mulQuadMask na nb m))) := by
  let H : Matrix (Fin k) (Fin k) (ZMod 2) := Matrix.of fun u v => hankelEntry na nb m (rs u) (cs v)
  let idx : Fin k ⊕ Fin k → Fin (na + nb) := Sum.elim (Fin.castAdd nb ∘ rs) (Fin.natAdd na ∘ cs)
  have hsub : (altMat (mulQuadMask na nb m)).submatrix idx idx = Matrix.fromBlocks 0 H Hᵀ 0 := by
    ext x y; cases x <;> cases y <;>
      simp [idx, H, Matrix.submatrix_apply, Matrix.fromBlocks, altMat_mulQuadMask_AA_6,
        altMat_mulQuadMask_BB_6, altMat_mulQuadMask_AB_6, altMat_mulQuadMask_BA_6]
  have hswap : ((altMat (mulQuadMask na nb m)).submatrix idx idx).submatrix
      (Equiv.sumComm (Fin k) (Fin k)) id = Matrix.fromBlocks Hᵀ 0 0 H := by
    rw [hsub]; ext x y; cases x <;> cases y <;> simp [Matrix.submatrix_apply, Matrix.fromBlocks]
  have hdet_swap :
      (((altMat (mulQuadMask na nb m)).submatrix idx idx).submatrix
        (Equiv.sumComm (Fin k) (Fin k)) id).det ≠ 0 := by
    rw [hswap, Matrix.det_fromBlocks_zero₂₁, Matrix.det_transpose]; exact mul_ne_zero hdet hdet
  have hdet_full : ((altMat (mulQuadMask na nb m)).submatrix idx idx).det ≠ 0 := by
    intro h0; rw [Matrix.det_permute (Equiv.sumComm (Fin k) (Fin k)), h0, mul_zero] at hdet_swap
    exact hdet_swap rfl
  have hge := finrank_colSpace_ge_of_submatrix_det_ne_zero_6 (altMat (mulQuadMask na nb m)) idx idx hdet_full
  have hcard : Fintype.card (Fin k ⊕ Fin k) = 2 * k := by simp; omega
  rwa [hcard] at hge

private theorem dotProduct_eq_zero_of_mem_colSpace_altMat_6 {d : ℕ} (f : F2Fun d)
    {v w : Fin d → ZMod 2} (hv : v ∈ colSpace (altMat f)) (hw : altMat f *ᵥ w = 0) :
    dotProduct v w = 0 := by
  refine Submodule.span_induction (p := fun u _ => dotProduct u w = 0) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨j, rfl⟩; have hj := congrFun hw j
    simpa [dotProduct, Matrix.mulVec, altMat_symm_6 f] using hj
  · simp [dotProduct]
  · intro u₁ u₂ _ _ h1 h2; rw [add_dotProduct, h1, h2, add_zero]
  · intro r u _ hu; rw [smul_dotProduct, hu, smul_zero]

private theorem sum_pow_two_fin_6 (n : ℕ) : (∑ r : Fin n, 2 ^ r.val) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; omega

private theorem natOfMask_lt_6 {r₁ : ℕ} (m : Fin r₁ → ZMod 2) : natOfMask m < 2 ^ r₁ := by
  unfold natOfMask
  have hle : (∑ r : Fin r₁, if m r = 1 then 2 ^ r.val else 0) ≤ ∑ r : Fin r₁, 2 ^ r.val :=
    Finset.sum_le_sum fun r _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
  have hsum := sum_pow_two_fin_6 r₁; omega

private theorem testBit_add_bit_pow_6 {a n k : ℕ} (ha : a < 2 ^ n) (b : Bool) :
    (a + if b then 2 ^ n else 0).testBit k =
      if k < n then a.testBit k else if k = n then b else false := by
  have hdiv : ∀ m : ℕ, n ≤ m → a / 2 ^ m = 0 := fun m hm =>
    Nat.div_eq_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hm))
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    by_cases hlt : k < n
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv k (by omega)]; split_ifs <;> rfl
  · simp only [↓reduceIte]
    by_cases hlt : k < n
    · simp only [hlt, ↓reduceIte]
      have hpow : 2 ^ n = 2 ^ (n - k) * 2 ^ k := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have heven : 2 ∣ 2 ^ (n - k) := by
        obtain ⟨t, ht⟩ : ∃ t, n - k = t + 1 := ⟨n - k - 1, by omega⟩
        rw [ht, pow_succ]; exact dvd_mul_left 2 _
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
      obtain ⟨q, hq⟩ := heven; rw [hq]; simp [Nat.add_mul_mod_self_left]
    · by_cases heq : k = n
      · subst heq; simp only [lt_irrefl, ↓reduceIte]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hq : (a + 2 ^ k) / 2 ^ k = 1 := by rw [Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha]
        rw [hq]; decide
      · simp only [hlt, heq, ↓reduceIte]
        have hlt2 : a + 2 ^ n < 2 ^ k := by
          have h1 : a + 2 ^ n < 2 ^ (n + 1) := by rw [pow_succ]; omega
          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt2]; rfl

private theorem testBit_natOfMask_6 {r₁ : ℕ} (m : Fin r₁ → ZMod 2) (r : Fin r₁) :
    (natOfMask m).testBit r.val = decide (m r = 1) := by
  induction r₁ with
  | zero => exact Fin.elim0 r
  | succ k ih =>
      let m' : Fin k → ZMod 2 := fun i => m i.castSucc
      have hsplit : natOfMask m = natOfMask m' + if decide (m (Fin.last k) = 1) then 2 ^ k else 0 := by
        unfold natOfMask m'; rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, decide_eq_true_eq]
      rw [hsplit, testBit_add_bit_pow_6 (natOfMask_lt_6 m')]
      by_cases hlt : r.val < k
      · simp only [hlt, ↓reduceIte]
        have hreq : r = (⟨r.val, hlt⟩ : Fin k).castSucc := Fin.ext rfl
        simpa [m', ← hreq] using ih m' ⟨r.val, hlt⟩
      · have hreq : r = Fin.last k := Fin.ext (by have := r.isLt; simp [Fin.val_last]; omega)
        simp [hreq]

private theorem maskOfNat_natOfMask_6 {r₁ : ℕ} (m : Fin r₁ → ZMod 2) :
    maskOfNat r₁ (natOfMask m) = m := by
  funext r; unfold maskOfNat; rw [testBit_natOfMask_6]
  rcases z2_eq_0_or_1 (m r) with h | h <;> simp [h, boolToZ2]

private theorem dotProduct_maskOfNat_6 {r₁ : ℕ} (x y : ℕ) :
    dotProduct (maskOfNat r₁ x) (maskOfNat r₁ y) = boolToZ2 (parityBits r₁ (x &&& y)) := by
  induction r₁ with
  | zero => simp [dotProduct, parityBits, boolToZ2]
  | succ k ih =>
      unfold dotProduct parityBits at ih ⊢
      rw [Fin.sum_univ_castSucc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [Fin.val_castSucc, Fin.val_last, maskOfNat] at ih ⊢
      rw [ih, boolToZ2_xor, Nat.testBit_and, boolToZ2_and]

private theorem testBit_one_shiftLeft_6 (k idx : ℕ) : (1 <<< k).testBit idx = decide (k = idx) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hle : k ≤ idx
  · by_cases heq : k = idx
    · subst heq; simp
    · have hdiv : 1 / 2 ^ (idx - k) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
      simp only [hle, decide_true, Bool.true_and, heq, decide_false]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
  · have hne : k ≠ idx := by omega
    simp [hle, hne]

private def det2Bool (k i1 i2 j1 j2 : ℕ) : Bool :=
  xor (k.testBit (i1 + j1) && k.testBit (i2 + j2)) (k.testBit (i1 + j2) && k.testBit (i2 + j1))

private def det3Bool (k i0 i1 i2 j0 j1 j2 : ℕ) : Bool :=
  xor (xor (k.testBit (i0 + j0) && det2Bool k i1 i2 j1 j2)
           (k.testBit (i0 + j1) && det2Bool k i1 i2 j0 j2))
      (k.testBit (i0 + j2) && det2Bool k i1 i2 j0 j1)

private def deg4Bool (k1 k2 i1 i2 j1 j2 : ℕ) : Bool :=
  xor (xor (k1.testBit (i1 + j1) && k2.testBit (i2 + j2))
           (k1.testBit (i1 + j2) && k2.testBit (i2 + j1)))
      (xor (k1.testBit (i2 + j1) && k2.testBit (i1 + j2))
           (k1.testBit (i2 + j2) && k2.testBit (i1 + j1)))

private def sig4Nat (quads : List (ℕ × ℕ × ℕ × ℕ)) (k1 k2 : ℕ) : ℕ :=
  quads.foldl
    (fun acc q => acc * 2 + if deg4Bool k1 k2 q.1 q.2.1 q.2.2.1 q.2.2.2 then 1 else 0) 0

private def altMulVecZeroBool (na nb m w : ℕ) : Bool :=
  (List.range na).all (fun i =>
    !(List.range nb).foldl (fun acc j => xor acc (m.testBit (i + j) && w.testBit (na + j))) false) &&
  (List.range nb).all (fun j =>
    !(List.range na).foldl (fun acc i => xor acc (m.testBit (i + j) && w.testBit i)) false)

private theorem det2Bool_to_hankel_det {na nb : ℕ} (m : Fin (na + nb - 1) → ZMod 2)
    (i1 i2 : Fin na) (j1 j2 : Fin nb)
    (h : det2Bool (natOfMask m) i1.val i2.val j1.val j2.val = true) :
    (Matrix.of fun u v : Fin 2 => hankelEntry na nb m (![i1, i2] u) (![j1, j2] v)).det ≠ 0 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsub : ∀ a b : ZMod 2, a - b = a + b := fun a b => by
    rcases z2_eq_0_or_1 a with rfl | rfl <;> rcases z2_eq_0_or_1 b with rfl | rfl <;> decide
  rw [hsub]
  have hbit : ∀ (i : Fin na) (j : Fin nb),
      hankelEntry na nb m i j = boolToZ2 ((natOfMask m).testBit (i.val + j.val)) := fun i j => by
    unfold hankelEntry; exact congrFun (maskOfNat_natOfMask_6 m).symm ⟨i.val + j.val, by omega⟩
  rw [hbit, hbit, hbit, hbit, ← boolToZ2_and, ← boolToZ2_and, ← boolToZ2_xor]
  change boolToZ2 (det2Bool (natOfMask m) i1.val i2.val j1.val j2.val) ≠ 0; rw [h]; decide

private theorem det3Bool_to_not_hasAltRankLe4 {na nb : ℕ} (m : Fin (na + nb - 1) → ZMod 2)
    (i0 i1 i2 : Fin na) (j0 j1 j2 : Fin nb)
    (h : det3Bool (natOfMask m) i0.val i1.val i2.val j0.val j1.val j2.val = true) :
    ¬ HasAltRankLe 4 (altMat (mulQuadMask na nb m)) := by
  have hdet : (Matrix.of fun u v : Fin 3 =>
      hankelEntry na nb m (![i0, i1, i2] u) (![j0, j1, j2] v)).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsub : ∀ a b : ZMod 2, a - b = a + b := fun a b => by
      rcases z2_eq_0_or_1 a with rfl | rfl <;> rcases z2_eq_0_or_1 b with rfl | rfl <;> decide
    have hbit : ∀ (i : Fin na) (j : Fin nb),
        hankelEntry na nb m i j = boolToZ2 ((natOfMask m).testBit (i.val + j.val)) := fun i j => by
      unfold hankelEntry; exact congrFun (maskOfNat_natOfMask_6 m).symm ⟨i.val + j.val, by omega⟩
    have hdet_eq :
        hankelEntry na nb m i0 j0 * hankelEntry na nb m i1 j1 * hankelEntry na nb m i2 j2 -
        hankelEntry na nb m i0 j0 * hankelEntry na nb m i1 j2 * hankelEntry na nb m i2 j1 -
        hankelEntry na nb m i0 j1 * hankelEntry na nb m i1 j0 * hankelEntry na nb m i2 j2 +
        hankelEntry na nb m i0 j1 * hankelEntry na nb m i1 j2 * hankelEntry na nb m i2 j0 +
        hankelEntry na nb m i0 j2 * hankelEntry na nb m i1 j0 * hankelEntry na nb m i2 j1 -
        hankelEntry na nb m i0 j2 * hankelEntry na nb m i1 j1 * hankelEntry na nb m i2 j0 =
        (hankelEntry na nb m i0 j0 *
          (hankelEntry na nb m i1 j1 * hankelEntry na nb m i2 j2 +
           hankelEntry na nb m i1 j2 * hankelEntry na nb m i2 j1) +
         hankelEntry na nb m i0 j1 *
          (hankelEntry na nb m i1 j0 * hankelEntry na nb m i2 j2 +
           hankelEntry na nb m i1 j2 * hankelEntry na nb m i2 j0)) +
        hankelEntry na nb m i0 j2 *
          (hankelEntry na nb m i1 j0 * hankelEntry na nb m i2 j1 +
           hankelEntry na nb m i1 j1 * hankelEntry na nb m i2 j0) := by
      simp only [hsub]; ring
    rw [hdet_eq]; simp only [hbit, ← boolToZ2_and, ← boolToZ2_xor]
    change boolToZ2 (det3Bool (natOfMask m) i0.val i1.val i2.val j0.val j1.val j2.val) ≠ 0; rw [h]; decide
  have hge := finrank_colSpace_altMat_ge_of_hankel_det_ne_zero_6 m ![i0, i1, i2] ![j0, j1, j2] hdet
  intro hrk; unfold HasAltRankLe at hrk; omega

private theorem deg4Bool_iff {na nb : ℕ} (m₁ m₂ : Fin (na + nb - 1) → ZMod 2)
    (i₁ i₂ : Fin na) (j₁ j₂ : Fin nb) :
    deg4Bool (natOfMask m₁) (natOfMask m₂) i₁.val i₂.val j₁.val j₂.val = true ↔
      hankelEntry na nb m₁ i₁ j₁ * hankelEntry na nb m₂ i₂ j₂ +
      hankelEntry na nb m₁ i₁ j₂ * hankelEntry na nb m₂ i₂ j₁ +
      hankelEntry na nb m₁ i₂ j₁ * hankelEntry na nb m₂ i₁ j₂ +
      hankelEntry na nb m₁ i₂ j₂ * hankelEntry na nb m₂ i₁ j₁ ≠ 0 := by
  have hbit : ∀ (m : Fin (na + nb - 1) → ZMod 2) (i : Fin na) (j : Fin nb),
      hankelEntry na nb m i j = boolToZ2 ((natOfMask m).testBit (i.val + j.val)) := fun m i j => by
    unfold hankelEntry; exact congrFun (maskOfNat_natOfMask_6 m).symm ⟨i.val + j.val, by omega⟩
  have hsum :
      hankelEntry na nb m₁ i₁ j₁ * hankelEntry na nb m₂ i₂ j₂ +
      hankelEntry na nb m₁ i₁ j₂ * hankelEntry na nb m₂ i₂ j₁ +
      hankelEntry na nb m₁ i₂ j₁ * hankelEntry na nb m₂ i₁ j₂ +
      hankelEntry na nb m₁ i₂ j₂ * hankelEntry na nb m₂ i₁ j₁ =
      boolToZ2 (deg4Bool (natOfMask m₁) (natOfMask m₂) i₁.val i₂.val j₁.val j₂.val) := by
    unfold deg4Bool; simp only [hbit, boolToZ2_xor, boolToZ2_and]; ring
  rw [hsum]; cases deg4Bool (natOfMask m₁) (natOfMask m₂) i₁.val i₂.val j₁.val j₂.val <;> decide

private theorem sig4Nat_eq_of_all_deg4_eq {na nb : ℕ}
    (quads : List (ℕ × ℕ × ℕ × ℕ))
    (hvalid : quads.all (fun q => decide (q.1 < na ∧ q.2.1 < na ∧ q.1 ≠ q.2.1 ∧
      q.2.2.1 < nb ∧ q.2.2.2 < nb ∧ q.2.2.1 ≠ q.2.2.2)) = true)
    (a₁ a₂ b₁ b₂ : Fin (na + nb - 1) → ZMod 2)
    (heq : ∀ (i₁ i₂ : Fin na) (j₁ j₂ : Fin nb), i₁ ≠ i₂ → j₁ ≠ j₂ →
      hankelEntry na nb a₁ i₁ j₁ * hankelEntry na nb a₂ i₂ j₂ +
      hankelEntry na nb a₁ i₁ j₂ * hankelEntry na nb a₂ i₂ j₁ +
      hankelEntry na nb a₁ i₂ j₁ * hankelEntry na nb a₂ i₁ j₂ +
      hankelEntry na nb a₁ i₂ j₂ * hankelEntry na nb a₂ i₁ j₁ =
      hankelEntry na nb b₁ i₁ j₁ * hankelEntry na nb b₂ i₂ j₂ +
      hankelEntry na nb b₁ i₁ j₂ * hankelEntry na nb b₂ i₂ j₁ +
      hankelEntry na nb b₁ i₂ j₁ * hankelEntry na nb b₂ i₁ j₂ +
      hankelEntry na nb b₁ i₂ j₂ * hankelEntry na nb b₂ i₁ j₁) :
    sig4Nat quads (natOfMask a₁) (natOfMask a₂) = sig4Nat quads (natOfMask b₁) (natOfMask b₂) := by
  have hpoint : ∀ q ∈ quads,
      deg4Bool (natOfMask a₁) (natOfMask a₂) q.1 q.2.1 q.2.2.1 q.2.2.2 =
      deg4Bool (natOfMask b₁) (natOfMask b₂) q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    intro q hq
    rcases of_decide_eq_true (List.all_eq_true.mp hvalid q hq) with ⟨hi1, hi2, hine, hj1, hj2, hjne⟩
    have h1 := deg4Bool_iff a₁ a₂ ⟨q.1, hi1⟩ ⟨q.2.1, hi2⟩ ⟨q.2.2.1, hj1⟩ ⟨q.2.2.2, hj2⟩
    have h2 := deg4Bool_iff b₁ b₂ ⟨q.1, hi1⟩ ⟨q.2.1, hi2⟩ ⟨q.2.2.1, hj1⟩ ⟨q.2.2.2, hj2⟩
    have hhe := heq ⟨q.1, hi1⟩ ⟨q.2.1, hi2⟩ ⟨q.2.2.1, hj1⟩ ⟨q.2.2.2, hj2⟩
      (fun h => hine (congrArg Fin.val h)) (fun h => hjne (congrArg Fin.val h))
    have hiff : deg4Bool (natOfMask a₁) (natOfMask a₂) q.1 q.2.1 q.2.2.1 q.2.2.2 = true ↔
        deg4Bool (natOfMask b₁) (natOfMask b₂) q.1 q.2.1 q.2.2.1 q.2.2.2 = true := by rw [h1, h2, hhe]
    cases ha : deg4Bool (natOfMask a₁) (natOfMask a₂) q.1 q.2.1 q.2.2.1 q.2.2.2 <;>
      cases hb : deg4Bool (natOfMask b₁) (natOfMask b₂) q.1 q.2.1 q.2.2.1 q.2.2.2 <;> simp_all
  have hfold : ∀ (l : List (ℕ × ℕ × ℕ × ℕ)) (init : ℕ), (∀ q ∈ l, q ∈ quads) →
      l.foldl (fun acc q => acc * 2 + if deg4Bool (natOfMask a₁) (natOfMask a₂) q.1 q.2.1 q.2.2.1 q.2.2.2 then 1 else 0) init =
      l.foldl (fun acc q => acc * 2 + if deg4Bool (natOfMask b₁) (natOfMask b₂) q.1 q.2.1 q.2.2.1 q.2.2.2 then 1 else 0) init := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons q qs ih =>
        intro init hmem
        simp only [List.foldl_cons, hpoint q (hmem q (by simp))]
        exact ih _ fun x hx => hmem x (by simp [hx])
  exact hfold quads 0 fun q hq => hq

private theorem altMulVec_eq_zero_of_bool {na nb m w : ℕ}
    (h : altMulVecZeroBool na nb m w = true) :
    altMat (mulQuadMask na nb (maskOfNat (na + nb - 1) m)) *ᵥ maskOfNat (na + nb) w = 0 := by
  have hfold_sum : ∀ (n : ℕ) (f : ℕ → Bool),
      (∑ i : Fin n, boolToZ2 (f i.val)) =
      boolToZ2 ((List.range n).foldl (fun acc i => xor acc (f i)) false) := by
    intro n f; induction n with
    | zero => simp [boolToZ2]
    | succ k ih =>
        rw [Fin.sum_univ_castSucc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp only [Fin.val_castSucc, Fin.val_last]; rw [ih, boolToZ2_xor]
  unfold altMulVecZeroBool at h; rw [Bool.and_eq_true] at h; rcases h with ⟨hA, hB⟩
  funext r; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]; rw [Fin.sum_univ_add]
  by_cases hlt : r.val < na
  · let i₀ : Fin na := ⟨r.val, hlt⟩
    have hreq : r = Fin.castAdd nb i₀ := Fin.ext rfl; rw [hreq]
    have h1 : (∑ i : Fin na, altMat (mulQuadMask na nb (maskOfNat (na + nb - 1) m))
        (Fin.castAdd nb i₀) (Fin.castAdd nb i) * maskOfNat (na + nb) w (Fin.castAdd nb i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [altMat_mulQuadMask_AA_6, zero_mul]
    rw [h1, zero_add]
    have h2 : (∑ j : Fin nb, altMat (mulQuadMask na nb (maskOfNat (na + nb - 1) m))
        (Fin.castAdd nb i₀) (Fin.natAdd na j) * maskOfNat (na + nb) w (Fin.natAdd na j)) =
        ∑ j : Fin nb, boolToZ2 (m.testBit (i₀.val + j.val) && w.testBit (na + j.val)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [altMat_mulQuadMask_AB_6, hankelEntry, maskOfNat, maskOfNat, boolToZ2_and]; rfl
    rw [h2, hfold_sum nb (fun j => m.testBit (i₀.val + j) && w.testBit (na + j))]
    have hiA := List.all_eq_true.mp hA i₀.val (List.mem_range.mpr i₀.isLt)
    have hfalse : (List.range nb).foldl
        (fun acc j => xor acc (m.testBit (i₀.val + j) && w.testBit (na + j))) false = false := by
      cases hx : (List.range nb).foldl
        (fun acc j => xor acc (m.testBit (i₀.val + j) && w.testBit (na + j))) false <;> simp_all
    rw [hfalse]; rfl
  · let j₀ : Fin nb := ⟨r.val - na, by omega⟩
    have hreq : r = Fin.natAdd na j₀ := Fin.ext (by simp [j₀]; omega); rw [hreq]
    have h2 : (∑ j : Fin nb, altMat (mulQuadMask na nb (maskOfNat (na + nb - 1) m))
        (Fin.natAdd na j₀) (Fin.natAdd na j) * maskOfNat (na + nb) w (Fin.natAdd na j)) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [altMat_mulQuadMask_BB_6, zero_mul]
    rw [h2, add_zero]
    have h1 : (∑ i : Fin na, altMat (mulQuadMask na nb (maskOfNat (na + nb - 1) m))
        (Fin.natAdd na j₀) (Fin.castAdd nb i) * maskOfNat (na + nb) w (Fin.castAdd nb i)) =
        ∑ i : Fin na, boolToZ2 (m.testBit (i.val + j₀.val) && w.testBit i.val) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [altMat_mulQuadMask_BA_6, hankelEntry, maskOfNat, maskOfNat, boolToZ2_and]; rfl
    rw [h1, hfold_sum na (fun i => m.testBit (i + j₀.val) && w.testBit i)]
    have hjB := List.all_eq_true.mp hB j₀.val (List.mem_range.mpr j₀.isLt)
    have hfalse : (List.range na).foldl
        (fun acc i => xor acc (m.testBit (i + j₀.val) && w.testBit i)) false = false := by
      cases hx : (List.range na).foldl
        (fun acc i => xor acc (m.testBit (i + j₀.val) && w.testBit i)) false <;> simp_all
    rw [hfalse]; rfl

/-- Bitmask encoding of `Q*`, `Q'`, and `Q₆` for `na, nb ∈ {(5, 6), (6, 6)}` (`C'(1) = 682`). -/
private def qStarNat (na nb a : ℕ) : ℕ :=
  (if a.testBit 0 then 1 else 0) ^^^
  (if a.testBit 1 then 1 <<< (na + nb - 2) else 0) ^^^
  (if a.testBit 2 then (1 <<< (na + nb - 1)) - 1 else 0)

private def qCpNat (na nb b : ℕ) : ℕ :=
  (if b.testBit 0 then 2 else 0) ^^^
  (if b.testBit 1 then 1 <<< (na + nb - 3) else 0) ^^^
  (if b.testBit 2 then 682 else 0)

private def q6Nat (na nb ab : ℕ) : ℕ :=
  qStarNat na nb (ab % 8) ^^^ qCpNat na nb (ab / 8)

private def deg3QNat (na nb pm t : ℕ) : ℕ :=
  match t with
  | 0 => 1
  | 1 => 1 <<< (na + nb - 2)
  | 2 => (1 <<< (na + nb - 1)) - 1
  | _ => qCpNat na nb pm

private def rowMaskA (na nb pm : ℕ) (tri : ℕ × ℕ × ℕ) : ℕ :=
  let (i1, i2, j) := tri
  (List.range 4).foldl (fun acc t =>
    let q := deg3QNat na nb pm t
    let acc1 := if q.testBit (i1 + j) then acc ^^^ (1 <<< (t * na + i2)) else acc
    if q.testBit (i2 + j) then acc1 ^^^ (1 <<< (t * na + i1)) else acc1) 0

private def rowMaskB (na nb pm : ℕ) (tri : ℕ × ℕ × ℕ) : ℕ :=
  let (i, j1, j2) := tri
  (List.range 4).foldl (fun acc t =>
    let q := deg3QNat na nb pm t
    let acc1 := if q.testBit (i + j1) then acc ^^^ (1 <<< (t * nb + j2)) else acc
    if q.testBit (i + j2) then acc1 ^^^ (1 <<< (t * nb + j1)) else acc1) 0

private def checkDeg3EntryA (na nb pm : ℕ) (entry : ℕ × List (ℕ × ℕ × ℕ)) : Bool :=
  entry.2.all (fun tri => decide (tri.1 < tri.2.1 ∧ tri.2.1 < na ∧ tri.2.2 < nb)) &&
  (entry.2.foldl (fun acc tri => acc ^^^ rowMaskA na nb pm tri) 0 == entry.1)

private def checkDeg3EntryB (na nb pm : ℕ) (entry : ℕ × List (ℕ × ℕ × ℕ)) : Bool :=
  entry.2.all (fun tri => decide (tri.1 < na ∧ tri.2.1 < tri.2.2 ∧ tri.2.2 < nb)) &&
  (entry.2.foldl (fun acc tri => acc ^^^ rowMaskB na nb pm tri) 0 == entry.1)

private def checkDeg3Cov (n : ℕ) (deg3 : Fin 8 → List (ℕ × List (ℕ × ℕ × ℕ))) : Bool :=
  (List.finRange 8).all (fun pm =>
    let tms := (deg3 pm).map Prod.fst
    if pm.val = 0 then
      (List.range n).all (fun i => (i == 0) || tms.contains (1 <<< (0 * n + i))) &&
      (List.range n).all (fun i => (i == n - 1) || tms.contains (1 <<< (1 * n + i))) &&
      (List.range n).all (fun i => (i == 0) || tms.contains ((1 <<< (2 * n + i)) ^^^ (1 <<< (2 * n + 0))))
    else if pm.val = 1 then
      (List.range n).all (fun i => (i == 0) || tms.contains (1 <<< (3 * n + i)))
    else if pm.val = 2 then
      (List.range n).all (fun i => (i == n - 1) || tms.contains (1 <<< (3 * n + i)))
    else if pm.val = 4 then
      (List.range n).all (fun i => (i == 0) || tms.contains ((1 <<< (3 * n + i)) ^^^ (1 <<< (3 * n + 0))))
    else
      (List.range n).all (fun i => tms.contains (1 <<< (3 * n + i))))

private theorem deg3_elim_A {na nb pm : ℕ}
    (V : Fin 4 → Fin na → ZMod 2)
    (heq : ∀ (i1 i2 : Fin na) (j : Fin nb), i1.val < i2.val →
      (∑ t : Fin 4,
        (boolToZ2 ((deg3QNat na nb pm t.val).testBit (i1.val + j.val)) * V t i2 +
         boolToZ2 ((deg3QNat na nb pm t.val).testBit (i2.val + j.val)) * V t i1)) = 0)
    (tmask : ℕ) (tris : List (ℕ × ℕ × ℕ))
    (hchk : checkDeg3EntryA na nb pm (tmask, tris) = true) :
    (∑ t : Fin 4, ∑ i : Fin na, boolToZ2 (tmask.testBit (t.val * na + i.val)) * V t i) = 0 := by
  have hrow_bit : ∀ (tri : ℕ × ℕ × ℕ), tri.1 < tri.2.1 → tri.2.1 < na → tri.2.2 < nb →
      ∀ (t : Fin 4) (i : Fin na),
      (rowMaskA na nb pm tri).testBit (t.val * na + i.val) =
      xor ((deg3QNat na nb pm t.val).testBit (tri.1 + tri.2.2) && decide (i.val = tri.2.1))
          ((deg3QNat na nb pm t.val).testBit (tri.2.1 + tri.2.2) && decide (i.val = tri.1)) := by
    intro ⟨i1, i2, j⟩ h12 h2a hjb t i
    have hstep : ∀ (n : ℕ), n ≤ 4 →
        ((List.range n).foldl (fun acc s =>
          let q := deg3QNat na nb pm s
          let acc1 := if q.testBit (i1 + j) then acc ^^^ (1 <<< (s * na + i2)) else acc
          if q.testBit (i2 + j) then acc1 ^^^ (1 <<< (s * na + i1)) else acc1) 0).testBit
            (t.val * na + i.val) =
        if t.val < n then
          xor ((deg3QNat na nb pm t.val).testBit (i1 + j) && decide (i.val = i2))
              ((deg3QNat na nb pm t.val).testBit (i2 + j) && decide (i.val = i1))
        else false := by
      intro n hn; induction n with
      | zero => simp
      | succ s ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have h1 : ∀ (a k idx : ℕ) (b : Bool),
              (if b then a ^^^ (1 <<< k) else a).testBit idx = xor (a.testBit idx) (b && decide (k = idx)) := by
            intro a k idx b; cases b
            · simp
            · simp only [↓reduceIte, Bool.true_and, Nat.testBit_xor, testBit_one_shiftLeft_6]
          rw [h1, h1, ih (by omega)]
          have hne_idx : ∀ (u : ℕ), u < na → (s * na + u = t.val * na + i.val ↔ s = t.val ∧ u = i.val) := by
            intro u hu; constructor
            · intro h
              have hq : s = t.val := by
                have hd1 := congrArg (· / na) h
                rw [Nat.add_comm (s * na), Nat.add_comm (t.val * na),
                  Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_div_right _ _ (by omega),
                  Nat.div_eq_of_lt hu, Nat.div_eq_of_lt i.isLt] at hd1; simpa using hd1
              subst hq; exact ⟨rfl, by omega⟩
            · rintro ⟨rfl, rfl⟩; rfl
          have h_eq1 : decide (s * na + i2 = t.val * na + i.val) = (decide (s = t.val) && decide (i.val = i2)) := by
            by_cases h : s = t.val ∧ i2 = i.val
            · rcases h with ⟨rfl, rfl⟩; simp
            · have hne : s * na + i2 ≠ t.val * na + i.val := fun he => h ((hne_idx i2 h2a).mp he)
              by_cases hs : s = t.val <;> by_cases hi : i.val = i2 <;> simp_all
          have h_eq2 : decide (s * na + i1 = t.val * na + i.val) = (decide (s = t.val) && decide (i.val = i1)) := by
            by_cases h : s = t.val ∧ i1 = i.val
            · rcases h with ⟨rfl, rfl⟩; simp
            · have hne : s * na + i1 ≠ t.val * na + i.val := fun he => h ((hne_idx i1 (by omega)).mp he)
              by_cases hs : s = t.val <;> by_cases hi : i.val = i1 <;> simp_all
          rw [h_eq1, h_eq2]
          by_cases hlt : t.val < s
          · have hne : s ≠ t.val := by omega
            have hlt' : t.val < s + 1 := by omega
            simp [hlt, hne, hlt']
          · by_cases hts : s = t.val
            · subst hts; simp
            · have hgt : ¬ t.val < s + 1 := by omega
              simp [hlt, hts, hgt]
    simpa [rowMaskA, t.isLt] using hstep 4 le_rfl
  unfold checkDeg3EntryA at hchk; dsimp only at hchk; rw [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨hall, hfold_eq⟩; rw [← hfold_eq]
  have hind : ∀ (l : List (ℕ × ℕ × ℕ)) (init : ℕ),
      (∀ tri ∈ l, tri.1 < tri.2.1 ∧ tri.2.1 < na ∧ tri.2.2 < nb) →
      (∑ t : Fin 4, ∑ i : Fin na,
        boolToZ2 ((l.foldl (fun acc tri => acc ^^^ rowMaskA na nb pm tri) init).testBit (t.val * na + i.val)) * V t i) =
      (∑ t : Fin 4, ∑ i : Fin na, boolToZ2 (init.testBit (t.val * na + i.val)) * V t i) := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons tri ts ih =>
        intro init hmem
        rw [List.foldl_cons, ih _ (fun x hx => hmem x (by simp [hx]))]
        have ⟨h12, h2a, hjb⟩ := hmem tri (by simp)
        simp_rw [Nat.testBit_xor, boolToZ2_xor, add_mul, Finset.sum_add_distrib]
        have hz : (∑ t : Fin 4, ∑ i : Fin na,
            boolToZ2 ((rowMaskA na nb pm tri).testBit (t.val * na + i.val)) * V t i) = 0 := by
          have hsub : ∀ t : Fin 4,
              (∑ i : Fin na, boolToZ2 ((rowMaskA na nb pm tri).testBit (t.val * na + i.val)) * V t i) =
              boolToZ2 ((deg3QNat na nb pm t.val).testBit (tri.1 + tri.2.2)) * V t ⟨tri.2.1, h2a⟩ +
              boolToZ2 ((deg3QNat na nb pm t.val).testBit (tri.2.1 + tri.2.2)) * V t ⟨tri.1, by omega⟩ := by
            intro t
            have hpt : ∀ i : Fin na,
                boolToZ2 ((rowMaskA na nb pm tri).testBit (t.val * na + i.val)) * V t i =
                (if i = ⟨tri.2.1, h2a⟩ then boolToZ2 ((deg3QNat na nb pm t.val).testBit (tri.1 + tri.2.2)) * V t i else 0) +
                (if i = ⟨tri.1, by omega⟩ then boolToZ2 ((deg3QNat na nb pm t.val).testBit (tri.2.1 + tri.2.2)) * V t i else 0) := by
              intro i; rw [hrow_bit tri h12 h2a hjb t i, boolToZ2_xor, add_mul]; congr 1
              · by_cases hi : i = ⟨tri.2.1, h2a⟩
                · subst hi; simp
                · have hne : i.val ≠ tri.2.1 := fun h => hi (Fin.ext h); simp [hi, hne, boolToZ2]
              · by_cases hi : i = ⟨tri.1, by omega⟩
                · subst hi; simp
                · have hne : i.val ≠ tri.1 := fun h => hi (Fin.ext h); simp [hi, hne, boolToZ2]
            simp_rw [hpt]; rw [Finset.sum_add_distrib]; simp
          simp_rw [hsub]; exact heq ⟨tri.1, by omega⟩ ⟨tri.2.1, h2a⟩ ⟨tri.2.2, hjb⟩ h12
        rw [hz, add_zero]
  rw [hind tris 0 (fun tri htri => of_decide_eq_true (List.all_eq_true.mp hall tri htri))]; simp [boolToZ2]

private theorem deg3_elim_B {na nb pm : ℕ}
    (V : Fin 4 → Fin nb → ZMod 2)
    (heq : ∀ (i : Fin na) (j1 j2 : Fin nb), j1.val < j2.val →
      (∑ t : Fin 4,
        (boolToZ2 ((deg3QNat na nb pm t.val).testBit (i.val + j1.val)) * V t j2 +
         boolToZ2 ((deg3QNat na nb pm t.val).testBit (i.val + j2.val)) * V t j1)) = 0)
    (tmask : ℕ) (tris : List (ℕ × ℕ × ℕ))
    (hchk : checkDeg3EntryB na nb pm (tmask, tris) = true) :
    (∑ t : Fin 4, ∑ j : Fin nb, boolToZ2 (tmask.testBit (t.val * nb + j.val)) * V t j) = 0 := by
  have hrow_bit : ∀ (tri : ℕ × ℕ × ℕ), tri.1 < na → tri.2.1 < tri.2.2 → tri.2.2 < nb →
      ∀ (t : Fin 4) (j : Fin nb),
      (rowMaskB na nb pm tri).testBit (t.val * nb + j.val) =
      xor ((deg3QNat na nb pm t.val).testBit (tri.1 + tri.2.1) && decide (j.val = tri.2.2))
          ((deg3QNat na nb pm t.val).testBit (tri.1 + tri.2.2) && decide (j.val = tri.2.1)) := by
    intro ⟨i, j1, j2⟩ hia h12 h2b t j; dsimp only at hia h12 h2b
    have hstep : ∀ (n : ℕ), n ≤ 4 →
        ((List.range n).foldl (fun acc s =>
          let q := deg3QNat na nb pm s
          let acc1 := if q.testBit (i + j1) then acc ^^^ (1 <<< (s * nb + j2)) else acc
          if q.testBit (i + j2) then acc1 ^^^ (1 <<< (s * nb + j1)) else acc1) 0).testBit
            (t.val * nb + j.val) =
        if t.val < n then
          xor ((deg3QNat na nb pm t.val).testBit (i + j1) && decide (j.val = j2))
              ((deg3QNat na nb pm t.val).testBit (i + j2) && decide (j.val = j1))
        else false := by
      intro n hn; induction n with
      | zero => simp
      | succ s ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have h1 : ∀ (a k idx : ℕ) (b : Bool),
              (if b then a ^^^ (1 <<< k) else a).testBit idx = xor (a.testBit idx) (b && decide (k = idx)) := by
            intro a k idx b; cases b
            · simp
            · simp only [↓reduceIte, Bool.true_and, Nat.testBit_xor, testBit_one_shiftLeft_6]
          rw [h1, h1, ih (by omega)]
          have hne_idx : ∀ (u : ℕ), u < nb → (s * nb + u = t.val * nb + j.val ↔ s = t.val ∧ u = j.val) := by
            intro u hu; constructor
            · intro h
              have hq : s = t.val := by
                have hd1 := congrArg (· / nb) h
                rw [Nat.add_comm (s * nb), Nat.add_comm (t.val * nb),
                  Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_div_right _ _ (by omega),
                  Nat.div_eq_of_lt hu, Nat.div_eq_of_lt j.isLt] at hd1; simpa using hd1
              subst hq; exact ⟨rfl, by omega⟩
            · rintro ⟨rfl, rfl⟩; rfl
          have h_eq1 : decide (s * nb + j2 = t.val * nb + j.val) = (decide (s = t.val) && decide (j.val = j2)) := by
            by_cases h : s = t.val ∧ j2 = j.val
            · rcases h with ⟨rfl, rfl⟩; simp
            · have hne : s * nb + j2 ≠ t.val * nb + j.val := fun he => h ((hne_idx j2 h2b).mp he)
              by_cases hs : s = t.val <;> by_cases hj : j.val = j2 <;> simp_all
          have h_eq2 : decide (s * nb + j1 = t.val * nb + j.val) = (decide (s = t.val) && decide (j.val = j1)) := by
            by_cases h : s = t.val ∧ j1 = j.val
            · rcases h with ⟨rfl, rfl⟩; simp
            · have hne : s * nb + j1 ≠ t.val * nb + j.val := fun he => h ((hne_idx j1 (by omega)).mp he)
              by_cases hs : s = t.val <;> by_cases hj : j.val = j1 <;> simp_all
          rw [h_eq1, h_eq2]
          by_cases hlt : t.val < s
          · have hne : s ≠ t.val := by omega
            have hlt' : t.val < s + 1 := by omega
            simp [hlt, hne, hlt']
          · by_cases hts : s = t.val
            · subst hts; simp
            · have hgt : ¬ t.val < s + 1 := by omega
              simp [hlt, hts, hgt]
    simpa [rowMaskB, t.isLt] using hstep 4 le_rfl
  unfold checkDeg3EntryB at hchk; dsimp only at hchk; rw [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨hall, hfold_eq⟩; rw [← hfold_eq]
  have hind : ∀ (l : List (ℕ × ℕ × ℕ)) (init : ℕ),
      (∀ tri ∈ l, tri.1 < na ∧ tri.2.1 < tri.2.2 ∧ tri.2.2 < nb) →
      (∑ t : Fin 4, ∑ j : Fin nb,
        boolToZ2 ((l.foldl (fun acc tri => acc ^^^ rowMaskB na nb pm tri) init).testBit (t.val * nb + j.val)) * V t j) =
      (∑ t : Fin 4, ∑ j : Fin nb, boolToZ2 (init.testBit (t.val * nb + j.val)) * V t j) := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons tri ts ih =>
        intro init hmem
        rw [List.foldl_cons, ih _ (fun x hx => hmem x (by simp [hx]))]
        have ⟨hia, h12, h2b⟩ := hmem tri (by simp)
        simp_rw [Nat.testBit_xor, boolToZ2_xor, add_mul, Finset.sum_add_distrib]
        have hz : (∑ t : Fin 4, ∑ j : Fin nb,
            boolToZ2 ((rowMaskB na nb pm tri).testBit (t.val * nb + j.val)) * V t j) = 0 := by
          have hsub : ∀ t : Fin 4,
              (∑ j : Fin nb, boolToZ2 ((rowMaskB na nb pm tri).testBit (t.val * nb + j.val)) * V t j) =
              boolToZ2 ((deg3QNat na nb pm t.val).testBit (tri.1 + tri.2.1)) * V t ⟨tri.2.2, h2b⟩ +
              boolToZ2 ((deg3QNat na nb pm t.val).testBit (tri.1 + tri.2.2)) * V t ⟨tri.2.1, by omega⟩ := by
            intro t
            have hpt : ∀ j : Fin nb,
                boolToZ2 ((rowMaskB na nb pm tri).testBit (t.val * nb + j.val)) * V t j =
                (if j = ⟨tri.2.2, h2b⟩ then boolToZ2 ((deg3QNat na nb pm t.val).testBit (tri.1 + tri.2.1)) * V t j else 0) +
                (if j = ⟨tri.2.1, by omega⟩ then boolToZ2 ((deg3QNat na nb pm t.val).testBit (tri.1 + tri.2.2)) * V t j else 0) := by
              intro j; rw [hrow_bit tri hia h12 h2b t j, boolToZ2_xor, add_mul]; congr 1
              · by_cases hj : j = ⟨tri.2.2, h2b⟩
                · subst hj; simp
                · have hne : j.val ≠ tri.2.2 := fun h => hj (Fin.ext h); simp [hj, hne, boolToZ2]
              · by_cases hj : j = ⟨tri.2.1, by omega⟩
                · subst hj; simp
                · have hne : j.val ≠ tri.2.1 := fun h => hj (Fin.ext h); simp [hj, hne, boolToZ2]
            simp_rw [hpt]; rw [Finset.sum_add_distrib]; simp
          simp_rw [hsub]; exact heq ⟨tri.1, hia⟩ ⟨tri.2.1, by omega⟩ ⟨tri.2.2, h2b⟩ h12
        rw [hz, add_zero]
  rw [hind tris 0 (fun tri htri => of_decide_eq_true (List.all_eq_true.mp hall tri htri))]; simp [boolToZ2]

private theorem single_bit_sum_eq {n : ℕ} (V : Fin 4 → Fin n → ZMod 2) (t₀ : Fin 4) (i₀ : Fin n)
    (h : (∑ t : Fin 4, ∑ i : Fin n, boolToZ2 ((1 <<< (t₀.val * n + i₀.val)).testBit (t.val * n + i.val)) * V t i) = 0) :
    V t₀ i₀ = 0 := by
  have hbit : ∀ (t : Fin 4) (i : Fin n),
      (1 <<< (t₀.val * n + i₀.val)).testBit (t.val * n + i.val) = decide (t = t₀ ∧ i = i₀) := by
    intro t i; rw [testBit_one_shiftLeft_6]
    by_cases hti : t = t₀ ∧ i = i₀
    · rcases hti with ⟨rfl, rfl⟩; simp
    · have hne : t₀.val * n + i₀.val ≠ t.val * n + i.val := by
        intro heq
        have hq : t₀.val = t.val := by
          have hd := congrArg (· / n) heq
          have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i)
          rw [Nat.add_comm (t₀.val * n), Nat.add_comm (t.val * n),
            Nat.add_mul_div_right _ _ hn, Nat.add_mul_div_right _ _ hn,
            Nat.div_eq_of_lt i₀.isLt, Nat.div_eq_of_lt i.isLt] at hd; simpa using hd
        rw [hq] at heq; exact hti ⟨Fin.ext hq.symm, Fin.ext (by omega)⟩
      simp [hti, hne]
  simp_rw [hbit] at h
  rw [Finset.sum_eq_single t₀] at h
  · rw [Finset.sum_eq_single i₀] at h
    · simpa [boolToZ2] using h
    · intro i _ hi; simp [hi, boolToZ2]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  · intro t _ ht; refine Finset.sum_eq_zero fun i _ => by simp [ht, boolToZ2]
  · intro hmem; exact absurd (Finset.mem_univ t₀) hmem

private theorem pair_bit_sum_eq {n : ℕ} (V : Fin 4 → Fin n → ZMod 2) (t₀ : Fin 4) {i₀ i₁ : Fin n}
    (h : (∑ t : Fin 4, ∑ i : Fin n,
      boolToZ2 (((1 <<< (t₀.val * n + i₁.val)) ^^^ (1 <<< (t₀.val * n + i₀.val))).testBit (t.val * n + i.val)) * V t i) = 0) :
    V t₀ i₁ = V t₀ i₀ := by
  have hbit : ∀ (t : Fin 4) (i : Fin n) (i' : Fin n),
      (1 <<< (t₀.val * n + i'.val)).testBit (t.val * n + i.val) = decide (t = t₀ ∧ i = i') := by
    intro t i i'; rw [testBit_one_shiftLeft_6]
    by_cases hti : t = t₀ ∧ i = i'
    · rcases hti with ⟨rfl, rfl⟩; simp
    · have hne' : t₀.val * n + i'.val ≠ t.val * n + i.val := by
        intro heq
        have hq : t₀.val = t.val := by
          have hd := congrArg (· / n) heq
          have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i)
          rw [Nat.add_comm (t₀.val * n), Nat.add_comm (t.val * n),
            Nat.add_mul_div_right _ _ hn, Nat.add_mul_div_right _ _ hn,
            Nat.div_eq_of_lt i'.isLt, Nat.div_eq_of_lt i.isLt] at hd; simpa using hd
        rw [hq] at heq; exact hti ⟨Fin.ext hq.symm, Fin.ext (by omega)⟩
      simp [hti, hne']
  simp_rw [Nat.testBit_xor, boolToZ2_xor, add_mul, Finset.sum_add_distrib, hbit] at h
  have hterm : ∀ i' : Fin n,
      (∑ t : Fin 4, ∑ i : Fin n, boolToZ2 (decide (t = t₀ ∧ i = i')) * V t i) = V t₀ i' := fun i' => by
    rw [Finset.sum_eq_single t₀]
    · rw [Finset.sum_eq_single i']
      · simp [boolToZ2]
      · intro i _ hi; simp [hi, boolToZ2]
      · intro hm; exact absurd (Finset.mem_univ i') hm
    · intro t _ ht; refine Finset.sum_eq_zero fun i _ => by simp [ht, boolToZ2]
    · intro hm; exact absurd (Finset.mem_univ t₀) hm
  rw [hterm i₁, hterm i₀] at h
  exact z2_eq_of_add_zero h

private theorem build_hTypeL_deg3 {na nb : ℕ} (hna : 2 ≤ na) (hnb : 2 ≤ nb)
    (deg3A : Fin 8 → List (ℕ × List (ℕ × ℕ × ℕ)))
    (deg3B : Fin 8 → List (ℕ × List (ℕ × ℕ × ℕ)))
    (hQmatch : ∀ (pm : Fin 8) (t : Fin 4),
      maskOfNat (na + nb - 1) (deg3QNat na nb pm.val t.val) =
      match t.val with
      | 0 => placeMaskC na nb 0
      | 1 => placeMaskC na nb 1
      | 2 => placeMaskC na nb 2
      | _ => qCpMask na nb (maskOfNat 3 pm.val))
    (hchkA : ∀ pm : Fin 8, (deg3A pm).all (checkDeg3EntryA na nb pm.val) = true)
    (hchkB : ∀ pm : Fin 8, (deg3B pm).all (checkDeg3EntryB na nb pm.val) = true)
    (hcovA : checkDeg3Cov na deg3A = true)
    (hcovB : checkDeg3Cov nb deg3B = true) :
    ∀ (L : Fin 3 → Fin (na + nb) → ZMod 2) (L₃ : Fin (na + nb) → ZMod 2) (β : Fin 3 → ZMod 2),
      ((∑ p : Fin 3, linForm (L p) * mulQuadMask na nb (placeMaskC na nb p)) +
        linForm L₃ * mulQuadMask na nb (∑ p : Fin 3, β p • placeMaskCp na nb p)) ∈
        polySubspace (na + nb) 2 →
      (β = 0 → ∀ p : Fin 3, ∃ cA cB : ZMod 2, L p = cA • placeVecA na nb p + cB • placeVecB na nb p) ∧
      (∀ p : Fin 3, β = Pi.single p 1 → ∃ cA cB : ZMod 2,
        L₃ = cA • placeVecA na nb p + cB • placeVecB na nb p) ∧
      (β ≠ 0 → (∀ p : Fin 3, β ≠ Pi.single p 1) → L₃ = 0) := by
  intro L L₃ β hp2
  let pm : Fin 8 := ⟨natOfMask β, natOfMask_lt_6 β⟩
  have hβ_eq : maskOfNat 3 pm.val = β := maskOfNat_natOfMask_6 β
  let VA : Fin 4 → Fin na → ZMod 2 := fun t i =>
    match t.val with
    | 0 => L 0 (Fin.castAdd nb i)
    | 1 => L 1 (Fin.castAdd nb i)
    | 2 => L 2 (Fin.castAdd nb i)
    | _ => L₃ (Fin.castAdd nb i)
  let VB : Fin 4 → Fin nb → ZMod 2 := fun t j =>
    match t.val with
    | 0 => L 0 (Fin.natAdd na j)
    | 1 => L 1 (Fin.natAdd na j)
    | 2 => L 2 (Fin.natAdd na j)
    | _ => L₃ (Fin.natAdd na j)
  have hAeq : ∀ (i1 i2 : Fin na) (j : Fin nb), i1.val < i2.val →
      (∑ t : Fin 4,
        (boolToZ2 ((deg3QNat na nb pm.val t.val).testBit (i1.val + j.val)) * VA t i2 +
         boolToZ2 ((deg3QNat na nb pm.val t.val).testBit (i2.val + j.val)) * VA t i1)) = 0 := by
    intro i1 i2 j h12
    have hine : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; omega
    have hcard : 2 < ({Fin.castAdd nb i1, Fin.castAdd nb i2, Fin.natAdd na j} :
        Finset (Fin (na + nb))).card := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · omega
      · simp [castAdd_ne_natAdd_6]
      · simp [hine, castAdd_ne_natAdd_6, Fin.castAdd_inj]
    have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace_6 hcard hp2
    rw [map_add, map_sum] at h0
    have hterm : ∀ (m : Fin (na + nb - 1) → ZMod 2) (w : Fin (na + nb) → ZMod 2),
        anfCoeffAt ({Fin.castAdd nb i1, Fin.castAdd nb i2, Fin.natAdd na j} : Finset (Fin (na + nb)))
          (linForm w * mulQuadMask na nb m) =
        hankelEntry na nb m i1 j * w (Fin.castAdd nb i2) +
        hankelEntry na nb m i2 j * w (Fin.castAdd nb i1) := fun m w => by
      rw [mul_comm, anfCoeffAt_mulQuadMask_mul_linForm_A_6 m w hine j]
    simp_rw [hterm] at h0; rw [Fin.sum_univ_three] at h0; rw [Fin.sum_univ_four]
    have hq0 := hQmatch pm 0; have hq1 := hQmatch pm 1; have hq2 := hQmatch pm 2; have hq3 := hQmatch pm 3
    have hbit : ∀ (t : Fin 4) (i : Fin na),
        boolToZ2 ((deg3QNat na nb pm.val t.val).testBit (i.val + j.val)) =
        hankelEntry na nb (maskOfNat (na + nb - 1) (deg3QNat na nb pm.val t.val)) i j := fun _ _ => rfl
    simp_rw [hbit]; rw [hq0, hq1, hq2, hq3]
    simpa only [VA, hβ_eq, qCpMask, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, add_assoc] using h0
  have hBeq : ∀ (i : Fin na) (j1 j2 : Fin nb), j1.val < j2.val →
      (∑ t : Fin 4,
        (boolToZ2 ((deg3QNat na nb pm.val t.val).testBit (i.val + j1.val)) * VB t j2 +
         boolToZ2 ((deg3QNat na nb pm.val t.val).testBit (i.val + j2.val)) * VB t j1)) = 0 := by
    intro i j1 j2 h12
    have hjne : j1 ≠ j2 := fun h => by have := congrArg Fin.val h; omega
    have hnat_ne : Fin.natAdd na j1 ≠ Fin.natAdd na j2 := fun h =>
      hjne (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
    have hcard : 2 < ({Fin.castAdd nb i, Fin.natAdd na j1, Fin.natAdd na j2} :
        Finset (Fin (na + nb))).card := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · omega
      · simp [hnat_ne]
      · simp [castAdd_ne_natAdd_6]
    have h0 := anfCoeffAt_eq_zero_of_mem_polySubspace_6 hcard hp2
    rw [map_add, map_sum] at h0
    have hterm : ∀ (m : Fin (na + nb - 1) → ZMod 2) (w : Fin (na + nb) → ZMod 2),
        anfCoeffAt ({Fin.castAdd nb i, Fin.natAdd na j1, Fin.natAdd na j2} : Finset (Fin (na + nb)))
          (linForm w * mulQuadMask na nb m) =
        hankelEntry na nb m i j1 * w (Fin.natAdd na j2) +
        hankelEntry na nb m i j2 * w (Fin.natAdd na j1) := fun m w => by
      rw [mul_comm, anfCoeffAt_mulQuadMask_mul_linForm_B_6 m w i hjne]
    simp_rw [hterm] at h0; rw [Fin.sum_univ_three] at h0; rw [Fin.sum_univ_four]
    have hq0 := hQmatch pm 0; have hq1 := hQmatch pm 1; have hq2 := hQmatch pm 2; have hq3 := hQmatch pm 3
    have hbit : ∀ (t : Fin 4) (j : Fin nb),
        boolToZ2 ((deg3QNat na nb pm.val t.val).testBit (i.val + j.val)) =
        hankelEntry na nb (maskOfNat (na + nb - 1) (deg3QNat na nb pm.val t.val)) i j := fun _ _ => rfl
    simp_rw [hbit]; rw [hq0, hq1, hq2, hq3]
    simpa only [VB, hβ_eq, qCpMask, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, add_assoc] using h0
  have htmA : ∀ tmask, ((deg3A pm).map Prod.fst).contains tmask = true →
      (∑ t : Fin 4, ∑ i : Fin na, boolToZ2 (tmask.testBit (t.val * na + i.val)) * VA t i) = 0 := by
    intro tmask hc
    rcases List.mem_map.mp (List.contains_iff_mem.mp hc) with ⟨⟨tm, tris⟩, hmem, rfl⟩
    exact deg3_elim_A VA hAeq tm tris (List.all_eq_true.mp (hchkA pm) (tm, tris) hmem)
  have htmB : ∀ tmask, ((deg3B pm).map Prod.fst).contains tmask = true →
      (∑ t : Fin 4, ∑ j : Fin nb, boolToZ2 (tmask.testBit (t.val * nb + j.val)) * VB t j) = 0 := by
    intro tmask hc
    rcases List.mem_map.mp (List.contains_iff_mem.mp hc) with ⟨⟨tm, tris⟩, hmem, rfl⟩
    exact deg3_elim_B VB hBeq tm tris (List.all_eq_true.mp (hchkB pm) (tm, tris) hmem)
  have hcov_extract : ∀ {n : ℕ} (deg3 : Fin 8 → List (ℕ × List (ℕ × ℕ × ℕ))),
      checkDeg3Cov n deg3 = true →
      let tms := (deg3 pm).map Prod.fst
      (pm.val = 0 →
        (∀ i : Fin n, 0 < i.val → tms.contains (1 <<< (0 * n + i.val)) = true) ∧
        (∀ i : Fin n, i.val < n - 1 → tms.contains (1 <<< (1 * n + i.val)) = true) ∧
        (∀ i : Fin n, 0 < i.val → tms.contains ((1 <<< (2 * n + i.val)) ^^^ (1 <<< (2 * n + 0))) = true)) ∧
      (pm.val = 1 → ∀ i : Fin n, 0 < i.val → tms.contains (1 <<< (3 * n + i.val)) = true) ∧
      (pm.val = 2 → ∀ i : Fin n, i.val < n - 1 → tms.contains (1 <<< (3 * n + i.val)) = true) ∧
      (pm.val = 4 → ∀ i : Fin n, 0 < i.val → tms.contains ((1 <<< (3 * n + i.val)) ^^^ (1 <<< (3 * n + 0))) = true) ∧
      (pm.val ≠ 0 → pm.val ≠ 1 → pm.val ≠ 2 → pm.val ≠ 4 → ∀ i : Fin n, tms.contains (1 <<< (3 * n + i.val)) = true) := by
    intro n deg3 hc
    have hpm_at := List.all_eq_true.mp hc pm (List.mem_finRange pm)
    dsimp only at hpm_at ⊢; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h0; simp only [h0, ↓reduceIte] at hpm_at; rw [Bool.and_eq_true, Bool.and_eq_true] at hpm_at
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      · have := List.all_eq_true.mp hpm_at.1.1 i.val (List.mem_range.mpr i.isLt)
        have hne : (i.val == 0) = false := by simp; omega
        simpa [hne] using this
      · have := List.all_eq_true.mp hpm_at.1.2 i.val (List.mem_range.mpr i.isLt)
        have hne : (i.val == n - 1) = false := by simp; omega
        simpa [hne] using this
      · have := List.all_eq_true.mp hpm_at.2 i.val (List.mem_range.mpr i.isLt)
        have hne : (i.val == 0) = false := by simp; omega
        simpa [hne] using this
    · intro h1; simp only [h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hpm_at
      intro i hi; have := List.all_eq_true.mp hpm_at i.val (List.mem_range.mpr i.isLt)
      have hne : (i.val == 0) = false := by simp; omega
      simpa [hne] using this
    · intro h2; simp only [h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hpm_at
      intro i hi; have := List.all_eq_true.mp hpm_at i.val (List.mem_range.mpr i.isLt)
      have hne : (i.val == n - 1) = false := by simp; omega
      simpa [hne] using this
    · intro h4; simp only [h4, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
        show (4 : ℕ) ≠ 2 by decide, ↓reduceIte] at hpm_at
      intro i hi; have := List.all_eq_true.mp hpm_at i.val (List.mem_range.mpr i.isLt)
      have hne : (i.val == 0) = false := by simp; omega
      simpa [hne] using this
    · intro h0 h1 h2 h4; simp only [h0, h1, h2, h4, ↓reduceIte] at hpm_at
      intro i; exact List.all_eq_true.mp hpm_at i.val (List.mem_range.mpr i.isLt)
  have hbuild_p0 : ∀ (w : Fin (na + nb) → ZMod 2),
      (∀ i : Fin na, 0 < i.val → w (Fin.castAdd nb i) = 0) →
      (∀ j : Fin nb, 0 < j.val → w (Fin.natAdd na j) = 0) →
      ∃ cA cB : ZMod 2, w = cA • placeVecA na nb 0 + cB • placeVecB na nb 0 := by
    intro w hA hB; refine ⟨w ⟨0, by omega⟩, w ⟨na, by omega⟩, ?_⟩; funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, placeVecA, placeVecB]
    by_cases hlt : k.val < na
    · by_cases hk0 : k.val = 0
      · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0; have h0na : (0 : ℕ) ≠ na := by omega
        rw [hk]; simp [h0na]
      · have hne : k.val ≠ na := by omega
        have hw0 := hA ⟨k.val, hlt⟩ (show 0 < k.val by omega)
        have hkeq : Fin.castAdd nb ⟨k.val, hlt⟩ = k := Fin.ext rfl
        rw [hkeq] at hw0; simp [hw0, hk0, hne]
    · by_cases hkn : k.val = na
      · have hk : k = ⟨na, by omega⟩ := Fin.ext hkn; have hna0 : na ≠ 0 := by omega
        rw [hk]; simp [hna0]
      · have hne0 : k.val ≠ 0 := by omega
        have hw0 := hB ⟨k.val - na, by omega⟩ (show 0 < k.val - na by omega)
        have hkeq : Fin.natAdd na ⟨k.val - na, by omega⟩ = k := Fin.ext (by simp; omega)
        rw [hkeq] at hw0; simp [hw0, hkn, hne0]
  have hbuild_p1 : ∀ (w : Fin (na + nb) → ZMod 2),
      (∀ i : Fin na, i.val < na - 1 → w (Fin.castAdd nb i) = 0) →
      (∀ j : Fin nb, j.val < nb - 1 → w (Fin.natAdd na j) = 0) →
      ∃ cA cB : ZMod 2, w = cA • placeVecA na nb 1 + cB • placeVecB na nb 1 := by
    intro w hA hB; refine ⟨w ⟨na - 1, by omega⟩, w ⟨na + nb - 1, by omega⟩, ?_⟩; funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, placeVecA, placeVecB]
    by_cases hlt : k.val < na
    · by_cases hkl : k.val = na - 1
      · have hk : k = ⟨na - 1, by omega⟩ := Fin.ext hkl; have hne : na - 1 ≠ na + nb - 1 := by omega
        rw [hk]; simp [hne]
      · have hne : k.val ≠ na + nb - 1 := by omega
        have hw0 := hA ⟨k.val, hlt⟩ (show k.val < na - 1 by omega)
        have hkeq : Fin.castAdd nb ⟨k.val, hlt⟩ = k := Fin.ext rfl
        rw [hkeq] at hw0; simp [hw0, hkl, hne]
    · by_cases hkl : k.val = na + nb - 1
      · have hk : k = ⟨na + nb - 1, by omega⟩ := Fin.ext hkl; have hne : na + nb - 1 ≠ na - 1 := by omega
        rw [hk]; simp [hne]
      · have hne : k.val ≠ na - 1 := by omega
        have hw0 := hB ⟨k.val - na, by omega⟩ (show k.val - na < nb - 1 by omega)
        have hkeq : Fin.natAdd na ⟨k.val - na, by omega⟩ = k := Fin.ext (by simp; omega)
        rw [hkeq] at hw0; simp [hw0, hkl, hne]
  have hbuild_p2 : ∀ (w : Fin (na + nb) → ZMod 2),
      (∀ i : Fin na, 0 < i.val → w (Fin.castAdd nb i) = w (Fin.castAdd nb ⟨0, by omega⟩)) →
      (∀ j : Fin nb, 0 < j.val → w (Fin.natAdd na j) = w (Fin.natAdd na ⟨0, by omega⟩)) →
      ∃ cA cB : ZMod 2, w = cA • placeVecA na nb 2 + cB • placeVecB na nb 2 := by
    intro w hA hB
    refine ⟨w (Fin.castAdd nb ⟨0, by omega⟩), w (Fin.natAdd na ⟨0, by omega⟩), ?_⟩; funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, placeVecA, placeVecB]
    by_cases hlt : k.val < na
    · have hnot : ¬ na ≤ k.val := by omega
      simp only [hlt, hnot, ↓reduceIte, mul_one, mul_zero, add_zero]
      by_cases hk0 : k.val = 0
      · have hk : k = Fin.castAdd nb ⟨0, by omega⟩ := Fin.ext hk0; rw [hk]
      · have hkeq : Fin.castAdd nb ⟨k.val, hlt⟩ = k := Fin.ext rfl
        rw [← hkeq]; exact hA ⟨k.val, hlt⟩ (show 0 < k.val by omega)
    · have hge : na ≤ k.val := by omega
      simp only [hlt, hge, ↓reduceIte, mul_one, mul_zero, zero_add]
      by_cases hkn : k.val = na
      · have hk : k = Fin.natAdd na ⟨0, by omega⟩ := Fin.ext (by simp [hkn]); rw [hk]
      · have hkeq : Fin.natAdd na ⟨k.val - na, by omega⟩ = k := Fin.ext (by simp; omega)
        rw [← hkeq]; exact hB ⟨k.val - na, by omega⟩ (show 0 < k.val - na by omega)
  have hpmA := hcov_extract deg3A hcovA; have hpmB := hcov_extract deg3B hcovB
  refine ⟨?_, ?_, ?_⟩
  · intro hβ0; have hpm0 : pm.val = 0 := by simp [pm, natOfMask, hβ0]
    rcases hpmA.1 hpm0 with ⟨hA0, hA1, hA2⟩; rcases hpmB.1 hpm0 with ⟨hB0, hB1, hB2⟩
    intro p; fin_cases p
    · exact hbuild_p0 (L 0) (fun i hi => single_bit_sum_eq VA 0 i (htmA _ (hA0 i hi)))
        (fun j hj => single_bit_sum_eq VB 0 j (htmB _ (hB0 j hj)))
    · exact hbuild_p1 (L 1) (fun i hi => single_bit_sum_eq VA 1 i (htmA _ (hA1 i hi)))
        (fun j hj => single_bit_sum_eq VB 1 j (htmB _ (hB1 j hj)))
    · exact hbuild_p2 (L 2) (fun i hi => pair_bit_sum_eq VA 2 (htmA _ (hA2 i hi)))
        (fun j hj => pair_bit_sum_eq VB 2 (htmB _ (hB2 j hj)))
  · intro p hβp
    have hpm_val : pm.val = 2 ^ p.val := by
      change natOfMask β = 2 ^ p.val; rw [hβp]; unfold natOfMask
      rw [Finset.sum_eq_single p]
      · simp
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro hm; exact absurd (Finset.mem_univ p) hm
    fin_cases p
    · exact hbuild_p0 L₃ (fun i hi => single_bit_sum_eq VA 3 i (htmA _ (hpmA.2.1 hpm_val i hi)))
        (fun j hj => single_bit_sum_eq VB 3 j (htmB _ (hpmB.2.1 hpm_val j hj)))
    · exact hbuild_p1 L₃ (fun i hi => single_bit_sum_eq VA 3 i (htmA _ (hpmA.2.2.1 hpm_val i hi)))
        (fun j hj => single_bit_sum_eq VB 3 j (htmB _ (hpmB.2.2.1 hpm_val j hj)))
    · exact hbuild_p2 L₃ (fun i hi => pair_bit_sum_eq VA 3 (htmA _ (hpmA.2.2.2.1 hpm_val i hi)))
        (fun j hj => pair_bit_sum_eq VB 3 (htmB _ (hpmB.2.2.2.1 hpm_val j hj)))
  · intro hne0 hne1
    have hpm_ne : pm.val ≠ 0 ∧ pm.val ≠ 1 ∧ pm.val ≠ 2 ∧ pm.val ≠ 4 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h0; apply hne0; rw [← hβ_eq, h0]; funext r; simp [maskOfNat, boolToZ2]
      · intro h1; apply hne1 0; rw [← hβ_eq, h1]; funext r; fin_cases r <;> decide
      · intro h2; apply hne1 1; rw [← hβ_eq, h2]; funext r; fin_cases r <;> decide
      · intro h4; apply hne1 2; rw [← hβ_eq, h4]; funext r; fin_cases r <;> decide
    have hAall := hpmA.2.2.2.2 hpm_ne.1 hpm_ne.2.1 hpm_ne.2.2.1 hpm_ne.2.2.2
    have hBall := hpmB.2.2.2.2 hpm_ne.1 hpm_ne.2.1 hpm_ne.2.2.1 hpm_ne.2.2.2
    funext k
    by_cases hlt : k.val < na
    · have hkeq : Fin.castAdd nb ⟨k.val, hlt⟩ = k := Fin.ext rfl
      rw [← hkeq]; exact single_bit_sum_eq VA 3 ⟨k.val, hlt⟩ (htmA _ (hAall ⟨k.val, hlt⟩))
    · have hkeq : Fin.natAdd na ⟨k.val - na, by omega⟩ = k := Fin.ext (by simp; omega)
      rw [← hkeq]; exact single_bit_sum_eq VB 3 ⟨k.val - na, by omega⟩ (htmB _ (hBall ⟨k.val - na, by omega⟩))

private def qStarPlane1 (k : Fin 7) : ℕ :=
  match k.val with | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 1 | 4 => 2 | 5 => 4 | _ => 3

private def qStarPlane2 (k : Fin 7) : ℕ :=
  match k.val with | 0 => 2 | 1 => 4 | 2 => 4 | 3 => 6 | 4 => 5 | 5 => 3 | _ => 5

private theorem natOfMask_xor_6 {r₁ : ℕ} (u v : Fin r₁ → ZMod 2) :
    natOfMask (u + v) = natOfMask u ^^^ natOfMask v := by
  apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_xor]
  by_cases hlt : k < r₁
  · rw [testBit_natOfMask_6 (u + v) ⟨k, hlt⟩, testBit_natOfMask_6 u ⟨k, hlt⟩, testBit_natOfMask_6 v ⟨k, hlt⟩]
    simp only [Pi.add_apply]
    rcases z2_eq_0_or_1 (u ⟨k, hlt⟩) with h1 | h1 <;>
      rcases z2_eq_0_or_1 (v ⟨k, hlt⟩) with h2 | h2 <;> simp [h1, h2]
  · have h0 : ∀ w : Fin r₁ → ZMod 2, (natOfMask w).testBit k = false := fun w => by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (lt_of_lt_of_le (natOfMask_lt_6 w) (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
    rw [h0, h0, h0]; rfl

private theorem q6_pair_xor_fin :
    ∀ g1 d1 g2 d2 : Fin 8,
      (g1.val ^^^ g2.val) + 8 * (d1.val ^^^ d2.val) =
      (g1.val + 8 * d1.val) ^^^ (g2.val + 8 * d2.val) := by
  decide +kernel

private theorem q6_pair_xor {g₁ d₁ g₂ d₂ : Fin 3 → ZMod 2} :
    (natOfMask (g₁ + g₂) + 8 * natOfMask (d₁ + d₂)) =
    (natOfMask g₁ + 8 * natOfMask d₁) ^^^ (natOfMask g₂ + 8 * natOfMask d₂) := by
  rw [natOfMask_xor_6, natOfMask_xor_6]
  exact q6_pair_xor_fin ⟨natOfMask g₁, natOfMask_lt_6 g₁⟩ ⟨natOfMask d₁, natOfMask_lt_6 d₁⟩
    ⟨natOfMask g₂, natOfMask_lt_6 g₂⟩ ⟨natOfMask d₂, natOfMask_lt_6 d₂⟩

private theorem natOfMask_eq_of_lt_6 {r₁ x : ℕ} (hx : x < 2 ^ r₁) :
    natOfMask (maskOfNat r₁ x) = x := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hlt : k < r₁
  · rw [testBit_natOfMask_6 (maskOfNat r₁ x) ⟨k, hlt⟩]; unfold maskOfNat
    cases x.testBit k <;> decide
  · have h0 : ∀ a < 2 ^ r₁, a.testBit k = false := fun a ha => by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
        Nat.div_eq_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
    rw [h0 _ (natOfMask_lt_6 _), h0 _ hx]

private theorem natOfMask_eq_zero_iff_6 {r₁ : ℕ} (m : Fin r₁ → ZMod 2) :
    natOfMask m = 0 ↔ m = 0 := by
  constructor
  · intro h0; rw [← maskOfNat_natOfMask_6 m, h0]; funext r; simp [maskOfNat, boolToZ2]
  · intro h0; subst h0; simp [natOfMask]

private theorem natOfMask_inj_6 {r₁ : ℕ} {m₁ m₂ : Fin r₁ → ZMod 2}
    (h : natOfMask m₁ = natOfMask m₂) : m₁ = m₂ := by
  rw [← maskOfNat_natOfMask_6 m₁, ← maskOfNat_natOfMask_6 m₂, h]

private theorem q6_pair_eq_iff {g₁ d₁ g₂ d₂ : Fin 3 → ZMod 2} :
    natOfMask g₁ + 8 * natOfMask d₁ = natOfMask g₂ + 8 * natOfMask d₂ ↔ (g₁, d₁) = (g₂, d₂) := by
  constructor
  · intro h
    have hg1 : natOfMask g₁ < 8 := natOfMask_lt_6 g₁; have hg2 : natOfMask g₂ < 8 := natOfMask_lt_6 g₂
    have h1 : natOfMask g₁ = natOfMask g₂ := by omega
    have h2 : natOfMask d₁ = natOfMask d₂ := by omega
    exact Prod.ext (natOfMask_inj_6 h1) (natOfMask_inj_6 h2)
  · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl

private theorem sig4Nat_comm (quads : List (ℕ × ℕ × ℕ × ℕ)) (k1 k2 : ℕ) :
    sig4Nat quads k1 k2 = sig4Nat quads k2 k1 := by
  have hdeg : ∀ a b c d : ℕ, deg4Bool k1 k2 a b c d = deg4Bool k2 k1 a b c d := by
    intro a b c d; unfold deg4Bool
    cases k1.testBit (a + c) <;> cases k2.testBit (b + d) <;>
      cases k1.testBit (a + d) <;> cases k2.testBit (b + c) <;>
      cases k1.testBit (b + c) <;> cases k2.testBit (a + d) <;>
      cases k1.testBit (b + d) <;> cases k2.testBit (a + c) <;> decide
  unfold sig4Nat; simp only [hdeg]

private theorem sig4Nat_zero_left (quads : List (ℕ × ℕ × ℕ × ℕ)) (k2 : ℕ) :
    sig4Nat quads 0 k2 = 0 := by
  have hdeg : ∀ a b c d : ℕ, deg4Bool 0 k2 a b c d = false := fun _ _ _ _ => by simp [deg4Bool]
  have hfold : ∀ (l : List (ℕ × ℕ × ℕ × ℕ)), l.foldl (fun acc _ => acc * 2 + 0) 0 = 0 := by
    intro l; induction l with | nil => rfl | cons _ _ ih => exact ih
  unfold sig4Nat; simp only [hdeg, Bool.false_eq_true, ↓reduceIte]; exact hfold quads

private theorem xor_ite_const (c₁ c₂ : Bool) (v : ℕ) :
    (if c₁ then v else 0) ^^^ (if c₂ then v else 0) = if xor c₁ c₂ then v else 0 := by
  cases c₁ <;> cases c₂ <;> simp

private theorem qStarNat_xor (na nb a b : ℕ) :
    qStarNat na nb (a ^^^ b) = qStarNat na nb a ^^^ qStarNat na nb b := by
  have hx6 : ∀ a1 b1 a2 b2 a3 b3 : Bool,
      xor (xor (xor a1 b1) (xor a2 b2)) (xor a3 b3) =
      xor (xor (xor a1 a2) a3) (xor (xor b1 b2) b3) := by decide
  unfold qStarNat; simp only [Nat.testBit_xor, ← xor_ite_const]
  apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]; exact hx6 _ _ _ _ _ _

private theorem qCpNat_xor (na nb a b : ℕ) :
    qCpNat na nb (a ^^^ b) = qCpNat na nb a ^^^ qCpNat na nb b := by
  have hx6 : ∀ a1 b1 a2 b2 a3 b3 : Bool,
      xor (xor (xor a1 b1) (xor a2 b2)) (xor a3 b3) =
      xor (xor (xor a1 a2) a3) (xor (xor b1 b2) b3) := by decide
  unfold qCpNat; simp only [Nat.testBit_xor, ← xor_ite_const]
  apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]; exact hx6 _ _ _ _ _ _

private theorem q6Nat_xor (na nb a b : ℕ) :
    q6Nat na nb (a ^^^ b) = q6Nat na nb a ^^^ q6Nat na nb b := by
  have hx4 : ∀ x1 y1 x2 y2 : Bool, xor (xor x1 y1) (xor x2 y2) = xor (xor x1 x2) (xor y1 y2) := by decide
  have hmod : (a ^^^ b) % 8 = (a % 8) ^^^ (b % 8) := by
    apply Nat.eq_of_testBit_eq; intro t
    simp only [Nat.testBit_xor, show (8 : ℕ) = 2 ^ 3 by decide, Nat.testBit_mod_two_pow]
    cases decide (t < 3) <;> simp
  have hdiv : (a ^^^ b) / 8 = (a / 8) ^^^ (b / 8) := by
    apply Nat.eq_of_testBit_eq; intro t
    simp only [Nat.testBit_xor, show (8 : ℕ) = 2 ^ 3 by decide, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  unfold q6Nat; rw [hmod, hdiv, qStarNat_xor, qCpNat_xor]
  apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]; exact hx4 _ _ _ _

private theorem deg4Bool_xor_right (m₁ m₂ i₁ i₂ j₁ j₂ : ℕ) :
    deg4Bool m₁ (m₁ ^^^ m₂) i₁ i₂ j₁ j₂ = deg4Bool m₁ m₂ i₁ i₂ j₁ j₂ := by
  unfold deg4Bool; simp only [Nat.testBit_xor, Bool.and_xor_distrib_left]
  have h14 : (m₁.testBit (i₁ + j₁) && m₁.testBit (i₂ + j₂)) =
      (m₁.testBit (i₂ + j₂) && m₁.testBit (i₁ + j₁)) := Bool.and_comm _ _
  have h23 : (m₁.testBit (i₁ + j₂) && m₁.testBit (i₂ + j₁)) =
      (m₁.testBit (i₂ + j₁) && m₁.testBit (i₁ + j₂)) := Bool.and_comm _ _
  rw [h14, h23]
  have hcancel : ∀ x y u1 u2 u3 u4 : Bool,
      xor (xor (xor x u1) (xor y u2)) (xor (xor y u3) (xor x u4)) =
      xor (xor u1 u2) (xor u3 u4) := by decide
  exact hcancel _ _ _ _ _ _

private theorem sig4Nat_xor_right (quads : List (ℕ × ℕ × ℕ × ℕ)) (m₁ m₂ : ℕ) :
    sig4Nat quads m₁ (m₁ ^^^ m₂) = sig4Nat quads m₁ m₂ := by
  unfold sig4Nat; simp only [deg4Bool_xor_right]

private theorem canonPlane2_exists (b1 b2 : Fin 64) (hb1 : 0 < b1.val) (hlt : b1.val < b2.val) :
    ∃ c1 c2 : Fin 64,
      0 < c1.val ∧ c1.val < c2.val ∧ c2.val < c1.val ^^^ c2.val ∧
      (∀ na nb quads,
        sig4Nat quads (q6Nat na nb c1.val) (q6Nat na nb c2.val) =
        sig4Nat quads (q6Nat na nb b1.val) (q6Nat na nb b2.val)) ∧
      (∀ v : ℕ,
        (v = c1.val ∨ v = c2.val ∨ v = c1.val ^^^ c2.val) ↔
        (v = b1.val ∨ v = b2.val ∨ v = b1.val ^^^ b2.val)) := by
  have hb3_lt : b1.val ^^^ b2.val < 64 := Nat.xor_lt_two_pow (n := 6) b1.isLt b2.isLt
  have hx1 : b1.val ^^^ (b1.val ^^^ b2.val) = b2.val := by
    apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]
    cases b1.val.testBit t <;> cases b2.val.testBit t <;> decide
  have hx2 : (b1.val ^^^ b2.val) ^^^ b1.val = b2.val := by rw [Nat.xor_comm, hx1]
  have hb3_pos : 0 < b1.val ^^^ b2.val := by
    by_contra h0; have heq0 : b1.val ^^^ b2.val = 0 := by omega
    have h12 : b1.val = b2.val := by have := hx1; rw [heq0, Nat.xor_zero] at this; exact this
    omega
  have hne23 : b1.val ^^^ b2.val ≠ b2.val := by
    intro h
    have h0 := congrArg (· ^^^ b2.val) h
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h0
    omega
  have hne13 : b1.val ^^^ b2.val ≠ b1.val := by
    intro h
    have h0 := hx2
    rw [h, Nat.xor_self] at h0
    omega
  by_cases h23 : b2.val < b1.val ^^^ b2.val
  · exact ⟨b1, b2, hb1, hlt, h23, fun _ _ _ => rfl, fun _ => Iff.rfl⟩
  · by_cases h13 : b1.val < b1.val ^^^ b2.val
    · refine ⟨b1, ⟨b1.val ^^^ b2.val, hb3_lt⟩, hb1, h13, by dsimp only; rw [hx1]; omega, ?_, ?_⟩
      · intro na nb quads; dsimp only; rw [q6Nat_xor, sig4Nat_xor_right]
      · intro v; dsimp only; rw [hx1]; tauto
    · refine ⟨⟨b1.val ^^^ b2.val, hb3_lt⟩, b1, hb3_pos, by dsimp only; omega, by dsimp only; rw [hx2]; omega, ?_, ?_⟩
      · intro na nb quads; dsimp only; rw [sig4Nat_comm, q6Nat_xor, sig4Nat_xor_right]
      · intro v; dsimp only; rw [hx2]; tauto

private theorem natOfMask_zero_6 (d : ℕ) : natOfMask (0 : Fin d → ZMod 2) = 0 := by simp [natOfMask]

private theorem natOfMask_single3 (p : Fin 3) :
    natOfMask (Pi.single (M := fun _ => ZMod 2) p 1) = 1 <<< p.val := by
  unfold natOfMask; rw [Finset.sum_eq_single p]
  · simp [Nat.one_shiftLeft]
  · intro r _ hr; simp [Pi.single_eq_of_ne hr]
  · intro hm; exact absurd (Finset.mem_univ p) hm

private theorem xor_span2_trans {u₁ u₂ v₁ v₂ w : ℕ} (hv : v₁ ≠ v₂)
    (h1 : v₁ = u₁ ∨ v₁ = u₂ ∨ v₁ = u₁ ^^^ u₂)
    (h2 : v₂ = u₁ ∨ v₂ = u₂ ∨ v₂ = u₁ ^^^ u₂)
    (hw : w = v₁ ∨ w = v₂ ∨ w = v₁ ^^^ v₂) :
    w = u₁ ∨ w = u₂ ∨ w = u₁ ^^^ u₂ := by
  have hx1 : (u₁ ^^^ u₂) ^^^ u₁ = u₂ := by
    apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]
    cases u₁.testBit t <;> cases u₂.testBit t <;> decide
  have hx2 : (u₁ ^^^ u₂) ^^^ u₂ = u₁ := by
    apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]
    cases u₁.testBit t <;> cases u₂.testBit t <;> decide
  have hx3 : u₁ ^^^ (u₁ ^^^ u₂) = u₂ := by rw [Nat.xor_comm, hx1]
  have hx4 : u₂ ^^^ (u₁ ^^^ u₂) = u₁ := by rw [Nat.xor_comm, hx2]
  rcases hw with rfl | rfl | rfl
  · exact h1
  · exact h2
  · rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
    · exact absurd h.symm hv
    · right; right; rw [h]
    · right; left; rw [h, hx3]
    · right; right; rw [h, Nat.xor_comm]
    · exact absurd h.symm hv
    · left; rw [h, hx4]
    · right; left; rw [h, hx1]
    · left; rw [h, hx2]
    · exact absurd h.symm hv

private theorem xor_span2_symm {u₁ u₂ v₁ v₂ : ℕ} (hv : v₁ ≠ v₂)
    (h1 : v₁ = u₁ ∨ v₁ = u₂ ∨ v₁ = u₁ ^^^ u₂)
    (h2 : v₂ = u₁ ∨ v₂ = u₂ ∨ v₂ = u₁ ^^^ u₂) :
    (u₁ = v₁ ∨ u₁ = v₂ ∨ u₁ = v₁ ^^^ v₂) ∧ (u₂ = v₁ ∨ u₂ = v₂ ∨ u₂ = v₁ ^^^ v₂) := by
  have hx1 : (u₁ ^^^ u₂) ^^^ u₁ = u₂ := by
    apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]
    cases u₁.testBit t <;> cases u₂.testBit t <;> decide
  have hx2 : (u₁ ^^^ u₂) ^^^ u₂ = u₁ := by
    apply Nat.eq_of_testBit_eq; intro t; simp only [Nat.testBit_xor]
    cases u₁.testBit t <;> cases u₂.testBit t <;> decide
  have hx3 : u₁ ^^^ (u₁ ^^^ u₂) = u₂ := by rw [Nat.xor_comm, hx1]
  have hx4 : u₂ ^^^ (u₁ ^^^ u₂) = u₁ := by rw [Nat.xor_comm, hx2]
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
  · exact absurd rfl hv
  · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨Or.inl rfl, Or.inr (Or.inr hx3.symm)⟩
  · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
  · exact absurd rfl hv
  · exact ⟨Or.inr (Or.inr hx4.symm), Or.inl rfl⟩
  · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr hx1.symm)⟩
  · exact ⟨Or.inr (Or.inr hx2.symm), Or.inr (Or.inl rfl)⟩
  · exact absurd rfl hv

private theorem build_hTypeL_deg4 {na nb : ℕ}
    (quads : List (ℕ × ℕ × ℕ × ℕ))
    (hvalid : quads.all (fun q => decide (q.1 < na ∧ q.2.1 < na ∧ q.1 ≠ q.2.1 ∧
      q.2.2.1 < nb ∧ q.2.2.2 < nb ∧ q.2.2.1 ≠ q.2.2.2)) = true)
    (hQstar_eq : ∀ a : Fin 8, maskOfNat (na + nb - 1) (qStarNat na nb a.val) = qStarMask na nb (maskOfNat 3 a.val))
    (hQstar_lt : ∀ a : Fin 8, qStarNat na nb a.val < 2 ^ (na + nb - 1))
    (hQ6_eq : ∀ ab : Fin 64, maskOfNat (na + nb - 1) (q6Nat na nb ab.val) =
      q6Mask na nb (maskOfNat 3 (ab.val % 8)) (maskOfNat 3 (ab.val / 8)))
    (hQ6_lt : ∀ ab : Fin 64, q6Nat na nb ab.val < 2 ^ (na + nb - 1))
    (hL_zero : ∀ b1 b2 : Fin 64, b1.val < b2.val →
      sig4Nat quads (q6Nat na nb b1.val) (q6Nat na nb b2.val) = 0 →
      b1.val = 0 ∨ ∃ p : Fin 3,
        (1 <<< p.val = b1.val ∨ 1 <<< p.val = b2.val ∨ 1 <<< p.val = b1.val ^^^ b2.val) ∧
        (8 * (1 <<< p.val) = b1.val ∨ 8 * (1 <<< p.val) = b2.val ∨ 8 * (1 <<< p.val) = b1.val ^^^ b2.val))
    (hL_plane : ∀ a1 a2 : Fin 8, 0 < a1.val → 0 < a2.val → a1.val ≠ a2.val →
      ∃ k : Fin 7,
        sig4Nat quads (qStarNat na nb a1.val) (qStarNat na nb a2.val) =
          sig4Nat quads (qStarNat na nb (qStarPlane1 k)) (qStarNat na nb (qStarPlane2 k)) ∧
        sig4Nat quads (qStarNat na nb (qStarPlane1 k)) (qStarNat na nb (qStarPlane2 k)) ≠ 0 ∧
        (qStarPlane1 k = a1.val ∨ qStarPlane1 k = a2.val ∨ qStarPlane1 k = a1.val ^^^ a2.val) ∧
        (qStarPlane2 k = a1.val ∨ qStarPlane2 k = a2.val ∨ qStarPlane2 k = a1.val ^^^ a2.val))
    (hL_nz : ∀ b1 b2 : Fin 64, 0 < b1.val → b1.val < b2.val →
      let s := sig4Nat quads (q6Nat na nb b1.val) (q6Nat na nb b2.val)
      ∀ k : Fin 7, s = sig4Nat quads (qStarNat na nb (qStarPlane1 k)) (qStarNat na nb (qStarPlane2 k)) →
        ((qStarPlane1 k = b1.val ∨ qStarPlane1 k = b2.val ∨ qStarPlane1 k = b1.val ^^^ b2.val) ∧
         (qStarPlane2 k = b1.val ∨ qStarPlane2 k = b2.val ∨ qStarPlane2 k = b1.val ^^^ b2.val)) ∨
        ∃ p : Fin 3, ∃ x : Fin 8,
          x.val ≠ 1 <<< p.val ∧
          (1 <<< p.val = qStarPlane1 k ∨ 1 <<< p.val = qStarPlane2 k ∨ 1 <<< p.val = qStarPlane1 k ^^^ qStarPlane2 k) ∧
          (x.val = qStarPlane1 k ∨ x.val = qStarPlane2 k ∨ x.val = qStarPlane1 k ^^^ qStarPlane2 k) ∧
          (1 <<< p.val = b1.val ∨ 1 <<< p.val = b2.val ∨ 1 <<< p.val = b1.val ^^^ b2.val) ∧
          ((x.val + 8 * (1 <<< p.val)) = b1.val ∨ (x.val + 8 * (1 <<< p.val)) = b2.val ∨
           (x.val + 8 * (1 <<< p.val)) = b1.val ^^^ b2.val)) :
    ∀ (α₁ α₂ γ₁ δ₁ γ₂ δ₂ : Fin 3 → ZMod 2),
      (α₁ = 0 ∨ (α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ α₁ ≠ α₂)) →
      ((γ₁ = 0 ∧ δ₁ = 0) ∨ ((γ₁, δ₁) ≠ (0, 0) ∧ (γ₂, δ₂) ≠ (0, 0) ∧ (γ₁, δ₁) ≠ (γ₂, δ₂))) →
      (∀ (i₁ i₂ : Fin na) (j₁ j₂ : Fin nb), i₁ ≠ i₂ → j₁ ≠ j₂ →
        hankelEntry na nb (qStarMask na nb α₁) i₁ j₁ * hankelEntry na nb (qStarMask na nb α₂) i₂ j₂ +
        hankelEntry na nb (qStarMask na nb α₁) i₁ j₂ * hankelEntry na nb (qStarMask na nb α₂) i₂ j₁ +
        hankelEntry na nb (qStarMask na nb α₁) i₂ j₁ * hankelEntry na nb (qStarMask na nb α₂) i₁ j₂ +
        hankelEntry na nb (qStarMask na nb α₁) i₂ j₂ * hankelEntry na nb (qStarMask na nb α₂) i₁ j₁ =
        hankelEntry na nb (q6Mask na nb γ₁ δ₁) i₁ j₁ * hankelEntry na nb (q6Mask na nb γ₂ δ₂) i₂ j₂ +
        hankelEntry na nb (q6Mask na nb γ₁ δ₁) i₁ j₂ * hankelEntry na nb (q6Mask na nb γ₂ δ₂) i₂ j₁ +
        hankelEntry na nb (q6Mask na nb γ₁ δ₁) i₂ j₁ * hankelEntry na nb (q6Mask na nb γ₂ δ₂) i₁ j₂ +
        hankelEntry na nb (q6Mask na nb γ₁ δ₁) i₂ j₂ * hankelEntry na nb (q6Mask na nb γ₂ δ₂) i₁ j₁) →
      TypeLMatched α₁ α₂ γ₁ δ₁ γ₂ δ₂ := by
  intro α₁ α₂ γ₁ δ₁ γ₂ δ₂ hα hγ hdeg4
  have hsig := sig4Nat_eq_of_all_deg4_eq quads hvalid (qStarMask na nb α₁) (qStarMask na nb α₂)
    (q6Mask na nb γ₁ δ₁) (q6Mask na nb γ₂ δ₂) hdeg4
  have hqs : ∀ α : Fin 3 → ZMod 2, natOfMask (qStarMask na nb α) = qStarNat na nb (natOfMask α) := by
    intro α; let a : Fin 8 := ⟨natOfMask α, natOfMask_lt_6 α⟩
    have h1 := hQstar_eq a
    rw [show maskOfNat 3 a.val = α from maskOfNat_natOfMask_6 α] at h1
    rw [← h1, natOfMask_eq_of_lt_6 (hQstar_lt a)]
  have hq6 : ∀ γ δ : Fin 3 → ZMod 2,
      natOfMask (q6Mask na nb γ δ) = q6Nat na nb (natOfMask γ + 8 * natOfMask δ) := by
    intro γ δ
    have hg : natOfMask γ < 8 := natOfMask_lt_6 γ; have hd : natOfMask δ < 8 := natOfMask_lt_6 δ
    let ab : Fin 64 := ⟨natOfMask γ + 8 * natOfMask δ, by omega⟩
    have h1 := hQ6_eq ab
    have hmod : ab.val % 8 = natOfMask γ := by simp [ab, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg]
    have hdiv : ab.val / 8 = natOfMask δ := by
      simp [ab, Nat.add_mul_div_left _ _ (by decide : 0 < 8), Nat.div_eq_of_lt hg]
    rw [hmod, hdiv, maskOfNat_natOfMask_6 γ, maskOfNat_natOfMask_6 δ] at h1
    rw [← h1, natOfMask_eq_of_lt_6 (hQ6_lt ab)]
  rw [hqs α₁, hqs α₂, hq6 γ₁ δ₁, hq6 γ₂ δ₂] at hsig
  let na1 : Fin 8 := ⟨natOfMask α₁, natOfMask_lt_6 α₁⟩
  let na2 : Fin 8 := ⟨natOfMask α₂, natOfMask_lt_6 α₂⟩
  let nb1 : Fin 64 := ⟨natOfMask γ₁ + 8 * natOfMask δ₁, by have := natOfMask_lt_6 γ₁; have := natOfMask_lt_6 δ₁; omega⟩
  let nb2 : Fin 64 := ⟨natOfMask γ₂ + 8 * natOfMask δ₂, by have := natOfMask_lt_6 γ₂; have := natOfMask_lt_6 δ₂; omega⟩
  have hLiftB : ∀ (g d : Fin 3 → ZMod 2),
      ((natOfMask g + 8 * natOfMask d) = nb1.val ∨
       (natOfMask g + 8 * natOfMask d) = nb2.val ∨
       (natOfMask g + 8 * natOfMask d) = nb1.val ^^^ nb2.val) →
      ((g, d) = (γ₁, δ₁) ∨ (g, d) = (γ₂, δ₂) ∨ (g, d) = (γ₁ + γ₂, δ₁ + δ₂)) := by
    intro g d hor; rcases hor with h | h | h
    · left; exact q6_pair_eq_iff.mp h
    · right; left; exact q6_pair_eq_iff.mp h
    · right; right; rw [← q6_pair_xor] at h; exact q6_pair_eq_iff.mp h
  have hLiftB_swap : ∀ (g d : Fin 3 → ZMod 2),
      ((natOfMask g + 8 * natOfMask d) = nb2.val ∨
       (natOfMask g + 8 * natOfMask d) = nb1.val ∨
       (natOfMask g + 8 * natOfMask d) = nb2.val ^^^ nb1.val) →
      ((g, d) = (γ₁, δ₁) ∨ (g, d) = (γ₂, δ₂) ∨ (g, d) = (γ₁ + γ₂, δ₁ + δ₂)) := by
    intro g d hor; apply hLiftB g d; rw [Nat.xor_comm nb2.val nb1.val] at hor; tauto
  have hLiftA : ∀ (a : Fin 3 → ZMod 2),
      (natOfMask a = na1.val ∨ natOfMask a = na2.val ∨ natOfMask a = na1.val ^^^ na2.val) →
      (a = α₁ ∨ a = α₂ ∨ a = α₁ + α₂) := by
    intro a hor; rcases hor with h | h | h
    · left; exact natOfMask_inj_6 h
    · right; left; exact natOfMask_inj_6 h
    · right; right; rw [← natOfMask_xor_6] at h; exact natOfMask_inj_6 h
  rcases hα with rfl | ⟨ha1, ha2, ha12⟩
  · have hzero : sig4Nat quads (q6Nat na nb nb1.val) (q6Nat na nb nb2.val) = 0 := by
      have h0 : qStarNat na nb (natOfMask (0 : Fin 3 → ZMod 2)) = 0 := by simp [natOfMask, qStarNat]
      rw [h0, sig4Nat_zero_left] at hsig; exact hsig.symm
    rcases hγ with ⟨rfl, rfl⟩ | ⟨hg1, hg2, hg12⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · have hnb1_pos : 0 < nb1.val := by
        by_contra h0; apply hg1
        have heq0 : natOfMask γ₁ + 8 * natOfMask δ₁ = 0 := by dsimp only [nb1] at h0; omega
        exact Prod.ext ((natOfMask_eq_zero_iff_6 γ₁).mp (by omega)) ((natOfMask_eq_zero_iff_6 δ₁).mp (by omega))
      have hnb_ne : nb1.val ≠ nb2.val := fun h => hg12 (q6_pair_eq_iff.mp h)
      right; left; refine ⟨rfl, ?_⟩
      by_cases hlt : nb1.val < nb2.val
      · rcases hL_zero nb1 nb2 hlt hzero with h0 | ⟨p, hpC, hpCp⟩
        · omega
        · refine ⟨p, ?_, ?_⟩
          · apply hLiftB (Pi.single p 1) 0; rw [natOfMask_single3, natOfMask_zero_6]; simpa using hpC
          · apply hLiftB 0 (Pi.single p 1); rw [natOfMask_single3, natOfMask_zero_6]; simpa using hpCp
      · have hgt : nb2.val < nb1.val := by omega
        rw [sig4Nat_comm] at hzero
        rcases hL_zero nb2 nb1 hgt hzero with h0 | ⟨p, hpC, hpCp⟩
        · exfalso; apply hg2
          have heq0 : natOfMask γ₂ + 8 * natOfMask δ₂ = 0 := by dsimp only [nb2] at h0; exact h0
          exact Prod.ext ((natOfMask_eq_zero_iff_6 γ₂).mp (by omega)) ((natOfMask_eq_zero_iff_6 δ₂).mp (by omega))
        · refine ⟨p, ?_, ?_⟩
          · apply hLiftB_swap (Pi.single p 1) 0; rw [natOfMask_single3, natOfMask_zero_6]; simpa using hpC
          · apply hLiftB_swap 0 (Pi.single p 1); rw [natOfMask_single3, natOfMask_zero_6]; simpa using hpCp
  · have hna1_pos : 0 < na1.val := by have : na1.val ≠ 0 := fun h => ha1 ((natOfMask_eq_zero_iff_6 α₁).mp h); omega
    have hna2_pos : 0 < na2.val := by have : na2.val ≠ 0 := fun h => ha2 ((natOfMask_eq_zero_iff_6 α₂).mp h); omega
    have hna_ne : na1.val ≠ na2.val := fun h => ha12 (natOfMask_inj_6 h)
    obtain ⟨k, hksig, hknz, hkp1, hkp2⟩ := hL_plane na1 na2 hna1_pos hna2_pos hna_ne
    have hsig_k : sig4Nat quads (q6Nat na nb nb1.val) (q6Nat na nb nb2.val) =
        sig4Nat quads (qStarNat na nb (qStarPlane1 k)) (qStarNat na nb (qStarPlane2 k)) := by rw [← hsig, hksig]
    rcases hγ with ⟨rfl, rfl⟩ | ⟨hg1, hg2, hg12⟩
    · exfalso
      have hnb0 : nb1.val = 0 := by simp [nb1, natOfMask]
      have hq60 : q6Nat na nb 0 = 0 := by simp [q6Nat, qStarNat, qCpNat]
      rw [hnb0, hq60, sig4Nat_zero_left] at hsig_k; exact hknz hsig_k.symm
    · have hnb1_pos : 0 < nb1.val := by
        by_contra h0; apply hg1
        have heq0 : natOfMask γ₁ + 8 * natOfMask δ₁ = 0 := by dsimp only [nb1] at h0; omega
        exact Prod.ext ((natOfMask_eq_zero_iff_6 γ₁).mp (by omega)) ((natOfMask_eq_zero_iff_6 δ₁).mp (by omega))
      have hnb2_pos : 0 < nb2.val := by
        by_contra h0; apply hg2
        have heq0 : natOfMask γ₂ + 8 * natOfMask δ₂ = 0 := by dsimp only [nb2] at h0; omega
        exact Prod.ext ((natOfMask_eq_zero_iff_6 γ₂).mp (by omega)) ((natOfMask_eq_zero_iff_6 δ₂).mp (by omega))
      have hnb_ne : nb1.val ≠ nb2.val := fun h => hg12 (q6_pair_eq_iff.mp h)
      have hFinish : ∀ (u1 u2 : Fin 64), 0 < u1.val → u1.val < u2.val →
          sig4Nat quads (q6Nat na nb u1.val) (q6Nat na nb u2.val) =
            sig4Nat quads (qStarNat na nb (qStarPlane1 k)) (qStarNat na nb (qStarPlane2 k)) →
          (∀ g d : Fin 3 → ZMod 2,
            (natOfMask g + 8 * natOfMask d = u1.val ∨ natOfMask g + 8 * natOfMask d = u2.val ∨
              natOfMask g + 8 * natOfMask d = u1.val ^^^ u2.val) →
            ((g, d) = (γ₁, δ₁) ∨ (g, d) = (γ₂, δ₂) ∨ (g, d) = (γ₁ + γ₂, δ₁ + δ₂))) →
          TypeLMatched α₁ α₂ γ₁ δ₁ γ₂ δ₂ := by
        intro u1 u2 hu1 hlt husig hLiftU
        have hp_ne : qStarPlane1 k ≠ qStarPlane2 k := by fin_cases k <;> decide
        rcases hL_nz u1 u2 hu1 hlt k husig with ⟨hp1B, hp2B⟩ | ⟨p, x, hx_ne, hp_inP, hx_inP, hp_inU, hxp_inU⟩
        · have hsym := xor_span2_symm hp_ne hkp1 hkp2
          right; right; left; refine ⟨ha1, ha2, ha12, ?_, ?_⟩
          · apply hLiftU α₁ 0; rw [natOfMask_zero_6, mul_zero, add_zero]
            exact xor_span2_trans hp_ne hp1B hp2B hsym.1
          · apply hLiftU α₂ 0; rw [natOfMask_zero_6, mul_zero, add_zero]
            exact xor_span2_trans hp_ne hp1B hp2B hsym.2
        · have hxlt : x.val < 2 ^ 3 := x.isLt
          right; right; right
          refine ⟨ha1, ha2, ha12, p, maskOfNat 3 x.val, ?_, ?_, ?_, ?_, ?_⟩
          · intro heq; apply hx_ne
            have h1 := congrArg natOfMask heq; rw [natOfMask_eq_of_lt_6 hxlt, natOfMask_single3] at h1; exact h1
          · apply hLiftA (Pi.single p 1); rw [natOfMask_single3]; exact xor_span2_trans hp_ne hkp1 hkp2 hp_inP
          · apply hLiftA (maskOfNat 3 x.val); rw [natOfMask_eq_of_lt_6 hxlt]; exact xor_span2_trans hp_ne hkp1 hkp2 hx_inP
          · apply hLiftU (Pi.single p 1) 0; rw [natOfMask_single3, natOfMask_zero_6]; simpa using hp_inU
          · apply hLiftU (maskOfNat 3 x.val) (Pi.single p 1); rw [natOfMask_eq_of_lt_6 hxlt, natOfMask_single3]; exact hxp_inU
      by_cases hlt : nb1.val < nb2.val
      · exact hFinish nb1 nb2 hnb1_pos hlt hsig_k hLiftB
      · have hgt : nb2.val < nb1.val := by omega
        rw [sig4Nat_comm] at hsig_k; exact hFinish nb2 nb1 hnb2_pos hgt hsig_k hLiftB_swap

private def deg4CodeRowMask (q code : ℕ) : ℕ :=
  let i1 := code &&& 7
  let i2 := (code >>> 3) &&& 7
  let j1 := (code >>> 6) &&& 7
  let j2 := (code >>> 9) &&& 7
  let m0 := if q.testBit (i2 + j2) then 1 <<< (i1 + j1) else 0
  let m1 := if q.testBit (i2 + j1) then 1 <<< (i1 + j2) else 0
  let m2 := if q.testBit (i1 + j2) then 1 <<< (i2 + j1) else 0
  let m3 := if q.testBit (i1 + j1) then 1 <<< (i2 + j2) else 0
  m0 ^^^ m1 ^^^ m2 ^^^ m3

private def checkTypeFEntry (na nb q target : ℕ) (codes : List ℕ) : Bool :=
  codes.all (fun c =>
    let i1 := c &&& 7; let i2 := (c >>> 3) &&& 7
    let j1 := (c >>> 6) &&& 7; let j2 := (c >>> 9) &&& 7
    decide (i1 < na ∧ i2 < na ∧ i1 ≠ i2 ∧ j1 < nb ∧ j2 < nb ∧ j1 ≠ j2)) &&
  (codes.foldl (fun acc c => acc ^^^ deg4CodeRowMask q c) 0 == target)

private theorem deg4_elim_typeF {na nb : ℕ}
    (m q : Fin (na + nb - 1) → ZMod 2) (target : ℕ) (codes : List ℕ)
    (hchk : checkTypeFEntry na nb (natOfMask q) target codes = true)
    (hdot : (∑ r : Fin (na + nb - 1), boolToZ2 (target.testBit r.val) * m r) ≠ 0) :
    ∃ (i₁ i₂ : Fin na) (j₁ j₂ : Fin nb), i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
      hankelEntry na nb m i₁ j₁ * hankelEntry na nb q i₂ j₂ +
      hankelEntry na nb m i₁ j₂ * hankelEntry na nb q i₂ j₁ +
      hankelEntry na nb m i₂ j₁ * hankelEntry na nb q i₁ j₂ +
      hankelEntry na nb m i₂ j₂ * hankelEntry na nb q i₁ j₁ ≠ 0 := by
  have hsingle_term : ∀ (a b : ℕ) (ha : a < na + nb - 1) (hb : b < na + nb - 1),
      (∑ r : Fin (na + nb - 1),
        boolToZ2 ((if (natOfMask q).testBit b then 1 <<< a else 0).testBit r.val) * m r) =
      m ⟨a, ha⟩ * q ⟨b, hb⟩ := by
    intro a b ha hb; rw [testBit_natOfMask_6 q ⟨b, hb⟩]
    rcases z2_eq_0_or_1 (q ⟨b, hb⟩) with hq | hq
    · simp [hq, boolToZ2]
    · simp only [hq, decide_true, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single ⟨a, ha⟩]
      · rw [testBit_one_shiftLeft_6]; simp [boolToZ2]
      · intro r _ hr; have hne : a ≠ r.val := fun h => hr (Fin.ext h.symm)
        rw [testBit_one_shiftLeft_6]; simp [hne, boolToZ2]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  have hcode : ∀ c : ℕ,
      let i1 := c &&& 7; let i2 := (c >>> 3) &&& 7
      let j1 := (c >>> 6) &&& 7; let j2 := (c >>> 9) &&& 7
      (hi1 : i1 < na) → (hi2 : i2 < na) → (hj1 : j1 < nb) → (hj2 : j2 < nb) →
      (∑ r : Fin (na + nb - 1), boolToZ2 ((deg4CodeRowMask (natOfMask q) c).testBit r.val) * m r) =
        hankelEntry na nb m ⟨i1, hi1⟩ ⟨j1, hj1⟩ * hankelEntry na nb q ⟨i2, hi2⟩ ⟨j2, hj2⟩ +
        hankelEntry na nb m ⟨i1, hi1⟩ ⟨j2, hj2⟩ * hankelEntry na nb q ⟨i2, hi2⟩ ⟨j1, hj1⟩ +
        hankelEntry na nb m ⟨i2, hi2⟩ ⟨j1, hj1⟩ * hankelEntry na nb q ⟨i1, hi1⟩ ⟨j2, hj2⟩ +
        hankelEntry na nb m ⟨i2, hi2⟩ ⟨j2, hj2⟩ * hankelEntry na nb q ⟨i1, hi1⟩ ⟨j1, hj1⟩ := by
    intro c i1 i2 j1 j2 hi1 hi2 hj1 hj2; unfold deg4CodeRowMask
    simp only [Nat.testBit_xor, boolToZ2_xor, add_mul, Finset.sum_add_distrib]
    rw [hsingle_term (i1 + j1) (i2 + j2) (by omega) (by omega),
        hsingle_term (i1 + j2) (i2 + j1) (by omega) (by omega),
        hsingle_term (i2 + j1) (i1 + j2) (by omega) (by omega),
        hsingle_term (i2 + j2) (i1 + j1) (by omega) (by omega)]; rfl
  by_contra hnone; push Not at hnone
  unfold checkTypeFEntry at hchk; rw [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨hall, hfold_eq⟩
  have hind : ∀ (l : List ℕ) (init : ℕ),
      (∀ c ∈ l, let i1 := c &&& 7; let i2 := (c >>> 3) &&& 7
        let j1 := (c >>> 6) &&& 7; let j2 := (c >>> 9) &&& 7
        i1 < na ∧ i2 < na ∧ i1 ≠ i2 ∧ j1 < nb ∧ j2 < nb ∧ j1 ≠ j2) →
      (∑ r : Fin (na + nb - 1),
        boolToZ2 ((l.foldl (fun acc c => acc ^^^ deg4CodeRowMask (natOfMask q) c) init).testBit r.val) * m r) =
      (∑ r : Fin (na + nb - 1), boolToZ2 (init.testBit r.val) * m r) := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons c cs ih =>
        intro init hmem
        rw [List.foldl_cons, ih _ (fun x hx => hmem x (by simp [hx]))]
        have ⟨hi1, hi2, hine, hj1, hj2, hjne⟩ := hmem c (by simp)
        simp_rw [Nat.testBit_xor, boolToZ2_xor, add_mul, Finset.sum_add_distrib]
        rw [hcode c hi1 hi2 hj1 hj2, hnone ⟨_, hi1⟩ ⟨_, hi2⟩ ⟨_, hj1⟩ ⟨_, hj2⟩
          (fun h => hine (congrArg Fin.val h)) (fun h => hjne (congrArg Fin.val h)), add_zero]
  have hzero : (∑ r : Fin (na + nb - 1), boolToZ2 (target.testBit r.val) * m r) = 0 := by
    rw [← hfold_eq, hind codes 0 (fun c hc => of_decide_eq_true (List.all_eq_true.mp hall c hc))]
    simp [boolToZ2]
  exact hdot hzero

private theorem sum_testBit_two {d : ℕ} (i j : Fin d) (m : Fin d → ZMod 2) :
    (∑ r : Fin d, boolToZ2 (((1 <<< i.val) ^^^ (1 <<< j.val)).testBit r.val) * m r) = m i + m j := by
  simp_rw [Nat.testBit_xor, testBit_one_shiftLeft_6, boolToZ2_xor, add_mul, Finset.sum_add_distrib]
  have h1 : ∀ k : Fin d, (∑ r : Fin d, boolToZ2 (decide (k.val = r.val)) * m r) = m k := fun k => by
    rw [Finset.sum_eq_single k]
    · simp [boolToZ2]
    · intro r _ hr; have hne : k.val ≠ r.val := fun h => hr (Fin.ext h.symm); simp [hne, boolToZ2]
    · intro hm; exact absurd (Finset.mem_univ k) hm
  rw [h1 i, h1 j]

/-! ## Section 2: Unconditional `MC(Mul₅,₆) ≥ 12` (`polyMulF2_56_mc_ge_12`) -/

private def mul56Minors2 : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 1), (1, 2)), ((0, 1), (3, 4)), ((0, 2), (1, 3)), ((1, 2), (4, 5)), ((0, 4), (1, 5)), ((2, 4), (3, 5)), ((3, 4), (4, 5)), ((0, 1), (0, 1))]

private def mul56Minors3 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
  [((0, 1, 2), (0, 1, 2)), ((0, 1, 2), (3, 4, 5)), ((2, 3, 4), (3, 4, 5)), ((0, 2, 4), (0, 2, 4)), ((0, 1, 3), (0, 2, 3)), ((1, 2, 3), (3, 4, 5)), ((0, 3, 4), (0, 4, 5)), ((0, 1, 4), (0, 1, 5)), ((0, 1, 2), (0, 2, 3)), ((0, 1, 3), (0, 1, 5))]

private def mul56TypeFWit : Array (Array (List ℕ)) := #[
  #[
    [], [520,1544], [2720,2848], [520,1544], [1032,1544], [1032,2056], [1032,1544], [1032,2056],
    [1032,2056], [1032,1544], [1032,2056], [1032,1544], [520,1096,1544], [520,1032,2120], [520,1096,1544], [520,1032,2120],
    [2712,2840], [520,1544], [2712,2840], [520,1544], [1032,1544], [1032,2056], [1032,1544], [1032,2056],
    [1032,2056], [1032,1544], [1032,2056], [1032,1544], [520,1096,1544], [520,1032,2120], [520,1096,1544], [520,1032,2120],
    [1032,2056], [520,1096,1544], [1032,2056], [520,1096,1544], [520,1544], [2120], [520,1544], [2120],
    [2184], [520,1096,1544], [2184], [520,1096,1544], [520,1096,1544], [1032,2056], [520,1096,1544], [1032,2056],
    [1032,2056], [520,1096,1544], [1032,2056], [520,1096,1544], [520,1544], [2120], [520,1544], [2120],
    [2184], [520,1096,1544], [2184], [520,1096,1544], [520,1096,1544], [1032,2056], [520,1096,1544], [1032,2056]
  ],
  #[
    [], [1032,2056], [2784,2849], [1032,2056], [1544,2056], [1544,2568], [1544,2056], [1544,2568],
    [1544,2568], [1544,2056], [1544,2568], [1544,2056], [1032,2056], [1608,2632], [1032,2056], [1608,2632],
    [2776,2848], [1032,2056], [2776,2840,2848], [1032,2056], [1544,2056], [1544,2568], [1544,2056], [1544,2568],
    [1544,2568], [1544,2056], [1544,2568], [1544,2056], [1032,2056], [1608,2632], [1032,2056], [1608,2632],
    [1544,2568], [520,1032,1096,1544,2056], [1544,2568], [520,1032,1096,1544,2056], [1032,2056], [1608,2632], [1032,2056], [1608,2632],
    [2696], [1032,2056], [2696], [1032,2056], [520,1032,1096,1544,2056], [1544,2568], [520,1032,1096,1544,2056], [1544,2568],
    [1544,2568], [520,1032,1096,1544,2056], [1544,2568], [520,1032,1096,1544,2056], [1032,2056], [1608,2632], [1032,2056], [1608,2632],
    [2696], [1032,2056], [2696], [1032,2056], [520,1032,1096,1544,2056], [1544,2568], [520,1032,1096,1544,2056], [1544,2568]
  ],
  #[
    [], [520,2568], [2720,2850], [520,2568], [1032,1544,2056,2568], [520,2568,2632], [1032,1544,2056,2568], [520,2568,2632],
    [1032,2632], [1032,1544,2056,2568], [1032,2632], [1032,1544,2056,2568], [520,1096,2568], [1608,2632,2696], [520,1096,2568], [1608,2632,2696],
    [2712,2849], [520,2568], [2712,2840,2848,2849], [520,2568], [1032,1544,2056,2568], [520,2568,2632], [1032,1544,2056,2568], [520,2568,2632],
    [1032,2632], [1032,1544,2056,2568], [1032,2632], [1032,1544,2056,2568], [520,1096,2568], [1608,2632,2696], [520,1096,2568], [1608,2632,2696],
    [2632], [1032,1544,2056,2568], [2632], [1032,1544,2056,2568], [520,2568], [2696], [520,2568], [2696],
    [2184,2760], [520,1096,2568], [2184,2760], [520,1096,2568], [1032,1544,2056,2568], [520,1032,2568,2632], [1032,1544,2056,2568], [520,1032,2568,2632],
    [2632], [1032,1544,2056,2568], [2632], [1032,1544,2056,2568], [520,2568], [2696], [520,2568], [2696],
    [2184,2760], [520,1096,2568], [2184,2760], [520,1096,2568], [1032,1544,2056,2568], [520,1032,2568,2632], [1032,1544,2056,2568], [520,1032,2568,2632]
  ],
  #[
    [], [1032,2576], [2784,2851], [1032,2576], [520,1544,2056,2576], [520,2568,2640], [520,1544,2056,2576], [520,2568,2640],
    [1544,2640], [520,1032,2576], [1544,2640], [520,1032,2576], [520,1032,2056,2576], [520,1032,1608,2120,2632,2704], [520,1032,2056,2576], [520,1032,1608,2120,2632,2704],
    [2776,2850], [1032,2576], [2776,2840,2848,2849,2850], [1032,2576], [520,1544,2056,2576], [520,2568,2640], [520,1544,2056,2576], [520,2568,2640],
    [1544,2640], [520,1032,2576], [1544,2640], [520,1032,2576], [520,1032,2056,2576], [520,1032,1608,2120,2632,2704], [520,1032,2056,2576], [520,1032,1608,2120,2632,2704],
    [2568,2640], [1032,2576], [2568,2640], [1032,2576], [1032,2056,2576], [1608,2632,2704], [1032,2056,2576], [1608,2632,2704],
    [2768], [520,1032,2576], [2768], [520,1032,2576], [520,1032,1096,1544,2056,2576], [520,1544,2640], [520,1032,1096,1544,2056,2576], [520,1544,2640],
    [2568,2640], [1032,2576], [2568,2640], [1032,2576], [1032,2056,2576], [1608,2632,2704], [1032,2056,2576], [1608,2632,2704],
    [2768], [520,1032,2576], [2768], [520,1032,2576], [520,1032,1096,1544,2056,2576], [520,1544,2640], [520,1032,1096,1544,2056,2576], [520,1544,2640]
  ]
]

private def mul56QuadsL : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 3, 1, 5), (0, 1, 0, 1), (0, 1, 0, 2), (0, 3, 0, 5), (0, 4, 0, 5), (0, 4, 1, 5), (0, 4, 2, 5), (1, 4, 4, 5), (0, 1, 0, 3), (0, 1, 1, 3), (0, 3, 3, 5)]

private def mul56Deg3A (pm : Fin 8) : List (ℕ × List (ℕ × ℕ × ℕ)) :=
  match pm.val with
  | 0 => [(2, [(0, 1, 0), (0, 1, 1)]), (4, [(0, 2, 0), (0, 2, 1)]), (8, [(0, 3, 0), (0, 3, 1)]), (16, [(0, 4, 0), (0, 4, 1)]), (32, [(0, 4, 1), (0, 4, 5)]), (64, [(0, 1, 1), (0, 4, 1), (1, 4, 5)]), (128, [(0, 2, 1), (0, 4, 1), (2, 4, 5)]), (256, [(0, 3, 1), (0, 4, 1), (3, 4, 5)]), (3072, [(0, 1, 1)]), (5120, [(0, 2, 1)]), (9216, [(0, 3, 1)]), (17408, [(0, 4, 1)])]
  | 1 => [(65536, [(0, 1, 1), (0, 1, 2)]), (131072, [(0, 2, 1), (0, 2, 2)]), (262144, [(0, 3, 1), (0, 3, 2)]), (524288, [(0, 4, 1), (0, 4, 2)])]
  | 2 => [(32768, [(0, 3, 1), (0, 3, 5)]), (65536, [(0, 1, 1), (0, 3, 1), (1, 3, 5)]), (131072, [(0, 2, 1), (0, 3, 1), (2, 3, 5)]), (262144, [(0, 3, 1), (0, 4, 1), (3, 4, 4)])]
  | 3 => [(32768, [(0, 3, 2), (0, 3, 5)]), (65536, [(0, 1, 1), (0, 1, 2)]), (131072, [(0, 2, 1), (0, 2, 2)]), (262144, [(0, 3, 1), (0, 3, 2)]), (524288, [(0, 4, 1), (0, 4, 2)])]
  | 4 => [(98304, [(0, 1, 1), (0, 1, 2)]), (163840, [(0, 2, 1), (0, 2, 2)]), (294912, [(0, 3, 1), (0, 3, 2)]), (557056, [(0, 4, 1), (0, 4, 2)])]
  | 5 => [(32768, [(0, 1, 1), (0, 1, 2)]), (65536, [(0, 1, 1), (0, 1, 3)]), (131072, [(0, 2, 1), (0, 2, 3)]), (262144, [(0, 3, 1), (0, 3, 3)]), (524288, [(0, 4, 1), (0, 4, 3)])]
  | 6 => [(32768, [(0, 3, 1), (0, 3, 5)]), (65536, [(0, 1, 1), (0, 1, 2), (0, 3, 1), (0, 3, 5)]), (131072, [(0, 2, 1), (0, 2, 2), (0, 3, 1), (0, 3, 5)]), (262144, [(0, 3, 2), (0, 3, 5)]), (524288, [(0, 3, 1), (0, 3, 5), (0, 4, 1), (0, 4, 2)])]
  | _ => [(32768, [(0, 1, 1), (0, 1, 2)]), (65536, [(0, 1, 1), (0, 1, 3)]), (131072, [(0, 2, 1), (0, 2, 3)]), (262144, [(0, 3, 1), (0, 3, 3)]), (524288, [(0, 4, 1), (0, 4, 3)])]

private def mul56Deg3B (pm : Fin 8) : List (ℕ × List (ℕ × ℕ × ℕ)) :=
  match pm.val with
  | 0 => [(2, [(0, 0, 1), (1, 0, 1)]), (4, [(0, 0, 2), (0, 1, 2), (1, 0, 1)]), (8, [(0, 0, 3), (0, 1, 3), (1, 0, 1)]), (16, [(0, 0, 4), (0, 1, 4), (1, 0, 1)]), (32, [(0, 0, 5), (0, 1, 5), (1, 0, 1)]), (64, [(0, 1, 5), (1, 0, 1), (4, 0, 5)]), (128, [(0, 1, 5), (4, 1, 5)]), (256, [(0, 1, 2), (0, 1, 5), (4, 2, 5)]), (512, [(0, 1, 3), (0, 1, 5), (4, 3, 5)]), (1024, [(0, 1, 4), (0, 1, 5), (4, 4, 5)]), (12288, [(1, 0, 1)]), (20480, [(0, 1, 2), (1, 0, 1)]), (36864, [(0, 1, 3), (1, 0, 1)]), (69632, [(0, 1, 4), (1, 0, 1)]), (135168, [(0, 1, 5), (1, 0, 1)])]
  | 1 => [(524288, [(0, 1, 2), (1, 0, 1), (1, 0, 2)]), (1048576, [(0, 1, 2), (1, 1, 2)]), (2097152, [(0, 1, 3), (0, 2, 3), (1, 1, 2)]), (4194304, [(0, 1, 4), (0, 2, 4), (1, 1, 2)]), (8388608, [(0, 1, 5), (0, 2, 5), (1, 1, 2)])]
  | 2 => [(262144, [(0, 1, 5), (1, 0, 1), (3, 0, 5)]), (524288, [(0, 1, 5), (3, 1, 5)]), (1048576, [(0, 1, 2), (0, 1, 5), (3, 2, 5)]), (2097152, [(0, 1, 3), (0, 1, 5), (3, 3, 5)]), (4194304, [(0, 1, 4), (0, 1, 5), (3, 4, 5)])]
  | 3 => [(262144, [(0, 1, 2), (0, 2, 5), (1, 0, 2), (1, 1, 2), (3, 0, 5)]), (524288, [(0, 1, 2), (1, 0, 1), (1, 0, 2)]), (1048576, [(0, 1, 2), (1, 1, 2)]), (2097152, [(0, 1, 3), (0, 2, 3), (1, 1, 2)]), (4194304, [(0, 1, 4), (0, 2, 4), (1, 1, 2)]), (8388608, [(0, 1, 5), (0, 2, 5), (1, 1, 2)])]
  | 4 => [(786432, [(0, 1, 2), (1, 0, 1), (1, 0, 2)]), (1310720, [(1, 0, 1), (1, 0, 2), (1, 1, 2)]), (2359296, [(0, 1, 3), (0, 2, 3), (1, 0, 1), (1, 0, 2)]), (4456448, [(0, 1, 2), (0, 1, 4), (0, 2, 4), (1, 0, 1), (1, 0, 2), (1, 1, 2)]), (8650752, [(0, 1, 5), (0, 2, 5), (1, 0, 1), (1, 0, 2)])]
  | 5 => [(262144, [(0, 1, 2), (1, 0, 1), (1, 0, 2)]), (524288, [(0, 1, 3), (1, 0, 1), (1, 0, 3)]), (1048576, [(0, 1, 2), (0, 2, 3), (1, 0, 1), (1, 0, 3)]), (2097152, [(0, 1, 2), (1, 0, 1), (1, 0, 3), (1, 2, 3)]), (4194304, [(0, 1, 4), (0, 3, 4), (1, 0, 1), (1, 0, 3)]), (8388608, [(0, 1, 2), (0, 1, 3), (0, 1, 5), (0, 3, 5), (1, 0, 1), (1, 0, 3), (1, 2, 3)])]
  | 6 => [(262144, [(0, 1, 5), (1, 0, 1), (3, 0, 5)]), (524288, [(0, 1, 2), (0, 1, 5), (1, 0, 2), (3, 0, 5)]), (1048576, [(0, 1, 5), (1, 0, 2), (1, 1, 2), (3, 0, 5)]), (2097152, [(0, 1, 3), (0, 1, 5), (0, 2, 3), (1, 0, 2), (3, 0, 5)]), (4194304, [(0, 1, 2), (0, 1, 4), (0, 1, 5), (0, 2, 4), (1, 0, 2), (1, 1, 2), (3, 0, 5)]), (8388608, [(0, 2, 5), (1, 0, 2), (3, 0, 5)])]
  | _ => [(262144, [(0, 1, 2), (1, 0, 1), (1, 0, 2)]), (524288, [(0, 1, 3), (1, 0, 1), (1, 0, 3)]), (1048576, [(0, 1, 2), (0, 2, 3), (1, 0, 1), (1, 0, 3)]), (2097152, [(0, 1, 2), (1, 0, 1), (1, 0, 3), (1, 2, 3)]), (4194304, [(0, 1, 4), (0, 3, 4), (1, 0, 1), (1, 0, 3)]), (8388608, [(0, 1, 2), (0, 1, 3), (0, 1, 5), (0, 3, 5), (1, 0, 1), (1, 0, 3), (1, 2, 3)])]

private theorem mul56_qStar_eq :
    ∀ a : Fin 8, maskOfNat 10 (qStarNat 5 6 a.val) = qStarMask 5 6 (maskOfNat 3 a.val) := by
  intro a; funext r; revert a r; decide +kernel

private theorem mul56_q6_eq :
    ∀ ab : Fin 64, maskOfNat 10 (q6Nat 5 6 ab.val) =
      q6Mask 5 6 (maskOfNat 3 (ab.val % 8)) (maskOfNat 3 (ab.val / 8)) := by
  intro ab; funext r; revert ab r; decide +kernel

private theorem mul56_deg3Q_eq :
    ∀ (pm : Fin 8) (t : Fin 4),
      maskOfNat 10 (deg3QNat 5 6 pm.val t.val) =
      match t.val with
      | 0 => placeMaskC 5 6 0
      | 1 => placeMaskC 5 6 1
      | 2 => placeMaskC 5 6 2
      | _ => qCpMask 5 6 (maskOfNat 3 pm.val) := by
  intro pm t; funext r; revert pm t r; decide +kernel

private def mul56Minors2Fast (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : Bool :=
  let d2 (x00 x01 x10 x11 : Bool) : Bool := xor (x00 && x11) (x01 && x10)
  d2 b1 b2 b2 b3 ||
  d2 b3 b4 b4 b5 ||
  d2 b1 b3 b3 b5 ||
  d2 b5 b6 b6 b7 ||
  d2 b1 b5 b5 b9 ||
  d2 b5 b7 b7 b9 ||
  d2 b7 b8 b8 b9 ||
  d2 b0 b1 b1 b2

private theorem mul56Minors2Fast_eq (k : ℕ) :
    mul56Minors2Fast (k.testBit 0) (k.testBit 1) (k.testBit 2) (k.testBit 3) (k.testBit 4)
      (k.testBit 5) (k.testBit 6) (k.testBit 7) (k.testBit 8) (k.testBit 9) =
    mul56Minors2.any (fun p => det2Bool k p.1.1 p.1.2 p.2.1 p.2.2) := by
  simp only [mul56Minors2Fast, mul56Minors2, det2Bool, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc]

private theorem mul56_minors2_check_fast :
    ∀ k : Fin 1024, (∀ a : Fin 8, k.val ≠ qStarNat 5 6 a.val) →
      mul56Minors2Fast (k.val.testBit 0) (k.val.testBit 1) (k.val.testBit 2) (k.val.testBit 3) (k.val.testBit 4)
        (k.val.testBit 5) (k.val.testBit 6) (k.val.testBit 7) (k.val.testBit 8) (k.val.testBit 9) = true := by
  decide +kernel

private theorem mul56_minors2_check :
    ∀ k : Fin 1024, (∀ a : Fin 8, k.val ≠ qStarNat 5 6 a.val) →
      mul56Minors2.any (fun p => det2Bool k.val p.1.1 p.1.2 p.2.1 p.2.2) = true := fun k hk => by
  rw [← mul56Minors2Fast_eq]; exact mul56_minors2_check_fast k hk

private def mul56Minors3Fast (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : Bool :=
  let d2 (x00 x01 x10 x11 : Bool) : Bool := xor (x00 && x11) (x01 && x10)
  let d3 (x00 x01 x02 x10 x11 x12 x20 x21 x22 : Bool) : Bool :=
    xor (xor (x00 && d2 x11 x12 x21 x22) (x01 && d2 x10 x12 x20 x22)) (x02 && d2 x10 x11 x20 x21)
  !d3 b0 b1 b2 b1 b2 b3 b2 b3 b4 &&
  !d3 b3 b4 b5 b4 b5 b6 b5 b6 b7 &&
  !d3 b5 b6 b7 b6 b7 b8 b7 b8 b9 &&
  !d3 b0 b2 b4 b2 b4 b6 b4 b6 b8 &&
  !d3 b0 b2 b3 b1 b3 b4 b3 b5 b6 &&
  !d3 b4 b5 b6 b5 b6 b7 b6 b7 b8 &&
  !d3 b0 b4 b5 b3 b7 b8 b4 b8 b9 &&
  !d3 b0 b1 b5 b1 b2 b6 b4 b5 b9 &&
  !d3 b0 b2 b3 b1 b3 b4 b2 b4 b5 &&
  !d3 b0 b1 b5 b1 b2 b6 b3 b4 b8

private theorem mul56Minors3Fast_eq (k : ℕ) :
    mul56Minors3Fast (k.testBit 0) (k.testBit 1) (k.testBit 2) (k.testBit 3) (k.testBit 4)
      (k.testBit 5) (k.testBit 6) (k.testBit 7) (k.testBit 8) (k.testBit 9) =
    mul56Minors3.all (fun p => !det3Bool k p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) := by
  simp only [mul56Minors3Fast, mul56Minors3, det3Bool, det2Bool, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

private theorem mul56_minors3_check_fast :
    ∀ k : Fin 1024,
      mul56Minors3Fast (k.val.testBit 0) (k.val.testBit 1) (k.val.testBit 2) (k.val.testBit 3) (k.val.testBit 4)
        (k.val.testBit 5) (k.val.testBit 6) (k.val.testBit 7) (k.val.testBit 8) (k.val.testBit 9) = true →
      k.val ∈ ([0, 1, 2, 3, 256, 341, 438, 511, 512, 513, 682, 731, 768, 877, 1022, 1023] : List ℕ) := by
  decide +kernel

private theorem mul56_minors3_check :
    ∀ k : Fin 1024,
      mul56Minors3.all (fun p => !det3Bool k.val p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) = true →
      k.val ∈ ([0, 1, 2, 3, 256, 341, 438, 511, 512, 513, 682, 731, 768, 877, 1022, 1023] : List ℕ) := fun k hk =>
  mul56_minors3_check_fast k (by rwa [mul56Minors3Fast_eq])

private theorem mul56_typeF_check :
    ∀ ab : Fin 64, 0 < ab.val →
      checkTypeFEntry 5 6 (q6Nat 5 6 ab.val) 20 ((mul56TypeFWit[0]!)[ab.val]!) = true ∧
      checkTypeFEntry 5 6 (q6Nat 5 6 ab.val) 40 ((mul56TypeFWit[1]!)[ab.val]!) = true ∧
      checkTypeFEntry 5 6 (q6Nat 5 6 ab.val) 68 ((mul56TypeFWit[2]!)[ab.val]!) = true ∧
      checkTypeFEntry 5 6 (q6Nat 5 6 ab.val) 136 ((mul56TypeFWit[3]!)[ab.val]!) = true := by
  decide +kernel

private def mul56QStarSig (k : Fin 7) : ℕ :=
  match k.val with | 0 => 64 | 1 => 964 | 2 => 120 | 3 => 900 | 4 => 56 | 5 => 956 | _ => 1020

private theorem mul56_qStarSig_eq :
    ∀ k : Fin 7, sig4Nat mul56QuadsL (qStarNat 5 6 (qStarPlane1 k)) (qStarNat 5 6 (qStarPlane2 k)) =
      mul56QStarSig k := by
  decide +kernel

private def sig4Fast56Bits (a0 a1 a2 a3 a4 a5 a6 _a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 _b7 b8 b9 : Bool) : ℕ :=
  let d (x1 y1 x2 y2 x3 y3 x4 y4 : Bool) : ℕ :=
    if xor (xor (x1 && y1) (x2 && y2)) (xor (x3 && y3) (x4 && y4)) then 1 else 0
  let s1 := 0 * 2 + d a1 b8 a5 b4 a4 b5 a8 b1
  let s2 := s1 * 2 + d a0 b2 a1 b1 a1 b1 a2 b0
  let s3 := s2 * 2 + d a0 b3 a2 b1 a1 b2 a3 b0
  let s4 := s3 * 2 + d a0 b8 a5 b3 a3 b5 a8 b0
  let s5 := s4 * 2 + d a0 b9 a5 b4 a4 b5 a9 b0
  let s6 := s5 * 2 + d a1 b9 a5 b5 a5 b5 a9 b1
  let s7 := s6 * 2 + d a2 b9 a5 b6 a6 b5 a9 b2
  let s8 := s7 * 2 + d a5 b9 a6 b8 a8 b6 a9 b5
  let s9 := s8 * 2 + d a0 b4 a3 b1 a1 b3 a4 b0
  let s10 := s9 * 2 + d a1 b4 a3 b2 a2 b3 a4 b1
  s10 * 2 + d a3 b8 a5 b6 a6 b5 a8 b3

private theorem sig4Fast56Bits_eq (k1 k2 : ℕ) :
    sig4Fast56Bits (k1.testBit 0) (k1.testBit 1) (k1.testBit 2) (k1.testBit 3) (k1.testBit 4)
      (k1.testBit 5) (k1.testBit 6) (k1.testBit 7) (k1.testBit 8) (k1.testBit 9)
      (k2.testBit 0) (k2.testBit 1) (k2.testBit 2) (k2.testBit 3) (k2.testBit 4)
      (k2.testBit 5) (k2.testBit 6) (k2.testBit 7) (k2.testBit 8) (k2.testBit 9) =
    sig4Nat mul56QuadsL k1 k2 := by
  simp only [sig4Fast56Bits, sig4Nat, mul56QuadsL, deg4Bool, List.foldl_cons, List.foldl_nil]; rfl

private theorem mul56_typeL_canon_fast :
    ∀ b1 : Fin 64, 0 < b1.val →
      let q1 := q6Nat 5 6 b1.val
      let a0 := q1.testBit 0; let a1 := q1.testBit 1; let a2 := q1.testBit 2; let a3 := q1.testBit 3
      let a4 := q1.testBit 4; let a5 := q1.testBit 5; let a6 := q1.testBit 6; let a7 := q1.testBit 7
      let a8 := q1.testBit 8; let a9 := q1.testBit 9
      ∀ b2 : Fin 64, b1.val < b2.val → b2.val < b1.val ^^^ b2.val →
        let q2 := q6Nat 5 6 b2.val
        let s := sig4Fast56Bits a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
          (q2.testBit 0) (q2.testBit 1) (q2.testBit 2) (q2.testBit 3) (q2.testBit 4)
          (q2.testBit 5) (q2.testBit 6) (q2.testBit 7) (q2.testBit 8) (q2.testBit 9)
        (s = 0 → ∃ p : Fin 3,
          (1 <<< p.val = b1.val ∨ 1 <<< p.val = b2.val ∨ 1 <<< p.val = b1.val ^^^ b2.val) ∧
          (8 * (1 <<< p.val) = b1.val ∨ 8 * (1 <<< p.val) = b2.val ∨ 8 * (1 <<< p.val) = b1.val ^^^ b2.val)) ∧
        (∀ k : Fin 7, s = mul56QStarSig k →
          ((qStarPlane1 k = b1.val ∨ qStarPlane1 k = b2.val ∨ qStarPlane1 k = b1.val ^^^ b2.val) ∧
           (qStarPlane2 k = b1.val ∨ qStarPlane2 k = b2.val ∨ qStarPlane2 k = b1.val ^^^ b2.val)) ∨
          ∃ p : Fin 3, ∃ x : Fin 8,
            x.val ≠ 1 <<< p.val ∧
            (1 <<< p.val = qStarPlane1 k ∨ 1 <<< p.val = qStarPlane2 k ∨ 1 <<< p.val = qStarPlane1 k ^^^ qStarPlane2 k) ∧
            (x.val = qStarPlane1 k ∨ x.val = qStarPlane2 k ∨ x.val = qStarPlane1 k ^^^ qStarPlane2 k) ∧
            (1 <<< p.val = b1.val ∨ 1 <<< p.val = b2.val ∨ 1 <<< p.val = b1.val ^^^ b2.val) ∧
            ((x.val + 8 * (1 <<< p.val)) = b1.val ∨ (x.val + 8 * (1 <<< p.val)) = b2.val ∨
             (x.val + 8 * (1 <<< p.val)) = b1.val ^^^ b2.val)) := by
  decide +kernel

private theorem mul56_typeL_zero_check :
    ∀ b1 b2 : Fin 64, b1.val < b2.val →
      sig4Nat mul56QuadsL (q6Nat 5 6 b1.val) (q6Nat 5 6 b2.val) = 0 →
      b1.val = 0 ∨ ∃ p : Fin 3,
        (1 <<< p.val = b1.val ∨ 1 <<< p.val = b2.val ∨ 1 <<< p.val = b1.val ^^^ b2.val) ∧
        (8 * (1 <<< p.val) = b1.val ∨ 8 * (1 <<< p.val) = b2.val ∨ 8 * (1 <<< p.val) = b1.val ^^^ b2.val) := by
  intro b1 b2 hlt hsig
  by_cases h0 : b1.val = 0
  · exact Or.inl h0
  · obtain ⟨c1, c2, hc1, hc12, hc23, hcsig, hcmem⟩ := canonPlane2_exists b1 b2 (by omega) hlt
    obtain ⟨p, hp1, hp2⟩ := (mul56_typeL_canon_fast c1 hc1 c2 hc12 hc23).1 (by rw [sig4Fast56Bits_eq, hcsig]; exact hsig)
    exact Or.inr ⟨p, (hcmem _).mp hp1, (hcmem _).mp hp2⟩

private theorem mul56_typeL_plane_check :
    ∀ a1 a2 : Fin 8, 0 < a1.val → 0 < a2.val → a1.val ≠ a2.val →
      ∃ k : Fin 7,
        sig4Nat mul56QuadsL (qStarNat 5 6 a1.val) (qStarNat 5 6 a2.val) =
          sig4Nat mul56QuadsL (qStarNat 5 6 (qStarPlane1 k)) (qStarNat 5 6 (qStarPlane2 k)) ∧
        sig4Nat mul56QuadsL (qStarNat 5 6 (qStarPlane1 k)) (qStarNat 5 6 (qStarPlane2 k)) ≠ 0 ∧
        (qStarPlane1 k = a1.val ∨ qStarPlane1 k = a2.val ∨ qStarPlane1 k = a1.val ^^^ a2.val) ∧
        (qStarPlane2 k = a1.val ∨ qStarPlane2 k = a2.val ∨ qStarPlane2 k = a1.val ^^^ a2.val) := by
  decide +kernel

private theorem mul56_typeL_nz_check :
    ∀ b1 b2 : Fin 64, 0 < b1.val → b1.val < b2.val →
      let s := sig4Nat mul56QuadsL (q6Nat 5 6 b1.val) (q6Nat 5 6 b2.val)
      ∀ k : Fin 7, s = sig4Nat mul56QuadsL (qStarNat 5 6 (qStarPlane1 k)) (qStarNat 5 6 (qStarPlane2 k)) →
        ((qStarPlane1 k = b1.val ∨ qStarPlane1 k = b2.val ∨ qStarPlane1 k = b1.val ^^^ b2.val) ∧
         (qStarPlane2 k = b1.val ∨ qStarPlane2 k = b2.val ∨ qStarPlane2 k = b1.val ^^^ b2.val)) ∨
        ∃ p : Fin 3, ∃ x : Fin 8,
          x.val ≠ 1 <<< p.val ∧
          (1 <<< p.val = qStarPlane1 k ∨ 1 <<< p.val = qStarPlane2 k ∨ 1 <<< p.val = qStarPlane1 k ^^^ qStarPlane2 k) ∧
          (x.val = qStarPlane1 k ∨ x.val = qStarPlane2 k ∨ x.val = qStarPlane1 k ^^^ qStarPlane2 k) ∧
          (1 <<< p.val = b1.val ∨ 1 <<< p.val = b2.val ∨ 1 <<< p.val = b1.val ^^^ b2.val) ∧
          ((x.val + 8 * (1 <<< p.val)) = b1.val ∨ (x.val + 8 * (1 <<< p.val)) = b2.val ∨
           (x.val + 8 * (1 <<< p.val)) = b1.val ^^^ b2.val) := by
  intro b1 b2 hb1 hlt s k hk
  rw [mul56_qStarSig_eq k] at hk
  obtain ⟨c1, c2, hc1, hc12, hc23, hcsig, hcmem⟩ := canonPlane2_exists b1 b2 hb1 hlt
  rcases (mul56_typeL_canon_fast c1 hc1 c2 hc12 hc23).2 k (by rw [sig4Fast56Bits_eq, hcsig]; exact hk) with
    ⟨h1, h2⟩ | ⟨p, x, hne, hpP, hxP, hpB, hxpB⟩
  · exact Or.inl ⟨(hcmem _).mp h1, (hcmem _).mp h2⟩
  · exact Or.inr ⟨p, x, hne, hpP, hxP, (hcmem _).mp hpB, (hcmem _).mp hxpB⟩

private theorem mul56_cert : MulAsymOneSlackCert 5 6 where
  hna := by decide
  hnb := by decide
  hNotQ6 := by
    refine ⟨⟨2, by decide⟩, fun α β h => ?_⟩
    have h2 := congrFun h ⟨2, by decide⟩
    have h4 := congrFun h ⟨4, by decide⟩
    have heq2 : q6Mask 5 6 α β ⟨2, by decide⟩ = α 2 := by
      simp [q6Mask, Fin.sum_univ_three, placeMaskC, placeMaskCp]
    have heq4 : q6Mask 5 6 α β ⟨4, by decide⟩ = α 2 := by
      simp [q6Mask, Fin.sum_univ_three, placeMaskC, placeMaskCp]
    rw [heq2] at h2; rw [heq4] at h4
    have h01 : (1 : ZMod 2) = 0 := by
      calc (1 : ZMod 2) = Pi.single (M := fun _ => ZMod 2) (⟨2, by decide⟩ : Fin 10) 1 ⟨2, by decide⟩ := by simp
        _ = α 2 := h2.symm
        _ = Pi.single (M := fun _ => ZMod 2) (⟨2, by decide⟩ : Fin 10) 1 ⟨4, by decide⟩ := h4
        _ = 0 := by simp
    exact absurd h01 (by decide)
  hMinors2 := by
    intro m hm
    let k : Fin 1024 := ⟨natOfMask m, natOfMask_lt_6 m⟩
    have hk : ∀ a : Fin 8, k.val ≠ qStarNat 5 6 a.val := by
      intro a heq; apply hm (maskOfNat 3 a.val)
      rw [← mul56_qStar_eq a, ← heq, maskOfNat_natOfMask_6]
    have hany := mul56_minors2_check k hk
    rw [List.any_eq_true] at hany; rcases hany with ⟨p, hp_mem, hp_det⟩
    have hp_val : p.1.1 < 5 ∧ p.1.2 < 5 ∧ p.2.1 < 6 ∧ p.2.2 < 6 := by
      have hall : mul56Minors2.all (fun p => decide (p.1.1 < 5 ∧ p.1.2 < 5 ∧ p.2.1 < 6 ∧ p.2.2 < 6)) = true := by
        decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hall p hp_mem)
    exact ⟨![⟨p.1.1, hp_val.1⟩, ⟨p.1.2, hp_val.2.1⟩], ![⟨p.2.1, hp_val.2.2.1⟩, ⟨p.2.2, hp_val.2.2.2⟩],
      det2Bool_to_hankel_det m ⟨p.1.1, hp_val.1⟩ ⟨p.1.2, hp_val.2.1⟩ ⟨p.2.1, hp_val.2.2.1⟩ ⟨p.2.2, hp_val.2.2.2⟩ hp_det⟩
  hCase1 := by
    intro g _ _ hgrk2
    -- Universal annihilator `Λ = 108` kills EVERY `R_{≤ 4}` Hankel matrix on `Mul₅,₆`!
    refine ⟨maskOfNat 10 108, by intro h0; have := congrFun h0 ⟨2, by decide⟩; revert this; decide, ?_⟩
    intro m hm
    have hm_rk4 : HasAltRankLe 4 (altMat (mulQuadMask 5 6 m)) := by
      rcases hm with h2 | h2
      · unfold HasAltRankLe at h2 ⊢; omega
      · have heq_mat : altMat (mulQuadMask 5 6 m) = altMat (mulQuadMask 5 6 m + g) + altMat g := by
          rw [altMat_add_6, add_assoc]; ext i j; simp [Matrix.add_apply, z2_add_self_6]
        rw [heq_mat]; exact hasAltRankLe_add_6 h2 hgrk2
    have hmem : natOfMask m ∈ ([0, 1, 2, 3, 256, 341, 438, 511, 512, 513, 682, 731, 768, 877, 1022, 1023] : List ℕ) := by
      apply mul56_minors3_check ⟨natOfMask m, natOfMask_lt_6 m⟩
      rw [List.all_eq_true]; intro p hp
      have hpv : p.1.1 < 5 ∧ p.1.2.1 < 5 ∧ p.1.2.2 < 5 ∧ p.2.1 < 6 ∧ p.2.2.1 < 6 ∧ p.2.2.2 < 6 := by
        have hall : mul56Minors3.all (fun p => decide (p.1.1 < 5 ∧ p.1.2.1 < 5 ∧ p.1.2.2 < 5 ∧
            p.2.1 < 6 ∧ p.2.2.1 < 6 ∧ p.2.2.2 < 6)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hall p hp)
      cases hd : det3Bool (natOfMask m) p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2
      · rfl
      · exact absurd hm_rk4 (det3Bool_to_not_hasAltRankLe4 (na := 5) (nb := 6) m ⟨p.1.1, hpv.1⟩ ⟨p.1.2.1, hpv.2.1⟩
          ⟨p.1.2.2, hpv.2.2.1⟩ ⟨p.2.1, hpv.2.2.2.1⟩ ⟨p.2.2.1, hpv.2.2.2.2.1⟩
          ⟨p.2.2.2, hpv.2.2.2.2.2⟩ hd)
    have hpar : parityBits 10 (108 &&& natOfMask m) = false := by
      have hchk : ∀ x ∈ ([0, 1, 2, 3, 256, 341, 438, 511, 512, 513, 682, 731, 768, 877, 1022, 1023] : List ℕ),
          parityBits 10 (108 &&& x) = false := by decide +kernel
      exact hchk (natOfMask m) hmem
    rw [← maskOfNat_natOfMask_6 m, dotProduct_maskOfNat_6, hpar]; rfl
  hTypeF_deg4 := by
    intro m α β hm hq
    have hg : natOfMask α < 8 := natOfMask_lt_6 α; have hd : natOfMask β < 8 := natOfMask_lt_6 β
    let ab : Fin 64 := ⟨natOfMask α + 8 * natOfMask β, by omega⟩
    have hq_nat : natOfMask (q6Mask 5 6 α β) = q6Nat 5 6 ab.val := by
      have h1 := mul56_q6_eq ab
      have hmod : ab.val % 8 = natOfMask α := by simp [ab, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg]
      have hdiv : ab.val / 8 = natOfMask β := by
        simp [ab, Nat.add_mul_div_left _ _ (by decide : 0 < 8), Nat.div_eq_of_lt hg]
      rw [hmod, hdiv, maskOfNat_natOfMask_6 α, maskOfNat_natOfMask_6 β] at h1
      have hlt : q6Nat 5 6 ab.val < 2 ^ 10 := by
        have hall : ∀ x : Fin 64, q6Nat 5 6 x.val < 2 ^ 10 := by decide +kernel
        exact hall ab
      rw [← h1, natOfMask_eq_of_lt_6 hlt]
    have hab_pos : 0 < ab.val := by
      by_contra h0; have heq0 : ab.val = 0 := by omega
      apply hq; apply (natOfMask_eq_zero_iff_6 _).mp; rw [hq_nat, heq0]; decide
    have hperp : m 2 + m 4 ≠ 0 ∨ m 3 + m 5 ≠ 0 ∨ m 2 + m 6 ≠ 0 ∨ m 3 + m 7 ≠ 0 := by
      by_contra hall; push Not at hall
      have hm24 : m 4 = m 2 := (z2_eq_of_add_zero hall.1).symm
      have hm35 : m 5 = m 3 := (z2_eq_of_add_zero hall.2.1).symm
      have hm26 : m 6 = m 2 := (z2_eq_of_add_zero hall.2.2.1).symm
      have hm37 : m 7 = m 3 := (z2_eq_of_add_zero hall.2.2.2).symm
      have h2z : (2 : ZMod 2) = 0 := rfl
      apply hm ![m 0 + m 2, m 9 + m 3, m 2] ![m 1 + m 3, m 8 + m 2, m 3 + m 2]
      funext r
      fin_cases r <;>
        simp [q6Mask, Fin.sum_univ_three, placeMaskC, placeMaskCp, hm24, hm35, hm26, hm37] <;>
        (ring_nf; simp [h2z])
    rcases mul56_typeF_check ab hab_pos with ⟨hc20, hc40, hc68, hc136⟩
    rw [← hq_nat] at hc20 hc40 hc68 hc136
    rcases hperp with h20 | h40 | h68 | h136
    · refine deg4_elim_typeF m (q6Mask 5 6 α β) 20 _ hc20 ?_
      have hsum := sum_testBit_two (d := 10) ⟨2, by decide⟩ ⟨4, by decide⟩ m
      change (∑ r : Fin 10, boolToZ2 ((20 : ℕ).testBit r.val) * m r) = m 2 + m 4 at hsum
      rwa [hsum]
    · refine deg4_elim_typeF m (q6Mask 5 6 α β) 40 _ hc40 ?_
      have hsum := sum_testBit_two (d := 10) ⟨3, by decide⟩ ⟨5, by decide⟩ m
      change (∑ r : Fin 10, boolToZ2 ((40 : ℕ).testBit r.val) * m r) = m 3 + m 5 at hsum
      rwa [hsum]
    · refine deg4_elim_typeF m (q6Mask 5 6 α β) 68 _ hc68 ?_
      have hsum := sum_testBit_two (d := 10) ⟨2, by decide⟩ ⟨6, by decide⟩ m
      change (∑ r : Fin 10, boolToZ2 ((68 : ℕ).testBit r.val) * m r) = m 2 + m 6 at hsum
      rwa [hsum]
    · refine deg4_elim_typeF m (q6Mask 5 6 α β) 136 _ hc136 ?_
      have hsum := sum_testBit_two (d := 10) ⟨3, by decide⟩ ⟨7, by decide⟩ m
      change (∑ r : Fin 10, boolToZ2 ((136 : ℕ).testBit r.val) * m r) = m 3 + m 7 at hsum
      rwa [hsum]
  hTypeL_deg4 :=
    build_hTypeL_deg4 mul56QuadsL (by decide +kernel) mul56_qStar_eq (by decide +kernel)
      mul56_q6_eq (by decide +kernel) mul56_typeL_zero_check mul56_typeL_plane_check mul56_typeL_nz_check
  hTypeL_deg3 :=
    build_hTypeL_deg3 (by decide) (by decide) mul56Deg3A mul56Deg3B mul56_deg3Q_eq
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  hTypeL_rat_no_rk4 := by
    intro m p cA cB hm hrk4 hne hmem
    have hr4 : natOfMask m ∈ ([0, 1, 2, 3, 256, 341, 438, 511, 512, 513, 682, 731, 768, 877, 1022, 1023] : List ℕ) := by
      apply mul56_minors3_check ⟨natOfMask m, natOfMask_lt_6 m⟩
      rw [List.all_eq_true]; intro q hq
      have hqv : q.1.1 < 5 ∧ q.1.2.1 < 5 ∧ q.1.2.2 < 5 ∧ q.2.1 < 6 ∧ q.2.2.1 < 6 ∧ q.2.2.2 < 6 := by
        have hall : mul56Minors3.all (fun q => decide (q.1.1 < 5 ∧ q.1.2.1 < 5 ∧ q.1.2.2 < 5 ∧
            q.2.1 < 6 ∧ q.2.2.1 < 6 ∧ q.2.2.2 < 6)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hall q hq)
      cases hd : det3Bool (natOfMask m) q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2.1 q.2.2.2
      · rfl
      · exact absurd hrk4 (det3Bool_to_not_hasAltRankLe4 (na := 5) (nb := 6) m ⟨q.1.1, hqv.1⟩ ⟨q.1.2.1, hqv.2.1⟩
          ⟨q.1.2.2, hqv.2.2.1⟩ ⟨q.2.1, hqv.2.2.2.1⟩ ⟨q.2.2.1, hqv.2.2.2.2.1⟩
          ⟨q.2.2.2, hqv.2.2.2.2.2⟩ hd)
    have h3 : natOfMask m ∈ ([438, 731, 877] : List ℕ) := by
      have hnotQ6 : ∀ ab : Fin 64, natOfMask m ≠ q6Nat 5 6 ab.val := by
        intro ab heq; apply hm (maskOfNat 3 (ab.val % 8)) (maskOfNat 3 (ab.val / 8))
        rw [← mul56_q6_eq ab, ← heq, maskOfNat_natOfMask_6]
      have hchk : ∀ x ∈ ([0, 1, 2, 3, 256, 341, 438, 511, 512, 513, 682, 731, 768, 877, 1022, 1023] : List ℕ),
          (∀ ab : Fin 64, x ≠ q6Nat 5 6 ab.val) → x ∈ ([438, 731, 877] : List ℕ) := by decide +kernel
      exact hchk (natOfMask m) hr4 hnotQ6
    have hhit : ∃ w ∈ ([7, 9, 18, 224, 288, 576, 1120] : List ℕ),
        dotProduct (cA • placeVecA 5 6 p + cB • placeVecB 5 6 p) (maskOfNat 11 w) ≠ 0 := by
      have hc : cA ≠ 0 ∨ cB ≠ 0 := by
        by_contra h0; push Not at h0; rcases h0 with ⟨rfl, rfl⟩; simp at hne
      have hchk : ∀ (p : Fin 3) (cA cB : ZMod 2), (cA ≠ 0 ∨ cB ≠ 0) →
          ∃ w ∈ ([7, 9, 18, 224, 288, 576, 1120] : List ℕ),
            dotProduct (cA • placeVecA 5 6 p + cB • placeVecB 5 6 p) (maskOfNat 11 w) ≠ 0 := by decide +kernel
      exact hchk p cA cB hc
    obtain ⟨w, hw_mem, hw_dot⟩ := hhit
    have hker_ok : altMulVecZeroBool 5 6 (natOfMask m) w = true := by
      have hchk : ∀ x ∈ ([438, 731, 877] : List ℕ), ∀ w ∈ ([7, 9, 18, 224, 288, 576, 1120] : List ℕ),
          altMulVecZeroBool 5 6 x w = true := by decide +kernel
      exact hchk (natOfMask m) h3 w hw_mem
    have hmul0 : altMat (mulQuadMask 5 6 m) *ᵥ maskOfNat 11 w = 0 := by
      rw [← maskOfNat_natOfMask_6 m]; exact altMulVec_eq_zero_of_bool hker_ok
    exact hw_dot (dotProduct_eq_zero_of_mem_colSpace_altMat_6 (mulQuadMask 5 6 m) hmem hmul0)

/-- **UNCONDITIONAL `Mul₅,₆` MULTIPLICATIVE COMPLEXITY FLOOR (`12 ≤ MC(Mul₅,₆)`):**
Every unrestricted-depth `MCCircuit 11 10` computing `Mul₅,₆ : 𝔽₂¹¹ → 𝔽₂¹⁰` requires at least `12`
`AND` gates (strictly exceeding input bit-width `11`!) — proved unconditionally via 1-slack
multiplicative closure with universal Case-1 annihilator `Λ = 108`, ZERO SAT, ZERO `native_decide`. -/
theorem polyMulF2_56_mc_ge_12 (C : MCCircuit 11 10)
    (hC : ∀ x, C.eval x = polyMulF2Asym 5 6 x) :
    12 ≤ C.mcSize :=
  mulAsym_mc_ge_r1_add_two mul56_cert C hC

/-- Full-`B₂` nonlinear-gate transfer: `12 ≤ C.nonlinearGateCount` for `Mul₅,₆`. -/
theorem polyMulF2_56_b2_nonlinear_ge_12 (C : B2Circuit 11 10)
    (hC : ∀ x, C.eval x = polyMulF2Asym 5 6 x) :
    12 ≤ C.nonlinearGateCount :=
  mulAsym_b2_nonlinear_ge_r1_add_two mul56_cert C hC

/-! ## Section 3: Unconditional `MC(Mul₆) ≥ 13` (`polyMulF2_6_mc_ge_13`) -/

private def mul6Minors2 : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((0, 1), (1, 2)), ((0, 1), (3, 4)), ((0, 2), (1, 3)), ((0, 4), (1, 5)), ((1, 2), (4, 5)), ((2, 4), (3, 5)), ((3, 4), (4, 5)), ((0, 1), (0, 1)), ((4, 5), (4, 5))]

private def mul6Minors3 : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
  [((0, 1, 2), (0, 1, 2)), ((0, 1, 2), (3, 4, 5)), ((3, 4, 5), (3, 4, 5)), ((0, 2, 4), (0, 2, 4)), ((0, 2, 4), (1, 3, 5)), ((2, 3, 4), (3, 4, 5)), ((0, 1, 5), (0, 1, 5)), ((0, 1, 3), (0, 2, 3)), ((1, 2, 3), (3, 4, 5)), ((0, 4, 5), (0, 4, 5)), ((0, 1, 4), (0, 1, 5))]

private def mul6TypeFWit : Array (Array (List ℕ)) := #[
  #[
    [], [520,1544], [2728,2856], [520,1544], [1032,1544], [1032,2056], [1032,1544], [1032,2056],
    [1032,2056], [1032,1544], [1032,2056], [1032,1544], [520,1096,1544], [520,1032,2120], [520,1096,1544], [520,1032,2120],
    [2720,2848], [520,1544], [2720,2848], [520,1544], [1032,1544], [1032,2056], [1032,1544], [1032,2056],
    [1032,2056], [1032,1544], [1032,2056], [1032,1544], [520,1096,1544], [520,1032,2120], [520,1096,1544], [520,1032,2120],
    [1032,2056], [520,1096,1544], [1032,2056], [520,1096,1544], [520,1544], [2120], [520,1544], [2120],
    [2184], [520,1096,1544], [2184], [520,1096,1544], [520,1096,1544], [1032,2056], [520,1096,1544], [1032,2056],
    [1032,2056], [520,1096,1544], [1032,2056], [520,1096,1544], [520,1544], [2120], [520,1544], [2120],
    [2184], [520,1096,1544], [2184], [520,1096,1544], [520,1096,1544], [1032,2056], [520,1096,1544], [1032,2056]
  ],
  #[
    [], [1032,2056], [2792,2857], [1032,2056], [1544,2056], [1544,2568], [1544,2056], [1544,2568],
    [1544,2568], [1544,2056], [1544,2568], [1544,2056], [1032,2056], [1608,2632], [1032,2056], [1608,2632],
    [2784,2856], [1032,2056], [2784,2848,2856], [1032,2056], [1544,2056], [1544,2568], [1544,2056], [1544,2568],
    [1544,2568], [1544,2056], [1544,2568], [1544,2056], [1032,2056], [1608,2632], [1032,2056], [1608,2632],
    [1544,2568], [520,1032,1096,1544,2056], [1544,2568], [520,1032,1096,1544,2056], [1032,2056], [1608,2632], [1032,2056], [1608,2632],
    [2696], [1032,2056], [2696], [1032,2056], [520,1032,1096,1544,2056], [1544,2568], [520,1032,1096,1544,2056], [1544,2568],
    [1544,2568], [520,1032,1096,1544,2056], [1544,2568], [520,1032,1096,1544,2056], [1032,2056], [1608,2632], [1032,2056], [1608,2632],
    [2696], [1032,2056], [2696], [1032,2056], [520,1032,1096,1544,2056], [1544,2568], [520,1032,1096,1544,2056], [1544,2568]
  ],
  #[
    [], [520,2568], [2728,2858], [520,2568], [1032,1544,2056,2568], [520,2568,2632], [1032,1544,2056,2568], [520,2568,2632],
    [1032,2632], [1032,1544,2056,2568], [1032,2632], [1032,1544,2056,2568], [520,1096,2568], [1608,2632,2696], [520,1096,2568], [1608,2632,2696],
    [2720,2857], [520,2568], [2720,2848,2856,2857], [520,2568], [1032,1544,2056,2568], [520,2568,2632], [1032,1544,2056,2568], [520,2568,2632],
    [1032,2632], [1032,1544,2056,2568], [1032,2632], [1032,1544,2056,2568], [520,1096,2568], [1608,2632,2696], [520,1096,2568], [1608,2632,2696],
    [2632], [1032,1544,2056,2568], [2632], [1032,1544,2056,2568], [520,2568], [2696], [520,2568], [2696],
    [2184,2760], [520,1096,2568], [2184,2760], [520,1096,2568], [1032,1544,2056,2568], [520,1032,2568,2632], [1032,1544,2056,2568], [520,1032,2568,2632],
    [2632], [1032,1544,2056,2568], [2632], [1032,1544,2056,2568], [520,2568], [2696], [520,2568], [2696],
    [2184,2760], [520,1096,2568], [2184,2760], [520,1096,2568], [1032,1544,2056,2568], [520,1032,2568,2632], [1032,1544,2056,2568], [520,1032,2568,2632]
  ],
  #[
    [], [1032,2576], [2792,2859], [1032,2576], [520,1544,2056,2576], [520,2568,2640], [520,1544,2056,2576], [520,2568,2640],
    [1544,2640], [520,1032,2576], [1544,2640], [520,1032,2576], [520,1032,2056,2576], [520,1032,1608,2120,2632,2704], [520,1032,2056,2576], [520,1032,1608,2120,2632,2704],
    [2784,2858], [1032,2576], [2784,2848,2856,2857,2858], [1032,2576], [520,1544,2056,2576], [520,2568,2640], [520,1544,2056,2576], [520,2568,2640],
    [1544,2640], [520,1032,2576], [1544,2640], [520,1032,2576], [520,1032,2056,2576], [520,1032,1608,2120,2632,2704], [520,1032,2056,2576], [520,1032,1608,2120,2632,2704],
    [2568,2640], [1032,2576], [2568,2640], [1032,2576], [1032,2056,2576], [1608,2632,2704], [1032,2056,2576], [1608,2632,2704],
    [2768], [520,1032,2576], [2768], [520,1032,2576], [520,1032,1096,1544,2056,2576], [520,1544,2640], [520,1032,1096,1544,2056,2576], [520,1544,2640],
    [2568,2640], [1032,2576], [2568,2640], [1032,2576], [1032,2056,2576], [1608,2632,2704], [1032,2056,2576], [1608,2632,2704],
    [2768], [520,1032,2576], [2768], [520,1032,2576], [520,1032,1096,1544,2056,2576], [520,1544,2640], [520,1032,1096,1544,2056,2576], [520,1544,2640]
  ],
  #[
    [], [520,2584], [2728,2860], [520,2584], [520,1544,2056,2584], [520,1032,2056,2568,2648], [520,1544,2056,2584], [520,1032,2056,2568,2648],
    [1032,2648], [520,2584], [1032,2648], [520,2584], [520,1032,2056,2584], [2712], [520,1032,2056,2584], [2712],
    [2720,2859], [520,2584], [2720,2848,2856,2857,2858,2859], [520,2584], [520,1544,2056,2584], [520,1032,2056,2568,2648], [520,1544,2056,2584], [520,1032,2056,2568,2648],
    [1032,2648], [520,2584], [1032,2648], [520,2584], [520,1032,2056,2584], [2712], [520,1032,2056,2584], [2712],
    [1032,2056,2648], [1032,1096,1544,2056,2584], [1032,2056,2648], [1032,1096,1544,2056,2584], [520,2584], [2712], [520,2584], [2712],
    [2184,2760,2776], [520,1032,2056,2584], [2184,2760,2776], [520,1032,2056,2584], [520,2584], [520,1032,2568,2648], [520,2584], [520,1032,2568,2648],
    [1032,2056,2648], [1032,1096,1544,2056,2584], [1032,2056,2648], [1032,1096,1544,2056,2584], [520,2584], [2712], [520,2584], [2712],
    [2184,2760,2776], [520,1032,2056,2584], [2184,2760,2776], [520,1032,2056,2584], [520,2584], [520,1032,2568,2648], [520,2584], [520,1032,2568,2648]
  ]
]

private def mul6QuadsL : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 1, 0, 1), (0, 1, 0, 2), (0, 4, 0, 5), (0, 5, 0, 5), (0, 5, 1, 5), (0, 5, 4, 5), (0, 4, 1, 5), (0, 5, 3, 5), (0, 1, 0, 3), (0, 1, 1, 3), (0, 4, 2, 5)]

private def mul6Deg3A (pm : Fin 8) : List (ℕ × List (ℕ × ℕ × ℕ)) :=
  match pm.val with
  | 0 => [(2, [(0, 1, 0), (0, 1, 1)]), (4, [(0, 2, 0), (0, 2, 1)]), (8, [(0, 3, 0), (0, 3, 1)]), (16, [(0, 4, 0), (0, 4, 1)]), (32, [(0, 5, 0), (0, 5, 1)]), (64, [(0, 5, 1), (0, 5, 5)]), (128, [(0, 1, 1), (0, 5, 1), (1, 5, 5)]), (256, [(0, 2, 1), (0, 5, 1), (2, 5, 5)]), (512, [(0, 3, 1), (0, 5, 1), (3, 5, 5)]), (1024, [(0, 4, 1), (0, 5, 1), (4, 5, 5)]), (12288, [(0, 1, 1)]), (20480, [(0, 2, 1)]), (36864, [(0, 3, 1)]), (69632, [(0, 4, 1)]), (135168, [(0, 5, 1)])]
  | 1 => [(524288, [(0, 1, 1), (0, 1, 2)]), (1048576, [(0, 2, 1), (0, 2, 2)]), (2097152, [(0, 3, 1), (0, 3, 2)]), (4194304, [(0, 4, 1), (0, 4, 2)]), (8388608, [(0, 5, 1), (0, 5, 2)])]
  | 2 => [(262144, [(0, 4, 1), (0, 4, 5)]), (524288, [(0, 1, 1), (0, 4, 1), (1, 4, 5)]), (1048576, [(0, 2, 1), (0, 4, 1), (2, 4, 5)]), (2097152, [(0, 3, 1), (0, 4, 1), (3, 4, 5)]), (4194304, [(0, 4, 1), (0, 5, 1), (4, 5, 4)])]
  | 3 => [(262144, [(0, 4, 2), (0, 4, 5)]), (524288, [(0, 1, 1), (0, 1, 2)]), (1048576, [(0, 2, 1), (0, 2, 2)]), (2097152, [(0, 3, 1), (0, 3, 2)]), (4194304, [(0, 4, 1), (0, 4, 2)]), (8388608, [(0, 5, 1), (0, 5, 2)])]
  | 4 => [(786432, [(0, 1, 1), (0, 1, 2)]), (1310720, [(0, 2, 1), (0, 2, 2)]), (2359296, [(0, 3, 1), (0, 3, 2)]), (4456448, [(0, 4, 1), (0, 4, 2)]), (8650752, [(0, 5, 1), (0, 5, 2)])]
  | 5 => [(262144, [(0, 1, 1), (0, 1, 2)]), (524288, [(0, 1, 1), (0, 1, 3)]), (1048576, [(0, 2, 1), (0, 2, 3)]), (2097152, [(0, 3, 1), (0, 3, 3)]), (4194304, [(0, 4, 1), (0, 4, 3)]), (8388608, [(0, 5, 1), (0, 5, 3)])]
  | 6 => [(262144, [(0, 4, 1), (0, 4, 5)]), (524288, [(0, 1, 1), (0, 1, 2), (0, 4, 1), (0, 4, 5)]), (1048576, [(0, 2, 1), (0, 2, 2), (0, 4, 1), (0, 4, 5)]), (2097152, [(0, 3, 1), (0, 3, 2), (0, 4, 1), (0, 4, 5)]), (4194304, [(0, 4, 2), (0, 4, 5)]), (8388608, [(0, 4, 1), (0, 4, 5), (0, 5, 1), (0, 5, 2)])]
  | _ => [(262144, [(0, 1, 1), (0, 1, 2)]), (524288, [(0, 1, 1), (0, 1, 3)]), (1048576, [(0, 2, 1), (0, 2, 3)]), (2097152, [(0, 3, 1), (0, 3, 3)]), (4194304, [(0, 4, 1), (0, 4, 3)]), (8388608, [(0, 5, 1), (0, 5, 3)])]

private def mul6Deg3B (pm : Fin 8) : List (ℕ × List (ℕ × ℕ × ℕ)) :=
  match pm.val with
  | 0 => [(2, [(0, 0, 1), (1, 0, 1)]), (4, [(0, 0, 2), (0, 1, 2), (1, 0, 1)]), (8, [(0, 0, 3), (0, 1, 3), (1, 0, 1)]), (16, [(0, 0, 4), (0, 1, 4), (1, 0, 1)]), (32, [(0, 0, 5), (0, 1, 5), (1, 0, 1)]), (64, [(0, 1, 5), (1, 0, 1), (5, 0, 5)]), (128, [(0, 1, 5), (5, 1, 5)]), (256, [(0, 1, 2), (0, 1, 5), (5, 2, 5)]), (512, [(0, 1, 3), (0, 1, 5), (5, 3, 5)]), (1024, [(0, 1, 4), (0, 1, 5), (5, 4, 5)]), (12288, [(1, 0, 1)]), (20480, [(0, 1, 2), (1, 0, 1)]), (36864, [(0, 1, 3), (1, 0, 1)]), (69632, [(0, 1, 4), (1, 0, 1)]), (135168, [(0, 1, 5), (1, 0, 1)])]
  | 1 => [(524288, [(0, 1, 2), (1, 0, 1), (1, 0, 2)]), (1048576, [(0, 1, 2), (1, 1, 2)]), (2097152, [(0, 1, 3), (0, 2, 3), (1, 1, 2)]), (4194304, [(0, 1, 4), (0, 2, 4), (1, 1, 2)]), (8388608, [(0, 1, 5), (0, 2, 5), (1, 1, 2)])]
  | 2 => [(262144, [(0, 1, 5), (1, 0, 1), (4, 0, 5)]), (524288, [(0, 1, 5), (4, 1, 5)]), (1048576, [(0, 1, 2), (0, 1, 5), (4, 2, 5)]), (2097152, [(0, 1, 3), (0, 1, 5), (4, 3, 5)]), (4194304, [(0, 1, 4), (0, 1, 5), (4, 4, 5)])]
  | 3 => [(262144, [(0, 1, 2), (0, 2, 5), (1, 0, 2), (1, 1, 2), (4, 0, 5)]), (524288, [(0, 1, 2), (1, 0, 1), (1, 0, 2)]), (1048576, [(0, 1, 2), (1, 1, 2)]), (2097152, [(0, 1, 3), (0, 2, 3), (1, 1, 2)]), (4194304, [(0, 1, 4), (0, 2, 4), (1, 1, 2)]), (8388608, [(0, 1, 5), (0, 2, 5), (1, 1, 2)])]
  | 4 => [(786432, [(0, 1, 2), (1, 0, 1), (1, 0, 2)]), (1310720, [(1, 0, 1), (1, 0, 2), (1, 1, 2)]), (2359296, [(0, 1, 3), (0, 2, 3), (1, 0, 1), (1, 0, 2)]), (4456448, [(0, 1, 2), (0, 1, 4), (0, 2, 4), (1, 0, 1), (1, 0, 2), (1, 1, 2)]), (8650752, [(0, 1, 5), (0, 2, 5), (1, 0, 1), (1, 0, 2)])]
  | 5 => [(262144, [(0, 1, 2), (1, 0, 1), (1, 0, 2)]), (524288, [(0, 1, 3), (1, 0, 1), (1, 0, 3)]), (1048576, [(0, 1, 2), (0, 2, 3), (1, 0, 1), (1, 0, 3)]), (2097152, [(0, 1, 2), (1, 0, 1), (1, 0, 3), (1, 2, 3)]), (4194304, [(0, 1, 4), (0, 3, 4), (1, 0, 1), (1, 0, 3)]), (8388608, [(0, 1, 2), (0, 1, 3), (0, 1, 5), (0, 3, 5), (1, 0, 1), (1, 0, 3), (1, 2, 3)])]
  | 6 => [(262144, [(0, 2, 5), (1, 0, 2), (4, 0, 5)]), (524288, [(0, 1, 2), (0, 2, 5), (1, 0, 1), (4, 0, 5)]), (1048576, [(0, 2, 5), (1, 0, 1), (1, 1, 2), (4, 0, 5)]), (2097152, [(0, 1, 3), (0, 2, 3), (0, 2, 5), (1, 0, 1), (4, 0, 5)]), (4194304, [(0, 1, 2), (0, 1, 4), (0, 2, 4), (0, 2, 5), (1, 0, 1), (1, 1, 2), (4, 0, 5)]), (8388608, [(0, 1, 5), (1, 0, 1), (4, 0, 5)])]
  | _ => [(262144, [(0, 1, 2), (1, 0, 1), (1, 0, 2)]), (524288, [(0, 1, 3), (1, 0, 1), (1, 0, 3)]), (1048576, [(0, 1, 2), (0, 2, 3), (1, 0, 1), (1, 0, 3)]), (2097152, [(0, 1, 2), (1, 0, 1), (1, 0, 3), (1, 2, 3)]), (4194304, [(0, 1, 4), (0, 3, 4), (1, 0, 1), (1, 0, 3)]), (8388608, [(0, 1, 2), (0, 1, 3), (0, 1, 5), (0, 3, 5), (1, 0, 1), (1, 0, 3), (1, 2, 3)])]

private theorem mul6_qStar_eq :
    ∀ a : Fin 8, maskOfNat 11 (qStarNat 6 6 a.val) = qStarMask 6 6 (maskOfNat 3 a.val) := by
  intro a; funext r; revert a r; decide +kernel

private theorem mul6_q6_eq :
    ∀ ab : Fin 64, maskOfNat 11 (q6Nat 6 6 ab.val) =
      q6Mask 6 6 (maskOfNat 3 (ab.val % 8)) (maskOfNat 3 (ab.val / 8)) := by
  intro ab; funext r; revert ab r; decide +kernel

private theorem mul6_deg3Q_eq :
    ∀ (pm : Fin 8) (t : Fin 4),
      maskOfNat 11 (deg3QNat 6 6 pm.val t.val) =
      match t.val with
      | 0 => placeMaskC 6 6 0
      | 1 => placeMaskC 6 6 1
      | 2 => placeMaskC 6 6 2
      | _ => qCpMask 6 6 (maskOfNat 3 pm.val) := by
  intro pm t; funext r; revert pm t r; decide +kernel

private def mul6Minors2Fast (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) : Bool :=
  let d2 (x00 x01 x10 x11 : Bool) : Bool := xor (x00 && x11) (x01 && x10)
  d2 b1 b2 b2 b3 ||
  d2 b3 b4 b4 b5 ||
  d2 b1 b3 b3 b5 ||
  d2 b1 b5 b5 b9 ||
  d2 b5 b6 b6 b7 ||
  d2 b5 b7 b7 b9 ||
  d2 b7 b8 b8 b9 ||
  d2 b0 b1 b1 b2 ||
  d2 b8 b9 b9 b10

private theorem mul6Minors2Fast_eq (k : ℕ) :
    mul6Minors2Fast (k.testBit 0) (k.testBit 1) (k.testBit 2) (k.testBit 3) (k.testBit 4)
      (k.testBit 5) (k.testBit 6) (k.testBit 7) (k.testBit 8) (k.testBit 9) (k.testBit 10) =
    mul6Minors2.any (fun p => det2Bool k p.1.1 p.1.2 p.2.1 p.2.2) := by
  simp only [mul6Minors2Fast, mul6Minors2, det2Bool, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc]

private theorem mul6_minors2_check_fast :
    ∀ k : Fin 2048, (∀ a : Fin 8, k.val ≠ qStarNat 6 6 a.val) →
      mul6Minors2Fast (k.val.testBit 0) (k.val.testBit 1) (k.val.testBit 2) (k.val.testBit 3) (k.val.testBit 4)
        (k.val.testBit 5) (k.val.testBit 6) (k.val.testBit 7) (k.val.testBit 8) (k.val.testBit 9) (k.val.testBit 10) = true := by
  decide +kernel

private theorem mul6_minors2_check :
    ∀ k : Fin 2048, (∀ a : Fin 8, k.val ≠ qStarNat 6 6 a.val) →
      mul6Minors2.any (fun p => det2Bool k.val p.1.1 p.1.2 p.2.1 p.2.2) = true := fun k hk => by
  rw [← mul6Minors2Fast_eq]; exact mul6_minors2_check_fast k hk

private def mul6Minors3Fast (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool) : Bool :=
  let d2 (x00 x01 x10 x11 : Bool) : Bool := xor (x00 && x11) (x01 && x10)
  let d3 (x00 x01 x02 x10 x11 x12 x20 x21 x22 : Bool) : Bool :=
    xor (xor (x00 && d2 x11 x12 x21 x22) (x01 && d2 x10 x12 x20 x22)) (x02 && d2 x10 x11 x20 x21)
  !d3 b0 b1 b2 b1 b2 b3 b2 b3 b4 &&
  !d3 b3 b4 b5 b4 b5 b6 b5 b6 b7 &&
  !d3 b6 b7 b8 b7 b8 b9 b8 b9 b10 &&
  !d3 b0 b2 b4 b2 b4 b6 b4 b6 b8 &&
  !d3 b1 b3 b5 b3 b5 b7 b5 b7 b9 &&
  !d3 b5 b6 b7 b6 b7 b8 b7 b8 b9 &&
  !d3 b0 b1 b5 b1 b2 b6 b5 b6 b10 &&
  !d3 b0 b2 b3 b1 b3 b4 b3 b5 b6 &&
  !d3 b4 b5 b6 b5 b6 b7 b6 b7 b8 &&
  !d3 b0 b4 b5 b4 b8 b9 b5 b9 b10 &&
  !d3 b0 b1 b5 b1 b2 b6 b4 b5 b9

private theorem mul6Minors3Fast_eq (k : ℕ) :
    mul6Minors3Fast (k.testBit 0) (k.testBit 1) (k.testBit 2) (k.testBit 3) (k.testBit 4)
      (k.testBit 5) (k.testBit 6) (k.testBit 7) (k.testBit 8) (k.testBit 9) (k.testBit 10) =
    mul6Minors3.all (fun p => !det3Bool k p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) := by
  simp only [mul6Minors3Fast, mul6Minors3, det3Bool, det2Bool, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

private theorem mul6_minors3_check_fast :
    ∀ k : Fin 2048,
      mul6Minors3Fast (k.val.testBit 0) (k.val.testBit 1) (k.val.testBit 2) (k.val.testBit 3) (k.val.testBit 4)
        (k.val.testBit 5) (k.val.testBit 6) (k.val.testBit 7) (k.val.testBit 8) (k.val.testBit 9) (k.val.testBit 10) = true →
      k.val ∈ ([0, 1, 2, 3, 512, 682, 877, 1023, 1024, 1025, 1365, 1462, 1536, 1755, 2046, 2047] : List ℕ) := by
  decide +kernel

private theorem mul6_minors3_check :
    ∀ k : Fin 2048,
      mul6Minors3.all (fun p => !det3Bool k.val p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2) = true →
      k.val ∈ ([0, 1, 2, 3, 512, 682, 877, 1023, 1024, 1025, 1365, 1462, 1536, 1755, 2046, 2047] : List ℕ) := fun k hk =>
  mul6_minors3_check_fast k (by rwa [mul6Minors3Fast_eq])

private theorem mul6_typeF_check :
    ∀ ab : Fin 64, 0 < ab.val →
      checkTypeFEntry 6 6 (q6Nat 6 6 ab.val) 20 ((mul6TypeFWit[0]!)[ab.val]!) = true ∧
      checkTypeFEntry 6 6 (q6Nat 6 6 ab.val) 40 ((mul6TypeFWit[1]!)[ab.val]!) = true ∧
      checkTypeFEntry 6 6 (q6Nat 6 6 ab.val) 68 ((mul6TypeFWit[2]!)[ab.val]!) = true ∧
      checkTypeFEntry 6 6 (q6Nat 6 6 ab.val) 136 ((mul6TypeFWit[3]!)[ab.val]!) = true ∧
      checkTypeFEntry 6 6 (q6Nat 6 6 ab.val) 260 ((mul6TypeFWit[4]!)[ab.val]!) = true := by
  decide +kernel

private def mul6QStarSig (k : Fin 7) : ℕ :=
  match k.val with | 0 => 128 | 1 => 1924 | 2 => 232 | 3 => 1796 | 4 => 104 | 5 => 1900 | _ => 2028

private theorem mul6_qStarSig_eq :
    ∀ k : Fin 7, sig4Nat mul6QuadsL (qStarNat 6 6 (qStarPlane1 k)) (qStarNat 6 6 (qStarPlane2 k)) =
      mul6QStarSig k := by
  decide +kernel

private def sig4Fast66Bits (a0 a1 a2 a3 a4 a5 a6 _a7 a8 a9 a10 b0 b1 b2 b3 b4 b5 b6 _b7 b8 b9 b10 : Bool) : ℕ :=
  let d (x1 y1 x2 y2 x3 y3 x4 y4 : Bool) : ℕ :=
    if xor (xor (x1 && y1) (x2 && y2)) (xor (x3 && y3) (x4 && y4)) then 1 else 0
  let s1 := 0 * 2 + d a0 b2 a1 b1 a1 b1 a2 b0
  let s2 := s1 * 2 + d a0 b3 a2 b1 a1 b2 a3 b0
  let s3 := s2 * 2 + d a0 b9 a5 b4 a4 b5 a9 b0
  let s4 := s3 * 2 + d a0 b10 a5 b5 a5 b5 a10 b0
  let s5 := s4 * 2 + d a1 b10 a5 b6 a6 b5 a10 b1
  let s6 := s5 * 2 + d a4 b10 a5 b9 a9 b5 a10 b4
  let s7 := s6 * 2 + d a1 b9 a5 b5 a5 b5 a9 b1
  let s8 := s7 * 2 + d a3 b10 a5 b8 a8 b5 a10 b3
  let s9 := s8 * 2 + d a0 b4 a3 b1 a1 b3 a4 b0
  let s10 := s9 * 2 + d a1 b4 a3 b2 a2 b3 a4 b1
  s10 * 2 + d a2 b9 a5 b6 a6 b5 a9 b2

private theorem sig4Fast66Bits_eq (k1 k2 : ℕ) :
    sig4Fast66Bits (k1.testBit 0) (k1.testBit 1) (k1.testBit 2) (k1.testBit 3) (k1.testBit 4)
      (k1.testBit 5) (k1.testBit 6) (k1.testBit 7) (k1.testBit 8) (k1.testBit 9) (k1.testBit 10)
      (k2.testBit 0) (k2.testBit 1) (k2.testBit 2) (k2.testBit 3) (k2.testBit 4)
      (k2.testBit 5) (k2.testBit 6) (k2.testBit 7) (k2.testBit 8) (k2.testBit 9) (k2.testBit 10) =
    sig4Nat mul6QuadsL k1 k2 := by
  simp only [sig4Fast66Bits, sig4Nat, mul6QuadsL, deg4Bool, List.foldl_cons, List.foldl_nil]; rfl

private theorem mul6_typeL_canon_fast :
    ∀ b1 : Fin 64, 0 < b1.val →
      let q1 := q6Nat 6 6 b1.val
      let a0 := q1.testBit 0; let a1 := q1.testBit 1; let a2 := q1.testBit 2; let a3 := q1.testBit 3
      let a4 := q1.testBit 4; let a5 := q1.testBit 5; let a6 := q1.testBit 6; let a7 := q1.testBit 7
      let a8 := q1.testBit 8; let a9 := q1.testBit 9; let a10 := q1.testBit 10
      ∀ b2 : Fin 64, b1.val < b2.val → b2.val < b1.val ^^^ b2.val →
        let q2 := q6Nat 6 6 b2.val
        let s := sig4Fast66Bits a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
          (q2.testBit 0) (q2.testBit 1) (q2.testBit 2) (q2.testBit 3) (q2.testBit 4)
          (q2.testBit 5) (q2.testBit 6) (q2.testBit 7) (q2.testBit 8) (q2.testBit 9) (q2.testBit 10)
        (s = 0 → ∃ p : Fin 3,
          (1 <<< p.val = b1.val ∨ 1 <<< p.val = b2.val ∨ 1 <<< p.val = b1.val ^^^ b2.val) ∧
          (8 * (1 <<< p.val) = b1.val ∨ 8 * (1 <<< p.val) = b2.val ∨ 8 * (1 <<< p.val) = b1.val ^^^ b2.val)) ∧
        (∀ k : Fin 7, s = mul6QStarSig k →
          ((qStarPlane1 k = b1.val ∨ qStarPlane1 k = b2.val ∨ qStarPlane1 k = b1.val ^^^ b2.val) ∧
           (qStarPlane2 k = b1.val ∨ qStarPlane2 k = b2.val ∨ qStarPlane2 k = b1.val ^^^ b2.val)) ∨
          ∃ p : Fin 3, ∃ x : Fin 8,
            x.val ≠ 1 <<< p.val ∧
            (1 <<< p.val = qStarPlane1 k ∨ 1 <<< p.val = qStarPlane2 k ∨ 1 <<< p.val = qStarPlane1 k ^^^ qStarPlane2 k) ∧
            (x.val = qStarPlane1 k ∨ x.val = qStarPlane2 k ∨ x.val = qStarPlane1 k ^^^ qStarPlane2 k) ∧
            (1 <<< p.val = b1.val ∨ 1 <<< p.val = b2.val ∨ 1 <<< p.val = b1.val ^^^ b2.val) ∧
            ((x.val + 8 * (1 <<< p.val)) = b1.val ∨ (x.val + 8 * (1 <<< p.val)) = b2.val ∨
             (x.val + 8 * (1 <<< p.val)) = b1.val ^^^ b2.val)) := by
  decide +kernel

private theorem mul6_typeL_zero_check :
    ∀ b1 b2 : Fin 64, b1.val < b2.val →
      sig4Nat mul6QuadsL (q6Nat 6 6 b1.val) (q6Nat 6 6 b2.val) = 0 →
      b1.val = 0 ∨ ∃ p : Fin 3,
        (1 <<< p.val = b1.val ∨ 1 <<< p.val = b2.val ∨ 1 <<< p.val = b1.val ^^^ b2.val) ∧
        (8 * (1 <<< p.val) = b1.val ∨ 8 * (1 <<< p.val) = b2.val ∨ 8 * (1 <<< p.val) = b1.val ^^^ b2.val) := by
  intro b1 b2 hlt hsig
  by_cases h0 : b1.val = 0
  · exact Or.inl h0
  · obtain ⟨c1, c2, hc1, hc12, hc23, hcsig, hcmem⟩ := canonPlane2_exists b1 b2 (by omega) hlt
    obtain ⟨p, hp1, hp2⟩ := (mul6_typeL_canon_fast c1 hc1 c2 hc12 hc23).1 (by rw [sig4Fast66Bits_eq, hcsig]; exact hsig)
    exact Or.inr ⟨p, (hcmem _).mp hp1, (hcmem _).mp hp2⟩

private theorem mul6_typeL_plane_check :
    ∀ a1 a2 : Fin 8, 0 < a1.val → 0 < a2.val → a1.val ≠ a2.val →
      ∃ k : Fin 7,
        sig4Nat mul6QuadsL (qStarNat 6 6 a1.val) (qStarNat 6 6 a2.val) =
          sig4Nat mul6QuadsL (qStarNat 6 6 (qStarPlane1 k)) (qStarNat 6 6 (qStarPlane2 k)) ∧
        sig4Nat mul6QuadsL (qStarNat 6 6 (qStarPlane1 k)) (qStarNat 6 6 (qStarPlane2 k)) ≠ 0 ∧
        (qStarPlane1 k = a1.val ∨ qStarPlane1 k = a2.val ∨ qStarPlane1 k = a1.val ^^^ a2.val) ∧
        (qStarPlane2 k = a1.val ∨ qStarPlane2 k = a2.val ∨ qStarPlane2 k = a1.val ^^^ a2.val) := by
  decide +kernel

private theorem mul6_typeL_nz_check :
    ∀ b1 b2 : Fin 64, 0 < b1.val → b1.val < b2.val →
      let s := sig4Nat mul6QuadsL (q6Nat 6 6 b1.val) (q6Nat 6 6 b2.val)
      ∀ k : Fin 7, s = sig4Nat mul6QuadsL (qStarNat 6 6 (qStarPlane1 k)) (qStarNat 6 6 (qStarPlane2 k)) →
        ((qStarPlane1 k = b1.val ∨ qStarPlane1 k = b2.val ∨ qStarPlane1 k = b1.val ^^^ b2.val) ∧
         (qStarPlane2 k = b1.val ∨ qStarPlane2 k = b2.val ∨ qStarPlane2 k = b1.val ^^^ b2.val)) ∨
        ∃ p : Fin 3, ∃ x : Fin 8,
          x.val ≠ 1 <<< p.val ∧
          (1 <<< p.val = qStarPlane1 k ∨ 1 <<< p.val = qStarPlane2 k ∨ 1 <<< p.val = qStarPlane1 k ^^^ qStarPlane2 k) ∧
          (x.val = qStarPlane1 k ∨ x.val = qStarPlane2 k ∨ x.val = qStarPlane1 k ^^^ qStarPlane2 k) ∧
          (1 <<< p.val = b1.val ∨ 1 <<< p.val = b2.val ∨ 1 <<< p.val = b1.val ^^^ b2.val) ∧
          ((x.val + 8 * (1 <<< p.val)) = b1.val ∨ (x.val + 8 * (1 <<< p.val)) = b2.val ∨
           (x.val + 8 * (1 <<< p.val)) = b1.val ^^^ b2.val) := by
  intro b1 b2 hb1 hlt s k hk
  rw [mul6_qStarSig_eq k] at hk
  obtain ⟨c1, c2, hc1, hc12, hc23, hcsig, hcmem⟩ := canonPlane2_exists b1 b2 hb1 hlt
  rcases (mul6_typeL_canon_fast c1 hc1 c2 hc12 hc23).2 k (by rw [sig4Fast66Bits_eq, hcsig]; exact hk) with
    ⟨h1, h2⟩ | ⟨p, x, hne, hpP, hxP, hpB, hxpB⟩
  · exact Or.inl ⟨(hcmem _).mp h1, (hcmem _).mp h2⟩
  · exact Or.inr ⟨p, x, hne, hpP, hxP, (hcmem _).mp hpB, (hcmem _).mp hxpB⟩

private theorem mul6_cert : MulAsymOneSlackCert 6 6 where
  hna := by decide
  hnb := by decide
  hNotQ6 := by
    refine ⟨⟨2, by decide⟩, fun α β h => ?_⟩
    have h2 := congrFun h ⟨2, by decide⟩
    have h4 := congrFun h ⟨4, by decide⟩
    have heq2 : q6Mask 6 6 α β ⟨2, by decide⟩ = α 2 := by
      simp [q6Mask, Fin.sum_univ_three, placeMaskC, placeMaskCp]
    have heq4 : q6Mask 6 6 α β ⟨4, by decide⟩ = α 2 := by
      simp [q6Mask, Fin.sum_univ_three, placeMaskC, placeMaskCp]
    rw [heq2] at h2; rw [heq4] at h4
    have h01 : (1 : ZMod 2) = 0 := by
      calc (1 : ZMod 2) = Pi.single (M := fun _ => ZMod 2) (⟨2, by decide⟩ : Fin 11) 1 ⟨2, by decide⟩ := by simp
        _ = α 2 := h2.symm
        _ = Pi.single (M := fun _ => ZMod 2) (⟨2, by decide⟩ : Fin 11) 1 ⟨4, by decide⟩ := h4
        _ = 0 := by simp
    exact absurd h01 (by decide)
  hMinors2 := by
    intro m hm
    let k : Fin 2048 := ⟨natOfMask m, natOfMask_lt_6 m⟩
    have hk : ∀ a : Fin 8, k.val ≠ qStarNat 6 6 a.val := by
      intro a heq; apply hm (maskOfNat 3 a.val)
      rw [← mul6_qStar_eq a, ← heq, maskOfNat_natOfMask_6]
    have hany := mul6_minors2_check k hk
    rw [List.any_eq_true] at hany; rcases hany with ⟨p, hp_mem, hp_det⟩
    have hp_val : p.1.1 < 6 ∧ p.1.2 < 6 ∧ p.2.1 < 6 ∧ p.2.2 < 6 := by
      have hall : mul6Minors2.all (fun p => decide (p.1.1 < 6 ∧ p.1.2 < 6 ∧ p.2.1 < 6 ∧ p.2.2 < 6)) = true := by
        decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hall p hp_mem)
    exact ⟨![⟨p.1.1, hp_val.1⟩, ⟨p.1.2, hp_val.2.1⟩], ![⟨p.2.1, hp_val.2.2.1⟩, ⟨p.2.2, hp_val.2.2.2⟩],
      det2Bool_to_hankel_det m ⟨p.1.1, hp_val.1⟩ ⟨p.1.2, hp_val.2.1⟩ ⟨p.2.1, hp_val.2.2.1⟩ ⟨p.2.2, hp_val.2.2.2⟩ hp_det⟩
  hCase1 := by
    intro g _ _ hgrk2
    -- Universal annihilator `Λ = 108` kills EVERY `R_{≤ 4}` Hankel matrix on `Mul₆`!
    refine ⟨maskOfNat 11 108, by intro h0; have := congrFun h0 ⟨2, by decide⟩; revert this; decide, ?_⟩
    intro m hm
    have hm_rk4 : HasAltRankLe 4 (altMat (mulQuadMask 6 6 m)) := by
      rcases hm with h2 | h2
      · unfold HasAltRankLe at h2 ⊢; omega
      · have heq_mat : altMat (mulQuadMask 6 6 m) = altMat (mulQuadMask 6 6 m + g) + altMat g := by
          rw [altMat_add_6, add_assoc]; ext i j; simp [Matrix.add_apply, z2_add_self_6]
        rw [heq_mat]; exact hasAltRankLe_add_6 h2 hgrk2
    have hmem : natOfMask m ∈ ([0, 1, 2, 3, 512, 682, 877, 1023, 1024, 1025, 1365, 1462, 1536, 1755, 2046, 2047] : List ℕ) := by
      apply mul6_minors3_check ⟨natOfMask m, natOfMask_lt_6 m⟩
      rw [List.all_eq_true]; intro p hp
      have hpv : p.1.1 < 6 ∧ p.1.2.1 < 6 ∧ p.1.2.2 < 6 ∧ p.2.1 < 6 ∧ p.2.2.1 < 6 ∧ p.2.2.2 < 6 := by
        have hall : mul6Minors3.all (fun p => decide (p.1.1 < 6 ∧ p.1.2.1 < 6 ∧ p.1.2.2 < 6 ∧
            p.2.1 < 6 ∧ p.2.2.1 < 6 ∧ p.2.2.2 < 6)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hall p hp)
      cases hd : det3Bool (natOfMask m) p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2
      · rfl
      · exact absurd hm_rk4 (det3Bool_to_not_hasAltRankLe4 (na := 6) (nb := 6) m ⟨p.1.1, hpv.1⟩ ⟨p.1.2.1, hpv.2.1⟩
          ⟨p.1.2.2, hpv.2.2.1⟩ ⟨p.2.1, hpv.2.2.2.1⟩ ⟨p.2.2.1, hpv.2.2.2.2.1⟩
          ⟨p.2.2.2, hpv.2.2.2.2.2⟩ hd)
    have hpar : parityBits 11 (108 &&& natOfMask m) = false := by
      have hchk : ∀ x ∈ ([0, 1, 2, 3, 512, 682, 877, 1023, 1024, 1025, 1365, 1462, 1536, 1755, 2046, 2047] : List ℕ),
          parityBits 11 (108 &&& x) = false := by decide +kernel
      exact hchk (natOfMask m) hmem
    rw [← maskOfNat_natOfMask_6 m, dotProduct_maskOfNat_6, hpar]; rfl
  hTypeF_deg4 := by
    intro m α β hm hq
    have hg : natOfMask α < 8 := natOfMask_lt_6 α; have hd : natOfMask β < 8 := natOfMask_lt_6 β
    let ab : Fin 64 := ⟨natOfMask α + 8 * natOfMask β, by omega⟩
    have hq_nat : natOfMask (q6Mask 6 6 α β) = q6Nat 6 6 ab.val := by
      have h1 := mul6_q6_eq ab
      have hmod : ab.val % 8 = natOfMask α := by simp [ab, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg]
      have hdiv : ab.val / 8 = natOfMask β := by
        simp [ab, Nat.add_mul_div_left _ _ (by decide : 0 < 8), Nat.div_eq_of_lt hg]
      rw [hmod, hdiv, maskOfNat_natOfMask_6 α, maskOfNat_natOfMask_6 β] at h1
      have hlt : q6Nat 6 6 ab.val < 2 ^ 11 := by
        have hall : ∀ x : Fin 64, q6Nat 6 6 x.val < 2 ^ 11 := by decide +kernel
        exact hall ab
      rw [← h1, natOfMask_eq_of_lt_6 hlt]
    have hab_pos : 0 < ab.val := by
      by_contra h0; have heq0 : ab.val = 0 := by omega
      apply hq; apply (natOfMask_eq_zero_iff_6 _).mp; rw [hq_nat, heq0]; decide
    have hperp : m 2 + m 4 ≠ 0 ∨ m 3 + m 5 ≠ 0 ∨ m 2 + m 6 ≠ 0 ∨ m 3 + m 7 ≠ 0 ∨ m 2 + m 8 ≠ 0 := by
      by_contra hall; push Not at hall
      have hm24 : m 4 = m 2 := (z2_eq_of_add_zero hall.1).symm
      have hm35 : m 5 = m 3 := (z2_eq_of_add_zero hall.2.1).symm
      have hm26 : m 6 = m 2 := (z2_eq_of_add_zero hall.2.2.1).symm
      have hm37 : m 7 = m 3 := (z2_eq_of_add_zero hall.2.2.2.1).symm
      have hm28 : m 8 = m 2 := (z2_eq_of_add_zero hall.2.2.2.2).symm
      have h2z : (2 : ZMod 2) = 0 := rfl
      apply hm ![m 0 + m 2, m 10 + m 2, m 2] ![m 1 + m 3, m 9 + m 3, m 3 + m 2]
      funext r
      fin_cases r <;>
        simp [q6Mask, Fin.sum_univ_three, placeMaskC, placeMaskCp, hm24, hm35, hm26, hm37, hm28] <;>
        (ring_nf; simp [h2z])
    rcases mul6_typeF_check ab hab_pos with ⟨hc20, hc40, hc68, hc136, hc260⟩
    rw [← hq_nat] at hc20 hc40 hc68 hc136 hc260
    rcases hperp with h20 | h40 | h68 | h136 | h260
    · refine deg4_elim_typeF m (q6Mask 6 6 α β) 20 _ hc20 ?_
      have hsum := sum_testBit_two (d := 11) ⟨2, by decide⟩ ⟨4, by decide⟩ m
      change (∑ r : Fin 11, boolToZ2 ((20 : ℕ).testBit r.val) * m r) = m 2 + m 4 at hsum
      rwa [hsum]
    · refine deg4_elim_typeF m (q6Mask 6 6 α β) 40 _ hc40 ?_
      have hsum := sum_testBit_two (d := 11) ⟨3, by decide⟩ ⟨5, by decide⟩ m
      change (∑ r : Fin 11, boolToZ2 ((40 : ℕ).testBit r.val) * m r) = m 3 + m 5 at hsum
      rwa [hsum]
    · refine deg4_elim_typeF m (q6Mask 6 6 α β) 68 _ hc68 ?_
      have hsum := sum_testBit_two (d := 11) ⟨2, by decide⟩ ⟨6, by decide⟩ m
      change (∑ r : Fin 11, boolToZ2 ((68 : ℕ).testBit r.val) * m r) = m 2 + m 6 at hsum
      rwa [hsum]
    · refine deg4_elim_typeF m (q6Mask 6 6 α β) 136 _ hc136 ?_
      have hsum := sum_testBit_two (d := 11) ⟨3, by decide⟩ ⟨7, by decide⟩ m
      change (∑ r : Fin 11, boolToZ2 ((136 : ℕ).testBit r.val) * m r) = m 3 + m 7 at hsum
      rwa [hsum]
    · refine deg4_elim_typeF m (q6Mask 6 6 α β) 260 _ hc260 ?_
      have hsum := sum_testBit_two (d := 11) ⟨2, by decide⟩ ⟨8, by decide⟩ m
      change (∑ r : Fin 11, boolToZ2 ((260 : ℕ).testBit r.val) * m r) = m 2 + m 8 at hsum
      rwa [hsum]
  hTypeL_deg4 :=
    build_hTypeL_deg4 mul6QuadsL (by decide +kernel) mul6_qStar_eq (by decide +kernel)
      mul6_q6_eq (by decide +kernel) mul6_typeL_zero_check mul6_typeL_plane_check mul6_typeL_nz_check
  hTypeL_deg3 :=
    build_hTypeL_deg3 (by decide) (by decide) mul6Deg3A mul6Deg3B mul6_deg3Q_eq
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  hTypeL_rat_no_rk4 := by
    intro m p cA cB hm hrk4 hne hmem
    have hr4 : natOfMask m ∈ ([0, 1, 2, 3, 512, 682, 877, 1023, 1024, 1025, 1365, 1462, 1536, 1755, 2046, 2047] : List ℕ) := by
      apply mul6_minors3_check ⟨natOfMask m, natOfMask_lt_6 m⟩
      rw [List.all_eq_true]; intro q hq
      have hqv : q.1.1 < 6 ∧ q.1.2.1 < 6 ∧ q.1.2.2 < 6 ∧ q.2.1 < 6 ∧ q.2.2.1 < 6 ∧ q.2.2.2 < 6 := by
        have hall : mul6Minors3.all (fun q => decide (q.1.1 < 6 ∧ q.1.2.1 < 6 ∧ q.1.2.2 < 6 ∧
            q.2.1 < 6 ∧ q.2.2.1 < 6 ∧ q.2.2.2 < 6)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hall q hq)
      cases hd : det3Bool (natOfMask m) q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2.1 q.2.2.2
      · rfl
      · exact absurd hrk4 (det3Bool_to_not_hasAltRankLe4 (na := 6) (nb := 6) m ⟨q.1.1, hqv.1⟩ ⟨q.1.2.1, hqv.2.1⟩
          ⟨q.1.2.2, hqv.2.2.1⟩ ⟨q.2.1, hqv.2.2.2.1⟩ ⟨q.2.2.1, hqv.2.2.2.2.1⟩
          ⟨q.2.2.2, hqv.2.2.2.2.2⟩ hd)
    have h3 : natOfMask m ∈ ([877, 1462, 1755] : List ℕ) := by
      have hnotQ6 : ∀ ab : Fin 64, natOfMask m ≠ q6Nat 6 6 ab.val := by
        intro ab heq; apply hm (maskOfNat 3 (ab.val % 8)) (maskOfNat 3 (ab.val / 8))
        rw [← mul6_q6_eq ab, ← heq, maskOfNat_natOfMask_6]
      have hchk : ∀ x ∈ ([0, 1, 2, 3, 512, 682, 877, 1023, 1024, 1025, 1365, 1462, 1536, 1755, 2046, 2047] : List ℕ),
          (∀ ab : Fin 64, x ≠ q6Nat 6 6 ab.val) → x ∈ ([877, 1462, 1755] : List ℕ) := by decide +kernel
      exact hchk (natOfMask m) hr4 hnotQ6
    have hhit : ∃ w ∈ ([7, 9, 18, 35, 448, 576, 1152, 2240] : List ℕ),
        dotProduct (cA • placeVecA 6 6 p + cB • placeVecB 6 6 p) (maskOfNat 12 w) ≠ 0 := by
      have hc : cA ≠ 0 ∨ cB ≠ 0 := by
        by_contra h0; push Not at h0; rcases h0 with ⟨rfl, rfl⟩; simp at hne
      have hchk : ∀ (p : Fin 3) (cA cB : ZMod 2), (cA ≠ 0 ∨ cB ≠ 0) →
          ∃ w ∈ ([7, 9, 18, 35, 448, 576, 1152, 2240] : List ℕ),
            dotProduct (cA • placeVecA 6 6 p + cB • placeVecB 6 6 p) (maskOfNat 12 w) ≠ 0 := by decide +kernel
      exact hchk p cA cB hc
    obtain ⟨w, hw_mem, hw_dot⟩ := hhit
    have hker_ok : altMulVecZeroBool 6 6 (natOfMask m) w = true := by
      have hchk : ∀ x ∈ ([877, 1462, 1755] : List ℕ), ∀ w ∈ ([7, 9, 18, 35, 448, 576, 1152, 2240] : List ℕ),
          altMulVecZeroBool 6 6 x w = true := by decide +kernel
      exact hchk (natOfMask m) h3 w hw_mem
    have hmul0 : altMat (mulQuadMask 6 6 m) *ᵥ maskOfNat 12 w = 0 := by
      rw [← maskOfNat_natOfMask_6 m]; exact altMulVec_eq_zero_of_bool hker_ok
    exact hw_dot (dotProduct_eq_zero_of_mem_colSpace_altMat_6 (mulQuadMask 6 6 m) hmem hmul0)

/-- **UNCONDITIONAL `Mul₆` MULTIPLICATIVE COMPLEXITY FLOOR (`13 ≤ MC(Mul₆)`):**
Every unrestricted-depth `MCCircuit 12 11` computing 6-bit binary polynomial multiplication
`polyMulF2 6 : 𝔽₂¹² → 𝔽₂¹¹` requires at least `13` `AND` gates (strictly exceeding input
bit-width `2n = 12`!) — proved unconditionally via 1-slack multiplicative closure with
universal Case-1 annihilator `Λ = 108`, ZERO SAT, ZERO `native_decide`. -/
theorem polyMulF2_6_mc_ge_13 (C : MCCircuit 12 11)
    (hC : ∀ x, C.eval x = polyMulF2 6 x) :
    13 ≤ C.mcSize :=
  mulAsym_mc_ge_r1_add_two mul6_cert C hC

/-- Full-`B₂` nonlinear-gate transfer: `13 ≤ C.nonlinearGateCount` for `Mul₆`. -/
theorem polyMulF2_6_b2_nonlinear_ge_13 (C : B2Circuit 12 11)
    (hC : ∀ x, C.eval x = polyMulF2 6 x) :
    13 ≤ C.nonlinearGateCount :=
  mulAsym_b2_nonlinear_ge_r1_add_two mul6_cert C hC

end RhoFloor.Mul6OneSlackFloor
