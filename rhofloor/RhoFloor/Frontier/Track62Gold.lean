module

public import RhoFloor.Frontier.Track62Moore
public import RhoFloor.Frontier.Track51.AllSExterior
public import RhoFloor.BeyondDegreeMCFloor.Symplectic

/-! The Gold polar form and direct instantiation of `BeyondDegreeMCFloor.mc_ge_half_symplectic_rank`
for Track 38 circuits. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track62
open Frontier.Track38 Frontier.Track51 Matrix Finset Module
attribute [-instance] AddSubgroupClass.instZModModule in
section
local notation "𝔽" => ZMod 2
variable {N : ℕ} {K : Type*} [Field K] [Fintype K] [Algebra 𝔽 K]

theorem mersenne_mod_three (ho : Odd N) : (2^N-1) % 3 = 1 := by
  obtain ⟨k,rfl⟩ := ho
  have h : 4^k ≡ 1 [MOD 3] := by simpa using (show 4 ≡ 1 [MOD 3] by decide).pow k
  change 4^k % 3 = 1 at h
  rw [pow_succ, pow_mul]
  norm_num
  omega

def gold (α : K) : K →ₗ[𝔽] K →ₗ[𝔽] 𝔽 := by
  let : CharP K 2 := charP_of_injective_algebraMap (algebraMap 𝔽 K).injective 2
  refine LinearMap.mk₂ 𝔽 (fun x y => Algebra.trace 𝔽 K (α * (x * y^2 + x^2 * y))) ?_ ?_ ?_ ?_
  · intro x y z
    rw [add_pow_char, ← map_add]
    congr 1; ring
  · intro c x y
    rcases z2_eq_zero_or_one c with rfl | rfl <;> simp
  · intro x y z
    rw [add_pow_char, ← map_add]
    congr 1; ring
  · intro c x y
    rcases z2_eq_zero_or_one c with rfl | rfl <;> simp

omit [Fintype K] in
theorem gold_apply (α x y : K) : gold α x y =
    Algebra.trace 𝔽 K (α * (x * y^2 + x^2 * y)) := rfl

private theorem trace_sq (x : K) : Algebra.trace 𝔽 K (x^2) = Algebra.trace 𝔽 K x := by
  simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] using
    Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic 𝔽 K) x

private theorem radical_iff {α x : K} (ha : α ≠ 0) (hx : x ≠ 0) :
    gold α x = 0 ↔ α * x ^ 3 = 1 := by
  let t := α * x ^ 3
  have eq (z : K) : gold α x (x*z) = Algebra.trace 𝔽 K ((t + t^2) * z^2) := by
    rw [gold_apply, add_mul, map_add, ← mul_pow, trace_sq, ← map_add]
    congr 1; dsimp [t]; ring
  constructor
  · intro h
    have ht : t + t^2 = 0 := by
      apply (traceForm_nondegenerate 𝔽 K).1
      intro y
      obtain ⟨z,rfl⟩ := (FiniteField.frobeniusAlgEquivOfAlgebraic 𝔽 K).surjective y
      rw [Algebra.traceForm_apply, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card,
        ← eq, h]; rfl
    have : t^2 = t := by
      let : CharP K 2 := charP_of_injective_algebraMap (algebraMap 𝔽 K).injective 2
      exact (neg_eq_of_add_eq_zero_right ht).symm.trans (CharTwo.neg_eq t)
    exact mul_left_cancel₀ (show t ≠ 0 from mul_ne_zero ha (pow_ne_zero _ hx))
      (show t*t = t*1 by rw [mul_one, ← sq, this])
  · intro h
    ext y
    let : CharP K 2 := charP_of_injective_algebraMap (algebraMap 𝔽 K).injective 2
    rw [← mul_div_cancel₀ y hx, eq, show t = 1 from h]
    simp [CharTwo.add_self_eq_zero]

omit [Algebra 𝔽 K] in
private theorem cube_equiv (hc : Fintype.card K = 2^N) (ho : Odd N) :
    (Nat.card Kˣ).Coprime 3 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_units, hc, Nat.coprime_comm,
    Nat.prime_three.coprime_iff_not_dvd]
  have := mersenne_mod_three ho
  omega

theorem gold_radical (hc : Fintype.card K = 2^N) (ho : Odd N) {α : K} (ha : α ≠ 0) :
    ∃ z : K, z ≠ 0 ∧ ∀ x, gold α x = 0 ↔ x = 0 ∨ x = z := by
  let e := powCoprime (cube_equiv hc ho)
  let z := e.symm (Units.mk0 α ha)⁻¹
  refine ⟨z, z.ne_zero, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  rw [radical_iff ha hx, or_iff_right hx]
  have hz : α * (z : K)^3 = 1 := by
    have h := congrArg Units.val (e.apply_symm_apply (Units.mk0 α ha)⁻¹)
    change (z : K)^3 = α⁻¹ at h
    rw [h, mul_inv_cancel₀ ha]
  constructor
  · intro h
    exact congrArg Units.val (show Units.mk0 x hx = z from e.injective
      (Units.ext (show x^3 = (z : K)^3 from mul_left_cancel₀ ha (h.trans hz.symm))))
  · rintro rfl; exact hz

def goldMatrix (b : Basis (Fin N) 𝔽 K) (α : K) : Matrix (Fin N) (Fin N) 𝔽 :=
  .of fun i j => gold α (b j) (b i)

omit [Fintype K] in
private theorem gold_ker (b : Basis (Fin N) 𝔽 K) (α : K) (v : Fin N → 𝔽) :
    (goldMatrix b α).mulVecLin v = 0 ↔ gold α (b.equivFun.symm v) = 0 := by
  have h (i) : (goldMatrix b α).mulVecLin v i = gold α (b.equivFun.symm v) (b i) := by
    simp [Matrix.mulVec, dotProduct, goldMatrix, Basis.equivFun_symm_apply, map_sum,
      LinearMap.sum_apply, mul_comm]
  constructor
  · intro hv
    apply b.ext
    intro i
    rw [← h, hv]; rfl
  · intro hv
    funext i; rw [h,hv]; rfl

theorem gf2n_gold_symplectic_rank_eq_pred (hc : Fintype.card K = 2^N)
    (ho : Odd N) (b : Basis (Fin N) 𝔽 K) {α : K} (ha : α ≠ 0) :
    (goldMatrix b α).rank = N - 1 := by
  obtain ⟨z,hz,he⟩ := gold_radical hc ho ha
  let M := (goldMatrix b α).mulVecLin
  have hm (v) : v ∈ LinearMap.ker M ↔ b.equivFun.symm v = 0 ∨ b.equivFun.symm v = z :=
    (gold_ker b α v).trans (he _)
  have hk : finrank 𝔽 (LinearMap.ker M) = 1 := by
    apply finrank_eq_one_iff'.mpr
    refine ⟨⟨b.equivFun z,(hm _).mpr (.inr (by simp))⟩, ?_, ?_⟩
    · intro h
      exact hz (b.equivFun.map_eq_zero_iff.mp (congrArg Subtype.val h))
    · intro v
      rcases (hm _).mp v.property with h|h
      · exact ⟨0,Subtype.ext (by simp [b.equivFun.symm.map_eq_zero_iff.mp h])⟩
      · exact ⟨1,Subtype.ext (by rw [one_smul]; exact (b.equivFun.symm_apply_eq.mp h).symm)⟩
  have h := M.finrank_range_add_finrank_ker
  rw [finrank_pi, Fintype.card_fin, hk] at h
  exact show finrank 𝔽 (LinearMap.range M) = N - 1 by omega

section BeyondDegreeBridge
omit [Fintype K] [Field K] [Algebra 𝔽 K]

private theorem layer_boolToZ2 (x : Bool) : FullBasisGateElimFloor.boolToZ2 x = boolToZ2 x := by
  cases x <;> rfl

/-- Translate a Track 38 `MCAffine` form to a `LayerSliceMCFloor.MCAffine` form. -/
def track38AffineToLayer {k : ℕ} (a : Frontier.Track38.MCAffine k) :
    LayerSliceMCFloor.MCAffine k :=
  ⟨a.const, a.mask⟩

private theorem track38AffineToLayer_eval {k : ℕ} (a : Frontier.Track38.MCAffine k)
    (v : Fin k → Bool) :
    (track38AffineToLayer a).eval v = a.eval v := by
  apply boolToZ2_injective
  rw [← layer_boolToZ2, LayerSliceMCFloor.MCAffine.boolToZ2_eval, mcAffine_eval_z2]
  simp only [LayerSliceMCFloor.MCAffine.evalZ2, track38AffineToLayer, layer_boolToZ2]

/-- Translate a Track 38 `MCProgram` to a `LayerSliceMCFloor.MCProgram` preserving gate count. -/
def track38ProgToLayer {n : ℕ} : {k : ℕ} →
    Frontier.Track38.MCProgram n k → LayerSliceMCFloor.MCProgram n k
  | 0, .nil => .empty
  | _ + 1, .snoc prev gate =>
      .gate (track38ProgToLayer prev)
        ⟨track38AffineToLayer gate.left, track38AffineToLayer gate.right⟩

private theorem track38ProgToLayer_evalWires {n : ℕ} : {k : ℕ} →
    (P : Frontier.Track38.MCProgram n k) → (x : Fin n → Bool) →
    (track38ProgToLayer P).allWires x = P.evalWires x
  | 0, .nil, _ => rfl
  | _ + 1, .snoc prev gate, x => by
      simp only [track38ProgToLayer, LayerSliceMCFloor.MCProgram.allWires,
        Frontier.Track38.MCProgram.evalWires, track38ProgToLayer_evalWires prev x,
        track38AffineToLayer_eval]

/-- Evaluation- and size-preserving translation from Track 38's `MCCircuit` to
`LayerSliceMCFloor.MCCircuit`. -/
def track38CircuitToLayer {n m : ℕ} (C : Frontier.Track38.MCCircuit n m) :
    LayerSliceMCFloor.MCCircuit n m :=
  ⟨C.mcSize, track38ProgToLayer C.prog, fun j => track38AffineToLayer (C.outputs j)⟩

theorem track38CircuitToLayer_eval {n m : ℕ} (C : Frontier.Track38.MCCircuit n m)
    (x : Fin n → Bool) :
    (track38CircuitToLayer C).eval x = C.eval x := by
  funext j
  simp only [track38CircuitToLayer, LayerSliceMCFloor.MCCircuit.eval,
    Frontier.Track38.MCCircuit.eval, track38ProgToLayer_evalWires, track38AffineToLayer_eval]

end BeyondDegreeBridge

/-- Boolean encoding of the Gold cubic trace form `x ↦ Tr(α · x³)` in basis `b`. -/
def goldBool (b : Basis (Fin N) 𝔽 K) (α : K) (x : Fin N → Bool) : Bool :=
  z2ToBool (Algebra.trace 𝔽 K (α * decode b x ^ 3))

section GoldDegree
omit [Fintype K]

private theorem decode_z2VecToBool (b : Basis (Fin N) 𝔽 K) (u : Fin N → 𝔽) :
    decode b (FullBasisGateElimFloor.z2VecToBool u) = b.equivFun.symm u := by
  unfold decode
  congr 1
  funext i
  exact boolToZ2_z2ToBool (u i)

private theorem trace_cube_diff (α x y : K) :
    Algebra.trace 𝔽 K (α * x ^ 3) + Algebra.trace 𝔽 K (α * (x + y) ^ 3) =
      Algebra.trace 𝔽 K (α * y ^ 3) + gold α x y := by
  let : CharP K 2 := charP_of_injective_algebraMap (algebraMap 𝔽 K).injective 2
  rw [gold_apply, ← map_add, ← map_add, pow_succ (x + y) 2, add_pow_char]
  congr 1
  calc α * x ^ 3 + α * ((x ^ 2 + y ^ 2) * (x + y))
      = (α * x ^ 3 + α * x ^ 3) + (α * y ^ 3 + α * (x * y ^ 2 + x ^ 2 * y)) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, zero_add]

private theorem goldBool_bilinearDeriv (b : Basis (Fin N) 𝔽 K) (α : K) (u v : Fin N → 𝔽) :
    BeyondDegreeMCFloor.bilinearDeriv (goldBool b α) u v =
      gold α (b.equivFun.symm u) (b.equivFun.symm v) := by
  unfold BeyondDegreeMCFloor.bilinearDeriv goldBool
  simp only [layer_boolToZ2, boolToZ2_z2ToBool, decode_z2VecToBool, map_add, map_zero,
    zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero]
  rw [add_comm _ (Algebra.trace 𝔽 K (α * b.equivFun.symm u ^ 3)), trace_cube_diff,
    add_right_comm, z2_add_self, zero_add]

/-- Exact correspondence between `BeyondDegreeMCFloor.symplecticMatrix` on `goldBool` and
`goldMatrix`. -/
theorem goldBool_symplecticMatrix_eq (b : Basis (Fin N) 𝔽 K) (α : K) :
    BeyondDegreeMCFloor.symplecticMatrix (goldBool b α) = goldMatrix b α := by
  ext i j
  rw [BeyondDegreeMCFloor.symplecticMatrix, Matrix.of_apply, goldBool_bilinearDeriv,
    goldMatrix, Matrix.of_apply]
  have hb (k : Fin N) : b.equivFun.symm (Pi.single k 1) = b k := by
    apply b.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    ext r
    simp [Pi.single_apply, eq_comm]
  rw [hb i, hb j, gold_apply, gold_apply]
  congr 2; ring

private theorem decode_update_add (b : Basis (Fin N) 𝔽 K) (x : Fin N → Bool) (i : Fin N) :
    decode b (Function.update x i true) = decode b (Function.update x i false) + b i := by
  apply b.equivFun.injective
  rw [map_add, decode, decode, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  funext r
  by_cases hr : r = i
  · subst hr; simp [Basis.equivFun_apply]
  · simp [Basis.equivFun_apply, hr]

/-- The Gold cubic trace form `x ↦ Tr(α · x³)` has Boolean ANF degree at most 2 in characteristic 2. -/
theorem goldBool_f2Degree_le_two (b : Basis (Fin N) 𝔽 K) (α : K) :
    LayerSliceMCFloor.f2Degree (goldBool b α) ≤ 2 := by
  rw [LayerSliceMCFloor.f2Degree_le_iff]
  intro S hS
  by_contra hgt
  have hcard : 3 ≤ S.card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hcard1 : 2 ≤ (S.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase i).card)
  have hcard2 : 1 ≤ ((S.erase i).erase j).card := by rw [Finset.card_erase_of_mem hj]; omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase i).erase j).card)
  have hne_ji : j ≠ i := (Finset.mem_erase.mp hj).1
  apply hS
  have hdiff1 (x : Fin N → Bool) :
      boolToZ2 (goldBool b α (Function.update x i false)) +
        boolToZ2 (goldBool b α (Function.update x i true)) =
      Algebra.trace 𝔽 K (α * (b i) ^ 3) +
        gold α (decode b (Function.update x i false)) (b i) := by
    simp only [goldBool, boolToZ2_z2ToBool, decode_update_add, trace_cube_diff]
  let g1 : (Fin N → Bool) → Bool := fun x =>
    z2ToBool (Algebra.trace 𝔽 K (α * (b i) ^ 3) +
      gold α (decode b (Function.update x i false)) (b i))
  have hg1 : FullBasisGateElimFloor.f2MonomialCoeff (goldBool b α) S =
      FullBasisGateElimFloor.f2MonomialCoeff g1 (S.erase i) := by
    rw [FullBasisGateElimFloor.f2MonomialCoeff_split _ _ hi]
    unfold FullBasisGateElimFloor.f2MonomialCoeff
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by
      simp only [layer_boolToZ2, g1, boolToZ2_z2ToBool, hdiff1]
  have hdiff2 (x : Fin N → Bool) :
      boolToZ2 (g1 (Function.update x j false)) + boolToZ2 (g1 (Function.update x j true)) =
      gold α (b j) (b i) := by
    simp only [g1, boolToZ2_z2ToBool]
    have hcomm (v : Bool) : Function.update (Function.update x j v) i false =
        Function.update (Function.update x i false) j v :=
      Function.update_comm hne_ji v false x
    rw [hcomm false, hcomm true, decode_update_add, map_add, LinearMap.add_apply]
    have h2 (z : 𝔽) : z + z = 0 := CharTwo.add_self_eq_zero z
    set c := Algebra.trace 𝔽 K (α * (b i) ^ 3)
    set t := gold α (decode b (Function.update (Function.update x i false) j false)) (b i)
    calc (c + t) + (c + (t + gold α (b j) (b i)))
        = (c + c) + (t + t) + gold α (b j) (b i) := by ring
      _ = gold α (b j) (b i) := by rw [h2, h2, zero_add, zero_add]
  let g2 : (Fin N → Bool) → Bool := fun _ => z2ToBool (gold α (b j) (b i))
  have hg2 : FullBasisGateElimFloor.f2MonomialCoeff g1 (S.erase i) =
      FullBasisGateElimFloor.f2MonomialCoeff g2 ((S.erase i).erase j) := by
    rw [FullBasisGateElimFloor.f2MonomialCoeff_split _ _ hj]
    unfold FullBasisGateElimFloor.f2MonomialCoeff
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by
      simp only [layer_boolToZ2, g2, boolToZ2_z2ToBool, hdiff2]
  rw [hg1, hg2, FullBasisGateElimFloor.f2MonomialCoeff_split _ _ hk]
  exact CharTwo.add_self_eq_zero _

end GoldDegree

/-- The half-rank lower bound in the Track 38 model, proved by translating directly into
`LayerSliceMCFloor.MCCircuit` and instantiating `BeyondDegreeMCFloor.mc_ge_half_symplectic_rank`. -/
theorem gold_half_rank (hc : Fintype.card K = 2^N) (ho : Odd N) (b : Basis (Fin N) 𝔽 K)
    {α : K} (ha : α ≠ 0) (R : MCCircuit N 1)
    (hR : ∀ x, boolToZ2 (R.eval x 0) = Algebra.trace 𝔽 K (α * decode b x ^ 3)) :
    N - 1 ≤ 2 * R.mcSize := by
  have hcomp : ∀ x, (track38CircuitToLayer R).eval x 0 = goldBool b α x := fun x => by
    rw [track38CircuitToLayer_eval]
    apply boolToZ2_injective
    rw [hR x, goldBool, boolToZ2_z2ToBool]
  have hlb := BeyondDegreeMCFloor.mc_ge_half_symplectic_rank
    (goldBool_f2Degree_le_two b α) (track38CircuitToLayer R) hcomp
  rw [goldBool_symplecticMatrix_eq, gf2n_gold_symplectic_rank_eq_pred hc ho b ha] at hlb
  exact hlb

end
end RhoFloor.Track62
