module

public import RhoFloor.Frontier.Track62Moore
public import RhoFloor.Frontier.Track51.AllSExterior

/-! The Gold polar form and the affine restriction argument for Track 38 circuits. -/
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

section Restrict
omit [Fintype K]
private def affineOn (W : Subspace 𝔽 K) (f : K → Bool) :=
  ∃ (c : 𝔽) (l : Dual 𝔽 K), ∀ x ∈ W, boolToZ2 (f x) = c + l x

private theorem affine_eval {s : ℕ} {W : Subspace 𝔽 K} {w : K → Fin s → Bool}
    (hw : ∀ i, affineOn W (fun x => w x i)) (a : MCAffine s) :
    affineOn W (fun x => a.eval (w x)) := by
  unfold affineOn at hw
  choose c l h using hw
  refine ⟨boolToZ2 a.const + ∑ i, boolToZ2 (a.mask i) * c i,
    ∑ i, boolToZ2 (a.mask i) • l i, fun x hx => ?_⟩
  simp only [mcAffine_eval_z2, h _ x hx, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, mul_add, sum_add_distrib, add_assoc]

private def encode (b : Basis (Fin N) 𝔽 K) (x : K) : Fin N → Bool :=
  fun i => z2ToBool (b.repr x i)

variable [FiniteDimensional 𝔽 K] in
private theorem restrict_program (b : Basis (Fin N) 𝔽 K) {k : ℕ} (P : MCProgram N k) :
    ∃ W : Subspace 𝔽 K, N ≤ finrank 𝔽 W + k ∧
      ∀ i, affineOn W (fun x => P.evalWires (encode b x) i) := by
  induction P with
  | nil =>
    refine ⟨⊤, by simp [finrank_eq_card_basis b], fun i => ⟨0,b.coord i, fun x _ => ?_⟩⟩
    simp [encode, MCProgram.evalWires, Basis.coord_apply]
  | @snoc k P gate ih =>
    obtain ⟨W,hd,hw⟩ := ih
    obtain ⟨a,f,hf⟩ := affine_eval hw gate.left
    obtain ⟨c,g,hg⟩ := affine_eval hw gate.right
    refine ⟨W ⊓ LinearMap.ker f,?_,fun i => ?_⟩
    · have hr := f.finrank_range_add_finrank_ker
      have h1 : finrank 𝔽 (LinearMap.range f) ≤ 1 := by
        simpa using (LinearMap.range f).finrank_le
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker f)
      have h3 := (W ⊔ LinearMap.ker f : Subspace 𝔽 K).finrank_le
      omega
    · refine Fin.lastCases ?_ ?_ i
      · refine ⟨a*c,a • g,fun x hx => ?_⟩
        simp only [MCProgram.evalWires, Fin.snoc_last, boolToZ2_and, hf x hx.1, hg x hx.1,
          LinearMap.mem_ker.mp hx.2, add_zero, LinearMap.smul_apply, smul_eq_mul, mul_add]
      · intro j
        obtain ⟨u,l,hl⟩ := hw j
        exact ⟨u,l,fun x hx => by simpa only [MCProgram.evalWires, Fin.snoc_castSucc] using hl x hx.1⟩
end Restrict

/-- The affine restriction proof of the half-rank bound in the Track 38
model. The range on the restriction lies in its dual annihilator. -/
theorem gold_half_rank (hc : Fintype.card K = 2^N) (ho : Odd N) (b : Basis (Fin N) 𝔽 K)
    {α : K} (ha : α ≠ 0) (R : MCCircuit N 1)
    (hR : ∀ x, boolToZ2 (R.eval x 0) = Algebra.trace 𝔽 K (α * decode b x ^ 3)) :
    N - 1 ≤ 2 * R.mcSize := by
  obtain ⟨W, hd, hw⟩ := restrict_program b R.prog
  obtain ⟨c,l,hl⟩ := affine_eval hw (R.outputs 0)
  have he (x : K) (hx : x ∈ W) : Algebra.trace 𝔽 K (α * x^3) = c + l x := by
    have h : decode b (encode b x) = x := by
      apply b.equivFun.injective
      rw [decode, LinearEquiv.apply_symm_apply]
      funext i; exact boolToZ2_z2ToBool _
    have e := hR (encode b x)
    rw [h] at e
    exact e.symm.trans (hl x hx)
  have hc0 : c = 0 := by simpa using (he 0 W.zero_mem).symm
  let M := (gold α).domRestrict W
  have hle : LinearMap.range M ≤ W.dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro y hy
    change gold α x.val y = 0
    rw [gold_apply, show α * (x.val * y^2 + x.val^2*y) =
        α * (x.val+y)^3 - α * x.val^3 - α * y^3 by
      let : CharP K 2 := charP_of_injective_algebraMap (algebraMap 𝔽 K).injective 2
      have h : (x.val+y)^2 = x.val^2 + y^2 := add_pow_char _ _ 2
      rw [pow_succ (x.val+y) 2,h]; ring,
      map_sub, map_sub, he _ (W.add_mem x.property hy), he _ x.property, he _ hy, map_add, hc0]
    abel
  have hker : finrank 𝔽 (LinearMap.ker M) ≤ 1 := by
    obtain ⟨z,_,hz⟩ := gold_radical hc ho ha
    by_cases h : LinearMap.ker M = ⊥
    · rw [h, finrank_bot]; omega
    obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    have hvz := ((hz v).mp (LinearMap.mem_ker.mp hv)).resolve_left
      (fun e => hn (Subtype.ext e))
    have hs : M.ker ≤ Submodule.span 𝔽 {v} := by
      intro w hw
      rcases (hz w).mp (LinearMap.mem_ker.mp hw) with he|he
      · rw [show w = 0 from Subtype.ext he]; exact Submodule.zero_mem _
      · rw [show w = v from Subtype.ext (he.trans hvz.symm)]
        exact Submodule.subset_span (Set.mem_singleton _)
    exact (Submodule.finrank_mono hs).trans (by rw [finrank_span_singleton hn])
  have h1 := Submodule.finrank_mono hle
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [finrank_eq_card_basis b, Fintype.card_fin] at h2
  have h3 := M.finrank_range_add_finrank_ker
  have h4 : finrank 𝔽 (LinearMap.range M) + finrank 𝔽 W ≤ N := by rw [← h2, add_comm]; exact Nat.add_le_add_left h1 _
  omega

end
end RhoFloor.Track62
