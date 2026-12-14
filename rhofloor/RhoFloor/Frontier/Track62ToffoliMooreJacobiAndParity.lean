module

public import RhoFloor.Frontier.Track62Gold
public import RhoFloor.Frontier.Track62Parity

/-! Zero-initialized reversible circuits, their multiplicative complexity and
the degree-one-below-full derivative obstruction. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track62
open Frontier.Track38 Frontier.Track43 Frontier.Track51 Finset Matrix Module
local notation "𝔽" => ZMod 2
variable {N a : ℕ}

/-- The gate arguments are target first. The indices enforce genuine
reversible gates. Only the first N outputs are observed. -/
inductive ToffoliAncCircuit (N a : ℕ) where
  | start
  | flip (p : ToffoliAncCircuit N a) (t : Fin (N+a))
  | cnot (p : ToffoliAncCircuit N a) (t i : Fin (N+a)) (hi : t ≠ i)
  | tof (p : ToffoliAncCircuit N a) (t i j : Fin (N+a)) (hi : t ≠ i) (hj : t ≠ j) (hij : i ≠ j)

namespace ToffoliAncCircuit
def toffoliCount : ToffoliAncCircuit N a → ℕ
  | start => 0
  | flip p _ | cnot p _ _ _ => p.toffoliCount
  | tof p .. => p.toffoliCount + 1

def wires : ToffoliAncCircuit N a → (Fin N → Bool) → Fin (N+a) → Bool
  | start, x, i => if h : i.val < N then x ⟨i,h⟩ else false
  | flip p t, x, i => if i = t then !(p.wires x i) else p.wires x i
  | cnot p t j _, x, i => if i = t then xor (p.wires x i) (p.wires x j) else p.wires x i
  | tof p t j k _ _ _, x, i =>
    if i = t then xor (p.wires x i) (p.wires x j && p.wires x k) else p.wires x i

def computes (T : ToffoliAncCircuit N a) (f : (Fin N → Bool) → Fin N → Bool) :=
  ∀ x i, T.wires x (Fin.castAdd a i) = f x i


@[simp] private lemma mcAffConst_eval {k : ℕ} (c : Bool) (v : Fin k → Bool) :
    (mcAffConst c).eval v = c := by
  apply boolToZ2_injective; rw [mcAffine_eval_z2]; simp [mcAffConst]

@[simp] private lemma mcAffVar_eval {k : ℕ} (i : Fin k) (v : Fin k → Bool) :
    (mcAffVar i).eval v = v i := by
  apply boolToZ2_injective; rw [mcAffine_eval_z2]
  simp only [mcAffVar, boolToZ2_false, zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; have hne : (j == i) = false := beq_false_of_ne hji; simp [hne]
  · intro h; exact absurd (Finset.mem_univ i) h

@[simp] private lemma mcAffNot_eval {k : ℕ} (L : MCAffine k) (v : Fin k → Bool) :
    (mcAffNot L).eval v = !(L.eval v) := by
  apply boolToZ2_injective; rw [boolToZ2_not, mcAffine_eval_z2, mcAffine_eval_z2]
  simp only [mcAffNot, boolToZ2_not]; ring

@[simp] private lemma mcAffAdd_eval {k : ℕ} (L₁ L₂ : MCAffine k) (v : Fin k → Bool) :
    (mcAffAdd L₁ L₂).eval v = xor (L₁.eval v) (L₂.eval v) := by
  apply boolToZ2_injective; rw [boolToZ2_xor, mcAffine_eval_z2, mcAffine_eval_z2, mcAffine_eval_z2]
  simp only [mcAffAdd, boolToZ2_xor]
  have hsum : ∑ i : Fin k, (boolToZ2 (L₁.mask i) + boolToZ2 (L₂.mask i)) * boolToZ2 (v i) =
      (∑ i : Fin k, boolToZ2 (L₁.mask i) * boolToZ2 (v i)) +
      (∑ i : Fin k, boolToZ2 (L₂.mask i) * boolToZ2 (v i)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]; ring

@[simp] private lemma mcAffCastSucc_eval {k : ℕ} (L : MCAffine k) (v : Fin k → Bool) (b : Bool) :
    (mcAffCastSucc L).eval (Fin.snoc (α := fun _ => Bool) v b) = L.eval v := by
  apply boolToZ2_injective; rw [mcAffine_eval_z2, mcAffine_eval_z2, Fin.sum_univ_castSucc]
  simp [mcAffCastSucc]

theorem compileAll (T : ToffoliAncCircuit N a) :
    ∃ R : MCCircuit N (N+a), R.mcSize = T.toffoliCount ∧ ∀ x, R.eval x = T.wires x := by
  induction T with
  | start =>
    refine ⟨⟨0,.nil,fun i => if h : i.val < N then mcAffVar ⟨i.val,h⟩ else mcAffConst false⟩,
      rfl,fun x => ?_⟩
    funext i
    simp only [MCCircuit.eval, wires, MCProgram.evalWires]
    split <;> simp
  | flip p t ih =>
    obtain ⟨R,h,e⟩ := ih
    refine ⟨⟨_,R.prog,fun i => if i = t then mcAffNot (R.outputs i) else R.outputs i⟩,
      h,fun x => ?_⟩
    funext i
    simp only [wires, ← e, MCCircuit.eval]; split <;> simp
  | cnot p t j _ ih =>
    obtain ⟨R,h,e⟩ := ih
    refine ⟨⟨_,R.prog,fun i => if i = t then mcAffAdd (R.outputs i) (R.outputs j)
      else R.outputs i⟩,h,fun x => ?_⟩
    funext i
    simp only [wires, ← e, MCCircuit.eval]; split <;> simp
  | tof p t j k _ _ _ ih =>
    obtain ⟨R,h,e⟩ := ih
    refine ⟨⟨R.mcSize+1,.snoc R.prog ⟨R.outputs j,R.outputs k⟩,fun i =>
      if i = t then mcAffAdd (mcAffCastSucc (R.outputs i)) (mcAffVar (Fin.last _))
      else mcAffCastSucc (R.outputs i)⟩,congrArg Nat.succ h,fun x => ?_⟩
    funext i
    simp only [wires, ← e, MCCircuit.eval, MCProgram.evalWires]; split <;> simp

end ToffoliAncCircuit

theorem toffoliAncCircuit_to_mcCircuit (T : ToffoliAncCircuit N a) :
    ∃ R : MCCircuit N N, R.mcSize = T.toffoliCount ∧
      ∀ x i, R.eval x i = T.wires x (Fin.castAdd a i) := by
  obtain ⟨C,hc,he⟩ := T.compileAll
  exact ⟨⟨_,C.prog,fun i => C.outputs (Fin.castAdd a i)⟩,hc,
    fun x i => congrFun (he x) _⟩

section Field
variable {K : Type*} [Field K] [Fintype K] [Algebra 𝔽 K]

private theorem tracePrefix (b : Basis (Fin N) 𝔽 K) (hn : 1 ≤ N) (e D : ℕ)
    (obs : ∀ α : K, α ≠ 0 → ∀ R : MCCircuit N 1,
      (∀ x, boolToZ2 (R.eval x 0) = Algebra.trace 𝔽 K (α * decode b x ^ e)) → D < R.mcSize)
    (T : ToffoliAncCircuit N a) (hT : T.computes (powerPermBool b e)) :
    D + N ≤ T.toffoliCount := by
  obtain ⟨C,hc,he⟩ := toffoliAncCircuit_to_mcCircuit T
  rw [← hc]
  refine (prefix_lower_bound hn _ ?_).1 C (show C.computes (powerPermBool b e) from
    fun x => funext fun i => (he x i).trans (hT x i))
  intro c h R hs hr
  apply hs.not_gt
  exact obs (b.traceDual.equivFun.symm c) (by simpa only [ne_eq,
    LinearEquiv.map_eq_zero_iff] using h) R fun x =>
    (congrFun hr x).trans (trace_output b e c x)

omit [Fintype K] in
private theorem face_trace (b : Basis (Fin N) 𝔽 K) (α : K) (e : ℕ)
    (R : MCCircuit N 1) (h : ∀ x, boolToZ2 (R.eval x 0) =
      Algebra.trace 𝔽 K (α * decode b x ^ e)) (F : CoordFace N) :
    faceSum F (fun x => boolToZ2 (R.eval x 0)) =
      Algebra.trace 𝔽 K (α * ∑ x ∈ facePoints F, decode b x ^ e) := by
  simp only [faceSum, h, Finset.mul_sum, map_sum]

theorem gf2n_x_inv_toffoli_ge_2N_sub_3 (hn : 3 ≤ N) (hc : Fintype.card K = 2^N)
    (b : Basis (Fin N) 𝔽 K) (T : ToffoliAncCircuit N a)
    (hT : T.computes (powerPermBool b (2^N-2))) : 2*N-3 ≤ T.toffoliCount := by
  rw [show 2*N-3 = N-3+N by omega]
  refine tracePrefix b (by omega) _ _ ?_ T hT
  intro α ha R h
  by_contra! hs
  obtain ⟨_,_,hz⟩ := mcCircuit_topDegree_blade_det (D := N-2) (by omega) R (by omega)
  apply ha
  apply b.repr.injective
  ext i
  let F := zeroFace (univ.erase i)
  have hf : F.free.card = N-1 := by simp [F, zeroFace]
  have he := hz F (by unfold CoordFace.dim; omega)
  rw [face_trace b α _ R h] at he
  have ht := gf2n_invPow_topCoeffs_eq_dualMinors hc b F (fun _ : Fin 1 => i)
    (fun _ _ _ => Subsingleton.elim _ _) (by simp [F,zeroFace]) (by omega)
  simp only [Matrix.det_fin_one, Matrix.of_apply, Fin.val_zero, pow_zero, pow_one] at ht
  rw [ht] at he
  simpa [trace_coordinates] using he

private theorem rank_two (u v : Fin N → 𝔽) :
    (Matrix.of fun i j => u i * v j + v i * u j).rank ≤ 2 := by
  let A : Matrix (Fin N) (Fin 2) 𝔽 := Matrix.of fun i => ![u i,v i]
  let B : Matrix (Fin 2) (Fin N) 𝔽 := Matrix.of ![v,u]
  have h : (Matrix.of fun i j => u i * v j + v i * u j) = A*B := by
    ext i j
    simp [A,B,Matrix.mul_apply,Fin.sum_univ_two]
  rw [h]
  exact (rank_mul_le_left _ _).trans (by simpa using A.rank_le_card_width)

private theorem pair_face (hc : Fintype.card K = 2^N) (b : Basis (Fin N) 𝔽 K)
    (α : K) (i j : Fin N) (hij : i ≠ j) :
    Algebra.trace 𝔽 K (α * ∑ x ∈ facePoints (zeroFace ((univ.erase i).erase j)),
      decode b x ^ (2^N-4)) = goldMatrix b.traceDual α i j := by
  let : CharP K 2 := charP_of_injective_algebraMap (algebraMap 𝔽 K).injective 2
  let F := zeroFace ((univ.erase i).erase j)
  have hi : Function.Injective ![i,j] := by
    intro x y; fin_cases x <;> fin_cases y <;> simp [hij,Ne.symm hij]
  have hm : j ∈ univ.erase i := by simp [Ne.symm hij]
  have hn : 2 ≤ N := by have := Fin.val_ne_of_ne hij; omega
  have h := gf2n_invPow_topCoeffs_eq_dualMinors hc b F _ hi
    (by intro t; fin_cases t <;> simp [F,zeroFace])
    (by simp only [F,zeroFace,card_erase_of_mem hm,card_erase_of_mem (mem_univ i),
        card_univ,Fintype.card_fin]; omega)
  change Algebra.trace 𝔽 K (α * ∑ x ∈ facePoints F, decode b x ^ (2^N-2^2)) = _
  rw [h]
  simp [Matrix.det_fin_two, goldMatrix, gold_apply, sub_eq_add_neg, CharTwo.neg_eq]
  congr 2
  ring

theorem gf2n_x_m4_toffoli_ge_2N_sub_3 (hn : 5 ≤ N) (ho : Odd N)
    (hc : Fintype.card K = 2^N) (b : Basis (Fin N) 𝔽 K)
    (T : ToffoliAncCircuit N a) (hT : T.computes (powerPermBool b (2^N-4))) :
    2*N-3 ≤ T.toffoliCount := by
  rw [show 2*N-3 = N-3+N by omega]
  refine tracePrefix b (by omega) _ _ ?_ T hT
  intro α ha R h
  by_contra! hs
  obtain ⟨L,he,_⟩ := mcCircuit_topDegree_blade_det (D := N-2) (by omega) R (by omega)
  obtain ⟨u,v,huv⟩ := hodge_dual_cross_rank_le_two (by omega) L
  have eq : goldMatrix b.traceDual α = Matrix.of (fun i j => u i * v j + v i * u j) := by
    ext i j
    by_cases hij : i = j
    · subst j
      let : CharP K 2 := charP_of_injective_algebraMap (algebraMap 𝔽 K).injective 2
      simp [goldMatrix,gold_apply,mul_comm,CharTwo.add_self_eq_zero]
    let F := zeroFace ((univ.erase i).erase j)
    have hm : j ∈ univ.erase i := by simp [Ne.symm hij]
    let e : Fin (N-2) ≃ F.free := Fintype.equivOfCardEq (by
      simp only [F,zeroFace,Fintype.card_coe,card_erase_of_mem hm,card_erase_of_mem (mem_univ i),
        card_univ,Fintype.card_fin]; omega)
    exact (pair_face hc b α i j hij).symm.trans
      ((face_trace b α _ R h F).symm.trans ((he F e).trans (huv i j hij e)))
  have hr := gf2n_gold_symplectic_rank_eq_pred hc ho b.traceDual ha
  rw [eq] at hr
  have := rank_two u v
  omega

theorem gf2n_x3_toffoli_ge_three_halves (hn : 3 ≤ N) (ho : Odd N)
    (hc : Fintype.card K = 2^N) (b : Basis (Fin N) 𝔽 K)
    (T : ToffoliAncCircuit N a) (hT : T.computes (powerPermBool b 3)) :
    (3*N-3)/2 ≤ T.toffoliCount := by
  rw [show (3*N-3)/2 = (N-3)/2+N by omega]
  refine tracePrefix b (by omega) _ _ ?_ T hT
  intro α ha R h
  have := gold_half_rank hc ho b ha R h
  omega
end Field

def topPred (H : F2Fun N) (i : Fin N) := anfCoeff H (univ.erase i)

/-- The kernel is specified by the vanishing of all pair contractions.
This includes every direction if the top form vanishes. -/
theorem deg_pred_top_annihilator_diff_drop (hn : 3 ≤ N)
    (u : Fin N → Bool) (H : F2Fun N) (h : H ∈ PolyLe N (N-1))
    (hu : ∀ i j, boolToZ2 (u i) * topPred H j = boolToZ2 (u j) * topPred H i) :
    boolDiff u H ∈ PolyLe N (N-3) := by
  by_cases hz : ∀ i, u i = false
  · have he : boolDiff u H = 0 := by funext x; simp [boolDiff,hz]
    rw [he]; exact Submodule.zero_mem _
  push Not at hz
  obtain ⟨i,hi⟩ := hz
  let c := topPred H i
  let G := H + c • boolDiff u (monom univ)
  have hg : G ∈ PolyLe N (N-2) := by
    apply mem_polyLe_of_faceSum_zero
    · apply Submodule.add_mem
      · exact polyLe_mono (by omega) h
      · exact Submodule.smul_mem _ _ (boolDiff_mem_polyLe u (monom_mem_polyLe _ (by simp; omega)))
    intro S hs
    have hcard : (Sᶜ).card = 1 := by rw [card_compl, Fintype.card_fin]; omega
    obtain ⟨j,hj⟩ := card_eq_one.mp hcard
    have he : S = univ.erase j := by
      ext x; simpa using not_congr (show x ∈ Sᶜ ↔ x ∈ ({j} : Finset _) by rw [hj])
    change faceSum (zeroFace S) G = 0
    rw [show G = H + c • boolDiff u (monom univ) from rfl, faceSum_add, faceSum_smul,
      faceSum_zeroFace_boolDiff_monom _ _ _ (by simp; omega), he]
    have hd := hu i j
    rw [Bool.eq_true_of_not_eq_false hi, boolToZ2_true, one_mul] at hd
    change topPred H j + c * _ = 0
    simp [erase_inj univ (mem_univ _), hd, c, mul_comm]
  have hd := boolDiff_mem_polyLe (d := N-3) u (polyLe_mono (by omega) hg)
  simpa [G,boolDiff_add,boolDiff_smul,boolDiff_self] using hd

end RhoFloor.Track62
