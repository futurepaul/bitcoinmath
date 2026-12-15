module

public import RhoFloor.Frontier.Track83Schedule
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
namespace RhoFloor.Track83
open Track73 Finset Matrix
open scoped Matrix
noncomputable section

theorem rank_bounds {ι : Type} [Fintype ι] (a : ℚ) (u v : Vec ι) :
    (pairB a u v).rank ≤ 2 ∧ (pairE u v).rank ≤ 2 := by
  let M : Matrix ι (Fin 2) ℚ := Matrix.of fun i j => if j = 0 then u i else v i
  let P : Matrix (Fin 2) ι ℚ := Matrix.of fun i j => if i = 0 then a/2*u j else v j/(2*a)
  let Q : Matrix (Fin 2) ι ℚ := Matrix.of fun i j => if i = 0 then v j/2 else u j/2
  have h₁ : pairB a u v = M*P := by
    ext i j
    simp [pairB,M,P,Matrix.mul_apply,Fin.sum_univ_two,vecMulVec,div_eq_mul_inv]
    ring
  have h₂ : pairE u v = M*Q := by
    ext i j
    simp [pairE,M,Q,Matrix.mul_apply,Fin.sum_univ_two,vecMulVec]
    ring
  rw [h₁,h₂]
  have hm : M.rank ≤ 2 := M.rank_le_card_width.trans (Fintype.card_fin _).le
  exact ⟨(rank_mul_le_left _ _).trans hm,(rank_mul_le_left _ _).trans hm⟩

/-- Telescoping form for any choice of shifts, including a nonzero residual. -/
theorem trace_budget {N d : ℕ} {u : ℚ} (ψ q c : ℕ → ℚ)
    (hstart : ψ 0 ≤ d/u) (hend : 0 ≤ ψ N)
    (hstep : ∀ i < N, ψ (i+1) + charge (q i) (c i) ≤ ψ i) :
    ∑ i ∈ range N, q i / (1+(1+c i)*q i) ≤ d/u := by
  have h := sum_le_sum (s := range N) (fun i hi => hstep i (mem_range.mp hi))
  rw [sum_add_distrib] at h
  have he := (sum_range_succ ψ N).symm.trans (sum_range_succ' ψ N)
  unfold charge at h
  linarith only [he,h,hstart,hend]

theorem start_budget {ι : Type} [Fintype ι] [DecidableEq ι] {D : Mat ι} (hd : D.PosSemidef)
    {u e : ℚ} (hu : 0 < u) (he : 0 < e) :
    let S := u • (e • (1 : Mat ι) + D)
    S.PosDef ∧ phi D S ≤ Fintype.card ι/u := by
  intro S
  have ht := (PosDef.one.smul he).add_posSemidef hd
  have hs : S.PosDef := ht.smul hu
  have hnn := weighted_nonneg (PosDef.one.smul he).posSemidef (qnn hs.inv.posSemidef)
  refine ⟨hs,?_⟩
  rw [← start_phi ht hu,phi,phi,add_mul,trace_add]
  exact le_add_of_nonneg_left hnn

/-- In a basis of the working space a positive part factoring through one
column per gate must span whenever it strictly dominates a PSD matrix. -/
theorem positive_rank_floor {ι J : Type} [Fintype ι] [Fintype J] (P : Matrix ι J ℚ)
    (Q : Matrix J ι ℚ) (D : Mat ι) (hd : D.PosSemidef) (h : (P*Q-D).PosDef) :
    Fintype.card ι ≤ Fintype.card J := by
  classical
  have hp : (P*Q).PosDef := by simpa using h.add_posSemidef hd
  rw [← rank_of_isUnit _ hp.isUnit]
  exact (rank_mul_le_left _ _).trans P.rank_le_card_width
