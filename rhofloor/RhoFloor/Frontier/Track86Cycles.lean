module

public import RhoFloor.Frontier.Track86Edges

@[expose] public section
namespace RhoFloor.Track86
open Matrix Finset Track73
open scoped Matrix
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {l : ℕ}

def nextEdge (e : J × Fin l) : J × Fin l := (e.1,finRotate l e.2)

def cycleMap (s b d : J × Fin l → I) (x : Cube I) (e : J × Fin l) :=
  mux (x (s e)) (x (b e)) (x (b (nextEdge e))) (x (d e))

def stepSize (l : ℕ) : ℚ := 1/((l:ℚ)/2+2)

omit [Fintype I] in
theorem total_reward (b : J × Fin l → I) (h : Odd l) (x : Cube I) :
    (Fintype.card J : ℚ) ≤
      ∑ e, (reward x (b e) (b (nextEdge e)) - stepSize l*(1/2 + reward x (b e) (b (nextEdge e)))) := by
  rw [Fintype.sum_prod_type]
  apply le_trans (b := ∑ _j : J, (1:ℚ)) (by simp)
  apply sum_le_sum
  intro j _
  let t := fun k : Fin l => reward x (b (j,k)) (b (j,finRotate l k))
  have ht : 2 ≤ ∑ k, t k := (odd_reward (fun k => b (j,k)) (finRotate l)
    (by rwa [Fintype.card_fin]) x).1
  change 1 ≤ ∑ k, (t k - stepSize l*(1/2+t k))
  rw [sum_sub_distrib, ← Finset.mul_sum,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,stepSize]
  field_simp
  linarith only [ht,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℚ) l)]

/-- Each edge gets its own sign. The order may freely interleave different cycles. -/
theorem cycle_sweep [DecidableEq I] [DecidableEq J] (s b d : J × Fin l → I) (h : Odd l)
    (order : List (J × Fin l)) (ho : order.Nodup) (ha : ∀ e, e ∈ order)
    (hm : 0 < Fintype.card I) (hn : (50*l+200)*Fintype.card I < 36*Fintype.card J) :
    let u := stepSize l*9/10
    let U := fun e => unitV (d e)
    let V := fun e => unitV (b e) + unitV (b (nextEdge e))
    let B := fun e => dom 1 (U e) (V e)
    let E := fun e => cross (U e) (V e)
    let m := (Fintype.card I : ℚ)
    let ε := ((Fintype.card J:ℚ) - 5/2*(m/u))/(u*(m+1))
    let t := sweep B E (m/u) order (u • (ε • (1 : Mat I) + (order.map B).sum))
    t.2.1 ≤ m/u ∧ ∀ x, cycleMap s b d x ≠ t.1 := by
  intro u U V B E m ε t
  let f (x : Cube I) (e : J × Fin l) := reward x (b e) (b (nextEdge e)) -
    stepSize l*(1/2 + reward x (b e) (b (nextEdge e)))
  have hN : (50*(l:ℚ)+200)*m < 36*Fintype.card J := by unfold m; exact_mod_cast hn
  have budget : 5/2 * (m / u) < Fintype.card J := by
    unfold u stepSize; field_simp; linarith only [hN]
  have ht := aggregate_pass B E ⟨u,5/2,0⟩ f (Fintype.card J) (total_reward b h)
    (fun e => pair_major (by norm_num : (0:ℚ) < 1) (U e) (V e)) order ho ha
    (show 0 < u by unfold u stepSize; positivity) (by norm_num) budget spin spin_norm
    (fun x e y => cycleMap s b d x e = y) (by
      rintro x e y rfl
      refine edge_valid (stepSize l) (m/u) (by unfold stepSize; positivity) ?_ (s e) (b e) (b (nextEdge e)) (d e) x
      have ht : (1:ℚ) ≤ m := by unfold m; exact_mod_cast hm
      have hu : 0 < stepSize l := by unfold stepSize; positivity
      unfold u; field_simp; linarith only [ht])
  exact ⟨ht.1,fun x hx => ht.2 x (congrFun hx)⟩

theorem odd_cycles (s b d : J × Fin l → I) (h : Odd l) (hl : 3 ≤ l)
    (hm : 0 < Fintype.card I) (hn : (4*l-1)*Fintype.card I ≤ Fintype.card J) :
    Avoid (cycleMap s b d) := by
  classical
  have ht := Nat.mul_lt_mul_of_pos_right (show 50*l+200 < 36*(4*l-1) by omega) hm
  rw [mul_assoc] at ht
  exact ⟨_,(cycle_sweep s b d h univ.toList (nodup_toList _) (by simp)
    (hm) (ht.trans_le (Nat.mul_le_mul_left 36 hn))).2⟩

theorem cycle_constants : 4*3-1 = (11:ℕ) ∧ 4*5-1 = (19:ℕ) ∧ 4*7-1 = (27:ℕ) ∧
    11*3 = (33:ℕ) ∧ 19*5 = (95:ℕ) ∧ 27*7 = (189:ℕ) := by decide
