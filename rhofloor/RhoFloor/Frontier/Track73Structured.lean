module

public import RhoFloor.Frontier.Track73Annihilator

@[expose] public section
namespace RhoFloor.Track73
open Finset Module
noncomputable section

variable {I : Type} [Fintype I] {m n w : ℕ}

/-- Constants are kept separate. The affine relation need not be homogeneous. -/
theorem feature_avoid (a : Fin n → I → F) (b : Bits n) (v : Bits m → I → F)
    (hn : Fintype.card I < n) :
    ∃ y : Bits n, ∀ x, (fun i => b i + ∑ j, a i j * v x j) ≠ y := by
  classical
  have h : ¬ LinearIndependent F a := by
    intro hi
    have he := hi.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_fin] at he
    omega
  obtain ⟨c,hc,j,hj⟩ := Fintype.not_linearIndependent_iff.mp h
  refine ⟨b + Pi.single j 1, fun x hx => ?_⟩
  have he : (fun i => ∑ k, a i k * v x k) = Pi.single j 1 :=
    add_left_cancel (a := b) hx
  have hz (k) : ∑ i, c i * a i k = 0 := by
    simpa [sum_apply] using congrFun hc k
  have hsum : ∑ i, c i * (∑ k, a i k * v x k) = 0 := by
    simp_rw [Finset.mul_sum,← mul_assoc]
    rw [sum_comm]
    simp_rw [← Finset.sum_mul,hz,zero_mul,sum_const_zero]
  apply hj
  simpa [show ∀ i, (∑ k, a i k * v x k) = (Pi.single j (1 : F) : Bits n) i from
    fun i => congrFun he i,Pi.single_apply] using hsum

abbrev Edge (m : ℕ) := Fin m × Fin m

/-- A feature for each allowed polar parameter, with arbitrary affine tail. -/
def structured (P : I → Edge m → F) (a : Fin n → Fin m ⊕ I → F) (b : Bits n)
    (x : Bits m) (i : Fin n) :=
  b i + ∑ j, a i j * Sum.elim x
    (fun k => ∑ e : Edge m, P k e * x e.1 * x e.2) j

def toe (k : Fin m) (e : Edge (m+1)) : F :=
  if e.2.val = e.1.val + k.val + 1 then 1 else 0

def hankel (k : Fin m) (e : Edge (m+1)) : F :=
  if e.1 < e.2 ∧ e.1.val + e.2.val = 2*k.val+1 then 1 else 0

def band (k : Fin m × Fin w) (e : Edge m) : F :=
  if e.1 = k.1 ∧ e.2.val = e.1.val + k.2.val + 1 then 1 else 0

private theorem disjoint_basis [DecidableEq I] (P : I → Edge m → F) (pick : I → Edge m)
    (h : ∀ i j, P j (pick i) = if i = j then 1 else 0) :
    LinearIndependent F P := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  simpa [sum_apply,h] using congrFun hc (pick i)

theorem toe_dimension (m : ℕ) :
    finrank F (Submodule.span F (Set.range (@toe m))) = m := by
  have ht := disjoint_basis (@toe m) (fun i => (0,i.succ)) (by
    intro i j
    simp [toe,Fin.ext_iff])
  rw [finrank_span_eq_card ht,Fintype.card_fin]

theorem hankel_dimension (m : ℕ) :
    finrank F (Submodule.span F (Set.range (@hankel m))) = m := by
  have ht := disjoint_basis (@hankel m) (fun i => (i.castSucc,i.succ)) (by
    intro i j
    simp only [hankel,Fin.val_castSucc,Fin.val_succ,Fin.lt_def]
    split_ifs <;> first | rfl | omega)
  rw [finrank_span_eq_card ht,Fintype.card_fin]

theorem toe_avoid (a : Fin n → Fin (m+1) ⊕ Fin m → F) (b : Bits n)
    (hn : 2*(m+1) ≤ n) : ∃ y, ∀ x, structured toe a b x ≠ y := by
  apply feature_avoid a b (fun x : Bits (m+1) => Sum.elim x
    (fun k => ∑ e : Edge (m+1), toe k e * x e.1 * x e.2))
  simp only [Fintype.card_sum,Fintype.card_fin]; omega

theorem hankel_avoid (a : Fin n → Fin (m+1) ⊕ Fin m → F) (b : Bits n)
    (hn : 2*(m+1) ≤ n) : ∃ y, ∀ x, structured hankel a b x ≠ y := by
  apply feature_avoid a b (fun x : Bits (m+1) => Sum.elim x
    (fun k => ∑ e : Edge (m+1), hankel k e * x e.1 * x e.2))
  simp only [Fintype.card_sum,Fintype.card_fin]; omega

theorem band_avoid (a : Fin n → Fin m ⊕ (Fin m × Fin w) → F) (b : Bits n)
    (hn : (w+1)*m+1 ≤ n) : ∃ y, ∀ x, structured band a b x ≠ y := by
  apply feature_avoid a b (fun x : Bits m => Sum.elim x
    (fun k => ∑ e : Edge m, band k e * x e.1 * x e.2))
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  rw [add_mul,one_mul,mul_comm w] at hn
  omega
