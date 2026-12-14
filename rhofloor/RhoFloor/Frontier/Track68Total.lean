module

public import RhoFloor.Frontier.Track68Formula

/-! A disjoint product chain for every minterm makes the formula minimum total. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track68

namespace Minterms
variable {n : ℕ}

abbrev N (n : ℕ) := Fintype.card (Input n) * n

def pos (n : ℕ) : Input n × Fin n ≃ Fin (N n) :=
  (Equiv.prodCongr (Fintype.equivFin _) (Equiv.refl _)).trans finProdFinEquiv

def Next (u v : Input n × Fin n) := u.1 = v.1 ∧ u.2.val + 1 = v.2.val

open scoped Classical in
def chain (f : Input n → Bit) : Net n (N n) Bit where
  a i := let u := (pos n).symm i
         ⟨1 + u.1 u.2, Pi.single u.2 1,0⟩
  b i := let u := (pos n).symm i
         ⟨if u.2.val = 0 then 1 else 0, 0,
           fun j => if Next ((pos n).symm j) u then 1 else 0⟩
  out := ⟨0,0,fun j => let u := (pos n).symm j
                        if u.2.val + 1 = n then f u.1 else 0⟩

theorem legal (f : Input n → Bit) : (chain f).Legal := by
  intro i j hij
  refine ⟨rfl,?_⟩
  have he : ¬ Next ((pos n).symm j) ((pos n).symm i) := by
    intro h
    have lt : pos n ((pos n).symm j) < pos n ((pos n).symm i) := by
      generalize (pos n).symm j = a, (pos n).symm i = b at *
      change (finProdFinEquiv (Fintype.equivFin _ a.1,a.2)).val <
        (finProdFinEquiv (Fintype.equivFin _ b.1,b.2)).val
      rw [finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
      dsimp only
      rw [h.1, ← h.2]
      omega
    simp only [Equiv.apply_symm_apply] at lt
    exact hij.not_gt lt
  simp [chain,he]

theorem used (f : Input n → Bit) (i j : Fin (N n)) (s : Bool)
    (h : ((chain f).side j s).wire i ≠ 0) :
    s = false ∧ Next ((pos n).symm i) ((pos n).symm j) := by
  cases s <;> simp [Net.side,chain] at *
  exact h

theorem single (f : Input n → Bit) : (chain f).SingleUse := by
  intro i j s h
  obtain ⟨rfl,he⟩ := used f i j s h
  constructor
  · have hn : ((pos n).symm i).2.val + 1 ≠ n := he.2.trans_ne (Fin.isLt _).ne
    simp [chain,hn]
  · intro l b hb
    obtain ⟨rfl,hl⟩ := used f i l b hb
    exact ⟨(pos n).symm.injective (Prod.ext (he.1.symm.trans hl.1)
      (Fin.ext (he.2.symm.trans hl.2))),rfl⟩

def literal (x a : Input n) (k : ℕ) : Bit :=
  if h : k < n then 1 + a ⟨k,h⟩ + x ⟨k,h⟩ else 1

theorem product (f : Input n → Bit) (x a : Input n) (k : Fin n) :
    (chain f).run x (pos n (a,k)) = ∏ j ∈ Finset.range (k.val+1), literal x a j := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    rw [(chain f).run_fixed (legal f), Finset.prod_range_succ, mul_comm _ (literal x a k.val)]
    congr 1
    · simp [chain, Port.eval, literal]
    · generalize hw : (chain f).run x = w
      simp only [chain,Equiv.symm_apply_apply,Port.eval,zero_dotProduct,add_zero]
      rw [dotProduct]
      by_cases hk : k.val = 0
      · simp [hk,Next]
      · let l : Fin n := ⟨k.val-1,by omega⟩
        have hl : l.val+1 = k.val := by dsimp [l]; omega
        have hit : ∀ j, Next ((pos n).symm j) (a,k) ↔ j = pos n (a,l) := by
          intro j
          constructor
          · intro e
            exact (pos n).symm_apply_eq.mp (Prod.ext e.1 (Fin.ext (Nat.add_right_cancel
              (e.2.trans hl.symm))))
          · rintro rfl
            rw [Equiv.symm_apply_apply]
            exact ⟨rfl,hl⟩
        have e := ih l (by change l.val < k.val; omega)
        rw [hw,hl] at e
        simp [hit,hk,ite_mul,e]

theorem computes (f : Input n → Bit) (hn : 0 < n) : (chain f).eval = f := by
  funext x
  let l : Fin n := ⟨n-1,by omega⟩
  have hl : l.val+1 = n := by dsimp [l]; omega
  unfold Net.eval
  change (0 : Bit) + (0 : Input n) ⬝ᵥ x + _ = _
  rw [zero_dotProduct,zero_add,zero_add,dotProduct,← Equiv.sum_comp (pos n),Fintype.sum_prod_type]
  have cond : ∀ i : Fin n, i.val + 1 = n ↔ i = l :=
    fun i => ⟨fun h => Fin.ext (Nat.add_right_cancel (h.trans hl.symm)),fun e => e ▸ hl⟩
  have out : ∀ a i, (chain f).out.wire (pos n (a,i)) = if i = l then f a else 0 := by
    intro a i
    simp [chain,cond]
  simp only [out,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,product,hl]
  rw [Fintype.sum_eq_single x]
  · have e : ∀ j, literal x x j = 1 := by
      intro j
      simp [literal,add_assoc,CharTwo.add_self_eq_zero]
    simp [e]
  · intro a h
    obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr k.isLt),mul_zero]
    simp [literal,add_assoc,bit_diff hk,CharTwo.add_self_eq_zero]

end Minterms

theorem formula_total {n : ℕ} (f : Input n → Bit) : ∃ t, FormulaSize f t := by
  by_cases hn : 0 < n
  · exact ⟨_,Minterms.chain f,Minterms.legal f,Minterms.single f,Minterms.computes f hn⟩
  · let C : Net n 0 Bit := ⟨Fin.elim0,Fin.elim0,⟨f 0,0,0⟩⟩
    refine ⟨0,C,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
    funext x
    have hx : x = 0 := funext fun i => by have := i.isLt; omega
    simp [C,Net.eval,Port.eval,hx]

theorem formula_min {n : ℕ} (f : Input n → Bit) : rkKW f ≤ formulaMC f + 1 :=
  formula_bound (formula_total f)

end RhoFloor.Track68
