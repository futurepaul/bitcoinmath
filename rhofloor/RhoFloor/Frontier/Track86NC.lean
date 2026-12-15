module

public import RhoFloor.Frontier.Track86Gates
public import RhoFloor.Frontier.Track66GateClassification

@[expose] public section
namespace RhoFloor.Track86
open Matrix Finset Track73
open scoped Matrix
noncomputable section

open Track57 Track60 Track66

private def boolOf (a : Bit) : Bool := decide (a = 1)

private theorem decode_bits (a b c d e f : Bit) :
    boolOf ((a+d)*(b+e)+c+f) =
      ((boolOf c ^^ boolOf f) ^^ ((boolOf a ^^ boolOf d) && (boolOf b ^^ boolOf e))) := by
  revert a b c d e f
  decide +kernel

theorem all_nc03 {m N : ℕ} (G : Printer m N) (hg : NC03 G)
    (hn : 15*m + 7 ≤ 2*N) : Avoid G := by
  classical
  have hm : 0 < m := by
    obtain ⟨w,_,_⟩ := hg ⟨0,by omega⟩
    exact Nat.zero_lt_of_lt (w 0).isLt
  let A : Finset (Fin N) := univ.filter fun i => Other fun x => G x i
  by_cases ha : 3*m ≤ A.card
  · apply on_subset A ha G
    intro w hw
    have hh : ∀ i, Other fun x => G x (w i) := fun i => (mem_filter.mp (hw i)).2
    unfold Other at hh
    choose e he using hh
    exact mixed_232_linear_3m_avoid (fun x => G x ∘ w) e hm le_rfl he
  have hb : 9*(m+1) ≤ 2*Aᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
  apply on_subset Aᶜ le_rfl G
  intro w hw
  have hh : ∀ i, Hard fun x => G x (w i) := by
    intro i
    obtain ⟨v,f,hf⟩ := hg (w i)
    exact (classify _ v f hf).resolve_left fun h =>
      mem_compl.mp (hw i) (mem_filter.mpr ⟨mem_univ _,h⟩)
  unfold Hard at hh
  choose a b c γ he using hh
  let F (x : Cube (Fin m)) i := (x (c i) ^^ boolOf (γ i)) ^^
    ((x (a i).1 ^^ boolOf (a i).2) && (x (b i).1 ^^ boolOf (b i).2))
  have hf (i) : Pinned 2 (fun x => F x i) :=
    ⟨(some (c i),boolOf (γ i)),[(some (a i).1,boolOf (a i).2),
      (some (b i).1,boolOf (b i).2)],rfl,by simp [F,literal]⟩
  obtain ⟨y,hy⟩ := pure03fc F hf (by simpa only [Fintype.card_fin])
  refine ⟨fun i => if y i then 1 else 0, fun x hx => hy (boolOf ∘ x) ?_⟩
  funext i
  have h := (he i x).symm.trans (congrFun hx i)
  have k := congrArg boolOf h
  rw [AndXor,lit,lit,decode_bits] at k
  exact k.trans (by cases y i <;> decide)
