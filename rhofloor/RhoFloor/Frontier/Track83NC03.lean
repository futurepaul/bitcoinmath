module

public import RhoFloor.Frontier.Track83Families
public import RhoFloor.Frontier.Track66GateClassification

@[expose] public section
namespace RhoFloor.Track83
open Track73 Finset Matrix
open scoped Matrix
noncomputable section

open Track57 Track60 Track66
variable {m N C : ℕ}

def toBool (x : Bit) := decide (x = 1)

def toBit (x : Bool) : Bit := if x then 1 else 0

private theorem bit_round (x : Bit) : toBit (toBool x) = x := by
  revert x; decide +kernel

private theorem bool_round (x : Bool) : toBool (toBit x) = x := by
  cases x <;> decide

theorem hard_shape {g : Dial m → Bit} (h : Hard g) :
    ShapeAt 3 (fun x => toBool (g (toBit ∘ x))) := by
  obtain ⟨a,b,c,t,h⟩ := h
  refine ⟨c,toBool t,[(a.1,toBool a.2),(b.1,toBool b.2)],rfl,fun x => ?_⟩
  have e (p q r : Bool) (u v w : Bit) :
      toBool ((toBit p + u)*(toBit q + v)+toBit r+w) =
      (r ^^ toBool w ^^ ((p ^^ toBool u) && (q ^^ toBool v))) := by
    revert p q r u v w; decide +kernel
  simp [h,AndXor,lit,e]

theorem nc03_lift (G : Printer m N) (hg : NC03 G) (hp : 2 ≤ C)
    (avoid : ∀ H : Cube (Fin m) → Cube (Fin (C*(m+1))), Family 3 H → Avoid H)
    (hn : (C+3)*m+(C-1) ≤ N) : Avoid G := by
  classical
  by_cases hm : 1 ≤ m
  · let A := univ.filter fun i => Other fun x => G x i
    by_cases ha : 3*m ≤ A.card
    · apply on_subset A ha G
      intro w hw
      have h : ∀ i, Other fun x => G x (w i) := fun i => (mem_filter.mp (hw i)).2
      unfold Other at h
      choose e he using h
      exact mixed_232_linear_3m_avoid (fun x => G x ∘ w) e hm le_rfl he
    have hb : C*(m+1) ≤ Aᶜ.card := by
      rw [card_compl,Fintype.card_fin]
      rw [Nat.add_mul] at hn
      rw [Nat.mul_add,Nat.mul_one]
      omega
    apply on_subset Aᶜ hb G
    intro w hw
    have hh : ∀ i, Hard fun x => G x (w i) := by
      intro i
      obtain ⟨v,f,hf⟩ := hg (w i)
      exact (classify _ v f hf).resolve_left fun e =>
        mem_compl.mp (hw i) (mem_filter.mpr ⟨mem_univ _,e⟩)
    obtain ⟨y,hy⟩ := avoid (fun x i => toBool (G (toBit ∘ x) (w i)))
      (fun i => hard_shape (hh i))
    refine ⟨toBit ∘ y,fun x hx => hy (toBool ∘ x) ?_⟩
    have e : toBit ∘ toBool ∘ x = x := funext fun _ => bit_round _
    funext i
    simp only [e,show G x (w i) = toBit (y i) from congrFun hx i,bool_round]
  by_cases h : N = 0
  · subst N
    have he : 0 < C-1 := by omega
    omega
  obtain ⟨w,_,_⟩ := hg ⟨0,by omega⟩
  exact False.elim (by have := (w 0).isLt; omega)

theorem nc03_22 (G : Printer m N) (hg : NC03 G)
    (hn : 22*m+18 ≤ N) : Avoid G :=
  nc03_lift (C := 19) G hg (by decide) (fun H h => pure19 H h (by simp)) hn

theorem nc03_15 (G : Printer m N) (hg : NC03 G)
    (hn : 15*m+11 ≤ N) : Avoid G :=
  nc03_lift (C := 12) G hg (by decide) (fun H h => pure12 H h (by simp)) hn

theorem nc03_12 (G : Printer m N) (hg : NC03 G)
    (hn : 12*m+8 ≤ N) : Avoid G :=
  nc03_lift (C := 9) G hg (by decide) (fun H h => pure9 H h (by simp)) hn
