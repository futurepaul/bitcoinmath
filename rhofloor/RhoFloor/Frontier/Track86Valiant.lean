module

public import RhoFloor.Frontier.Track86UVLaw

@[expose] public section
namespace RhoFloor.Track86
open Matrix Finset Track73
open scoped Matrix
noncomputable section

namespace UV
open Track81
variable {n r : ℕ} (y : Leaf n r → Bool)

abbrev Node (r : ℕ) := Fin r ⊕ Fin (r-3)

def node (c : Cell n) : Node r → Index n r
  | .inl k => some (.inr (c,k))
  | .inr k => some (.inl (.inr (.inr (c,k))))

private theorem triangular : UnitLower (row y) stage := by
  constructor
  · rintro (_|a|e) <;> simp [row]
  rintro (_|a|e) (_|b|f) <;> simp [stage,row,Pi.single_apply]

theorem pivot_floor (i : Index n r) : 1/6 ≤ pivot i := by
  rcases i with _|(_|_|_)|_ <;> norm_num [pivot,prob]

theorem leaf_equations (e : Leaf n r) :
    quadEq (ldl (row y) pivot) none (some (.inl (ua e))) (some (.inl (va e)))
      (some (.inr e)) (y e) := by
  cases h : y e <;> norm_num [quadEq,ldl_entry,row,add_dotProduct,mulVec_diagonal,
    pivot,ua,va,prob,h,sign]

private theorem centered (c : Cell n) (i : Node r) :
    ldl (row y) pivot none (node c i) = 0 := by
  cases i <;> norm_num [ldl_entry,row,node,mulVec_diagonal,pivot,prob]

private theorem orth (c : Cell n) (i j : Node r) (h : i ≠ j) :
    ldl (row y) pivot (node c i) (node c j) = 0 := by
  cases i <;> cases j <;> simp at h <;>
    norm_num [ldl_entry,row,node,add_dotProduct,mulVec_diagonal,ua,va,pivot,prob,
      Pi.single_apply,h]

theorem node_equations (c : Cell n) (w : Fin 3 ↪ Node r) (s : Bool) :
    xorEq (ldl (row y) pivot) none (node c (w 0)) (node c (w 1)) (node c (w 2)) s := by
  rw [xorEq,orth _ _ _ _ (w.injective.ne (by decide : (0:Fin 3) ≠ 1)),
    orth _ _ _ _ (w.injective.ne (by decide : (1:Fin 3) ≠ 2)),
    orth _ _ _ _ (w.injective.ne (by decide : (2:Fin 3) ≠ 0))]
  simp [centered]

theorem valiant_pd (hn : 1 ≤ n) (hr : 3 ≤ r)
    (tree : Cell n → Fin (r-2) → Fin 3 ↪ Node r) (s : Cell n → Fin (r-2) → Bool) :
    let X := ldl (row y) pivot
    UnitLower (row y) stage ∧ X.PosDef ∧
    (∀ i : Index n r, 1/6 ≤ pivot i ∧ X i i = 1) ∧
    (∃ i : Index n r, pivot i = 1/6) ∧
    (∀ e : Leaf n r, quadEq X none (some (.inl (ua e))) (some (.inl (va e)))
      (some (.inr e)) (y e)) ∧
    (∀ c k, xorEq X none (node c (tree c k 0)) (node c (tree c k 1))
      (node c (tree c k 2)) (s c k)) ∧
    (∀ i j, X i j = (law y).e (fun x => liftSign x i * liftSign x j)) := by
  let i : Fin n := ⟨0,hn⟩
  let k : Fin r := ⟨0,by omega⟩
  refine ⟨triangular y,ldl_pd _ _ _ (triangular y) (fun a =>
    lt_of_lt_of_le (by norm_num) (pivot_floor a)), fun a => ⟨pivot_floor a,?_⟩,
    ⟨some (.inr ((i,i),k)),rfl⟩,leaf_equations y,fun c q => node_equations y c (tree c q) _,
    fun a b => (true_gram y a b).symm⟩
  rw [← true_gram]
  simpa only [← sq,lift_square] using (law y).const 1

end UV
