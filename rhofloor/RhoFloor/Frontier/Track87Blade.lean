module

public import RhoFloor.Frontier.Track87Tree

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
open Track67 Track72 Submodule
variable {n s : ℕ} {a f g : Word (Cube n)}

/-- Select the first child on the affine test's one-side. -/
def mux (a f g : Word (Cube n)) := a*f + (1+a)*g

inductive Piece (n : ℕ) : ℕ → Word (Cube n) → Prop
  | leaf {f : Word (Cube n)} : f ∈ inputs n → Piece n 0 f
  | node {s : ℕ} {a f g : Word (Cube n)} : a ∈ inputs n → Piece n s f → Piece n s g → Piece n (s+1) (mux a f g)

theorem piece_degree (h : Piece n s f) : f ∈ inputs n ^ (s+1) := by
  induction h with
  | leaf h => simpa using h
  | @node j a f g ha _ _ l r =>
    rw [pow_succ']
    exact add_mem (mul_mem_mul ha l) (mul_mem_mul (add_mem (one_le.mp (aff_one _)) ha) r)

/-- A nonconstant test at the root supplies a nonconstant affine annihilator
for multiplication into degree s+3. Here the entire tree has depth s+1. -/
theorem root_blade (ha : a ∈ inputs n) (hf : Piece n s f) (hg : Piece n s g) :
    mux a f g ∈ inputs n ^ (s+2) ∧ a * mux a f g ∈ inputs n ^ (s+2) := by
  refine ⟨piece_degree (.node ha hf hg),?_⟩
  rw [mux,mul_add,← mul_assoc,← mul_assoc,idem,mul_add,mul_one,idem,double,zero_mul,add_zero,
    pow_succ']
  exact mul_mem_mul ha (piece_degree hf)

def matching : List (ℕ × ℕ) :=
  [(0,1),(2,6),(3,11),(4,12),(5,7),(8,10),(9,13),(14,15)]

theorem no_closed_hyperplane :
    (∀ i : Fin 16, (matching.flatMap (fun p => [p.1,p.2])).count i.val = 1) ∧
    (matching.all fun p => [1,2,4,8].contains (p.1 ^^^ p.2)) = true ∧
    ∀ mask : Fin 16, mask.val ≠ 0 →
      (matching.any fun p => ((p.1 ^^^ p.2) &&& mask.val) != 0) = true := by decide +kernel

end RhoFloor.Track87
