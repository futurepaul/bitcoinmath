module

public import RhoFloor.Frontier.Track67Simulation
public import RhoFloor.Frontier.Track67Flags

/-!
# Cut ranks and clean simulation with bounded scratch

Paper proofs from cave-math/geometry/reverse/ (commit 00150da).
-/

@[expose] public section
noncomputable section
namespace RhoFloor.Track67
open Finset Module Submodule

variable {X I J : Type} [Fintype X] [Nonempty X] [Fintype I] [Fintype J]
    {x y : Reg J X} {W : Space X} {t n L : ℕ}

omit [Nonempty X] [Fintype J] in
theorem cut_bound {P Q R : Space X} (h₁ : R ≤ P) (h₂ : R ≤ Q) :
    dim (P ⊔ Q) + dim R ≤ dim P + dim Q :=
  (Nat.add_le_add_left (finrank_mono (le_inf h₁ h₂)) _).trans
    (finrank_sup_add_finrank_inf_eq P Q).le

omit [Nonempty X] [Fintype J] in
theorem Path.capacity (p : Path x y t W) {w : ℕ}
    (h : dim (aff x) + dim (aff y) + t ≤ dim W + (w+1)) :
    dim (aff x) ≤ w+1 ∧ dim (aff y) ≤ w+1 := by
  have := p.bound; have := p.reverse.bound; omega

/-- At each binary concatenation the live wires lie in both child spans.
The same capacity inequality therefore passes to both children. -/
theorem Path.simulate (p : Path x y t W)
    (h : dim (aff x) + dim (aff y) + t ≤ dim W + (Fintype.card I+1)) :
    Move I (aff x) (aff y) t := by
  classical
  induction p with
  | skip => exact Move.same rfl _
  | step g hh he =>
    obtain ⟨hx,hy⟩ := (Path.step g hh he).capacity h
    exact simulate_gate g hh he hx hy
  | @seq x y z a b P Q p q ih jh =>
    have hc := cut_bound p.right q.left
    have := q.reverse.bound
    have := p.bound
    have hp : dim (aff x) + dim (aff y) + a ≤ dim P + (Fintype.card I+1) := by omega
    exact (ih hp).seq (jh (by omega)) (aff_one _) (p.capacity hp).2

theorem from_clean {s : ℕ} {F : Cube n → Cube n}
    (h : Reach (clean (s := s) id) (clean F) t) :
    ∃ C : CleanToffoliCircuit n, C.computes F ∧ C.toffolis ≤ t ∧ C.scratch = s := by
  obtain ⟨j,hj,W,⟨p⟩⟩ := h
  exact ⟨⟨s,j,_,W,p⟩,rfl,hj,rfl⟩

theorem compress {F : Equiv.Perm (Cube n)} (C : CleanToffoliCircuit n) (hc : C.computes F)
    (h : n+1+L ≤ dim C.W) :
    ∃ D : CleanToffoliCircuit n, D.computes F ∧ D.toffolis ≤ C.toffolis ∧
      D.scratch = C.toffolis-L := by
  have p := C.trace
  rw [show C.result = _ from hc] at p
  apply from_clean
  apply p.simulate _ _ _ (clean_span _ |>.trans (clean_span _).symm)
    (clean_span _ |>.trans (clean_span _).symm)
  rw [clean_span,clean_span,aff_dim Function.surjective_id,aff_dim F.surjective,
    Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  omega

theorem no_scratch {F : Equiv.Perm (Cube n)} (C : CleanToffoliCircuit n) (hc : C.computes F)
    (h : n+1+L ≤ dim C.W) (ht : C.toffolis = L) :
    ∃ D : CleanToffoliCircuit n, D.computes F ∧ D.toffolis ≤ L ∧ D.scratch = 0 := by
  simpa [ht] using compress C hc h

end RhoFloor.Track67
