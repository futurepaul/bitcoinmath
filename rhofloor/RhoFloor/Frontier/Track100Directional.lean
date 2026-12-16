module

public import Mathlib.RingTheory.Trace.Defs
public import RhoFloor.Frontier.Track100Moore
public import RhoFloor.Frontier.Track100Guard
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Module RhoFloor.Track67 Submodule
namespace RhoFloor.Track100

open Finset
open scoped Pointwise
variable {m k R : ℕ} {K : Type} [Field K]

def directionalPolynomial [NeZero R] (t : ℕ) (x : Fin R → K) :=
  ∑ J ∈ (univ : Finset (Fin R)).powersetCard t,
    x (∑ i ∈ J, i) * ∏ i ∈ J, x i ^ (2^(4*R-2-2*i.val)-1)

theorem rich_threshold (p H B₀ R k sum : ℕ) (hk : k = H*p+(R-H)*B₀+1)
    (h : 1 ≤ H) (dim : k-p ≤ sum) :
    (H-1)*p+(R-H)*B₀ < sum := by
  have e : (H-1)*p+p = H*p := by rw [← Nat.succ_mul,show (H-1).succ = H by omega]
  omega

variable [Algebra B K] [FiniteDimensional B K]

theorem many_products (hp : (finrank B K).Prime) (V : Fin R → Submodule B K)
    (I : Finset (Fin R)) (q : ℕ) (rich : ∀ i ∈ I, q+1 ≤ finrank B (V i)) :
    min (finrank B K) (I.card*q+1) ≤ finrank B ↥(∏ i ∈ I, V i : Submodule B K) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [prod_empty,one_eq_span,finrank_span_singleton one_ne_zero]
    simp
  | @insert i S fresh ih =>
    have a := rich i (by simp)
    have b := ih fun j hj => rich j (mem_insert_of_mem hj)
    have nz : V i ≠ ⊥ := by intro e; rw [e,finrank_bot] at a; omega
    have nz' : (∏ j ∈ S, V j) ≠ ⊥ := by
      intro e; rw [e,finrank_bot] at b
      have := hp.pos
      omega
    rw [prod_insert fresh,card_insert_of_notMem fresh,Nat.succ_mul]
    exact le_trans (by unfold B at *; omega) (prime_product_span hp _ _ nz nz')

theorem trace_product (hp : (finrank B K).Prime) (V : Fin R → Submodule B K)
    (I : Finset (Fin R)) (q : ℕ) (rich : ∀ i ∈ I, q+1 ≤ finrank B (V i))
    (room : finrank B K ≤ I.card*q+1) (L : K →ₗ[B] B) (ne : L ≠ 0) :
    ∃ z ∈ ∏ i ∈ I, (V i : Set K), L z ≠ 0 := by
  have lo := many_products hp V I q rich
  rw [min_eq_left room] at lo
  have full := eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) lo)
  by_contra! hn
  have sub : span B (∏ i ∈ I, (V i : Set K)) ≤ LinearMap.ker L :=
    span_le.mpr fun z hz => hn z hz
  rw [← Submodule.prod_span] at sub
  simp only [Submodule.span_eq,full,top_le_iff,LinearMap.ker_eq_top] at sub
  exact ne sub

/-- A nonempty instance of the polynomial transfer with both field blocks
varying. All positive powers act identically on the prime subfield. -/
theorem polynomial_example :
    let L := GaloisField 2 3
    let blocks := fun (x : Cube 2) (i : Fin 2) => algebraMap B L (x i)
    let f := fun x => Algebra.trace B L (directionalPolynomial 2 (blocks x))
    (finrank B L).Prime ∧ directional 2 f := by
  intro L blocks f
  have dim : finrank B L = 3 := GaloisField.finrank _ (by decide)
  have hp : (finrank B L).Prime := by rw [dim]; decide
  have one : Algebra.trace B L 1 = 1 := by
    have e := Algebra.trace_algebraMap (R := B) (S := L) 1
    rw [map_one,dim] at e
    exact e.trans (by decide)
  have eq : f = fun x : Cube 2 => x 0 * x 1 := by
    funext x
    have set : (univ : Finset (Fin 2)).powersetCard 2 = {univ} := by
      simpa using powersetCard_self (univ : Finset (Fin 2))
    simp only [f,directionalPolynomial,set,sum_singleton,Fin.prod_univ_two,Fin.sum_univ_two,zero_add]
    change Algebra.trace B L (blocks x 1 * (blocks x 0 ^ 63 * blocks x 1 ^ 15)) = _
    rcases bit (x 0) with a|a <;> rcases bit (x 1) with b|b <;> simp [blocks,a,b,one]
  have hard : directional 2 f := eq.symm ▸ two_point_example.1
  exact ⟨hp,hard⟩

end RhoFloor.Track100
