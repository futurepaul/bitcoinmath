module
public import RhoFloor.Frontier.Track111Paths

@[expose] public section
noncomputable section
namespace RhoFloor.Track111
open Finset Real Filter

open Module

def localBits (a s w P : ℕ) := (3*a+10)*s + 6*w*(P-1) + (2*a+1)*P

theorem ordinary_payload (a g v : ℕ) :
    (3*a+4)*g + 6*(v+g) = (3*a+10)*g + 6*v := by ring

theorem raw_payload (a g v r Q w : ℕ) (keep : r ≤ w) (hw : w ≤ g)
    (threshold : Q ≤ (3*a+10)*(g-w)) :
    (3*a+4)*r + v + Q ≤ (3*a+10)*g + 6*v := by
  have h := Nat.mul_le_mul_left (3*a+10) keep
  rw [Nat.mul_sub] at threshold
  have := Nat.mul_le_mul_left (3*a+10) hw
  have := (Nat.le_sub_iff_add_le this).mp threshold
  nlinarith

theorem total_bits {P a s w : ℕ} (g v : Fin P → ℕ) (birth : ∑ i, g i ≤ s)
    (live : ∑ i, v i ≤ w*(P-1)) :
    (∑ i, ((3*a+10)*g i + 6*v i + (2*a+1))) ≤ localBits a s w P := by
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,
    card_univ,Fintype.card_fin,smul_eq_mul, mul_comm P,localBits, mul_assoc 6]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ birth)
    (Nat.mul_le_mul_left _ live)) _

theorem affine_expansion {I J : Type} [Fintype I] [Fintype J]
    (f : I → Bit) (g : J → Bit) (a : I → Bit) (b : J → Bit) :
    (∑ i, a i * f i) * (∑ j, b j * g j) =
      ∑ i, ∑ j, (a i * b j) * (f i * g j) := by
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intros
  ring

theorem exception_dimension {V : Type} [AddCommGroup V] [Module Bit V]
    [FiniteDimensional Bit V] (span exc : Submodule Bit V) {M P Q : ℕ}
    (base : finrank Bit span ≤ M/2) (exceptions : finrank Bit exc ≤ Q*(P/4)) :
    finrank Bit ↥(span ⊔ exc) ≤ M/2 + Q*(P/4) := by
  have := Submodule.finrank_sup_add_finrank_inf_eq span exc
  omega

def walk {X : Type} (next : X → Bool → X) (mass : X → ℕ) (x : X) : ℕ → X
  | 0 => x
  | n+1 =>
    let y := walk next mass x n
    next y (decide (mass (next y true) < mass (next y false)))

theorem walk_halves {X : Type} (next : X → Bool → X) (mass : X → ℕ) (x : X)
    (add : ∀ y, mass (next y false) + mass (next y true) = mass y) (n : ℕ) :
    mass (walk next mass x n) * 2^n ≤ mass x := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    let y := walk next mass x n
    have h : mass (walk next mass x (n+1))*2 ≤ mass y := by
      have := add y
      simp only [walk,← show y = walk next mass x n from rfl]
      by_cases h : mass (next y true) < mass (next y false) <;> simp [h] <;> omega
    rw [pow_succ',← mul_assoc]
    exact (Nat.mul_le_mul_right _ h).trans ih

theorem singleton {X : Type} (next : X → Bool → X) (mass : X → ℕ) (x : X)
    (add : ∀ y, mass (next y false) + mass (next y true) = mass y)
    {a s w M Q P B N H : ℕ} (extraUnion : ℕ)
    (root : mass x ≤ 2^(B*N+1+H) *
      (2^localBits a s w P + 2^(P+M/2+Q*(P/4))) + extraUnion)
    (room : 2^(B*N+1+H) *
      (2^localBits a s w P + 2^(P+M/2+Q*(P/4))) + extraUnion < 2^M) :
    mass (walk next mass x M) = 0 := by
  have h := (walk_halves next mass x add M).trans_lt (root.trans_lt room)
  exact Nat.eq_zero_of_not_pos fun p => (not_lt.mpr (Nat.le_mul_of_pos_left _ p)) h

theorem tree_count (nodes : ℕ → ℕ) (d : ℕ) (leaves : nodes 0 = d+2)
    (pair : ∀ n, nodes (n+1) = 16*nodes n^2) (D : ℕ) :
    nodes D = 16^(2^D-1) * (d+2)^(2^D) := by
  induction D with
  | zero => simp [leaves]
  | succ D ih =>
    rw [pair,ih,mul_pow,← pow_mul,← pow_mul,pow_succ,← mul_assoc,← pow_succ']
    have p : 0 < 2^D := by positivity
    rw [show (2^D-1)*2+1 = 2^D*2-1 by omega]

def orMasks (L j : ℕ) := ∑ i ∈ Icc 1 j, (i-1)*Nat.choose L i

def sparseBill (P Q L r j t : ℕ) :=
  P*(2*(Q/L+L)+r+orMasks L j+2*(Q/L)) + 2*(t/j) + 3*(P-1)

theorem sparse_price (P Q L r j t groups : ℕ) (packet : groups ≤ P*(Q/L)+t/j) :
    P*(2*(Q/L+L)+r+orMasks L j) + 2*groups + 3*(P-1) ≤ sparseBill P Q L r j t := by
  unfold sparseBill
  linarith

theorem many_tables {X : Type} [DecidableEq X] (D : Finset X) {r : ℕ}
    (encode : (Fin r → Bool) → X) (read : X → Fin r → Bool)
    (ok : ∀ p, encode p ∈ D) (correct : Function.LeftInverse read encode) :
    2^r ≤ D.card := by
  simpa [Fintype.card_fun] using card_le_card_of_injOn encode
    (s := univ) (fun p _ => ok p) correct.injective.injOn

theorem pivot_solution {I J Y : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [AddCommGroup Y] [Module Bit Y]
    (A : (I → Bit) →ₗ[Bit] Y) (put : J → I → Bit) (pivots : Finset I)
    (support : ∀ j i, i ∉ pivots → put j i = 0)
    (basis : ∀ x, ∃ c : J → Bit, ∑ j, c j • A (put j) = A x)
    (target : Y) (consistent : ∃ x, A x = target) :
    ∃ y, A y = target ∧ (univ.filter fun i => y i ≠ 0).card ≤ pivots.card := by
  obtain ⟨x,rfl⟩ := consistent
  obtain ⟨c,h⟩ := basis x
  refine ⟨∑ j, c j • put j, by rw [map_sum]; simpa only [map_smul] using h,?_⟩
  apply card_le_card
  intro i hi
  by_contra hp
  apply (mem_filter.mp hi).2
  simp [support _ i hp]

theorem strict_escape {X : Type} (D C V : Set X) (extendsOld : C ⊆ D) (realize : V ⊆ D)
    {H T W M D₀ : ℕ} (saving : V ⊆ C → 2^(M-D₀) ≤ (H*T*2^(2*W))^T)
    (separation : (H*T*2^(2*W))^T < 2^(M-D₀)) :
    C ⊂ D := ⟨extendsOld,fun h => (not_lt.mpr (saving (realize.trans h))) separation⟩

end RhoFloor.Track111
