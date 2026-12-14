module

public import RhoFloor.Frontier.Track66Barrier
public import RhoFloor.Frontier.Track60NC03LinearAndTraceAvoid

@[expose] public section
/-- The function-level version of circuit range avoidance, also usable for binary words. -/
def RhoFloor.RangeAvoidanceDeepFloor.Avoids {X Y : Type} (G : X → Y) (y : Y) := ∀ x, G x ≠ y

namespace RhoFloor.Track66
open Matrix Finset Track57 Track60 RangeAvoidanceDeepFloor
open scoped Matrix
noncomputable section
variable {m N : ℕ}

structure AndXorGen (m N : ℕ) where
  a : Fin N → Lit m
  b : Fin N → Lit m
  c : Fin N → Fin m
  γ : Dial N

def AndXorGen.eval (G : AndXorGen m N) (x : Dial m) (i : Fin N) :=
  AndXor (G.a i) (G.b i) (G.c i) (G.γ i) x

def z (u : Bit) : ℚ := (-1)^u.val

theorem z_cases (u : Bit) : z u = 1 ∨ z u = -1 := by
  rcases bit_cases u with rfl|rfl <;> decide

theorem z_sq (u : Bit) : z u ^ 2 = 1 := by
  rcases z_cases u with h|h <;> rw [h] <;> norm_num

theorem z_add (u v : Bit) : z (u+v) = z u * z v := by
  rcases bit_cases u with rfl|rfl <;> rcases bit_cases v with rfl|rfl <;> norm_num [z, show (2 : Bit) = 0 by decide, show (1 : Bit).val = 1 by decide]
  rw [show (2 : Bit).val = 0 by decide, pow_zero]

theorem z_mul (u v : Bit) : z (u*v) = (1 + z u + z v - z u * z v)/2 := by
  rcases bit_cases u with rfl|rfl <;> rcases bit_cases v with rfl|rfl <;> norm_num [z, show (1 : Bit).val = 1 by decide]

theorem andXor_singleMatrix_factorization (a b : Lit m) (c : Fin m) (γ : Bit)
    (x : Dial m) (σ : ℚ) :
    σ * z (AndXor a b c γ x) = σ * z γ / 2 *
    (z (x c) * (1 + z a.2 * z (x a.1) + z b.2 * z (x b.1)) -
      z a.2 * z b.2 * z (x c) * z (x a.1) * z (x b.1)) := by
  simp only [AndXor, lit, z_add, z_mul]
  ring

abbrev Coord (m : ℕ) := Fin m ⊕ Option (Fin m)
def left (G : AndXorGen m N) (i : Fin N) : Vec (Coord m) :=
  Pi.single (.inl (G.c i)) 1

def right (G : AndXorGen m N) (i : Fin N) : Vec (Coord m) :=
  Pi.single (.inr none) 1 + Pi.single (.inr (some (G.a i).1)) (z (G.a i).2) +
    Pi.single (.inr (some (G.b i).1)) (z (G.b i).2)

/-- Clearing the common denominator √3 in the test vector keeps the proof rational. -/
def test (x : Dial m) : Vec (Coord m) :=
  Sum.elim (fun i => 3 * z (x i)) (fun i => Option.elim i 1 fun j => z (x j))

variable (G : AndXorGen m N) (x : Dial m)

theorem test_left (i : Fin N) : left G i ⬝ᵥ test x = 3 * z (x (G.c i)) := by
  rw [left, single_one_dotProduct]; rfl

theorem test_right (i : Fin N) :
    right G i ⬝ᵥ test x = 1 + z (lit (G.a i) x) + z (lit (G.b i) x) := by
  rw [right, add_dotProduct, add_dotProduct, single_one_dotProduct, single_dotProduct,
    single_dotProduct, lit, lit, z_add, z_add, mul_comm (z (G.a i).2), mul_comm (z (G.b i).2)]
  rfl

theorem test_norm : test x ⬝ᵥ test x = 10 * m + 1 := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_option, test, Sum.elim_inl, Sum.elim_inr,
    Option.elim_none, Option.elim_some, ← sq, mul_pow, z_sq, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

theorem reg_energy :
    test x ⬝ᵥ reg (left G) (right G) *ᵥ test x ≤ 3 * (6 * N + 4 * m + 1) := by
  have hh (i : Fin N) : test x ⬝ᵥ cov (left G i) (right G i) *ᵥ test x ≤ 18 := by
    rw [cov_q, test_left, test_right, mul_pow, z_sq]
    rcases z_cases (lit (G.a i) x) with ha|ha <;> rcases z_cases (lit (G.b i) x) with hb|hb <;>
      rw [ha,hb] <;> norm_num
  rw [reg, add_mulVec, one_mulVec, dotProduct_add, test_norm, sum_mulVec, dotProduct_sum]
  have hs := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  linarith only [hs, Nat.cast_nonneg (α := ℚ) m]

private theorem gate_lower (i : Fin N) {s : ℚ} (h : z (G.eval x i) = s * z (G.γ i)) :
    6 ≤ test x ⬝ᵥ (s • cross (left G i) (right G i)) *ᵥ test x := by
  have he : s = z (lit (G.a i) x * lit (G.b i) x) * z (x (G.c i)) := by
    rw [AndXorGen.eval, AndXor, z_add, z_add] at h
    exact mul_right_cancel₀ (show z (G.γ i) ≠ 0 by
      rcases z_cases (G.γ i) with h'|h' <;> simp [h']) h.symm
  rw [smul_mulVec, cross_mv, dotProduct_smul, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, dotProduct_comm (test x) (left G i),
    dotProduct_comm (test x) (right G i), test_left, test_right, he, z_mul]
  have h1 (a b c : ℚ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c^2 = 1) :
      6 ≤ (1+a+b-a*b)/2*c*((1+a+b)*(3*c)+3*c*(1+a+b)) := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> linarith only [hc]
  exact h1 _ _ _ (z_cases _) (z_cases _) (z_sq _)

def output (G : AndXorGen m N) (s : Fin N → ℚ) (i : Fin N) : Bit :=
  if s i * z (G.γ i) = 1 then 0 else 1

theorem sign_output (s : Fin N → ℚ) (hs : ∀ i, s i ^ 2 = 1) (i : Fin N) :
    z (output G s i) = s i * z (G.γ i) := by
  have he : (s i * z (G.γ i))^2 = 1 := by rw [mul_pow, hs, z_sq, one_mul]
  unfold output
  split
  · next h => rw [h]; decide
  · next h =>
      rw [show z 1 = -1 by decide]
      rcases sq_eq_one_iff.mp he with he|he
      · contradiction
      exact he.symm

theorem certificate_avoid {T : ℕ} {u : ℚ} (hu : 0 ≤ u)
    (hn : u * (6*N + 4*m + 1) < 2*T) {L : Finset (Fin N)} (hL : L.card = T)
    {s : Fin N → ℚ} (hs : ∀ i, s i^2 = 1)
    (hp : (u • reg (left G) (right G) - signedSum (left G) (right G) L s).PosDef) :
    ∃ ystar, Avoids G.eval ystar := by
  refine ⟨output G s, fun x he => ?_⟩
  have hh := qnn hp.posSemidef (test x)
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    signedSum, sum_mulVec, dotProduct_sum] at hh
  have hl := sum_le_sum (s := L) fun i _ =>
    gate_lower G x i (s := s i) (by rw [he]; exact sign_output G s hs i)
  rw [sum_const, hL, nsmul_eq_mul] at hl
  linarith only [hh, hl, hn, mul_le_mul_of_nonneg_left (reg_energy G x) hu]

theorem andXor_sharp_fixed_avoid (hNeven : Even N)
    (hN : 400 * (2 * m + 1) ≤ N) : ∃ ystar, Avoids G.eval ystar := by
  obtain ⟨T, hT⟩ := hNeven
  have hc : Fintype.card (Coord m) = 2*m+1 := by simp [Coord]; omega
  obtain ⟨L,hL,s,hs,hp⟩ := fixed_step_barrier (left G) (right G) (T := T)
    (by rw [Fintype.card_fin,hT]) (by rw [hc]; omega)
  have hn : (6 : ℚ)*N + 4*m + 1 < 13*T := by exact_mod_cast
    (show 6*N+4*m+1 < 13*T by omega)
  exact certificate_avoid G (by norm_num : (0:ℚ) ≤ 2/13) (by linarith only [hn]) hL hs hp

theorem andXor_trueLinear_pureRat_avoid (_hm : 1 ≤ m) (hNeven : Even N)
    (hN : 1400 * (2 * m + 1) ≤ N) (G : AndXorGen m N) :
    ∃ ystar : Fin N → ZMod 2, Avoids G.eval ystar :=
  andXor_sharp_fixed_avoid G hNeven (by omega)
