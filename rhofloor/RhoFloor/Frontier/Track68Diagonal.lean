module

public import RhoFloor.Frontier.Track68Dual
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Field.ZMod

/-! Diagonal differentiation and the quotient by the Boolean relation on a line. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track68
open Matrix TrivSqZeroExt Polynomial

variable {n t : ℕ}

def seed (x : Input n) (k : Fin n) : Fin n → D :=
  fun i => liftBit (x i) + if i = k then DualNumber.eps else 0

theorem lift_inl (a : Bit) : liftBit a = inl a := rfl

theorem seed_val (x : Input n) (k : Fin n) : base ∘ seed x k = x := by
  funext i
  change fst (seed x k i) = _
  by_cases e : i = k <;> simp [seed, e, lift_inl]

theorem seed_port (p : Port n t Bit) (x : Input n) (k : Fin n) (w : Fin t → D) :
    snd ((p.map liftBit).eval (seed x k) w) = p.inp k + p.wire ⬝ᵥ (snd ∘ w) := by
  simp only [Port.map, Port.eval, dotProduct, Function.comp_apply, lift_inl, snd_add, snd_sum,
    DualNumber.snd_mul, fst_inl, snd_inl, zero_mul, zero_add, add_zero]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp [seed, lift_inl]
  · intro i _ hi
    simp [seed, hi, lift_inl]
  · simp

namespace Net

variable (N : Net n t Bit)

def derivative (k : Fin n) (x : Input n) :=
  snd ((N.map liftBit).eval (seed x k))

theorem descend : (N.map liftBit).map base = N := by
  cases N
  rfl

theorem diagonal (h : N.Legal) (k : Fin n) (x : Input n) :
    N.psi k x x = N.derivative k x := by
  let w := (N.map liftBit).run (seed x k)
  let z := snd ∘ w
  have hw : base ∘ w = N.run x := by
    have e := (N.map liftBit).map_run base (N.map_legal _ h) (seed x k)
    rw [descend, seed_val] at e
    exact e.symm
  have val : ∀ p : Port n t Bit, fst ((p.map liftBit).eval (seed x k) w) =
      p.eval x (N.run x) := by
    intro p
    have e := (p.map liftBit).map_eval base (seed x k) w
    rw [hw, seed_val] at e
    exact e.symm
  have hz : (1 - N.K (N.left x) (N.right x)) *ᵥ z = N.v (N.left x) (N.right x) k := by
    rw [sub_mulVec, one_mulVec]
    funext i
    have e := congrArg snd ((N.map liftBit).run_fixed (N.map_legal _ h) (seed x k) i)
    change z i = snd (((N.a i).map liftBit).eval (seed x k) w *
      ((N.b i).map liftBit).eval (seed x k) w) at e
    rw [DualNumber.snd_mul, val, val, seed_port, seed_port] at e
    rw [Pi.sub_apply, e]
    change _ - ((fun j => N.left x i * (N.b i).wire j + N.right x i * (N.a i).wire j)
      ⬝ᵥ (snd ∘ w)) = _
    rw [mix]
    unfold v left right
    ring
  rw [psi, mat, schur_forward _ _ _ _ (N.strictK h _ _).det hz]
  exact (seed_port N.out x k w).symm

/-- Formal substitution T ↦ x + T e_k before Boolean reduction. -/
def line (k : Fin n) (x : Input n) : Polynomial Bit :=
  (N.map C).eval fun i => C (x i) + if i = k then X else 0

theorem line_map {S : Type} [CommRing S] (φ : Bit →+* S) (a : S) (h : N.Legal)
    (k : Fin n) (x : Input n) :
    eval₂RingHom φ a (N.line k x) =
    (N.map φ).eval (fun i => φ (x i) + if i = k then a else 0) := by
  unfold line
  rw [← map_eval _ _ (N.map_legal _ h)]
  have e : (N.map C).map (eval₂RingHom φ a) = N.map φ := by
    simp [map, Port.map, Function.comp_def]
  rw [e]
  congr 1
  funext i
  by_cases hi : i = k <;> simp [hi]

theorem line_zero (h : N.Legal) (k : Fin n) (x : Input n) :
    (N.line k x).eval 0 = N.eval x := by
  have e := N.line_map (RingHom.id Bit) 0 h k x
  simpa [coeff_zero_eq_eval_zero, eval₂_at_apply, map, Port.map] using! e

theorem line_one (h : N.Legal) (k : Fin n) (x : Input n) :
    (N.line k x).eval 1 = N.eval (flip x k) := by
  have e := N.line_map (RingHom.id Bit) 1 h k x
  simpa [eval₂_at_one, map, Port.map, flip] using! e

def ghostNumerator (k : Fin n) (x : Input n) : Polynomial Bit :=
  N.line k x - C (N.eval x) - X * C (N.eval (flip x k) - N.eval x)

theorem ghost_divides (h : N.Legal) (k : Fin n) (x : Input n) :
    X * (X - 1) ∣ N.ghostNumerator k x := by
  have h0 : X - C (0 : Bit) ∣ N.ghostNumerator k x :=
    dvd_iff_isRoot.mpr (by simp [IsRoot, ghostNumerator, line_zero N h])
  rw [map_zero, sub_zero] at h0
  obtain ⟨q,hq⟩ := h0
  have h1 : (N.ghostNumerator k x).eval 1 = 0 := by
    simp [ghostNumerator, line_one N h]
  rw [hq, eval_mul, eval_X, one_mul] at h1
  have hd : X - C (1 : Bit) ∣ q := dvd_iff_isRoot.mpr h1
  rw [map_one] at hd
  rw [hq]
  exact mul_dvd_mul_left _ hd

def ghost (k : Fin n) (x : Input n) :=
  (N.ghostNumerator k x /ₘ (X * (X - 1))).eval 0

theorem ghost_jump (h : N.Legal) (k : Fin n) (x : Input n) :
    N.psi k x x + N.psi k x (flip x k) = N.ghost k x := by
  rw [N.diagonal h, pinned (N.member h)]
  let q := N.ghostNumerator k x /ₘ (X * (X - 1))
  have eq : N.ghostNumerator k x = X * (X - 1) * q := by
    obtain ⟨p,hp⟩ := N.ghost_divides h k x
    have hm : Monic (X * (X - 1) : Polynomial Bit) :=
      monic_X.mul (by simpa using monic_X_sub_C (1 : Bit))
    unfold q
    rw [hp, mul_divByMonic_cancel_left _ hm]
  have hq : fst (eval₂RingHom liftBit DualNumber.eps q) = q.eval 0 := by
    change base (eval₂RingHom liftBit DualNumber.eps q) = _
    have hφ : base.comp (eval₂RingHom liftBit DualNumber.eps) = evalRingHom (0 : Bit) := by
      ext a
      · simp [show ∀ z, base (liftBit z) = z from fun _ => rfl]
      · simp [show base DualNumber.eps = 0 from rfl]
    exact DFunLike.congr_fun hφ q
  have e := congrArg (fun p => snd (eval₂RingHom liftBit DualNumber.eps p)) eq
  dsimp only [ghostNumerator] at e
  rw [map_sub, map_sub, line_map _ _ _ h] at e
  have hC : ∀ b, eval₂RingHom liftBit DualNumber.eps (C b) = liftBit b := by simp
  have hX : eval₂RingHom liftBit DualNumber.eps X = DualNumber.eps := by simp
  have hX1 : eval₂RingHom liftBit DualNumber.eps (X * (X - 1)) =
      DualNumber.eps * (DualNumber.eps - 1) := by simp
  rw [map_mul, map_mul, hX1] at e
  simpa only [hC, hX, snd_sub,
    DualNumber.snd_mul, fst_mul, fst_sub, DualNumber.fst_eps, DualNumber.snd_eps, snd_one,
    fst_one, hq, lift_inl, fst_inl, snd_inl, zero_mul, mul_zero, one_mul, zero_add, add_zero,
    sub_zero, CharTwo.sub_eq_add, add_comm (N.eval (flip x k))] using! e

end Net
end RhoFloor.Track68
