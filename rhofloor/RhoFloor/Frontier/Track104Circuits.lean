module
public import RhoFloor.Frontier.Track104Compiler
public import RhoFloor.Frontier.Track104Approximation

@[expose] public section
noncomputable section
namespace RhoFloor.Track104
open Finset Module
open scoped Classical

variable {I J : Type} {n a m h d : ℕ}

abbrev Bank (a n : ℕ) := Fin a → Bits n
abbrev Addr (I : Type) := Row I × Fin 8

def Low (row : Bits m → Row I) (d : ℕ) (f : Addr I → Bit) :=
  ∀ i, Degree d (fun x => f (row x,i))

-- A wire carries a truth function and a function of the shared bank.
-- Tests refer to the true predecessor word of each gate of the DAG.
def Approx (row : Bits m → Row I) (words : Addr I → J → Bits n)
    (h : ℕ) (f : Addr I → Bit) (g : Bank a n → Addr I → Bit) :=
  (∀ r, Low row (a^h) (g r)) ∧
    ∀ r x, (∀ j, ¬ miss (words x j) r) → g r x = f x

variable (row : Bits m → Row I) (words : Addr I → J → Bits n)

theorem input_wire (f : Addr I → Bit) (base : Low row 1 f) :
    Approx row words 0 f (fun _ : Bank a n => f) :=
  ⟨fun _ => by simpa using base,fun _ _ _ => rfl⟩

theorem xor_wire (f u : Addr I → Bit) (g v : Bank a n → Addr I → Bit)
    (one : Approx row words h f g) (two : Approx row words h u v) :
    Approx row words h (fun x => f x + u x) (fun r x => g r x + v r x) :=
  ⟨fun r i => degree_sum _ _ _ (one.1 r i) (two.1 r i),
    fun r x ok => by dsimp only; rw [one.2 r x ok,two.2 r x ok]⟩

theorem raise_wire (f : Addr I → Bit) (g : Bank a n → Addr I → Bit) (e : h ≤ d)
    (ha : 1 ≤ a) (one : Approx row words h f g) : Approx row words d f g :=
  ⟨fun r i => raise_degree (one.1 r i) (Nat.pow_le_pow_right ha e),one.2⟩

theorem nor_wire (j : J) (g : Bank a n → Addr I → Bits n)
    (inputs : ∀ i, Approx row words h (fun x => words x j i) (fun r x => g r x i)) :
    Approx row words (h+1) (fun x => if words x j = 0 then 1 else 0)
      (fun r x => zeroPoly r (g r x)) := by
  refine ⟨fun r i => parity_degree r h (fun x => g r (row x,i)) (fun t => (inputs t).1 r i),?_⟩
  intro r x ok
  have eq : g r x = words x j := funext fun i => (inputs i).2 r x ok
  dsimp only
  rw [eq]
  exact true_input _ _ (ok j)

theorem ac_cover [Fintype I] [Fintype J] {U W : Type} [AddCommGroup U] [Module Bit U] [Fintype U]
    [AddCommGroup W] [Module Bit W] {ρ : ℕ} (size : Fintype.card I = 32*ρ) (pos : 0 < ρ)
    (C : U →ₗ[Bit] (I → Byte)) (sel : Fill C (2*ρ))
    (V : W →ₗ[Bit] Table I) (pay : Fill V (5376*ρ))
    (shift : I → Byte) (off dp y : Table I) (e : Row I → Fin 8 → Post)
    (f : Addr I → Bit) (g : Bank a n → Addr I → Bit) (output : Approx row words h f g)
    (budget : 65536 * Fintype.card J ≤ 2^a) (depth : a^h ≤ d)
    (edits : distance (Function.uncurry (y+translation dp e)) f ≤ ρ) :
    ∃ P : Table I, Low row d (Function.uncurry P) ∧
      ∃ u w z, (∀ x : Row I, ∀ i, checks ((C u+shift) x.1) x.2
        ((V w+off) x i) ((P+dp) x i) (z x i) = e x i) ∧ readout (P+dp) z = y := by
  have len : Fintype.card (Addr I) = 65536*ρ := by
    rw [Fintype.card_prod,Fintype.card_prod,size,Fintype.card_fin,bits_card]; ring
  obtain ⟨r,_,b⟩ := corruption len f _ g (first_error words f g output.2 budget) edits
  let P : Table I := fun x i => g r (x,i)
  refine ⟨P,fun i => raise_degree (output.1 r i) depth,?_⟩
  apply compiled_cover size C sel V pay shift off dp _ y e
  apply (row_charge _ _).trans_lt
  apply b.trans_lt
  split <;> omega

theorem depth_schedule (s h t d : ℕ) (hs : s ≤ 2^t) (degree : (16+t)^h ≤ d) :
    let a := Nat.clog 2 (65536*max 1 s)
    65536*s ≤ 2^a ∧ a^h ≤ d := by
  intro a
  constructor
  · exact (Nat.mul_le_mul_left _ (le_max_right _ _)).trans (Nat.le_pow_clog (by decide) _)
  apply le_trans _ degree
  apply Nat.pow_le_pow_left
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_add]
  exact Nat.mul_le_mul_left 65536 (max_le (by exact Nat.one_le_pow _ _ (by decide)) hs)

theorem budget_example :
    let ρ := 64
    let b := 8*(1+19+171)
    4096*(b+8*(10*ρ+7424*ρ)) ≤ 3845*(65536*ρ) ∧
    512*(2*ρ)+257*(30*ρ) < 2*(5376*ρ) ∧
    65536*1 ≤ 2^16 ∧ 16^0 ≤ 2 ∧ 2^3 ≤ 19 ∧ 19 < 3^3 := by decide

end RhoFloor.Track104
