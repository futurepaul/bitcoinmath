module

public import RhoFloor.Frontier.Track74Walsh
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option

@[expose] public section

noncomputable section
namespace RhoFloor.Track74
open Finset

abbrev Table (n : ℕ) := Cube n → F
abbrev Language := (n : ℕ) → Table n
abbrev Form (n i : ℕ) := F × Cube n × Cube i
abbrev Gates (n : ℕ) := (i : ℕ) → Bool → Form n i

variable {n s : ℕ}

def readForm {i : ℕ} (a : Form n i) (x : Cube n) (g : Cube i) :=
  a.1 + dot a.2.1 x + dot a.2.2 g

/-- Gate i has access to the preceding i products, newest first. -/
def wires (A : Gates n) (x : Cube n) : (i : ℕ) → Cube i
  | 0 => 0
  | i+1 =>
    let g := wires A x i
    Fin.cons (readForm (A i false) x g * readForm (A i true) x g) g

def run (A : Gates n) (b : Form n s) (x : Cube n) := readForm b x (wires A x s)

def MC (s : ℕ) (p : Table n) := ∃ (A : Gates n) (b : Form n s), run A b = p

theorem MC.pad {p : Table n} (hp : MC s p) {t : ℕ} (hst : s ≤ t) : MC t p := by
  induction hst with
  | refl => exact hp
  | @step t _ ih =>
    obtain ⟨A,b,rfl⟩ := ih
    refine ⟨A, (b.1,b.2.1,Fin.cons 0 b.2.2),?_⟩
    funext x
    simp [run,readForm,wires,dot, Fin.sum_univ_succ]

def mGen (n s : ℕ) := s^2 + (2*n+2)*s + n+1

abbrev Code (n s : ℕ) := ((i : Fin s) → Bool → Form n i.val) × Form n s

theorem gate_bits (n s : ℕ) :
    (∑ i : Fin s, 2*(n+i.val+1)) + (n+s+1) = mGen n s := by
  induction s with
  | zero => simp [mGen]
  | succ s ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    unfold mGen at *
    linarith

theorem form_size (n i : ℕ) : Fintype.card (Form n i) = 2^(n+i+1) := by
  simp only [Form,Fintype.card_prod,cube_size,ZMod.card,pow_add,pow_one,F]
  ring

theorem description_size (n s : ℕ) : Fintype.card (Code n s) = Fintype.card (Cube (mGen n s)) := by
  rw [cube_size, ← gate_bits]
  unfold Code
  rw [Fintype.card_prod,Fintype.card_pi]
  simp_rw [Fintype.card_fun, Fintype.card_bool, form_size, ← pow_mul, mul_comm _ 2,
    prod_pow_eq_pow_sum, ← pow_add]

def codec (n s : ℕ) := Fintype.equivOfCardEq (description_size n s)

def decode (w : Code n s) : Gates n := fun i =>
  if h : i < s then w.1 ⟨i,h⟩ else 0

def generator (n s : ℕ) (w : Cube (mGen n s)) : Table n :=
  let c := (codec n s).symm w
  run (decode c) c.2

theorem range_generator (p : Table n) : p ∈ Set.range (generator n s) ↔ MC s p := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,_,rfl⟩
  · rintro ⟨A,b,rfl⟩
    let c : Code n s := (fun i => A i.val,b)
    refine ⟨codec n s c,?_⟩
    simp only [generator,Equiv.symm_apply_apply]
    funext x
    have h (i : ℕ) (hi : i ≤ s) : wires (decode c) x i = wires A x i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have he : decode c i = A i := dite_eq_left hi
        simp only [wires, ih (by omega),he]
    exact congrArg (readForm b x) (h s le_rfl)

def budget (n : ℕ) := (2^n : ℕ).sqrt - n - 2

theorem stretch_sq (hs : (s+n+2)^2 ≤ 2^n) : mGen n s < 2^n := by
  unfold mGen; nlinarith

theorem stretch (hn : 2 ≤ n) (hs : s ≤ budget n) : mGen n s < 2^n := by
  by_cases h : s = 0
  · subst s
    simp [mGen]
    induction hn with
    | refl => decide
    | step _ ih => rw [pow_succ]; omega
  · apply stretch_sq
    refine le_trans (Nat.pow_le_pow_left ?_ 2) (Nat.sqrt_le' _)
    unfold budget at hs; omega

theorem missing (h : mGen n s < 2^n) : ∃ p : Table n, ¬MC s p := by
  by_contra! hall
  have ht := Fintype.card_le_of_surjective (generator n s) (fun p =>
    (range_generator _).mpr (hall p))
  rw [cube_size, show Fintype.card (Table n) = 2^(2^n) by
    unfold Table; rw [Fintype.card_fun,cube_size,ZMod.card]] at ht
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) h).not_ge ht

theorem unrestricted_avoid : ∃ L : Language, ∀ n ≥ 2, ¬ MC (budget n) (L n) := by
  have h (n : ℕ) : ∃ p : Table n, 2 ≤ n → ¬ MC (budget n) p := by
    by_cases hn : 2 ≤ n
    · obtain ⟨p,hp⟩ := missing (stretch hn (le_refl _))
      exact ⟨p,fun _ => hp⟩
    · exact ⟨0, fun h => (hn h).elim⟩
  exact Classical.skolem.mp h

end RhoFloor.Track74
