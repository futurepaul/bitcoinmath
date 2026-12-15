module

public import RhoFloor.Frontier.Track81Homogeneous

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset

private theorem swap_digit (t lo d : ℕ) (z : Four) (x : Four)
    (hm : validMove lo d (Equiv.refl _) z) :
    table (exchange t lo d) x = table t (rewire (Equiv.refl _) z x) := by
  obtain ⟨hab,he⟩ := hm x
  simp only [table,exchange,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,he]
  have step (a b c v e l : Bool) (h : (!(a && (b && c))) = true) :
      (v ^^ ((v ^^ e) && a) ^^ (b && ((l ^^ v) && c))) =
      (if a then e else if b && c then l else v) := by
    revert a b c v e l; decide
  by_cases hh : encode x ≥ d
  · rw [Nat.add_sub_of_le hh]
    simpa only [apply_ite (Nat.testBit t)] using step _ _ _ (t.testBit (encode x))
      (t.testBit (d+encode x)) (t.testBit (encode x-d)) hab
  simp only [decide_eq_false hh,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  split <;> simp_all

def changeBit (b : Bool) (i : Fin 4) (x : Four) :=
  if b then rewire (Equiv.refl _) (fun j => decide (j = i)) x else x

private theorem move (t lo d : ℕ) (i : Fin 4) (b : Bool) (x : Four)
    (hm : validMove lo d (Equiv.refl _) (fun j => decide (j = i))) :
    table (if b then exchange t lo d else t) x = table t (changeBit b i x) := by
  cases b
  · rfl
  exact swap_digit t lo d _ _ hm

theorem input_translation (t : ℕ) (z x : Four) :
    table (negateInputs t (encode z)) x = table t (fun i => x i ^^ z i) := by
  unfold negateInputs
  rw [move _ _ _ 3 _ _ (by unfold validMove; decide +kernel),move _ _ _ 2 _ _ (by unfold validMove; decide +kernel),
    move _ _ _ 1 _ _ (by unfold validMove; decide +kernel),move _ _ _ 0 _ _ (by unfold validMove; decide +kernel)]
  apply congrArg (table t)
  revert z x
  decide +kernel

def reorder {M : Type} (π : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4 → M) where
  toFun w := w ∘ π
  invFun w := w ∘ π.symm
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp

variable {M : Type} [Fintype M] [Nonempty M]

theorem translated_gap (u : Row) (hu : u ∈ rows) (hp : notParity u.rep = true)
    (f : Four → Bool) (h : NPN (table u.rep) f) :
    ∃ π : Equiv.Perm (Fin 4), MeanGap (M := M) (fun c => leftWire c ∘ reorder π)
      (fun c => rightWire c ∘ reorder π) (fun x w => f (x ∘ w)) := by
  obtain ⟨π,z,b,hf⟩ := h
  refine ⟨π,fun x => ?_⟩
  have hr : encode z < 16 := (show ∀ v : Four, encode v < 16 by decide +kernel) z
  obtain ⟨c,s,t,hs⟩ := goldreich_gap u hu hp (encode z) hr x
  refine ⟨c,fun i => s i ^^ b,t,hs.trans_eq ?_⟩
  unfold bilinearScore
  rw [← Equiv.sum_comp (reorder (M := M) π)]
  apply sum_congr rfl
  intro w _
  simp only [Function.comp_apply,gate,input_translation,hf,signed_xor]
  have e : rewire π z (x ∘ w) = fun i => (x ∘ reorder π w) i ^^ z i := rfl
  rw [e]
  cases b <;> simp only [Function.comp_apply,show sign true = -1 by rfl,show sign false = 1 by rfl] <;> ring

def ParityClass (f : Four → Bool) := NPN (table 0x3cc3) f ∨ NPN (table 0x6996) f

theorem parity_form (x : Four) :
    table 0x3cc3 x = (!(x 1 ^^ x 2 ^^ x 3)) ∧
    table 0x6996 x = (x 0 ^^ x 1 ^^ x 2 ^^ x 3) := by
  revert x; decide +kernel

theorem every_function (n : ℕ) (hn : n < 65536) :
    ParityClass (table n) ∨
    ∃ π : Equiv.Perm (Fin 4), MeanGap (M := M) (fun c => leftWire c ∘ reorder π)
      (fun c => rightWire c ∘ reorder π) (gate n) := by
  obtain ⟨u,hu,h⟩ := all_tables n hn
  by_cases hp : notParity u.rep = true
  · exact Or.inr (translated_gap u hu hp _ h)
  simp [notParity] at hp
  by_cases h3 : u.rep = 0x3cc3
  · rw [h3] at h; exact Or.inl (Or.inl h)
  rw [hp h3] at h
  exact Or.inl (Or.inr h)
