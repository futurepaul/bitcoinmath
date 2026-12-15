module

public import RhoFloor.Frontier.Track77Parity

@[expose] public section
noncomputable section
namespace RhoFloor.Track77.Fabric
open Finset

variable {m : ℕ}

/-- Butterfly indexing by binary vectors, where addition is XOR. -/
abbrev Cube (m : ℕ) := Fin (m+1) → ZMod 2

def basis (t : Fin (m+1)) : Cube m := fun j => if j = t then 1 else 0

theorem cube_offset (k : Word m) (t : Fin (m+1)) :
    offset basis k t = if k t then 1 else 0 := by
  change (Pi.evalAddMonoidHom (fun _ : Fin (m+1) => ZMod 2) t) (offset basis k) = _
  rw [offset,map_sum,sum_eq_single t]
  · cases k t <;> simp [step,basis]
  · intro j _ hj
    cases k j <;> simp [step,basis,hj.symm]
  · simp

def butterfly (m : ℕ) : Switches m (Cube m) where
  g := basis
  parity := Pi.evalAddMonoidHom _ 0
  low := by change basis 0 (0 : Fin (m+1)) = 1; simp [basis]
  high t h := by change basis t 0 = 0; simp [basis,h.symm]
  complete := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro k l e
      funext t
      have h := congrFun e t
      rw [cube_offset,cube_offset] at h
      cases hk : k t <;> cases hl : l t <;> simp_all
    · simp [Word,Cube,ZMod.card]

def digits {n : ℕ} (k : Fin n → Bool) := ∑ t, if k t then (2:ℕ)^t.val else 0

theorem digits_step (k : Word m) :
    digits k = (if k 0 then 1 else 0) + 2 * digits (fun t : Fin m => k t.succ) := by
  unfold digits
  rw [Fin.sum_univ_succ,mul_sum]
  simp [pow_succ,mul_comm 2]

theorem digits_spec {n : ℕ} (k : Fin n → Bool) :
    digits k < 2^n ∧ ∀ l, digits k = digits l → k = l := by
  induction n with
  | zero =>
    exact ⟨by simp [digits],fun l _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨hp,hi⟩ := ih (fun t => k t.succ)
    constructor
    · rw [digits_step,pow_succ]
      split <;> omega
    intro l e
    rw [digits_step,digits_step] at e
    have h0 : k 0 = l 0 := by cases hk : k 0 <;> cases hl : l 0 <;> simp_all <;> omega
    rw [h0] at e
    have hs := hi (fun t => l t.succ) (by omega)
    funext t
    exact Fin.cases h0 (fun j => congrFun hs j) t

abbrev RingIndex (m : ℕ) := ZMod (2^(m+1))
def stride (t : Fin (m+1)) : RingIndex m := 2^t.val

theorem stride_offset (k : Word m) : offset stride k = (digits k : RingIndex m) := by
  unfold offset digits
  rw [Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  cases k i <;> simp [step,stride]

def barrel (m : ℕ) : Switches m (RingIndex m) where
  g := stride
  parity := (ZMod.castHom (show 2 ∣ 2^(m+1) from dvd_pow_self _ (by omega)) (ZMod 2)).toAddMonoidHom
  low := by simp [stride]
  high t h := by
    have ht : t.val ≠ 0 := fun e => h (Fin.ext e)
    change (ZMod.castHom (show 2 ∣ 2^(m+1) from dvd_pow_self _ (by omega)) (ZMod 2)) ((2 : RingIndex m)^t.val) = 0
    rw [map_pow,map_ofNat,show (2 : ZMod 2) = 0 by decide,zero_pow ht]
  complete := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro k l e
      rw [stride_offset,stride_offset] at e
      have eq := congrArg ZMod.val e
      rw [ZMod.val_natCast_of_lt (digits_spec k).1,
        ZMod.val_natCast_of_lt (digits_spec l).1] at eq
      exact (digits_spec k).2 l eq
    · simp [Word,RingIndex,ZMod.card]

theorem butterfly_barrel (m : ℕ) :
    ExactSeparation (butterfly m) ∧ ExactSeparation (barrel m) :=
  ⟨exact_separation _,exact_separation _⟩

end RhoFloor.Track77.Fabric
