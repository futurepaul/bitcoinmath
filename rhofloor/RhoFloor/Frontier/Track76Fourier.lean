module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section
namespace RhoFloor.Track76.Fourier
open Matrix Fintype

variable {I F : Type} [AddCommGroup I] [Field F]

structure Pairing (I F : Type) [AddCommGroup I] [Field F] where
  chi : I → I → F
  symm : ∀ a b, chi a b = chi b a
  zero : ∀ b, chi 0 b = 1
  add : ∀ a b c, chi (a+b) c = chi a c * chi b c
  separate : ∀ a, a ≠ 0 → ∃ b, chi a b ≠ 1

def transform (H : Pairing I F) : Matrix I I F := Matrix.of H.chi
def dual (H : Pairing I F) : Matrix I I F := Matrix.of fun i j => H.chi (-i) j

def shift [DecidableEq I] (F : Type) [Field F] (a : I) : Matrix I I F :=
  Matrix.of fun r c => if r = c + a then 1 else 0

theorem transitive (c r : I) : ∃! a, r = c + a :=
  ⟨r-c,by simp,fun a h => by rw [h]; simp⟩

variable (H : Pairing I F) [Fintype I] [DecidableEq I]

theorem orthogonal (a : I) :
    ∑ j, H.chi a j = if a = 0 then (card I : F) else 0 := by
  split
  · next h => simp [h,H.zero]
  next h =>
    obtain ⟨b,hb⟩ := H.separate a h
    have he : (∑ j, H.chi a j) * H.chi a b = ∑ j, H.chi a j := by
      rw [Finset.sum_mul]
      exact Fintype.sum_equiv (Equiv.addRight b) _ _ fun j => by
        change _ = H.chi a (j+b)
        rw [H.symm a (j+b), H.add,H.symm j,H.symm b]
    exact (mul_eq_zero.mp (show (∑ j, H.chi a j) * (H.chi a b - 1) = 0 by
      rw [mul_sub,he,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr hb)

theorem glue_identity (a : I) :
    dual H * diagonal (H.chi a) * transform H = (card I : F) • shift F a := by
  ext r c
  rw [Matrix.mul_apply]
  simp only [mul_diagonal,dual,transform,of_apply,shift]
  have he : ∀ j, H.chi (-r) j * H.chi a j * H.chi j c = H.chi (-r+a+c) j :=
    fun j => by rw [H.add,H.add,H.symm j]
  simp only [he,orthogonal]
  have iff : -r+a+c = 0 ↔ r = c+a := by
    rw [add_assoc, add_comm a,neg_add_eq_zero]
  simp [iff]

theorem inverse (hn : (card I : F) ≠ 0) :
    (transform H)⁻¹ = (card I : F)⁻¹ • dual H := by
  apply Matrix.inv_eq_left_inv
  have h := glue_identity H 0
  have h0 : shift F (0 : I) = 1 := by ext; simp [shift,Matrix.one_apply]
  rw [show H.chi 0 = (fun _ => 1) from funext H.zero,diagonal_one,mul_one,h0] at h
  rw [Matrix.smul_mul,h,inv_smul_smul₀ hn]

theorem dft_shift (hn : (card I : F) ≠ 0) (a : I) :
    (transform H)⁻¹ * diagonal (H.chi a) * transform H = shift F a := by
  rw [inverse H hn,Matrix.smul_mul,Matrix.smul_mul,glue_identity,inv_smul_smul₀ hn]

variable {n : ℕ} [NeZero n]

def cyclic (ω : F) (h : IsPrimitiveRoot ω n) : Pairing (ZMod n) F where
  chi a b := ω ^ (a*b).val
  symm a b := by rw [mul_comm]
  zero b := by simp
  add a b c := by
    rw [add_mul,ZMod.val_add,← pow_eq_pow_mod _ h.pow_eq_one,pow_add]
  separate a ha := by
    refine ⟨1,?_⟩
    rw [mul_one,ne_eq,h.pow_eq_one_iff_dvd]
    exact fun hd => ha ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hd a.val_lt))

abbrev Cube (m : ℕ) := Fin m → ZMod 2

def dot {m : ℕ} (a b : Cube m) := ∑ i, a i * b i

def walsh (m : ℕ) (h : (2:F) ≠ 0) : Pairing (Cube m) F where
  chi a b := (-1 : F) ^ (dot a b).val
  symm a b := by simp [dot,mul_comm]
  zero b := by simp [dot]
  add a b c := by
    have hh : (-1 : F)^2 = 1 := by simp
    have he : dot (a+b) c = dot a c + dot b c := by simp [dot,add_mul,Finset.sum_add_distrib]
    rw [he,ZMod.val_add,← pow_eq_pow_mod _ hh,pow_add]
  separate a ha := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    refine ⟨Pi.single i 1,?_⟩
    have hd : dot a (Pi.single i 1) = a i := by simp [dot,Pi.single_apply,mul_ite]
    have hi' : (a i).val = 1 := by
      have hn := (ZMod.val_eq_zero (a i)).not.mpr hi
      have := (a i).val_lt
      omega
    rw [hd,hi',pow_one]
    intro he
    exact h (one_add_one_eq_two.symm.trans (neg_eq_iff_add_eq_zero.mp he))

theorem hadamard_shift {m : ℕ} (h : (2:F) ≠ 0) (a : Cube m) :
    transform (walsh m h) * diagonal ((walsh m h).chi a) * transform (walsh m h) =
      (2^m : F) • shift F a := by
  have hn (x : Cube m) : -x = x := by
    ext i
    exact (show ∀ z : ZMod 2, -z = z by decide) (x i)
  have he : dual (walsh m h) = transform (walsh m h) := by ext; simp [dual,transform,hn]
  have hh := glue_identity (walsh m h) a
  rw [he] at hh
  simpa [Cube,Fintype.card_fun,ZMod.card] using hh

end RhoFloor.Track76.Fourier
