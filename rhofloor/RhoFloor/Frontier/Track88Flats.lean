module

public import RhoFloor.Frontier.Track88Cuts
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

open Module
variable {n d : ℕ}

def volume (d : ℕ) := ∏ j ∈ range d, (1-(1:ℝ)/2^(j+1))

theorem volume_quarter (d : ℕ) : 1/4 < volume d := by
  have h (j : ℕ) : 1+2/2^(j+1) ≤ 4*volume (j+1) := by
    induction j with
    | zero => norm_num [volume]
    | succ j ih =>
      rw [volume,prod_range_succ,← volume,← mul_assoc]
      let a := (2:ℝ)^(j+1)
      have ha : 2 ≤ a := by
        simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
          (by omega : 1 ≤ j+1)
      rw [pow_succ (2:ℝ) (j+1)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih
        (show 0 ≤ 1-1/(a*2) by rw [sub_nonneg,div_le_iff₀ (by positivity)]; linarith))
      change 1+2/(a*2) ≤ (1+2/a)*(1-1/(a*2))
      field_simp
      nlinarith
  cases d with
  | zero => norm_num [volume]
  | succ d => linarith [h d,show (0:ℝ) < 2/2^(d+1) by positivity]

def frames (d : ℕ) := ∏ i : Fin d, ((2:ℕ)^d - 2^i.val)

theorem frame_ratio (d : ℕ) : (frames d : ℝ) = ((2:ℝ)^d)^d * volume d := by
  have e : (frames d : ℝ) = ∏ i : Fin d, ((2:ℝ)^d - 2^i.val) := by
    rw [frames,Nat.cast_prod]
    apply prod_congr rfl
    intro i _
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide : 0 < 2) i.isLt.le)]
    push_cast
    rfl
  rw [e]
  clear e
  induction d with
  | zero => simp [volume]
  | succ d ih =>
    rw [Fin.prod_univ_succ]
    have h (i : Fin d) : (2:ℝ)^(d+1)-2^i.succ.val = 2*(2^d-2^i.val) := by
      rw [Fin.val_succ,pow_succ,pow_succ]; ring
    simp_rw [h]
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,ih,
      volume,volume,prod_range_succ]
    simp only [Fin.val_zero,pow_zero]
    rw [pow_succ ((2:ℝ)^(d+1)),pow_succ (2:ℝ) d,mul_pow]
    field_simp

abbrev Directions (n d : ℕ) := {U : Submodule F (Cube n) // finrank F U = d}

abbrev Bases (U : Directions n d) := {v : Fin d → U.val // LinearIndependent F v}

def ambient (p : Σ U : Directions n d, Bases U) : Fin d → Cube n :=
  p.1.val.subtype ∘ p.2.val

theorem recover_direction (p : Σ U : Directions n d, Bases U) :
    Submodule.span F (Set.range (ambient p)) = p.1.val := by
  have e := p.2.property.span_eq_top_of_card_eq_finrank' ((Fintype.card_fin d).trans p.1.property.symm)
  rw [ambient,Set.range_comp,← Submodule.map_span,e,Submodule.map_top,Submodule.range_subtype]

theorem basis_injection : Function.Injective (ambient (n := n) (d := d)) := by
  rintro ⟨U,v⟩ ⟨W,w⟩ h
  have he : U = W := Subtype.ext ((recover_direction ⟨U,v⟩).symm.trans
    ((congrArg (fun f => Submodule.span F (Set.range f)) h).trans (recover_direction ⟨W,w⟩)))
  subst W
  have eq : v = w := Subtype.ext (funext fun i => Subtype.ext (congrFun h i))
  rw [eq]

theorem direction_bound (hd : d ≤ n) : Nat.card (Directions n d) ≤ 4*2^(d*(n-d)) := by
  classical
  let := Fintype.ofFinite (Directions n d)
  have h := Nat.card_le_card_of_injective _ (basis_injection (n := n) (d := d))
  have e (U : Directions n d) : Nat.card (Bases U) = frames d := by
    unfold Bases
    rw [card_linearIndependent U.property.ge,U.property]
    simp [frames,F,ZMod.card]
  rw [Nat.card_sigma,Nat.card_fun,Nat.card_eq_fintype_card,cube_size,Nat.card_fin] at h
  simp_rw [e,sum_const,card_univ,smul_eq_mul,← Nat.card_eq_fintype_card] at h
  have a : ((2:ℝ)^d)^d ≤ 4*(frames d : ℝ) := by
    rw [frame_ratio]
    nlinarith [mul_le_mul_of_nonneg_left (volume_quarter d).le
      (show (0:ℝ) ≤ (2^d)^d by positivity)]
  have b : ((2:ℕ)^d)^d ≤ 4*frames d := by exact_mod_cast a
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℕ) < (2^d)^d)
  calc
    _ ≤ Nat.card (Directions n d)*(4*frames d) := Nat.mul_le_mul_left _ b
    _ = 4*(Nat.card (Directions n d)*frames d) := by ring
    _ ≤ 4*(2^n)^d := Nat.mul_le_mul_left _ h
    _ = _ := by
      rw [mul_assoc 4,← pow_mul,← pow_mul,← pow_add,
        show d*(n-d)+d*d = n*d by rw [← Nat.mul_add,Nat.sub_add_cancel hd,Nat.mul_comm]]

end RhoFloor.Track88
