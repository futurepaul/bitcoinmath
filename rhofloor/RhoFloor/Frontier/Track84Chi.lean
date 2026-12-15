module

public import RhoFloor.Frontier.Track84Cliff

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule


attribute [local instance] Fin.instCommRing

abbrev RingIx (m : ℕ) := Fin (2*m+1)
abbrev RingBits (m : ℕ) := Cube (2*m+1)

variable {m : ℕ}

theorem full_turn : (m : RingIx m) + m + 1 = 0 := by
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,two_mul] using
    (Fin.natCast_self (2*m+1))

def chi (m : ℕ) (x : RingBits m) (i : RingIx m) := x i + (1 + x (i+1))*x (i+2)

def rowChi (m : ℕ) (x : RingBits m) (i : RingIx m) := x i + (1 + x (i+m))*x (i-1)

def rotation (m : ℕ) : Equiv.Perm (RingIx m) :=
  have h : (-2 : RingIx m) * m = 1 := by
    calc
      _ = 1 - ((m : RingIx m) + m + 1) := by ring
      _ = 1 := by rw [full_turn,sub_zero]
  ⟨fun i => -2*i,fun i => m*i,fun i => by dsimp; rw [← mul_assoc,mul_comm _ (-2),h,one_mul],
    fun i => by dsimp; rw [← mul_assoc,h,one_mul]⟩

theorem rotate_chi (x : RingBits m) :
    shuffle (rotation m) (rowChi m x) = chi m (shuffle (rotation m) x) := by
  ext i
  change rowChi m x (m*i) = x (m*i) + (1+x (m*(i+1)))*x (m*(i+2))
  have e : (m : RingIx m)*(i+2) = m*i - 1 := by
    calc
      (m : RingIx m)*(i+2) = (m : RingIx m)*i-1 + ((m : RingIx m) + (m : RingIx m) + 1) := by ring
      _ = _ := by rw [full_turn,add_zero]
  rw [rowChi,e,mul_add,mul_one]

def resets (y : RingBits m) (i : RingIx m) := 1 + y (i+m)

theorem chi_equation (x : RingBits m) (i : RingIx m) :
    rowChi m x i = x i + resets (rowChi m x) i * x (i + -1) := by
  have e : i + m + m = i - 1 := by
    rw [add_assoc,show (m : RingIx m) + m = -1 from eq_neg_of_add_eq_zero_left full_turn]
    rw [sub_eq_add_neg]
  unfold resets rowChi
  rw [e,sub_eq_add_neg]
  exact (show ∀ a b c d : B, a+(1+b)*c = a+(1+(b+(1+c)*d))*c by decide) _ _ _ _

private theorem need_reset {x : RingBits m} (hx : x 0 = 1) :
    ∃ j ≤ m, rowChi m x (-(j : RingIx m)) = 1 := by
  by_contra! h
  have step (j : ℕ) (hj : j ≤ m) (he : x (-(j : RingIx m)) = 1) :
      x (-(j : RingIx m)+m) = 0 ∧ x (-(j : RingIx m)-1) = 1 := by
    have hh := h j hj
    rw [rowChi,he] at hh
    exact (show ∀ a b : B, 1+(1+a)*b ≠ 1 → a = 0 ∧ b = 1 by decide) _ _ hh
  have he (j : ℕ) (hj : j ≤ m) : x (-(j : RingIx m)) = 1 := by
    induction j with
    | zero => simpa using hx
    | succ j ih =>
      rw [Nat.cast_succ,neg_add,← sub_eq_add_neg]
      exact (step j (by omega) (ih (by omega))).2
  have := (step m le_rfl (he _ le_rfl)).1
  simp [hx] at this

theorem scan_chi (x : RingBits m) (k : ℕ) (hk : m+1 ≤ k) :
    scan (-1) (resets (rowChi m x)) (rowChi m x) k = x (k : RingIx m) := by
  have e : -(k : RingIx m)*(-1) = k := by ring
  refine (scan_correct (-1) (chi_equation x) k ?_).trans (congrArg x e)
  rcases bit (x 0) with h|h
  · exact Or.inl h
  obtain ⟨j,hj,he⟩ := need_reset h
  refine Or.inr ⟨m-j+1,by omega,by omega,?_⟩
  have eq : -((m-j+1 : ℕ) : RingIx m)*(-1)+m = -(j : RingIx m) := by
    rw [Nat.cast_succ,Nat.cast_sub hj]
    calc
      _ = -(j : RingIx m) + ((m : RingIx m)+m+1) := by ring
      _ = _ := by rw [full_turn,add_zero]
  rw [resets,eq,he,twice]

def rowBack (m : ℕ) (y : RingBits m) (i : RingIx m) :=
  scan (-1) (resets y) y (m+1+(i-(m+1)).val)

def rowPerm (m : ℕ) : Equiv.Perm (RingBits m) :=
  have h : Function.LeftInverse (rowBack m) (rowChi m) := by
    intro x
    ext i
    rw [rowBack,scan_chi x _ (by omega),Nat.cast_add,Nat.cast_succ,Fin.cast_val_eq_self,
      add_sub_cancel]
  ⟨_,_,h,h.rightInverse_of_surjective
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨h.injective,rfl⟩).surjective⟩

theorem row_cost (m : ℕ) : Computes (rowBack m) (3*m) := by
  have hy (i) : coords id i ∈ inputs (2*m+1) := aff_mem _ _
  have hc (i) : coords (resets (m := m)) i ∈ inputs (2*m+1) :=
    add_mem (one_le.mp (aff_one _)) (hy (i+m))
  obtain ⟨P,p,he⟩ := scan_cost (-1) hc hy (3*m)
  refine ⟨_,p,aff_le ((aff_one _).trans p.le) ?_⟩
  intro i
  exact he (m+1+(i-(m+1)).val) (by have := (i-(m+1)).isLt; omega)

end RhoFloor.Track84
