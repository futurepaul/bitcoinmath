module

public import RhoFloor.Frontier.Track70Circuit

@[expose] public section

namespace RhoFloor.Track70
noncomputable section
open Module Finset Track58

variable {V : Type} [AddCommGroup V] [Module Bit V]

variable [Fintype V]

theorem three_bit_bound (hN : Fintype.card V = 8) (f : BoolFn V) :
    peak f ≤ 1/2 := by
  have h (p : P V) (hp : mass f p ≠ 0) (hn : p ∉ stab f) : mass f p ≤ 1/4 := by
    obtain ⟨a,b⟩ := p
    have ha := supported_shift hp hn
    obtain ⟨l,hl⟩ := Projective.exists_dual_eq_one Bit ha
    obtain ⟨k,hk⟩ := half_grid a l hl _ (test_period f b a (supported_arf hp))
    have he : mass f (a,b) = ((2 - k : ℚ)/2)^2 := by
      rw [mass,Xi,corr,avg,hk,hN]
      push_cast
      ring
    have hu := (mass_range f (a,b)).2.lt_of_ne (mt mem_stab.mpr hn)
    rw [he] at hu ⊢
    have ht : (0 : ℤ) < k ∧ k < 4 := by
      have hh : (0 : ℚ) < k ∧ (k : ℚ) < 4 := by constructor <;> nlinarith
      exact_mod_cast hh
    obtain h0|h0|h0 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    all_goals norm_num [h0]
  apply peak_upper (by norm_num)
  intro p q hq
  have h' : Pair f q p := ⟨(area_sym _ _).trans hq.1,hq.2.2,hq.2.1⟩
  linarith [h p hq.2.1 (pair_out hq),h q hq.2.2 (pair_out h')]

abbrev Triple := Bit × Bit × Bit
def firstBit (x : Triple) := x.1
def secondBit (x : Triple) := x.2.1
def thirdBit (x : Triple) := x.2.2
def ccz := firstBit * secondBit * thirdBit

theorem ccz_not_quad : ccz ∉ RM Triple 2 := by
  intro h
  have hh := rm_succ.mp (rm_succ.mp h (1,0,0)) (0,1,0) Fin.elim0 (0,0,1)
  change diff (0,1,0) (diff (1,0,0) ccz) (0,0,1) = diff (0,1,0) (diff (1,0,0) ccz) 0 at hh
  norm_num [ccz,firstBit,secondBit,thirdBit,Prod.mk_add_mk] at hh

def cczCircuit : Circuit Triple where
  gates := [(firstBit*secondBit,thirdBit),(firstBit,secondBit)]
  legal := by
    have h1 : firstBit ∈ RM Triple 1 := by intro y x; simp [cube,firstBit]
    have h2 : secondBit ∈ RM Triple 1 := by intro y x; simp [cube,secondBit]
    have h3 : thirdBit ∈ RM Triple 1 := by intro y x; simp [cube,thirdBit]
    exact ⟨⟨trivial,h1,h2⟩,Submodule.mem_sup_right (Submodule.mem_span_singleton_self _),
      Submodule.mem_sup_left h3⟩

theorem sharp_wall :
    cczCircuit.mcSize = 2 ∧ ccz ∈ wires cczCircuit.gates ∧ cGrMW ccz = 1/2 := by
  have hf : ccz ∈ wires cczCircuit.gates :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  refine ⟨rfl,hf,le_antisymm (fanout_wall cczCircuit (by decide) hf) ?_⟩
  have hn := mt (peak_zero.trans (lagrangian_iff ccz)).mp ccz_not_quad
  simp only [cGrMW,hn,↓reduceIte]
  linarith [three_bit_bound (V := Triple) (by decide) ccz]

end
end RhoFloor.Track70
