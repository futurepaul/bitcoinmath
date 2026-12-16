module
public import RhoFloor.Frontier.Track114Assembly
public import RhoFloor.Frontier.Track114Tags
public import RhoFloor.Frontier.Track114Reduction

@[expose] public section
namespace RhoFloor.Track114
open Finset Module Track105
open scoped Classical
noncomputable section

open Submodule
variable {V : Type} [AddCommGroup V] [Module Bit V]

def lines (a b : V) : Finset V := {a,b,a+b}

theorem plane_points (a b : V) (x : V) :
    x ∈ span Bit {a,b} ↔ x = 0 ∨ x ∈ lines a b := by
  rw [span_insert,Submodule.mem_sup]
  constructor
  · rintro ⟨y,hy,z,hz,rfl⟩
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hy
    obtain ⟨d,rfl⟩ := mem_span_singleton.mp hz
    have two : ∀ v : Bit, v = 0 ∨ v = 1 := by unfold Bit; decide
    rcases two c with rfl|rfl <;> rcases two d with rfl|rfl <;> simp [lines]
  intro h
  simp only [lines,mem_insert,mem_singleton] at h
  have ha : a ∈ span Bit {a} := mem_span_singleton_self _
  have hb : b ∈ span Bit {b} := mem_span_singleton_self _
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨0,zero_mem _,0,zero_mem _,zero_add _⟩
  · exact ⟨_,ha,0,zero_mem _,add_zero _⟩
  · exact ⟨0,zero_mem _,_,hb,zero_add _⟩
  exact ⟨a,ha,b,hb,rfl⟩

theorem lifted_planes [FiniteDimensional Bit V] {Y : Type} [AddCommGroup Y] [Module Bit Y] (P : V →ₗ[Bit] Y)
    (a b c d : V) (nonzero : 0 ∉ lines (P a) (P b))
    (separate : Disjoint (lines (P a) (P b)) (lines (P c) (P d))) :
    finrank Bit (span Bit {a,b}) = 2 ∧ Disjoint (span Bit {a,b}) (span Bit {c,d}) := by
  have lift (u v x : V) (hx : x ∈ lines u v) : P x ∈ lines (P u) (P v) := by
    simp only [lines,mem_insert,mem_singleton] at *
    rcases hx with rfl|rfl|rfl <;> simp
  have nz : 0 ∉ lines a b := fun h => nonzero (by simpa using lift _ _ _ h)
  have bz : b ≠ 0 := by intro e; apply nz; simp [lines,e]
  have out : a ∉ span Bit {b} := by
    intro h
    obtain ⟨s,e⟩ := mem_span_singleton.mp h
    rcases (show ∀ t : Bit, t = 0 ∨ t = 1 by unfold Bit; decide) s with rfl|rfl
    · rw [zero_smul] at e; apply nz; simp [lines,← e]
    rw [one_smul] at e
    have h : b+b = 0 := by rw [← one_smul Bit b,← add_smul,bit_cancel,zero_smul]
    apply nz; simp [lines,← e,h]
  constructor
  · rw [span_insert,sup_comm,finrank_sup_span_singleton out,finrank_span_singleton bz]
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  rcases (plane_points _ _ _).mp hx with e|h
  · exact e
  rcases (plane_points _ _ _).mp hy with e|k
  · exact e
  exact (disjoint_left.mp separate (lift _ _ _ h) (lift _ _ _ k)).elim

theorem two_gate_forest :
    let f := fun x : Cube 2 => x 0*x 1
    Description f 0 2 ∧ ¬ Degree 1 f := by
  intro f
  have linear (i : Fin 2) : Degree 1 (fun x : Cube 2 => x i) := by
    rw [degree_step]
    intro v
    rw [degree_base]
    simp [derivBit]
  constructor
  · refine ⟨∅,.empty,fun S _ => ?_⟩
    have leaf (i : Fin 2) : Forest S (fun x => x i) 0 ∅ :=
      .raw ⟨_,linear i,fun _ _ => rfl⟩
    have one : Forest S (fun _ => 1) 0 ∅ := .raw (constant_on 1 (fun _ _ => rfl))
    exact ⟨_,_,.mul one (.mul (leaf 0) (leaf 1)),.wire (by simp [f])⟩
  intro h
  have e := (degree_base _).mp ((degree_step _ _).mp h ![1,0]) ![0,1] 0
  simp [f,derivBit] at e

theorem simultaneous_example :
    let P : Finset (Cube 1) := {0}
    let size := fun _ : Cube 1 => 4
    let z := fun _ : Cube 1 => 1
    MaskTree z z z size 1 (2^(1+1)) 0 0 0 P ∧
      ∀ p ∈ P, 2^(z p) ≤ size p := by
  exact ⟨.forced 1 (.leaf 0),fun _ _ => by norm_num⟩

theorem small_zero_log :
    Real.logb 2 (1+(2:ℝ)^(-(7/2)*sigma)) ≤ 281/500 := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by positivity) small_zero_rate.2.1.le
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h

theorem integer_cut (m r g : ℝ) (hg : 0 ≤ g) (lo : 2*r+g ≤ m) (hr : 0 ≤ r) :
    let X := m+2777*g/4000
    let Y := r+g+r*281/500
    let M := ⌈(X-Y)/((1+7/2)*sigma)⌉₊
    max (X-sigma*M) (Y+7/2*sigma*M) ≤ rawBill m g+7/2*sigma := by
  obtain ⟨_,pos,_,_,h⟩ := two_streams m r g hg lo hr
  exact h _ (Nat.le_ceil _) (Nat.ceil_lt_add_one pos).le

end
end RhoFloor.Track114
