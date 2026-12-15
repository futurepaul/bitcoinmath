module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

/-!
# Binary signals, cumulative AND programs and their degree filtration

Paper proofs from cave-math/geometry/reverse/ (commit 00150da).
-/

@[expose] public section
noncomputable section
namespace RhoFloor.Track67
open Finset Module Submodule

abbrev B := ZMod 2
abbrev Word (I : Type) := I → B
abbrev Cube (n : ℕ) := Word (Fin n)
abbrev Space (X : Type) := Submodule B (Word X)
abbrev dim {X : Type} (S : Space X) := finrank B S
variable {X I : Type} {n j k m : ℕ}

theorem bit (x : B) : x = 0 ∨ x = 1 := by revert x; decide
@[simp] theorem twice (x : B) : x + x = 0 := by revert x; decide
@[simp] theorem double (x : Word X) : x + x = 0 := by ext; simp
@[simp] theorem idem (x : Word X) : x * x = x := by
  ext i
  exact (show ∀ a : B, a * a = a by decide) (x i)

def lin (v : I → Word X) : Space X := span B (Set.range v)
def aff (v : I → Word X) : Space X := 1 ⊔ lin v
def coords (F : X → Word I) (i : I) (x : X) := F x i
def plus (S : Space X) (a : Word X) : Space X := S ⊔ B ∙ a

theorem lin_mem (v : I → Word X) (i : I) : v i ∈ lin v := subset_span ⟨i,rfl⟩
theorem aff_mem (v : I → Word X) (i : I) : v i ∈ aff v := mem_sup_right (lin_mem v i)
theorem aff_one (v : I → Word X) : 1 ≤ aff v := le_sup_left
theorem aff_le {v : I → Word X} {S : Space X} (h : 1 ≤ S) (hv : ∀ i, v i ∈ S) :
    aff v ≤ S := sup_le h (span_le.mpr <| by rintro _ ⟨i,rfl⟩; exact hv i)
theorem plus_le {S T : Space X} {a : Word X} (h : S ≤ T) (ha : a ∈ T) :
    plus S a ≤ T := sup_le h ((span_singleton_le_iff_mem _ _).mpr ha)
theorem new_mem (S : Space X) (a : Word X) : a ∈ plus S a :=
  mem_sup_right (mem_span_singleton_self a)

theorem cases_plus {S : Space X} {a x : Word X} (h : x ∈ plus S a) :
    x ∈ S ∨ ∃ y ∈ S, x = y + a := by
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp h
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hz
  rcases bit c with rfl | rfl
  · left; simpa using hy
  · exact Or.inr ⟨_,hy,by simp⟩

theorem const_cases {x : Word X} (h : x ∈ (1 : Space X)) : x = 0 ∨ x = 1 := by
  rw [one_eq_span] at h
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp h
  rcases bit c with rfl | rfl <;> simp

theorem dim_one [Fintype X] [Nonempty X] : dim (1 : Space X) = 1 := by
  rw [one_eq_span]; exact finrank_span_singleton one_ne_zero

theorem dim_plus [Fintype X] (S : Space X) (a : Word X) :
    dim (plus S a) ≤ dim S + 1 := by
  by_cases h : a = 0
  · simp [h, plus]
  have q := finrank_sup_add_finrank_inf_eq S (B ∙ a)
  rw [finrank_span_singleton h] at q
  exact q ▸ Nat.le_add_right _ _

theorem dim_new [Fintype X] {S : Space X} {a : Word X} (h : a ∉ S) :
    dim (plus S a) = dim S + 1 := by
  apply le_antisymm (dim_plus ..)
  exact finrank_lt_finrank_of_lt (lt_of_le_not_ge le_sup_left fun hh => h (hh (new_mem S a)))

theorem lin_dim [Fintype X] [Fintype I] (v : I → Word X) :
    dim (lin v) ≤ Fintype.card I := finrank_range_le_card v

theorem coord_indep {F : X → Word I} [Fintype I] (h : Function.Surjective F) :
    LinearIndependent B (coords F) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  obtain ⟨x,hx⟩ := h (Pi.single i 1)
  simpa [sum_apply,coords,hx,Pi.single_apply] using congrFun hc x

theorem aff_dim [Fintype X] [Fintype I] {F : X → Word I} (h : Function.Surjective F) :
    dim (aff (coords F)) = Fintype.card I + 1 := by
  have hh : (1 : Word X) ∉ lin (coords F) := by
    intro hs
    obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun B).mp hs
    obtain ⟨x,hx⟩ := h 0
    simpa [sum_apply,coords,hx] using congrFun hc x
  rw [aff, sup_comm, one_eq_span]
  refine (dim_new hh).trans ?_
  exact congrArg (· + 1) (finrank_span_eq_card (coord_indep h))

variable {S T P : Space X}

theorem pow_mono (h : S ≤ T) (m : ℕ) : S^m ≤ T^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,pow_succ]
    exact mul_le.mpr fun _ ha _ hb => mul_mem_mul (ih ha) (h hb)

theorem pow_up (ho : 1 ≤ S) (h : j ≤ k) : S^j ≤ S^k := by
  induction h with
  | refl => exact le_rfl
  | step h ih =>
    rw [pow_succ]
    intro x hx
    simpa using mul_mem_mul (ih hx) (one_le.mp ho)

private theorem expand (S : Space X) (ho : 1 ≤ S) (p : Word X) (m : ℕ) :
    (plus S p)^(m+1) ≤ S^(m+1) ⊔ S^m * (B ∙ p) := by
  induction m with
  | zero => simp [plus]
  | succ m ih =>
    rw [pow_succ (plus S p)]
    apply mul_le.mpr
    intro a ha b hb
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp (ih ha)
    obtain ⟨w,hw,rfl⟩ := mem_mul_span_singleton.mp hv
    have step (b : Word X) (hb : b ∈ S) :
        (u + w * p) * b ∈ S^(m+1+1) ⊔ S^(m+1) * (B ∙ p) := by
      rw [add_mul, mul_right_comm w p b]
      apply add_mem
      · apply mem_sup_left; rw [pow_succ]; exact mul_mem_mul hu hb
      · apply mem_sup_right; exact mem_mul_span_singleton.mpr
          ⟨_, by rw [pow_succ]; exact mul_mem_mul hw hb,rfl⟩
    rcases cases_plus hb with hb|⟨b,hbb,rfl⟩
    · exact step _ hb
    rw [mul_add]
    apply add_mem (step _ hbb)
    apply mem_sup_right
    rw [add_mul, mul_assoc, idem, ← add_mul]
    exact mem_mul_span_singleton.mpr
      ⟨_, add_mem hu (pow_up ho (Nat.le_succ m) hw),rfl⟩

theorem product_power (ho : 1 ≤ S) {a b : Word X} (ha : a ∈ S) (hb : b ∈ S) (m : ℕ) :
    (plus S (a*b))^m ≤ S^(m+1) := by
  cases m with
  | zero => simpa using ho
  | succ m =>
    refine (expand S ho _ m).trans (sup_le (pow_up ho (Nat.le_succ _)) ?_)
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_mul_span_singleton.mp hx
    rw [pow_succ,pow_succ,← mul_assoc]
    exact mul_mem_mul (mul_mem_mul hy ha) hb

/-- Free affine wiring is implicit in membership of the cumulative space. -/
inductive Program (S : Space X) : ℕ → Space X → Prop
  | start : Program S 0 S
  | gate {j P a b} : Program S j P → a ∈ P → b ∈ P → Program S (j+1) (plus P (a*b))

def Cheap (S : Space X) (k : ℕ) (f : Word X) :=
  ∃ j ≤ k, ∃ P, Program S j P ∧ f ∈ P

theorem Program.le (h : Program S j P) : S ≤ P := by
  induction h with
  | start => exact le_rfl
  | gate _ _ _ ih => exact ih.trans le_sup_left

theorem Program.power (h : Program S j P) (ho : 1 ≤ S) (m : ℕ) : P^m ≤ S^(j+m) := by
  induction h generalizing m with
  | start => simp
  | @gate j P a b h ha hb ih =>
    rw [show j+1+m = j+(m+1) by omega]
    exact (product_power (ho.trans h.le) ha hb m).trans (ih _)

theorem Program.degree (h : Program S j P) (ho : 1 ≤ S) : P ≤ S^(j+1) := by
  simpa using h.power ho 1

/-- Keeping just the two direct linear operands at each step suffices. -/
theorem Program.support [Fintype X] {L : Space X} (h : Program (1 ⊔ L) j P) :
    ∃ U Q : Space X, U ≤ L ∧ dim U ≤ 2*j ∧ P ≤ L ⊔ Q ∧
      ∀ V : Space X, U ≤ V → ∀ m : ℕ, (1 ⊔ V ⊔ Q)^m ≤ (1 ⊔ V)^(j+m) := by
  induction h with
  | start => exact ⟨⊥,1,bot_le,by simp,by rw [sup_comm],by intros; simp [sup_comm]⟩
  | @gate j P a b _ ha hb ih =>
    obtain ⟨U,Q,hu,hd,hp,he⟩ := ih
    obtain ⟨u,hu',x,hx,rfl⟩ := mem_sup.mp (hp ha)
    obtain ⟨v,hv',y,hy,rfl⟩ := mem_sup.mp (hp hb)
    refine ⟨plus (plus U u) v, plus Q ((u+x)*(v+y)),plus_le (plus_le hu hu') hv',?_,?_,?_⟩
    · have := dim_plus U u
      have := dim_plus (plus U u) v
      omega
    · rw [plus, plus, ← sup_assoc]
      exact sup_le_sup_right hp _
    intro V hV m
    have hin : plus U u ≤ V := le_trans le_sup_left hV
    have ha' : u + x ∈ (1 : Space X) ⊔ V ⊔ Q :=
      add_mem (mem_sup_left (mem_sup_right (hin (new_mem U u)))) (mem_sup_right hx)
    have hb' : v + y ∈ (1 : Space X) ⊔ V ⊔ Q :=
      add_mem (mem_sup_left (mem_sup_right (hV (new_mem _ v)))) (mem_sup_right hy)
    rw [plus, ← sup_assoc, show j+1+m = j+(m+1) by omega]
    exact (product_power (le_trans le_sup_left le_sup_left) ha' hb' m).trans
      (he V (le_trans le_sup_left hin) _)

end RhoFloor.Track67
