module

public import RhoFloor.Frontier.Track72Degree

/-! Shannon counting of ordered AND programs. Each prefix is counted as a
space. Padding is a zero product, so one level covers every shorter trace. -/
@[expose] public section
noncomputable section
namespace RhoFloor.Track72
open Track67 Submodule
variable {X A I J : Type} {S P Q : Space X} {n m j k b : ℕ}

open Finset
open scoped Classical
variable [Fintype X]

def spaces (S : Space X) (k : ℕ) : Finset (Space X) :=
  univ.filter (fun P => Program S k P)

theorem mem_spaces : P ∈ spaces S k ↔ Program S k P := by simp [spaces]

def choices (P : Space X) : Finset (Space X) :=
  univ.image (fun a : P × P => plus P (a.1.val * a.2.val))

theorem choices_bound (P : Space X) : #(choices P) ≤ 2^(2*dim P) := by
  unfold choices
  refine card_image_le.trans ?_
  rw [card_univ,Fintype.card_prod,Module.card_eq_pow_finrank (K := B),two_mul,pow_add]
  simp [dim,B,ZMod.card]

theorem prefix_subset (S : Space X) (k : ℕ) : spaces S (k+1) ⊆ (spaces S k).biUnion choices := by
  intro Q h
  rw [mem_spaces] at h
  cases h with
  | @gate _ P a b p ha hb =>
    exact mem_biUnion.mpr ⟨P,mem_spaces.mpr p,mem_image.mpr
      ⟨(⟨a,ha⟩,⟨b,hb⟩),mem_univ _,rfl⟩⟩

theorem space_bound (S : Space X) (k : ℕ) :
    #(spaces S k) ≤ 2^(k*(2*dim S+k-1)) := by
  induction k with
  | zero =>
    simp only [zero_mul,pow_zero]
    apply card_le_one.mpr
    intro P hp Q hq
    rw [mem_spaces] at hp hq
    cases hp; cases hq; rfl
  | succ k ih =>
    have sub := prefix_subset S k
    refine (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ (2^(2*(dim S+k)))
      (fun P hp => (choices_bound P).trans (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left _ (mem_spaces.mp hp).cost)))).trans
        ((Nat.mul_le_mul_right _ ih).trans ?_))
    rw [← pow_add]
    apply le_of_eq
    congr 1
    cases k with
    | zero => simp
    | succ k =>
      rw [show 2*dim S+(k+1)-1 = 2*dim S+k by omega,
        show 2*dim S+(k+1+1)-1 = 2*dim S+k+1 by omega]
      ring

def outputs (m : ℕ) (P : Space X) : Finset (X → Cube m) :=
  univ.image (fun a : Fin m → P => fun x i => (a i).val x)

theorem output_bound (P : Space X) (m : ℕ) : #(outputs m P) ≤ 2^(m*dim P) := by
  unfold outputs
  refine card_image_le.trans ?_
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Module.card_eq_pow_finrank (K := B),
    mul_comm,pow_mul]
  simp [dim,B,ZMod.card]

theorem mem_outputs {F : X → Cube m} (h : aff (coords F) ≤ P) : F ∈ outputs m P :=
  mem_image.mpr ⟨fun i => ⟨_,h (aff_mem (coords F) i)⟩,mem_univ _,rfl⟩

omit [Fintype X] in
theorem pad (p : Program S j P) (h : j ≤ k) : Program S k P := by
  induction h with
  | refl => exact p
  | step _ ih =>
    have g := Program.gate ih (zero_mem _) (zero_mem _)
    rwa [zero_mul,plus_absorb (zero_mem _)] at g

def descriptions (n m k : ℕ) := (spaces (inputs n) k).biUnion (outputs m)
def bits (n m k : ℕ) := k*(2*n+k+1)+m*(n+k+1)

theorem input_dim (n : ℕ) : dim (inputs n) = n+1 := by
  rw [inputs,aff_dim Function.surjective_id,Fintype.card_fin]

theorem shannon (n m k : ℕ) : #(descriptions n m k) ≤ 2^bits n m k := by
  refine (card_biUnion_le_card_mul _ _ (2^(m*(n+k+1))) (fun P hp =>
    (output_bound _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ?_)))).trans
    ((Nat.mul_le_mul_right _ (space_bound _ _)).trans ?_)
  · have h := (mem_spaces.mp hp).cost
    rw [input_dim] at h
    omega
  rw [input_dim,← pow_add,show 2*(n+1)+k-1 = 2*n+k+1 by omega]
  exact le_rfl

theorem covered {F : Cube n → Cube m} (h : mc F ≤ k) : F ∈ descriptions n m k := by
  obtain ⟨P,p,hp⟩ := mc_spec F
  exact mem_biUnion.mpr ⟨_,mem_spaces.mpr (pad p h),mem_outputs hp⟩

theorem cube_card (n : ℕ) : Fintype.card (Cube n) = 2^n := by
  simp [Cube,Word,B,ZMod.card]

theorem hard_scalar (h : bits n 1 k < 2^n) : ∃ f : Cube n → B, k < MC₁ f := by
  by_contra! bad
  let e : (Cube n → B) → ↥(descriptions n 1 k) := fun f => ⟨scalar f, covered (bad f)⟩
  have inj : Function.Injective e := by
    intro f g he
    exact funext fun x => congrArg (fun z => z.val x 0) he
  have q := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fun,cube_card,Fintype.card_coe,show Fintype.card B = 2 from ZMod.card 2] at q
  exact (Nat.pow_lt_pow_right (a := 2) (by decide) h).not_ge (q.trans (shannon ..))

theorem hard_perm (h : 2^bits n n k < (2^n).factorial) :
    ∃ F : Equiv.Perm (Cube n), k < Tclean F := by
  by_contra! bad
  have bound (F : Equiv.Perm (Cube n)) : mc F ≤ k := by
    rw [square_mc]
    exact (le_max_left ..).trans ((bennett F).1.trans (bad F))
  let e : Equiv.Perm (Cube n) → ↥(descriptions n n k) := fun F => ⟨F,covered (bound F)⟩
  have inj : Function.Injective e := fun _ _ he => Equiv.ext (congrFun (congrArg Subtype.val he))
  have q := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_perm,cube_card,Fintype.card_coe] at q
  exact h.not_ge (q.trans (shannon ..))

end RhoFloor.Track72
