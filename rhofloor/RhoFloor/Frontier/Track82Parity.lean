module

public import RhoFloor.Frontier.Track82Cubic

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

open Equiv
open scoped Classical
variable {I X : Type} [Fintype I] [DecidableEq I] {i j : I}

def pulse (i : I) (f : Word I → B) (x : Word I) := x + Pi.single i (f x)

def Blind (i : I) (f : Word I → B) := ∀ x b, f (x + Pi.single i b) = f x

omit [Fintype I] in
theorem blind_coord (h : j ≠ i) : Blind i (fun x => x j) := by
  intro x b; simp [h]

omit [Fintype I] in
theorem pulse_perm (i : I) (f : Word I → B) (h : Blind i f) :
    Function.Involutive (pulse i f) := by
  unfold Blind at h; intro x; simp only [pulse,h,add_assoc,double,add_zero]

theorem pulse_even (hij : i ≠ j) (f : Word I → B) (hi : Blind i f) (hj : Blind j f) :
    ∃ p : Perm (Word I), Perm.sign p = 1 ∧ ∀ x, p x = pulse i f x := by
  let a := (pulse_perm j f hj).toPerm
  let b := (pulse_perm i (fun x => x j) (blind_coord hij.symm)).toPerm
  refine ⟨b*a*(b*a),?_,fun x => ?_⟩
  · rw [map_mul]
    rcases Int.units_eq_one_or (Perm.sign (b*a)) with h|h <;> rw [h] <;> decide
  change pulse i (fun x => x j) (pulse j f (pulse i (fun x => x j) (pulse j f x))) = _
  unfold Blind at hi hj
  simp only [pulse,hi,hj,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne hij.symm,
    add_zero]
  funext l
  by_cases h : l = i
  · subst l
    simp [hij,add_assoc]
    rw [add_left_comm,twice,add_zero]
  by_cases h' : l = j
  · subst l; simp [hij.symm,add_assoc]
  simp [h,h']

theorem spare (h : 4 ≤ Fintype.card I) (i j k : I) : ∃ a, i ≠ a ∧ j ≠ a ∧ k ≠ a := by
  obtain ⟨a,ha⟩ := exists_mem_notMem_of_card_lt_card (s := {i,j,k}) (t := univ)
    (by rw [card_univ]; have := card_insert_le i {j,k}; have := card_insert_le j {k}
        rw [card_singleton] at *; omega)
  simp only [mem_insert,mem_singleton,not_or] at ha
  exact ⟨a,Ne.symm ha.2.1,Ne.symm ha.2.2.1,Ne.symm ha.2.2.2⟩

theorem path_sign (h : 4 ≤ Fintype.card I) {x y : Reg I X} {t : ℕ} {W : Space X}
    (p : Path x y t W) :
    ∃ e : Perm (Word I), Perm.sign e = 1 ∧ ∀ z, e (fun i => x i z) = fun i => y i z := by
  induction p with
  | skip => exact ⟨1,map_one _,fun _ => rfl⟩
  | seq _ _ ih jh =>
    obtain ⟨a,ha,hx⟩ := ih
    obtain ⟨b,hb,hy⟩ := jh
    exact ⟨b*a,by rw [map_mul,ha,hb,one_mul],fun z => by rw [Perm.mul_apply,hx,hy]⟩
  | @step x y i a t g h' he =>
    suffices ∃ f : Word I → B, (∀ z, f (fun i => x i z) = a z) ∧
        ∃ j, i ≠ j ∧ Blind i f ∧ Blind j f by
      obtain ⟨f,hf,j,hij,hi,hj⟩ := this
      obtain ⟨e,hs,hh⟩ := pulse_even hij f hi hj
      refine ⟨e,hs,fun z => ?_⟩
      rw [hh,pulse,hf]
      funext l
      by_cases hl : l = i
      · subst l; simp [he]
      simp [h' _ hl,hl]
    cases g with
    | neg =>
      obtain ⟨j,hj,_⟩ := spare h i i i
      exact ⟨fun _ => 1,fun _ => rfl,j,hj,fun _ _ => rfl,fun _ _ => rfl⟩
    | cx j hj =>
      obtain ⟨k,hk,hjk,_⟩ := spare h i j j
      exact ⟨fun x => x j,fun _ => rfl,k,hk,blind_coord hj,blind_coord hjk⟩
    | ccx j k hj hk _ =>
      obtain ⟨l,hl,hjl,hkl⟩ := spare h i j k
      exact ⟨fun x => x j*x k,fun _ => rfl,l,hl,
        fun _ _ => by simp [hj,hk],fun _ _ => by simp [hjl,hkl]⟩

theorem no_aux_even {n t : ℕ} (hn : 4 ≤ n) (F : Perm (Cube n)) (h : Dirty F 0 t) :
    Perm.sign F = 1 := by
  obtain ⟨_,_,_,⟨p⟩⟩ := h
  obtain ⟨e,he,hg⟩ := path_sign (by simpa [Wires] using hn) p
  let E : Cube n ≃ Word (Wires n 0) := (Equiv.sumEmpty (Fin n) (Fin 0)).symm.arrowCongr
    (Equiv.refl B)
  refine (Perm.sign_eq_sign_of_equiv F e E ?_).trans he
  intro x
  have key (x : Cube n) : (fun i => borrowed id 0 i (x,0)) = E x := by
    funext i; cases i with
    | inl i => rfl
    | inr i => exact i.elim0
  have hh := hg (x,0)
  rw [key] at hh
  rw [hh]
  funext i; cases i with
  | inl i => rfl
  | inr i => exact i.elim0

end RhoFloor.Track82
