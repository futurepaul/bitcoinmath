module

public import RhoFloor.Frontier.Track100Masks
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Module RhoFloor.Track67 Submodule
namespace RhoFloor.Track100

open Function Finset
variable {n m l : ℕ}

def tripledGuard (code : Fin n ↪ Cube l) (pos : Fin l × Fin 3 ↪ Fin n)
    (x : Cube n) (i : Fin n) : Prop :=
  ∀ b j, pos (b,j) ≠ i → x (pos (b,j)) = code i b

theorem guards_disjoint (code : Fin n ↪ Cube l) (pos : Fin l × Fin 3 ↪ Fin n)
    (x : Cube n) {i j : Fin n} (a : tripledGuard code pos x i)
    (b : tripledGuard code pos x j) : i = j := by
  apply code.injective
  ext u
  have ex : ∃ v, pos (u,v) ≠ i ∧ pos (u,v) ≠ j := by
    by_contra! h
    have r (k : Fin 3) : pos (u,k) = i ∨ pos (u,k) = j := or_iff_not_imp_left.mpr (h k)
    have e (s t : Fin 3) (ne : s ≠ t) : pos (u,s) ≠ pos (u,t) := by simp [ne]
    have h01 := e 0 1 (by decide)
    have h12 := e 1 2 (by decide)
    have h02 := e 0 2 (by decide)
    have := r 0
    have := r 1
    have := r 2
    grind
  obtain ⟨v,p,q⟩ := ex
  exact (a _ _ p).symm.trans (b _ _ q)

theorem guard_data (pos : Fin l × Fin 3 ↪ Fin n) (room : 3*l+m+2 ≤ n) (i : Fin n) :
    ∃ d : Fin m ↪ Fin n, ∃ u : Fin n, u ≠ i ∧ (∀ j, d j ≠ i) ∧
      (∀ j, d j ≠ u) ∧ (∀ b, pos b ≠ u) ∧ (∀ j b, d j ≠ pos b) := by
  classical
  let bad := insert i (univ.image pos)
  have sz : bad.card ≤ 1 + l*3 := (card_insert_le ..).trans (by simp [card_image_of_injective _ pos.injective,add_comm])
  have enough : Fintype.card (Fin (m+1)) ≤ Fintype.card (↥(badᶜ : Finset (Fin n))) := by
    rw [Fintype.card_coe,card_compl,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨p⟩ := Embedding.nonempty_of_card_le enough
  let g (k) := (p k).val
  have ok (k) : g k ≠ i ∧ ∀ b, g k ≠ pos b := by
    have h := (mem_compl.mp (p k).property)
    simp only [bad,mem_insert,mem_image,mem_univ,true_and,not_or,not_exists] at h
    exact ⟨h.1,fun b => Ne.symm (h.2 _)⟩
  have hi : Injective g := fun _ _ h => p.injective (Subtype.ext h)
  exact ⟨⟨fun j => g j.succ,hi.comp (Fin.succ_injective _)⟩,g 0,(ok _).1,fun j => (ok _).1,
    fun j => hi.ne (Fin.succ_ne_zero _),fun b => Ne.symm ((ok _).2 b),fun j => (ok _).2⟩

/-- A spare bit supplies a square root. Its two consecutive flips cancel
while the target is flipped exactly once. -/
theorem even_toggle (A : Cube n → Fin n → Prop) (u : Fin n → Fin n)
    (unique : ∀ x i j, A x i → A x j → i = j)
    (spare : ∀ i, u i ≠ i)
    (stable : ∀ x i, A x i → ∀ b, A (x + Pi.single (u i) 1 + Pi.single i b) i) :
    ∃ P : Equiv.Perm (Cube n), Involutive P ∧ Equiv.Perm.sign P = 1 ∧
      (∀ x i, A x i → P x = x + Pi.single i 1) ∧ (∀ x, (∀ i, ¬ A x i) → P x = x) := by
  classical
  let R (x : Cube n) := if h : ∃ i, A x i then
      x + Pi.single (u h.choose) 1 + Pi.single h.choose (x (u h.choose)) else x
  have step (x i) (h : A x i) :
      R x = x + Pi.single (u i) 1 + Pi.single i (x (u i)) := by
    have ex : ∃ j, A x j := ⟨i,h⟩
    rw [show R x = _ from dite_eq_left ex,unique _ _ _ ex.choose_spec h]
  have keep (x i) (h : A x i) : A (R x) i := by rw [step x i h]; exact stable _ _ h _
  have pair (x i) (h : A x i) : R (R x) = x + Pi.single i 1 := by
    rw [step _ _ (keep _ _ h),step _ _ h]
    ext j
    simp only [Pi.add_apply,Pi.single_apply,ite_eq_right (spare i),add_zero]
    by_cases e : j = i
    · subst j; simp [Ne.symm (spare _),add_assoc (x i),← add_assoc (x (u i))]
    simp [e,add_assoc]
  have off (x) (h : ∀ i, ¬ A x i) : R x = x := by
    simp [R,not_exists.mpr h]
  have inv : Involutive (R ∘ R) := by
    intro x
    simp only [comp_apply]
    by_cases h : ∃ i, A x i
    · obtain ⟨i,hi⟩ := h
      rw [pair _ _ (keep _ _ (keep _ _ hi)),pair _ _ hi,add_assoc,double,add_zero]
    rw [off x (not_exists.mp h),off x (not_exists.mp h),off x (not_exists.mp h),off x (not_exists.mp h)]
  let Q : Equiv.Perm (Cube n) := ⟨R,R ∘ R ∘ R,inv,inv⟩
  refine ⟨Q*Q,inv,?_,pair,fun x h => show R (R x) = x by rw [off x h,off x h]⟩
  rw [Equiv.Perm.sign_mul]
  exact (show ∀ x : ℤˣ, x*x = 1 from fun x => by
    rcases Int.units_eq_one_or x with rfl|rfl <;> simp) _


/-- Construct the guarded involution for every scalar predicate, with all
sections available at once. No hardness assumption is needed here. -/
theorem guarded_involution (f : Word (Cube m)) (bits : n ≤ 2^l) (room : 3*l+m+2 ≤ n) :
    ∃ P : Equiv.Perm (Cube n), Involutive P ∧ Equiv.Perm.sign P = 1 ∧ sections P f := by
  classical
  obtain ⟨code⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (Cube l) by simpa [Cube,Word,B,ZMod.card] using bits)
  obtain ⟨pos⟩ := Embedding.nonempty_of_card_le
    (show Fintype.card (Fin l × Fin 3) ≤ Fintype.card (Fin n) by simp; omega)
  choose d u hu hd spare head fresh using guard_data pos room
  let A (x : Cube n) (i : Fin n) := tripledGuard code pos x i ∧ f (x ∘ d i) = 1
  have unique : ∀ x i j, A x i → A x j → i = j :=
    fun x _ _ a b => guards_disjoint code pos x a.1 b.1
  have stable (x i) (h : A x i) (b : B) : A (x + Pi.single (u i) 1 + Pi.single i b) i := by
    constructor
    · intro p q hi
      simpa [Pi.single_apply,hi,head] using h.1 p q hi
    have eq : (x + Pi.single (u i) 1 + Pi.single i b) ∘ d i = x ∘ d i := by
      ext j; simp [spare,hd]
    rw [eq]
    exact h.2
  obtain ⟨P,inv,sign,onGuard,off⟩ := even_toggle A u unique hu stable
  refine ⟨P,inv,sign,fun i => ?_⟩
  let init := Function.extend pos (fun b => code i b.1) (0 : Cube n)
  let e (x : Cube m) := Function.extend (d i) x init
  refine ⟨e,aff_le (aff_one _) ?_,?_⟩
  · intro j
    by_cases h : ∃ a, d i a = j
    · obtain ⟨a,rfl⟩ := h
      have eq : coords e (d i a) = coords id a := funext fun x => (d i).injective.extend_apply x init a
      rw [eq]; exact aff_mem _ _
    have eq : coords e j = init j • (1 : Word (Cube m)) := by
      ext x
      simp [coords,e,Function.extend_apply' _ _ j h]
    rw [eq]
    exact smul_mem _ _ (one_le.mp (aff_one _))
  intro x
  have fixed : tripledGuard code pos (e x) i := by
    intro p q _
    have no : ¬ ∃ a, d i a = pos (p,q) := fun ⟨a,h⟩ => fresh i a _ h
    rw [show e x (pos (p,q)) = init _ from Function.extend_apply' _ _ _ no]
    exact pos.injective.extend_apply _ _ (p,q)
  have read : (e x ∘ d i) = x := funext ((d i).injective.extend_apply x init)
  rcases bit (f x) with h|h
  · have none : ∀ j, ¬ A (e x) j := by
      intro j a
      have eq := guards_disjoint code pos _ a.1 fixed
      subst j
      have one := a.2
      rw [read,h] at one
      exact zero_ne_one one
    simp [off _ none,h]
  rw [h]
  exact onGuard _ _ ⟨fixed,by rw [read,h]⟩

theorem uniform_bound (f : Word (Cube m)) {k : ℕ} (bits : n ≤ 2^l) (room : 3*l+m+2 ≤ n)
    (hm : 0 < m) (hk : k ≤ m) (hard : directional k f) :
    ∃ P : Equiv.Perm (Cube n), Involutive P ∧ Equiv.Perm.sign P = 1 ∧ sections P f ∧
      n-1 + (m-k+(m+1)/2) ≤ MC P ∧ MC P ≤ Tclean P := by
  obtain ⟨P,inv,even,sec⟩ := guarded_involution f bits room
  obtain ⟨W,hW,inc⟩ := MC_spec P
  exact ⟨P,inv,even,sec,vector_bound P f (by omega) hm hk hard sec
    ⟨W,hW,le_sup_right.trans inc⟩,(le_max_left ..).trans (bennett P).1⟩

theorem clean_witness :
    ∃ P : Equiv.Perm (Cube 16), Involutive P ∧ Equiv.Perm.sign P = 1 ∧
      sections P (fun x : Cube 2 => x 0*x 1) ∧ 16 ≤ MC P ∧ MC P ≤ Tclean P ∧
      ∃ C : CleanToffoliCircuit 16, C.computes P := by
  obtain ⟨P,a,b,c,d,e⟩ := uniform_bound _ (by decide : 16 ≤ 2^4) (by decide)
    (by decide) (by decide) two_point_example.1
  obtain ⟨_,C,hC,_⟩ := clean_exists P
  exact ⟨P,a,b,c,d,e,C,hC⟩

end RhoFloor.Track100
