module
public import RhoFloor.Frontier.Track111Spectrum

@[expose] public section
noncomputable section
namespace RhoFloor.Track111
open Finset Real Filter

/-- On a Boolean subcube the coefficient of the full monomial is
the sum of the evaluations in characteristic two. -/
def topANF {X : Type} [Fintype X] (f : X → Bit) := ∑ x, f x

def legal {a : ℕ} (m : Fin (2^a)) (x : Fin (2^a)) : Bit := if x < m then 1 else 0

theorem odd_top {a : ℕ} (m : Fin (2^a)) (odd : Odd m.val) : topANF (legal m) = 1 := by
  unfold topANF legal
  rw [sum_boole,show (univ.filter fun x => x < m) = Iio m by ext; simp,Fin.card_Iio]
  obtain ⟨k,hk⟩ := odd
  rw [hk]
  simp [Bit,show (2 : ZMod 2) = 0 by decide]

theorem disjoint_degree {I : Type} [Fintype I] [DecidableEq I] {X : Type} [Fintype X]
    (f : I → X → Bit) (full : ∀ i, topANF (f i) = 1) :
    topANF (fun x : I → X => ∏ i, f i (x i)) = 1 := by
  rw [topANF,← Fintype.prod_sum f]
  exact prod_eq_one fun i _ => full i

theorem consecutive (d s : ℕ) : ∃ idx : Fin (s/2) → Fin s,
    Function.Injective idx ∧ ∀ i, Odd (d+2+(idx i).val) := by
  refine ⟨fun i => ⟨2*i.val+(1-d%2), by omega⟩,?_,?_⟩
  · intro i j e
    have h := congrArg Fin.val e
    simp only at h
    exact Fin.ext (by omega)
  intro i
  rw [Nat.odd_iff]
  simp only
  omega

theorem rank_parity {n : ℕ} {Y : Type} [Fintype Y] [AddCommGroup Y]
    (A : (Fin n → Bit) →+ Y) (f : Y → Bit) (few : Fintype.card Y < 2^n) :
    topANF (fun x => f (A x)) = 0 := by
  have h : Fintype.card Y < Fintype.card (Fin n → Bit) := by
    simpa [Fintype.card_fun,Bit,ZMod.card] using few
  obtain ⟨x,y,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt A h
  let z := x-y
  have z0 : A z = 0 := by simp [z,e]
  have zz : z+z = 0 := funext fun i => CharTwo.add_self_eq_zero (z i)
  apply sum_involution (fun a _ => a+z)
  · intro a _
    rw [map_add,z0,add_zero,CharTwo.add_self_eq_zero]
  · intro a _ _ eq
    exact sub_ne_zero.mpr ne (add_left_cancel (eq.trans (add_zero a).symm))
  · exact fun _ _ => mem_univ _
  intro a _
  rw [add_assoc,zz,add_zero]

abbrev Signal (n : ℕ) := (Fin n → Bit) → Bit

def Vanish {n : ℕ} (S : Set (Signal n)) (d : ℕ) : Prop :=
  ∀ B : Finset (Signal n), (∀ g ∈ B, g ∈ S) → B.card < d →
    topANF (fun x => ∏ g ∈ B, g x) = 0

def Raw (n : ℕ) : Set (Signal n) :=
  {g | ∃ (l : (Fin n → Bit) →+ Bit) (c : Bit), ∀ x, g x = l x+c}

theorem raw_vanish (n : ℕ) : Vanish (Raw n) n := by
  classical
  intro B all small
  choose l c h using fun i : ↥B => all i.val i.property
  let A : (Fin n → Bit) →+ (↥B → Bit) :=
    { toFun := fun x i => l i x
      map_zero' := funext fun i => map_zero _
      map_add' := fun x y => funext fun i => map_add _ _ _ }
  have p : Fintype.card (↥B → Bit) < 2^n := by
    simpa [Fintype.card_fun,Bit,ZMod.card] using Nat.pow_lt_pow_right (by decide : 1 < 2) small
  have e : (fun x => ∏ g ∈ B, g x) = (fun x => ∏ i : ↥B, (A x i + c i)) := by
    funext x
    rw [← B.prod_attach]
    exact prod_congr rfl fun i _ => h i x
  rw [e]
  exact rank_parity A (fun y => ∏ i, (y i+c i)) p

open scoped Classical in
theorem bool_insert {n : ℕ} (B : Finset (Signal n)) (g : Signal n) (x : Fin n → Bit) :
    (∏ f ∈ insert g B, f x) = g x * ∏ f ∈ B, f x := by
  by_cases h : g ∈ B
  · rw [insert_eq_of_mem h,← mul_prod_erase B _ h,← mul_assoc]
    have sq : ∀ b : Bit, b*b = b := by decide
    rw [sq]
  exact prod_insert h

theorem xor_free {n d : ℕ} {S : Set (Signal n)} {u v : Signal n}
    (h : Vanish S d) (a : u ∈ S) (b : v ∈ S) : Vanish (insert (u+v) S) d := by
  classical
  intro B all small
  by_cases t : u+v ∈ B
  · let R := B.erase (u+v)
    have k (g : Signal n) (hg : g ∈ S) :
        (∑ x, g x * ∏ f ∈ R, f x) = 0 := by
      have p : (insert g R).card < d := by
        have z := card_insert_le g R
        have e : R.card = B.card-1 := card_erase_of_mem t
        have := card_pos.mpr ⟨_,t⟩
        omega
      have l : ∀ f ∈ insert g R, f ∈ S := by
        intro f hf
        rcases mem_insert.mp hf with rfl|hf
        · exact hg
        exact (all f (mem_erase.mp hf).2).resolve_left (mem_erase.mp hf).1
      simpa only [topANF,bool_insert] using h _ l p
    unfold topANF
    simp_rw [← mul_prod_erase B _ t,Pi.add_apply,add_mul]
    rw [sum_add_distrib,k u a,k v b,add_zero]
  exact h B (fun f hf => (all f hf).resolve_left (by rintro rfl; contradiction)) small

theorem and_charge {n d : ℕ} {S : Set (Signal n)} {u v : Signal n}
    (h : Vanish S (d+1)) (a : u ∈ S) (b : v ∈ S) : Vanish (insert (u*v) S) d := by
  classical
  intro B all small
  by_cases t : u*v ∈ B
  · let R := B.erase (u*v)
    have p : (insert u (insert v R)).card < d+1 := by
      have := card_insert_le u (insert v R)
      have s := card_insert_le v R
      have e : R.card = B.card-1 := card_erase_of_mem t
      have pos := card_pos.mpr ⟨_,t⟩
      omega
    have l : ∀ f ∈ insert u (insert v R), f ∈ S := by
      intro f hf
      simp only [mem_insert] at hf
      rcases hf with rfl|rfl|hf
      · exact a
      · exact b
      exact (all f (mem_erase.mp hf).2).resolve_left (mem_erase.mp hf).1
    unfold topANF
    simp_rw [← mul_prod_erase B _ t,Pi.mul_apply,mul_assoc]
    simpa only [topANF,bool_insert] using h _ l p
  exact h B (fun f hf => (all f hf).resolve_left (by rintro rfl; contradiction)) (by omega)

/-- Forward circuit execution with free linear gates and charged products.
Previously computed wires remain available. -/
inductive Computes {n : ℕ} (out : Signal n) : Set (Signal n) → ℕ → Prop
  | done {S} : out ∈ S → Computes out S 0
  | add {S t u v} : u ∈ S → v ∈ S → Computes out (insert (u+v) S) t → Computes out S t
  | mul {S t u v} : u ∈ S → v ∈ S → Computes out (insert (u*v) S) t → Computes out S (t+1)

theorem degree_bound {n t : ℕ} {out : Signal n} {S : Set (Signal n)}
    (compute : Computes out S t) (full : topANF out ≠ 0) :
    ∀ d, Vanish S d → d ≤ t+1 := by
  classical
  induction compute with
  | done h =>
    intro d p
    by_contra! bad
    have z := p {_} (fun f hf => (mem_singleton.mp hf).symm ▸ h) (by simpa using bad)
    exact full (by simpa using z)
  | add a b _ ih => exact fun d p => ih d (xor_free p a b)
  | mul a b _ ih =>
    rintro (_|d) p
    · omega
    have := ih d (and_charge p a b)
    omega

theorem literal_obstruction {a s t u : ℕ}
    (m : Fin (s/2) → Fin (2^a)) (odd : ∀ i, Odd (m i).val)
    (bits : (Fin (a*(s/2)) → Bit) ≃ (Fin (s/2) → Fin (2^a)))
    (out : Signal (a*(s/2))) (truth : ∀ x, out x = ∏ i, legal (m i) (bits x i))
    (circuit : Computes out (Raw _) t)
    (rank : (Fin (a*(s/2)) → Bit) →+ (Fin u → Bit)) (post : (Fin u → Bit) → Bit)
    (aff : Signal (a*(s/2))) (linear : aff ∈ Raw _)
    (factor : ∀ x, out x = aff x + post (rank x)) :
    a*(s/2) ≤ t+1 ∧ a*(s/2) ≤ max 1 u := by
  have full : topANF out ≠ 0 := by
    have eq := disjoint_degree (fun i => legal (m i)) (fun i => odd_top _ (odd i))
    unfold topANF at *
    simp_rw [truth]
    rw [Equiv.sum_comp bits (fun y => ∏ i, legal (m i) (y i)),eq]
    exact one_ne_zero
  refine ⟨degree_bound circuit full _ (raw_vanish _),?_⟩
  by_contra! bad
  have l : topANF aff = 0 := by
    by_contra ne
    have := degree_bound (Computes.done linear) ne _ (raw_vanish _)
    omega
  have r := rank_parity rank post (by
    simpa [Fintype.card_fun,Bit,ZMod.card] using
      Nat.pow_lt_pow_right (by decide : 1 < 2) (show u < a*(s/2) by omega))
  unfold topANF at *
  apply full
  simp_rw [factor]
  rw [sum_add_distrib,l,r,add_zero]

end RhoFloor.Track111
