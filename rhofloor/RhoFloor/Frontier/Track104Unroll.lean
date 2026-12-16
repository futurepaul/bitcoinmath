module
public import RhoFloor.Frontier.Track104Hierarchy

@[expose] public section
noncomputable section
namespace RhoFloor.Track104
open Finset Module
open scoped Classical

variable {X : Type} {p : Ports X} {s n m : ℕ}

def inputs (n : ℕ) : Ports (Bits n) := fun f => f = (fun _ => 0) ∨ ∃ i, f = fun x => x i

theorem gate_step {a b : X → Bit} (ha : p a) (hb : p b) (op : Bit → Bit → Bit)
    (f : X × Bits 1 → ℤ) (rest : Net (fresh p 1) s f) :
    Net p (s+3) (fun x => f (x,fun _ => op (a x) (b x))) := by
  have check := rules_net.2.1 (p := fresh p 1) (.inl ⟨_,ha,rfl⟩) (.inl ⟨_,hb,rfl⟩)
    (.inr ⟨0,rfl⟩) (fun u v w => if w = op u v then 1 else 0)
    (by intros; split <;> simp [alphabet])
  convert rules_net.2.2.2 (rules_net.2.2.1 rest check) using 1
  funext x
  rw [sum_eq_single (fun _ : Fin 1 => op (a x) (b x))]
  · simp
  · intro y _ ne
    have h : y 0 ≠ op (a x) (b x) := fun e => ne (funext fun i => by fin_cases i; exact e)
    simp [h]
  · simp

-- Sequential binary circuits use a new wire per gate. The continuation
-- sees the old ports and the new result, so repeated reads are shared.
def circuit (s : ℕ) : (X : Type) → Ports X → (X → Bit) → Prop :=
  Nat.rec (motive := fun _ => (X : Type) → Ports X → (X → Bit) → Prop)
    (fun _ p f => p f)
    (fun _ prev X p f => ∃ (a b : X → Bit) (op : Bit → Bit → Bit) (g : X × Bits 1 → Bit), p a ∧ p b ∧ prev (X × Bits 1) (fresh p 1) g ∧
      ∀ x, f x = g (x,fun _ => op (a x) (b x))) s

theorem unroll (f : X → Bit) (h : circuit s X p f) :
    Net p (1+3*s) (fun x => ind (f x = 1)) := by
  induction s generalizing X with
  | zero =>
    change p f at h
    exact rules_net.2.1 h h h (fun i _ _ => ind (i = 1)) (by intros; unfold ind; split <;> simp [alphabet])
  | succ s ih =>
    obtain ⟨a,b,op,g,ha,hb,hg,e⟩ := h
    rw [mul_add,mul_one,← add_assoc]
    simp_rw [e]
    exact gate_step ha hb op _ (ih _ hg)

theorem np_network (f : Bits n × Bits m → Bit) (v : circuit s _ (fresh (inputs n) m) f) :
    Net (inputs n) (bill n m (1+3*s)) (fun x => ind (∃ w, f (x,w) = 1)) :=
  existential_net (bits_card _).le (.inl rfl) (fun x => f x = 1) (unroll _ v)

theorem ph_network (B k : ℕ) (b : Bool) (V : Bits n → Prop)
    (ph : level k B b _ (inputs n) V) :
    Net (inputs n) (polyCost k B n) (fun x => ind (V x)) :=
  hierarchy _ _ _ _ ph (bits_card _).le (.inl rfl)

theorem ring_reduction (R : Type) [CommRing R] {I J : Type} [Fintype I] [Fintype J]
    (T : I → J → ℤ) (P : Prop) (exactZ : ∑ i, ∏ j, T i j = ind P) :
    (∑ i, ∏ j, (T i j : R)) = if P then 1 else 0 := by
  have e := congrArg (fun a : ℤ => (a : R)) exactZ
  simpa [ind,apply_ite (fun a : ℤ => (a : R))] using e

theorem alternating_matrix :
    ∃ V : Bits 1 → Prop, level 2 1 true _ (inputs 1) V ∧ V 0 ∧
      Net (inputs 1) (polyCost 2 1 1) (fun x => ind (V x)) := by
  let V := fun _ : Bits 1 => ∀ x : Bits 1, ∃ y : Bits 1, y 0 = x 0
  have h : level 2 1 true _ (inputs 1) V := by
    refine ⟨1,le_rfl,fun x => ∃ y : Bits 1, y 0 = x.2 0,?_,by simp [V,flipP]⟩
    refine ⟨1,le_rfl,fun x => x.2 0 = x.1.2 0,?_,by simp [flipP]⟩
    let p := fresh (fresh (inputs 1) 1) 1
    have a : p (fun x => x.2 0) := .inr ⟨0,rfl⟩
    have b : p (fun x => x.1.2 0) := .inl ⟨_,.inr ⟨0,rfl⟩,rfl⟩
    exact rules_net.2.1 a b b (fun i j _ => ind (i = j))
      (by intros; unfold ind; split <;> simp [alphabet])
  exact ⟨V,h,fun x => ⟨x,rfl⟩,ph_network _ _ _ _ h⟩

end RhoFloor.Track104
