module
public import RhoFloor.Frontier.Track106Split

@[expose] public section
noncomputable section
namespace RhoFloor.Track106
open Finset Real

open Track105
open scoped Classical
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]

-- Unroll the first gate. Its output is a new free input to the remaining circuit.
def Circuit : ℕ → (V : Type) → [AddCommGroup V] → (V → Bit) → Prop :=
  Nat.rec (motive := fun _ => (V : Type) → [AddCommGroup V] → (V → Bit) → Prop)
    (fun _ _ f => Degree 1 f)
    (fun _ recu V _ f => ∃ a b : V → Bit, Degree 1 a ∧ Degree 1 b ∧
      ∃ g : V × Bit → Bit, recu _ g ∧ ∀ x, f x = g (x,a x*b x))

theorem restrict_degree (A : V → W) (add : ∀ x y, A (x+y) = A x + A y)
    (n : ℕ) (f : W → Bit) (hf : Degree n f) : Degree n (fun x => f (A x)) := by
  induction n generalizing f with
  | zero => exact fun _ _ => (degree_base f).mp hf _ _
  | succ n ih =>
    rw [degree_step] at *
    intro v
    convert ih _ (hf (A v)) using 1
    funext x
    simp [derivBit,add]

theorem raise_bit {f : V → Bit} (n : ℕ) (h : Degree n f) : Degree (n+1) f := by
  induction n generalizing f with
  | zero =>
    rw [degree_base] at h
    rw [degree_step]
    intro v
    rw [degree_base]
    intro x y
    simp only [derivBit,h (x+v) (y+v),h x y]
  | succ n ih =>
    rw [degree_step] at h ⊢
    exact fun v => ih (h v)

theorem substitute_gate (d : ℕ) (g : V × Bit → Bit) (hg : Degree (d+1) g)
    (a b : V → Bit) (ha : Degree 1 a) (hb : Degree 1 b) :
    Degree (d+2) (fun x => g (x,a x*b x)) := by
  let Z := fun x : V => (x,(0:Bit))
  have add (x y : V) : Z (x+y) = Z x + Z y := by simp [Z]
  have e := raise_bit _ (restrict_degree Z add _ _ hg)
  have l := restrict_degree Z add d _ ((degree_step d g).mp hg (0,1))
  have t := degree_product _ _ _ _ l (degree_product _ _ _ _ ha hb)
  convert degree_sum _ _ _ e t using 1
  funext x
  simp [derivBit,Z]
  have bit : ∀ y : Bit, y = 0 ∨ y = 1 := by decide
  rcases bit (a x*b x) with h|h <;> simp [h]

theorem circuit_degree (s : ℕ) (f : V → Bit) (c : Circuit s V f) : Degree (s+1) f := by
  induction s generalizing V with
  | zero => exact c
  | succ s ih =>
    obtain ⟨a,b,ha,hb,g,hg,h⟩ := c
    rw [funext h]
    exact substitute_gate s g (ih _ hg) a b ha hb

theorem coordinate_gate : Degree 1 (fun x : V × Bit => x.2) := by
  rw [degree_step]; intro v; rw [degree_base]; intro x y; simp [derivBit]

theorem fold_gates {I : Type} (s : Finset I) (a : V → Bit) (ha : Degree 1 a)
    (f : I → V → Bit) (hf : ∀ i ∈ s, Degree 1 (f i)) :
    Circuit s.card V (fun x => a x * ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on generalizing V with
  | empty => simp only [card_empty,prod_empty,mul_one]; exact ha
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi]
    refine ⟨a,f i,ha,hf i (mem_insert_self ..),_,ih _ coordinate_gate
      (fun j x => f j x.1) (fun j hj => restrict_degree Prod.fst (by intros; rfl) _ _
        (hf j (mem_insert_of_mem hj))),fun x => ?_⟩
    simp only [prod_insert hi,mul_assoc]

theorem conjunction_gates {I : Type} (s : Finset I) (ne : s.Nonempty) (f : I → V → Bit)
    (hf : ∀ i ∈ s, Degree 1 (f i)) :
    Circuit (s.card-1) V (fun x => ∏ i ∈ s, f i x) := by
  obtain ⟨i,hi⟩ := ne
  have h := fold_gates (s.erase i) _ (hf i hi) f (fun j hj => hf j (mem_erase.mp hj).2)
  rw [card_erase_of_mem hi] at h
  convert h using 1
  funext x
  exact (mul_prod_erase s (fun j => f j x) hi).symm

-- First materialize the selected independent products, then conjoin the affine leaves.
theorem product_bank {I : Type} [Fintype I] [Nonempty I] (s : Finset I)
    (f a b : I → V → Bit) (hf : ∀ i, Degree 1 (f i))
    (ha : ∀ i, Degree 1 (a i)) (hb : ∀ i, Degree 1 (b i)) :
    Circuit (s.card+(Fintype.card I-1)) V (fun x =>
      ∏ i, (f i x + if i ∈ s then a i x*b i x else 0)) := by
  induction s using Finset.induction_on generalizing V with
  | empty =>
    simpa using conjunction_gates univ univ_nonempty f (fun i _ => hf i)
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,Nat.succ_add]
    let F := fun j (x : V × Bit) => f j x.1 + if j = i then x.2 else 0
    have hF (j) : Degree 1 (F j) := by
      apply degree_sum _ _ _ (restrict_degree Prod.fst (by intros; rfl) _ _ (hf j))
      by_cases e : j = i
      · simpa [e] using (coordinate_gate (V := V))
      simpa [e] using (degree_const (V := V × Bit) 1 0)
    refine ⟨a i,b i,ha i,hb i,_,ih F (fun j x => a j x.1) (fun j x => b j x.1) hF
      (fun j => restrict_degree Prod.fst (by intros; rfl) _ _ (ha j))
      (fun j => restrict_degree Prod.fst (by intros; rfl) _ _ (hb j)),fun x => ?_⟩
    apply prod_congr rfl
    intro j _
    by_cases e : j = i <;> simp [F,e,hi]

theorem xor_affine (s : ℕ) (f a : V → Bit) (c : Circuit s V f) (ha : Degree 1 a) :
    Circuit s V (fun x => a x + f x) := by
  induction s generalizing V with
  | zero => exact degree_sum _ _ _ ha c
  | succ s ih =>
    obtain ⟨u,v,hu,hv,g,hg,e⟩ := c
    exact ⟨u,v,hu,hv,_,ih g (fun x => a x.1) hg
      (restrict_degree Prod.fst (by intros; rfl) _ _ ha),fun x => by simp only [e]⟩

end RhoFloor.Track106
