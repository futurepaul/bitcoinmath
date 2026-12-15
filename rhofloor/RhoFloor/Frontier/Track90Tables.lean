module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace RhoFloor.Track90
open Finset
def joined (S : Finset ℕ) (g : ℕ) := S ∪ S.image (fun x => x ^^^ g)

def sums (S : Finset ℕ) (l : List ℕ) : Finset ℕ :=
  l.foldl joined S

def tables (l : List ℕ) : List ℕ :=
  l.foldr (fun x xs => xs ++ xs.map (fun y => y ^^^ x)) [0]

def closedXor (S : Finset ℕ) : Prop :=
  0 ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x ^^^ y ∈ S

variable {S T V : Finset ℕ} {x y g : ℕ}

theorem joined_mem : x ∈ joined S g ↔ x ∈ S ∨ ∃ a ∈ S, a ^^^ g = x := by
  simp [joined]

theorem joined_sub (S : Finset ℕ) (g : ℕ) : S ⊆ joined S g :=
  fun _ h => joined_mem.mpr (.inl h)

theorem joined_new (h : closedXor S) (g : ℕ) : g ∈ joined S g :=
  joined_mem.mpr (.inr ⟨0,h.1,Nat.zero_xor _⟩)

theorem joined_closed (h : closedXor S) (g : ℕ) : closedXor (joined S g) := by
  refine ⟨joined_sub _ _ h.1,?_⟩
  intro x hx y hy
  rcases joined_mem.mp hx with hx|⟨a,ha,rfl⟩ <;> rcases joined_mem.mp hy with hy|⟨b,hb,rfl⟩
  · exact joined_sub _ _ (h.2 _ hx _ hy)
  · exact joined_mem.mpr (.inr ⟨_,h.2 _ hx _ hb,Nat.xor_assoc ..⟩)
  · rw [Nat.xor_comm]; exact joined_mem.mpr (.inr ⟨_,h.2 _ hy _ ha,Nat.xor_assoc ..⟩)
  · rw [Nat.xor_comm b g,← Nat.xor_assoc,Nat.xor_assoc a,Nat.xor_self,Nat.xor_zero]
    exact joined_sub _ _ (h.2 _ ha _ hb)

theorem joined_le (h : closedXor T) (hs : S ⊆ T) (hg : g ∈ T) : joined S g ⊆ T := by
  intro x hx
  rcases joined_mem.mp hx with hx|⟨a,ha,rfl⟩
  · exact hs hx
  exact h.2 _ (hs ha) _ hg

theorem joined_card (S : Finset ℕ) (g : ℕ) : (joined S g).card ≤ 2*S.card := by
  exact (card_union_le ..).trans (by have := card_image_le (s := S) (f := fun x => x ^^^ g); omega)

theorem joined_double (h : closedXor S) (hg : g ∉ S) : (joined S g).card = 2*S.card := by
  have hd : Disjoint S (S.image (fun x => x ^^^ g)) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
    apply hg
    simpa [← Nat.xor_assoc] using h.2 _ hy _ hx
  have hi : Function.Injective (fun x : ℕ => x ^^^ g) := by
    intro x y e
    simpa [Nat.xor_assoc] using congrArg (fun z => z ^^^ g) e
  rw [joined,card_union_of_disjoint hd,card_image_of_injective _ hi,two_mul]

theorem sums_spec (h : closedXor S) (l : List ℕ) :
    S ⊆ sums S l ∧ closedXor (sums S l) ∧ (∀ x ∈ l, x ∈ sums S l) ∧
      (sums S l).card ≤ 2^l.length*S.card := by
  induction l generalizing S with
  | nil => exact ⟨Subset.rfl,h,by simp,by simp [sums]⟩
  | cons a l ih =>
    obtain ⟨hs,hc,hm,hd⟩ := ih (joined_closed h a)
    refine ⟨Subset.trans (joined_sub _ _) hs,hc,?_,hd.trans ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hh
      · exact hs (joined_new h _)
      exact hm _ hh
    rw [List.length_cons,pow_succ,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (joined_card ..)

theorem tables_closed (l : List ℕ) : closedXor (tables l).toFinset := by
  induction l with
  | nil => simp [tables,closedXor]
  | cons a l ih =>
    have e : (tables (a::l)).toFinset = joined (tables l).toFinset a := by
      ext x; simp [tables,joined]
    rw [e]
    exact joined_closed ih _

/-- Truth tables use the low bit for input zero. The initial space
contains constants and every linear form. One extension is one AND. -/
inductive XorGates (S : Finset ℕ) : ℕ → Finset ℕ → Prop
  | start : XorGates S 0 S
  | step {k V x y} : XorGates S k V → x ∈ V → y ∈ V → XorGates S (k+1) (joined V (x &&& y))

def tableCost (S : Finset ℕ) (k : ℕ) (outputs : List ℕ) :=
  ∃ V, XorGates S k V ∧ ∀ x ∈ outputs, x ∈ V

variable {k : ℕ}

theorem gates_spec (h : closedXor S) (p : XorGates S k V) :
    S ⊆ V ∧ closedXor V ∧ V.card ≤ 2^k*S.card := by
  induction p with
  | start => exact ⟨Subset.rfl,h,by simp⟩
  | step _ _ _ ih =>
    refine ⟨Subset.trans ih.1 (joined_sub ..),joined_closed ih.2.1 _,(joined_card ..).trans ?_⟩
    rw [pow_succ',Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ih.2.2

theorem prefix_gates (p : XorGates S k V) (j : ℕ) (hj : j ≤ k) :
    ∃ P ⊆ V, XorGates S j P ∧ V.card ≤ 2^(k-j)*P.card := by
  induction p with
  | start =>
    obtain rfl : j = 0 := by omega
    exact ⟨S,Subset.rfl,.start,by simp⟩
  | @step k T a b h ha hb ih =>
    by_cases e : j = k+1
    · subst j; exact ⟨_,Subset.rfl,.step h ha hb,by simp⟩
    obtain ⟨P,hp,hg,hd⟩ := ih (by omega)
    refine ⟨P,Subset.trans hp (joined_sub ..),hg,(joined_card ..).trans ?_⟩
    rw [show k+1-j = k-j+1 by omega,pow_succ',Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hd

theorem sums_le (h : closedXor V) (hs : S ⊆ V) {l : List ℕ} (ho : ∀ a ∈ l, a ∈ V) :
    sums S l ⊆ V := by
  induction l generalizing S with
  | nil => exact hs
  | cons x l ih =>
    exact ih (joined_le h hs (ho _ (.head _))) (fun _ ha => ho _ (.tail _ ha))

theorem tables_le (h : closedXor V) {l : List ℕ} (ho : ∀ a ∈ l, a ∈ V) :
    ∀ a ∈ tables l, a ∈ V := by
  induction l with
  | nil => simpa [tables] using h.1
  | cons x l ih =>
    specialize ih (fun _ ha => ho _ (.tail _ ha))
    intro a ha
    change a ∈ tables l ++ (tables l).map (fun y => y ^^^ x) at ha
    rcases List.mem_append.mp ha with he|he
    · exact ih _ he
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
    exact h.2 _ (ih _ hy) _ (ho _ (.head _))

end RhoFloor.Track90
