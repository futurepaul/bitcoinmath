module

public import RhoFloor.Frontier.Track77Product
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section
noncomputable section
namespace RhoFloor.Track85.Deletion
open Finset Relation

abbrev Pair (n : ℕ) := Fin n × Fin n
abbrev Data (n B : ℕ) := Pair n → Fin B → Bool
abbrev Neighbors (n : ℕ) := Fin n → Finset (Fin n)

variable {n B M : ℕ} {V E : Type}

/-- Edges of the induced side-information graph point to known rows.
The strict order excludes loops, so only nonedges can be selected. -/
def acyclic (N : Neighbors n) (U : Finset (Pair n)) : Prop :=
  ∃ t : Pair n → ℕ, ∀ a ∈ U, ∀ b ∈ U, b.1 ∈ N a.2 → t a < t b

def family (N : Neighbors n) : Finset (Finset (Pair n)) := by
  classical
  exact (univ : Finset (Finset (Pair n))).filter (acyclic N)

def mais (N : Neighbors n) := (family N).sup Finset.card

def recovers {Z : Type} (N : Neighbors n) (send : Data n B → Z) : Prop :=
  ∀ x y, send x = send y → ∀ j, (∀ i ∈ N j, ∀ k, x (i,k) = y (i,k)) →
    ∀ i, x (i,j) = y (i,j)

theorem index_bound [Fintype E] {N : Neighbors n} {send : Data n B → E → Fin M → Bool}
    (h : recovers N send) : mais N * B ≤ Fintype.card E * M := by
  classical
  have step (U : Finset (Pair n)) (hu : acyclic N U) : U.card * B ≤ Fintype.card E * M := by
    obtain ⟨t,ht⟩ := hu
    let pad := fun (x : U → Fin B → Bool) a => if e : a ∈ U then x ⟨a,e⟩ else fun _ => false
    have inj : Function.Injective (fun x => send (pad x)) := by
      intro x y eq
      let bad := U.filter fun a => pad x a ≠ pad y a
      have same (a : Pair n) (ha : a ∈ U) : pad x a = pad y a := by
        by_contra ne
        obtain ⟨b,hb,hm⟩ := exists_max_image bad t ⟨a,mem_filter.mpr ⟨ha,ne⟩⟩
        obtain ⟨hbu,hne⟩ := mem_filter.mp hb
        apply hne
        apply h _ _ eq b.2 _ b.1
        intro i hi k
        by_cases e : (i,k) ∈ U
        · by_contra hdiff
          exact (not_lt.mpr (hm _ (mem_filter.mpr ⟨e,hdiff⟩))) (ht b hbu _ e hi)
        simp [pad,e]
      funext a
      simpa [pad,a.property] using same _ a.property
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    simpa [Fintype.card_fun,← pow_mul,mul_comm] using Fintype.card_le_of_injective _ inj
  unfold mais
  obtain ⟨U,hU,eq⟩ := Finset.exists_mem_eq_sup (s := family N) (f := Finset.card)
    ⟨∅, by simp [family,acyclic]⟩
  rw [eq]
  exact step U (mem_filter.mp hU).2

/-- Acyclic edge protocol. The local implication permits arbitrary
deterministic nonlinear functions and also covers fixed zero-error coins. -/
structure Protocol (V E : Type) (n B M : ℕ) where
  src : Fin n → V
  dst : Fin n → V
  tail : E → V
  head : E → V
  time : V → ℕ
  earlier : ∀ e, time (tail e) < time (head e)
  word : Data n B → E → Fin M → Bool
  local_rule : ∀ x y v, (∀ i, src i = v → ∀ j, x (i,j) = y (i,j)) →
    (∀ e, head e = v → word x e = word y e) →
    (∀ e, tail e = v → word x e = word y e) ∧
    (∀ j, dst j = v → ∀ i, x (i,j) = y (i,j))

variable (C : Protocol V E n B M) (D : Finset E)

def survives (u v : V) : Prop := ∃ e ∉ D, C.tail e = u ∧ C.head e = v

def reach (j : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter fun i => ReflTransGen (survives C D) (C.src i) (C.dst j)

theorem deletion_index : recovers (reach C D) (fun x (e : D) => C.word x e.val) := by
  classical
  intro x y eq j hx
  have agree (v : V) (hv : ReflTransGen (survives C D) v (C.dst j)) :
      ∀ e, C.head e = v → C.word x e = C.word y e := by
    induction v using (measure C.time).wf.induction with
    | h v ih =>
      intro e he
      by_cases hd : e ∈ D
      · exact congrFun eq ⟨e,hd⟩
      have hr := hv.head (show survives C D (C.tail e) v from ⟨e,hd,rfl,he⟩)
      exact (C.local_rule x y (C.tail e)
        (fun i hi => hx i (mem_filter.mpr ⟨mem_univ _,hi.symm ▸ hr⟩))
        (ih _ (show C.time (C.tail e) < C.time v by rw [← he]; exact C.earlier e) hr)).1 e rfl
  exact (C.local_rule x y (C.dst j)
    (fun i hi => hx i (mem_filter.mpr ⟨mem_univ _,hi.symm ▸ ReflTransGen.refl⟩))
    (agree _ .refl)).2 j rfl

theorem deletion_mais : mais (reach C D) * B ≤ D.card * M := by
  simpa using index_bound (deletion_index C D)

end RhoFloor.Track85.Deletion
