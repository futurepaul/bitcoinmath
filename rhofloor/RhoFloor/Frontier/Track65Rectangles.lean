module
public import RhoFloor.Frontier.Track59TopologyCnotAndToffoli
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
namespace RhoFloor.Track65
open Track59 Finset
noncomputable section
variable {V R : Type} [DecidableEq V]

def mix (S : Finset V) (x y : V → R) : V → R := fun i => if i ∈ S then x i else y i

/-- Each site has an unrestricted register R. A gate reads two bits and writes
one register. Arbitrary local operations are obtained by ignoring the bit.
The two control sites coincide for a one-control gate. -/
structure Operation (V R : Type) where
  target : V
  left : V
  right : V
  readL : R → Bit
  readR : R → Bit
  write : R → Bit → R

namespace Operation
variable (g : Operation V R) (S : Finset V)

def apply (x : V → R) : V → R := fun i =>
  if i = g.target then g.write (x i) (g.readL (x g.left) * g.readR (x g.right)) else x i

def crosses := ¬ ((g.left ∈ S ↔ g.target ∈ S) ∧ (g.right ∈ S ↔ g.target ∈ S))

instance : Decidable (g.crosses S) := by unfold crosses; infer_instance

def msg (x : V → R) : Bit :=
  (if g.left ∈ S ↔ g.target ∈ S then 1 else g.readL (x g.left)) *
  (if g.right ∈ S ↔ g.target ∈ S then 1 else g.readR (x g.right))

lemma silent (h : ¬ g.crosses S) (x : V → R) : g.msg S x = 1 := by
  have e := not_not.mp h
  simp [msg,e.1,e.2]

lemma msg_mix (x y : V → R) :
    g.msg S (mix S x y) = if g.target ∈ S then g.msg S y else g.msg S x := by
  by_cases a : g.left ∈ S <;> by_cases b : g.right ∈ S <;> by_cases c : g.target ∈ S <;>
    simp [msg,mix,a,b,c]

end Operation

theorem cnotOrToffoli_crossCut_oneBit (g : Operation V R) (S : Finset V) (x y : V → R)
    (h : g.msg S x = g.msg S y) :
    g.apply (mix S x y) = mix S (g.apply x) (g.apply y) := by
  funext i
  by_cases hi : i = g.target
  · subst i
    by_cases a : g.left ∈ S <;> by_cases b : g.right ∈ S <;> by_cases c : g.target ∈ S <;>
      simp [Operation.msg,Operation.apply,mix,a,b,c] at h ⊢ <;> rw [h]
  · simp [Operation.apply,mix,hi]

abbrev Data (V : Type) := V → Bit

def simulate : List (Operation V R) → (V → R) → V → R
  | [], x => x
  | g::gs, x => simulate gs (g.apply x)

def costAt (S : Finset V) : List (Operation V R) → ℕ
  | [] => 0
  | g::gs => costAt S gs + if g.crosses S then 1 else 0

variable [Fintype V]

def view (F : Data V → Data V) (S : Finset V) (x : Data V) :
    (↥S → Bit) × (↥S → Bit) := (fun i => x i, fun i => F x i)

def fiber (F : Data V → Data V) (S : Finset V) (z : (↥S → Bit) × (↥S → Bit)) :=
  univ.filter fun x => view F S x = z

def maxFiber (F : Data V → Data V) (S : Finset V) :=
  univ.sup fun z => (fiber F S z).card

lemma fiber_le (F : Data V → Data V) (S : Finset V) (z) :
    (fiber F S z).card ≤ maxFiber F S := le_sup (f := fun z => (fiber F S z).card) (mem_univ z)

lemma fiber_pos (F : Data V → Data V) (S : Finset V) : 0 < maxFiber F S :=
  lt_of_lt_of_le (card_pos.mpr ⟨0,by simp [fiber]⟩) (fiber_le F S (view F S 0))

lemma fiber_count (F : Data V → Data V) (S : Finset V) :
    2 ^ Fintype.card V ≤ 2^(2*S.card) * maxFiber F S := by
  have h := sum_le_sum (s := univ) (fun z _ => fiber_le F S z)
  unfold fiber at h
  rw [← card_eq_sum_card_fiberwise (f := view F S) (by simp [Set.MapsTo]),sum_const] at h
  simpa [Data,Bit,ZMod.card,two_mul,pow_add] using h

def Rectangle (S : Finset V) (D : Finset (Data V)) (st : Data V → V → R) :=
  ∀ x ∈ D, ∀ y ∈ D, mix S x y ∈ D ∧ st (mix S x y) = mix S (st x) (st y)

lemma rectangle_leaf (S : Finset V) (D : Finset (Data V)) (F : Data V → Data V)
    (h : Rectangle S D F) : D.card ≤ maxFiber F S * maxFiber F Sᶜ := by
  rcases D.eq_empty_or_nonempty with rfl|⟨z,hz⟩
  · simp
  apply le_trans _ (Nat.mul_le_mul (fiber_le F S (view F S z)) (fiber_le F Sᶜ (view F Sᶜ z)))
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => (mix S z x,mix S x z))
  · intro x hx
    simp only [Finset.mem_coe,mem_product, fiber,mem_filter,mem_univ,true_and,view,
      (h z hz x hx).2,(h x hx z hz).2,Prod.mk.injEq]
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> funext i <;> simp [mix,i.property,mem_compl.mp]
  · intro x _ y _ he
    funext i
    by_cases hi : i ∈ S
    · simpa [mix,hi] using congrFun (congrArg Prod.snd he) i
    · simpa [mix,hi] using congrFun (congrArg Prod.fst he) i

lemma rect_induction (S : Finset V) (F : Data V → Data V) (out : V → R → Bit)
    (gs : List (Operation V R)) (st : Data V → V → R)
    (he : ∀ x i, F x i = out i (simulate gs (st x) i))
    (D : Finset (Data V)) (hd : Rectangle S D st) :
    D.card ≤ 2^costAt S gs * (maxFiber F S * maxFiber F Sᶜ) := by
  induction gs generalizing D st with
  | nil =>
    rw [costAt,pow_zero,one_mul]
    refine rectangle_leaf S D F fun x hx y hy => ⟨(hd x hx y hy).1,?_⟩
    funext i
    by_cases hi : i ∈ S <;> simp [he,simulate,(hd x hx y hy).2,mix,hi]
  | cons g gs ih =>
    let part := fun b => D.filter fun x => g.msg S (st x) = b
    have hh (b : Bit) : (part b).card ≤ 2^costAt S gs * (maxFiber F S * maxFiber F Sᶜ) := by
      apply ih (fun x => g.apply (st x)) he
      intro x hx y hy
      obtain ⟨hx,hb⟩ := mem_filter.mp hx
      obtain ⟨hy,hc⟩ := mem_filter.mp hy
      obtain ⟨hm,hs⟩ := hd x hx y hy
      refine ⟨mem_filter.mpr ⟨hm,?_⟩,?_⟩
      · rw [hs,g.msg_mix,hb,hc,ite_self]
      · dsimp only
        rw [hs,cnotOrToffoli_crossCut_oneBit _ _ _ _ (hb.trans hc.symm)]
    rw [costAt]
    split_ifs with h
    · have ht := sum_le_sum (s := univ) (fun b _ => hh b)
      unfold part at ht
      rw [← card_eq_sum_card_fiberwise (f := fun x => g.msg S (st x)) (by simp [Set.MapsTo]),
        sum_const,card_univ,ZMod.card,smul_eq_mul] at ht
      rw [pow_succ]
      exact ht.trans_eq (by ring)
    · simpa [part,g.silent S h] using hh 1

theorem deterministic_comm_rect_lb (S : Finset V) (F : Data V → Data V)
    (gs : List (Operation V R)) (init : V → Bit → R) (out : V → R → Bit)
    (he : ∀ x i, F x i = out i (simulate gs (fun j => init j (x j)) i)) :
    2 ^ Fintype.card V ≤ 2 ^ costAt S gs * maxFiber F S * maxFiber F Sᶜ := by
  have h := rect_induction S F out gs (fun x i => init i (x i)) he univ (by
    intro x _ y _
    refine ⟨mem_univ _,?_⟩
    funext i; by_cases hi : i ∈ S <;> simp [mix,hi])
  simpa [Data,Bit,ZMod.card,mul_assoc] using h
end
end RhoFloor.Track65
