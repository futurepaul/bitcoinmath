module

public import RhoFloor.Frontier.Track71Exchange
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Algebra.Order.Ring.Int

@[expose] public section

namespace RhoFloor.Track71
open Multiset

namespace MV
variable {V : Type}

/-- Directed arcs with multiplicities, including the final step to y. -/
def trail (x : V) : List V → V → Multiset (V × V)
  | [], y => {(x,y)}
  | z :: zs, y => {(x,z)} + trail z zs y

def loopArcs : List V → Multiset (V × V)
  | [] => 0
  | x :: xs => trail x xs x

def arcs (S : Bag V) := S.bind (fun c => loopArcs (word c))

theorem trail_append (x y z : V) (a b : List V) :
    trail x (a ++ z :: b) y = trail x a z + trail z b y := by
  induction a generalizing x with
  | nil => rfl
  | cons v a ih => rw [List.cons_append,trail,ih,trail,add_assoc]

theorem loop_rotate (l : List V) (i : ℕ) : loopArcs (l.rotate i) = loopArcs l := by
  induction i generalizing l with
  | zero => rw [List.rotate_zero]
  | succ i ih =>
    cases l with
    | nil => simp
    | cons x xs =>
      rw [List.rotate_cons_succ,ih]
      cases xs with
      | nil => rfl
      | cons y ys =>
        rw [List.cons_append,loopArcs,loopArcs,trail_append,add_comm]
        rfl

theorem Pivot.arcs_eq [LinearOrder V] (p : Pivot V) (h : V) :
    arcs (pack h p.long) = arcs (pack h p.short) := by
  have he : loopArcs (word p.c) = trail p.v p.b p.v := by
    obtain ⟨i,hi⟩ := p.rot
    have e := loop_rotate (word p.c) i
    rw [hi] at e
    exact e.symm
  simp only [arcs,pack,Pivot.long,Pivot.short,cons_bind,he]
  change trail h ((p.a ++ p.v :: p.b) ++ p.v :: p.r) h + _ =
    trail h (p.a ++ p.v :: p.r) h + (trail p.v p.b p.v + _)
  rw [trail_append,trail_append,trail_append]
  ac_rfl

theorem Exchange.arcs_eq [LinearOrder V] {S T : Bag V} (e : Exchange S T) :
    arcs S = arcs T := by
  induction e with
  | @act h X Y _ hs =>
    rcases hs with ⟨p,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact p.arcs_eq h
    · exact (p.arcs_eq h).symm
  | skip _ he _ ih =>
    unfold arcs at *
    rw [pack,pack,cons_bind,cons_bind,he,ih]

end MV

open MV
variable {n : ℕ}

def ClowSeq (n : ℕ) := {S : Bag (Fin n) // Valid S ∧ (verts S).card = n}

theorem clow_tail_bound (W : ClowSeq n) {c : Clow (Fin n)} (hc : c ∈ W.val) :
    c.2.length ≤ n := by
  have h := W.property.2
  obtain ⟨S,he⟩ := exists_cons_of_mem hc
  rw [he,verts_cons,card_add,coe_card,word,List.length_cons] at h
  omega

instance (n : ℕ) : Finite (ClowSeq n) := by
  let B : Set (Clow (Fin n)) := {c | c.2.length ≤ n}
  have hB : B.Finite := (Set.finite_univ.prod (List.finite_length_le (Fin n) n)).subset
    (fun _ h => ⟨Set.mem_univ _,h⟩)
  let := hB.finite_subsets.to_subtype
  let f : ClowSeq n → {s : Set (Clow (Fin n)) // s ⊆ B} :=
    fun W => ⟨{c | c ∈ W.val},fun _ hc => clow_tail_bound W hc⟩
  apply Finite.of_injective f
  intro X Y e
  have he : ∀ c, c ∈ X.val ↔ c ∈ Y.val := fun c => Set.ext_iff.mp (congrArg Subtype.val e) c
  apply Subtype.ext
  exact le_antisymm ((le_iff_subset X.property.1.1.of_map).mpr fun _ h => (he _).mp h)
    ((le_iff_subset Y.property.1.1.of_map).mpr fun _ h => (he _).mpr h)

noncomputable instance (n : ℕ) : Fintype (ClowSeq n) := Fintype.ofFinite _

def isCycleCover (W : ClowSeq n) := (verts W.val).Nodup

def clowSign (W : ClowSeq n) : ℤ := (-1) ^ (n + W.val.card)

def clowWeight {R : Type} [CommMonoid R] (A : Fin n → Fin n → R) (W : ClowSeq n) :=
  ((arcs W.val).map fun e => A e.1 e.2).prod

theorem partner_exists (W : ClowSeq n) (hn : ¬ isCycleCover W) :
    ∃ T : ClowSeq n, Exchange W.val T.val := by
  obtain ⟨S,e⟩ := exchange_exists W.property.1 hn
  exact ⟨⟨S,e.valid W.property.1,by rw [← e.verts_eq,W.property.2]⟩,e⟩

/-- Select the uniquely determined split or merge, fixing covers. -/
noncomputable def mvInvolution (W : ClowSeq n) : ClowSeq n := by
  classical
  exact if hn : ¬ isCycleCover W then (partner_exists W hn).choose else W

theorem mv_exchange {W : ClowSeq n} (hn : ¬ isCycleCover W) :
    Exchange W.val (mvInvolution W).val := by
  classical
  simp only [mvInvolution,hn]
  exact (partner_exists W hn).choose_spec

theorem mvInvolution_preserves_noncover {W : ClowSeq n} (hn : ¬ isCycleCover W) :
    ¬ isCycleCover (mvInvolution W) := (mv_exchange hn).symm.bad

theorem mvInvolution_involutive (n : ℕ) : Function.Involutive (@mvInvolution n) := by
  intro W
  by_cases hc : isCycleCover W
  · simp [mvInvolution,hc]
  · exact Subtype.ext ((mv_exchange (mvInvolution_preserves_noncover hc)).unique
      (mv_exchange hc).symm)

theorem mvInvolution_weight_eq {R : Type} [CommMonoid R] (A : Fin n → Fin n → R)
    (W : ClowSeq n) : clowWeight A (mvInvolution W) = clowWeight A W := by
  by_cases hc : isCycleCover W
  · simp [mvInvolution,hc]
  · rw [clowWeight,clowWeight,(mv_exchange hc).arcs_eq]

theorem mvInvolution_sign_neg {W : ClowSeq n} (hn : ¬ isCycleCover W) :
    clowSign (mvInvolution W) = -clowSign W := by
  unfold clowSign
  rcases (mv_exchange hn).count with e|e <;> rw [e,← Nat.add_assoc,pow_succ] <;> ring

end RhoFloor.Track71
