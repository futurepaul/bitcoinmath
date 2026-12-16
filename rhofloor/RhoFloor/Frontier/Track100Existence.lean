module

public import RhoFloor.Frontier.Track100Guard
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Module RhoFloor.Track67 Submodule
namespace RhoFloor.Track100

open Finset Function
variable {m k : ℕ}

/-- An arbitrary nonempty ternary-closed set can be specified with m+1 words. -/
theorem flat_code (F : Finset (Cube m)) (h : closedFlat F) (x : Cube m) (hx : x ∈ F) :
    ∃ v : Fin m → Cube m, ∀ z, z ∈ F ↔ z+x ∈ lin v := by
  classical
  let U : Submodule B (Cube m) := {
    carrier := {a | a+x ∈ F}
    zero_mem' := by simpa
    add_mem' := by
      intro a b ha hb
      have := h _ ha _ hb _ hx
      rw [add_add_add_comm,double,add_zero] at this
      exact this
    smul_mem' := by
      intro a b hb
      change a • b + x ∈ F
      rcases bit a with rfl|rfl
      · simpa
      · rwa [one_smul] }
  have sz : finrank B U ≤ m := U.finrank_le.trans (by simp [Cube,Word])
  let base := finBasis B U
  let pad := Fin.castLEEmb sz
  let v := Function.extend pad (U.subtype ∘ base) (0 : Fin m → Cube m)
  have eq : lin v = U := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases hi : ∃ j, pad j = i
      · obtain ⟨j,rfl⟩ := hi
        rw [show v (pad j) = _ from pad.injective.extend_apply _ _ _]
        exact (base j).property
      rw [show v i = _ from Function.extend_apply' _ _ _ hi]
      exact U.zero_mem
    conv_lhs => rw [← U.map_subtype_top, ← base.span_eq]
    apply (map_span_le _ _ _).mpr
    rintro _ ⟨i,rfl⟩
    exact subset_span ⟨pad i,pad.injective.extend_apply _ _ _⟩
  refine ⟨v,fun z => ?_⟩
  rw [eq]
  change z ∈ F ↔ z+x+x ∈ F
  rw [add_assoc,double,add_zero]

private theorem independent_half (F : Finset (Cube m)) (h : Cube m) (ne : h ≠ 0) :
    ∃ S ⊆ F, F.card ≤ 2*S.card ∧ ∀ x ∈ S, x+h ∉ S := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have flip (x : Cube m) : (x+h) i ≠ x i := by
    change x i + h i ≠ x i
    simpa using hi
  let p (x : Cube m) := x i = 0
  have eq := card_filter_add_card_filter_not (s := F) p
  by_cases big : F.card ≤ 2*(F.filter p).card
  · refine ⟨_,filter_subset p F,big,fun x hx hh => flip x ?_⟩
    exact (mem_filter.mp hh).2.trans (mem_filter.mp hx).2.symm
  refine ⟨_,filter_subset (fun x => ¬p x) F,by omega,fun x hx hh => flip x ?_⟩
  exact ((bit _).resolve_left (mem_filter.mp hh).2).trans ((bit _).resolve_left (mem_filter.mp hx).2).symm

private theorem bad_count (F : Finset (Cube m)) (h : Cube m) (b : B)
    (s : Finset (Word (Cube m))) (sz : 2^k ≤ F.card) (ne : h ≠ 0)
    (fixed : ∀ f ∈ s, ∀ z ∈ F, f (z+h) + f z = b) :
    s.card ≤ 2^(2^m-2^(k-1)) := by
  classical
  obtain ⟨S,inc,big,free⟩ := independent_half F h ne
  let read (f : s) (z : ↥(Sᶜ : Finset (Cube m))) := f.val z.val
  have inj : Injective read := by
    intro f g eq
    apply Subtype.ext
    ext z
    by_cases hz : z ∈ S
    · have same : f.val (z+h) = g.val (z+h) := congrFun eq ⟨_,mem_compl.mpr (free _ hz)⟩
      have a := fixed f f.property z (inc hz)
      rw [same,← fixed g g.property z (inc hz)] at a
      exact add_left_cancel a
    exact congrFun eq ⟨z,mem_compl.mpr hz⟩
  have lb : 2^(k-1) ≤ S.card := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k-1 ≤ k)
    cases k with
    | zero => rw [pow_zero] at sz; simp only [Nat.zero_sub,pow_zero]; omega
    | succ k => rw [pow_succ] at sz; simp; omega
  have ub := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun,Fintype.card_coe,card_compl,Cube,Word,B,Fintype.card_fin,ZMod.card] at ub
  exact ub.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left lb _))

/-- Unconditional counting backup. It does not identify the short polynomial. -/
theorem directional_exists (m k : ℕ) (small : k ≤ m) (bits : m*m+m+m+1 < 2^(k-1)) :
    ∃ f : Word (Cube m), directional k f := by
  classical
  let I := (Fin m → Cube m) × Cube m × Cube m × B
  let flat (i : I) := univ.filter fun z => z+i.2.1 ∈ lin i.1
  let bad (i : I) := univ.filter fun f : Word (Cube m) =>
    2^k ≤ (flat i).card ∧ i.2.2.1 ≠ 0 ∧ ∀ z ∈ flat i, f (z+i.2.2.1)+f z = i.2.2.2
  have each (i : I) : (bad i).card ≤ 2^(2^m-2^(k-1)) := by
    rcases (bad i).eq_empty_or_nonempty with e|⟨g,hg⟩
    · simp [e]
    obtain ⟨sz,ne,_⟩ := (mem_filter.mp hg).2
    exact bad_count _ _ i.2.2.2 _ sz ne (fun _ h => (mem_filter.mp h).2.2.2)
  by_contra! none
  have cover : univ ⊆ univ.biUnion bad := by
    intro f _
    have no := none f
    unfold directional at no
    push Not at no
    obtain ⟨F,cl,sz,h,ne,b,hb⟩ := no
    obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) sz)
    obtain ⟨v,hv⟩ := flat_code F cl x hx
    let i : I := (v,x,h,b)
    have eq : flat i = F := by ext z; simp [flat,i,hv]
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,by rw [eq]; exact ⟨sz,ne,hb⟩⟩⟩
  have bound := (card_le_card cover).trans (card_biUnion_le.trans
    (sum_le_sum fun i _ => each i))
  rw [sum_const,card_univ,card_univ,smul_eq_mul] at bound
  have cardI : Fintype.card I = 2^(m*m+m+m+1) := by
    simp [I,Cube,Word,B,ZMod.card,pow_add,pow_mul,mul_assoc]
  rw [cardI,← pow_add] at bound
  have eq : Fintype.card (Word (Cube m)) = 2^(2^m) := by simp [Word,Cube,B,ZMod.card]
  rw [eq] at bound
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k-1 ≤ m)
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : m*m+m+m+1+(2^m-2^(k-1)) < 2^m)).not_ge bound

end RhoFloor.Track100
