module

public import RhoFloor.Frontier.Track95Heap

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88
open Finset hiding val
open scoped BigOperators

open scoped Classical
variable {n q : ℕ}

def pivot (v : Cube n) (i : ℕ) :=
  rawBit v i = 1 ∧ ∀ j, i < j → rawBit v j = 0

def pivots (U : Submodule F (Cube n)) :=
  (Icc 2 (n+1)).filter (fun i => ∃ v ∈ U, pivot v i)

theorem raw_add (x y : Cube n) (i : ℕ) :
    rawBit (x+y) i = rawBit x i + rawBit y i := by
  unfold rawBit; split <;> simp

theorem pivot_count (U : Submodule F (Cube n)) : Module.finrank F U ≤ (pivots U).card := by
  let g : U → (pivots U → F) := fun x i => rawBit x.val i.val
  have inj : Function.Injective g := by
    intro x y h
    by_contra hn
    let v := x.val + y.val
    have hv : v ≠ 0 := by
      intro he
      apply hn
      apply Subtype.ext
      rw [← undo x.val y.val,show x.val+y.val = 0 from he,zero_add]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    let s := (Icc 2 (n+1)).filter fun j => rawBit v j ≠ 0
    have hs : s.Nonempty := ⟨i.val+2,mem_filter.mpr
      ⟨mem_Icc.mpr (by omega),by rw [raw_index]; exact hi⟩⟩
    let p := s.max' hs
    obtain ⟨hp,he⟩ := mem_filter.mp (max'_mem s hs)
    have hm : p ∈ pivots U := by
      refine mem_filter.mpr ⟨hp,v,U.add_mem x.property y.property,(bit _).resolve_left he,?_⟩
      intro j hj
      by_contra hj'
      have hjk : j ∈ Icc 2 (n+1) := by
        by_contra h'
        exact hj' (by simp [rawBit,mt mem_Icc.mpr h'])
      exact hj.not_ge (le_max' s j (mem_filter.mpr ⟨hjk,hj'⟩))
    have eq : rawBit x.val p = rawBit y.val p := congrFun h ⟨p,hm⟩
    exact he (by change rawBit v p = 0; rw [show v = x.val+y.val by rfl,raw_add,eq,twice])
  let := Fintype.ofFinite U
  have h := Fintype.card_le_of_injective g inj
  rw [Module.card_eq_pow_finrank (K := F),Fintype.card_fun,Fintype.card_coe,
    show Fintype.card F = 2 by decide] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

def forbidden (H x : ℕ) :=
  ((range (H+1)).image (fun i => x/2^i)) ∪ {2*(x/2),2*(x/2)+1}

def apart (x y : ℕ) := ¬below x y ∧ ¬below y x ∧ x/2 ≠ y/2

private theorem keep_apart {H x y : ℕ} (hy : 2 ≤ y) (hle : y ≤ x)
    (hx : x < 2^(H+1)) (h : y ∉ forbidden H x) : apart x y := by
  have ha : ¬below y x := by
    rintro ⟨d,hd⟩
    have lt : d < H+1 := by
      by_contra! hh
      have e := Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hh))
      omega
    exact h (mem_union_left _ (mem_image.mpr ⟨d,mem_range.mpr lt,hd⟩))
  refine ⟨fun e => ha (by rw [le_antisymm hle (below_le e)]; exact self_below _),ha,?_⟩
  intro e
  exact h (mem_union_right _ (by simp; omega))

private theorem choose_apart (H : ℕ) (S : Finset (Fin q)) (C : Fin q → Finset ℕ)
    (large : ∀ i ∈ S, S.card*(H+3) ≤ (C i).card)
    (bounds : ∀ i ∈ S, ∀ x ∈ C i, 2 ≤ x ∧ x < 2^(H+1)) :
    ∃ p : Fin q → ℕ, (∀ i ∈ S, p i ∈ C i) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → apart (p i) (p j) := by
  induction S using Finset.strongInductionOn generalizing C with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with rfl|⟨a,ha⟩
    · exact ⟨0,by simp⟩
    have pos := card_pos.mpr (show S.Nonempty from ⟨a,ha⟩)
    have ne : (S.biUnion C).Nonempty := by
      obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) (large a ha))
      exact ⟨x,mem_biUnion.mpr ⟨a,ha,hx⟩⟩
    let x := (S.biUnion C).max' ne
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp (max'_mem _ ne)
    let D := fun j => C j \ forbidden H x
    have bound : (forbidden H x).card ≤ H+3 := by
      unfold forbidden
      apply le_trans (card_union_le ..)
      have h1 := card_image_le (s := range (H+1)) (f := fun i => x/2^i)
      have h2 := card_insert_le (2*(x/2)) ({2*(x/2)+1} : Finset ℕ)
      rw [card_range] at h1; rw [card_singleton] at h2; omega
    have size (j) (hj : j ∈ S.erase i) : (S.erase i).card*(H+3) ≤ (D j).card := by
      apply le_trans _ (le_card_sdiff ..)
      have h := large j (mem_of_mem_erase hj)
      rw [← card_erase_add_one hi] at h
      rw [add_mul,one_mul] at h; omega
    obtain ⟨p,hp,hq⟩ := ih _ (erase_ssubset hi) D size (fun j hj y hy =>
      bounds j (mem_of_mem_erase hj) y (mem_sdiff.mp hy).1)
    have good (j) (hj : j ∈ S) (he : j ≠ i) : p j ∈ C j ∧ apart x (p j) := by
      obtain ⟨hm,hn⟩ := mem_sdiff.mp (hp j (mem_erase.mpr ⟨he,hj⟩))
      exact ⟨hm,keep_apart (bounds j hj _ hm).1
        (le_max' _ _ (mem_biUnion.mpr ⟨j,hj,hm⟩)) (bounds i hi _ hx).2 hn⟩
    refine ⟨Function.update p i x,?_,?_⟩
    · intro j hj
      by_cases e : j = i
      · subst j; simpa using hx
      simpa [e] using (good j hj e).1
    intro j hj k hk ne'
    by_cases e : j = i
    · subst j; simpa [Ne.symm ne'] using (good k hk ne'.symm).2
    by_cases f : k = i
    · subst k
      obtain ⟨u,v,w⟩ := (good j hj e).2
      simpa [e] using (show apart (p j) x from ⟨v,u,w.symm⟩)
    simpa [e,f] using hq j (mem_erase.mpr ⟨e,hj⟩) k (mem_erase.mpr ⟨f,hk⟩) ne'

def height (n : ℕ) := Nat.log 2 (2*(n/2)+1)

theorem pivot_selection (U : Fin q → Submodule F (Cube n))
    (large : ∀ i, q*(height n+3)+1 ≤ Module.finrank F (U i)) :
    ∃ (p : Fin q → ℕ) (v : Fin q → Cube n),
      (∀ i, 2 ≤ p i ∧ p i ≤ 2*(n/2)+1 ∧ v i ∈ U i ∧ pivot (v i) (p i)) ∧
      ∀ i j, i ≠ j → apart (p i) (p j) := by
  let C := fun i => (pivots (U i)).erase (2*(n/2)+2)
  have large' (i) (_ : i ∈ univ) : (univ : Finset (Fin q)).card*(height n+3) ≤ (C i).card := by
    rw [card_univ,Fintype.card_fin]
    have h := (large i).trans (pivot_count _)
    by_cases e : 2*(n/2)+2 ∈ pivots (U i)
    · unfold C; rw [card_erase_of_mem e]; omega
    simp [C,e]; omega
  have bounds (i) (x) (h : x ∈ C i) : 2 ≤ x ∧ x ≤ 2*(n/2)+1 := by
    obtain ⟨ne,hm⟩ := mem_erase.mp h
    have := mem_Icc.mp (mem_filter.mp hm).1
    omega
  obtain ⟨p,hp,hs⟩ := choose_apart (height n) univ C large' (fun i _ x h =>
    ⟨(bounds i x h).1,lt_of_le_of_lt (bounds i x h).2 (Nat.lt_pow_succ_log_self (by decide) _)⟩)
  choose v hv using fun i => (mem_filter.mp (mem_of_mem_erase (hp i (mem_univ _)))).2
  exact ⟨p,v,fun i => ⟨(bounds _ _ (hp i (mem_univ _))).1,
    (bounds _ _ (hp i (mem_univ _))).2,hv i⟩,fun i j => hs i (mem_univ _) j (mem_univ _)⟩

end RhoFloor.Track95
