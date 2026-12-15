module

public import RhoFloor.Frontier.Track84Truth

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule

variable {n : ℕ} {X : Type} {S : Space X}


def zeroSet (g : Fin n → Word X) (x : X) := univ.filter (fun i => g i x = 0)

def selectRow (q : Fin n → Fin n → Word X) (g : Fin n → Word X) (j : Fin n) (x : X) :=
  if h : (zeroSet g x).Nonempty then q ((zeroSet g x).min' h) j x else 0

theorem select_hit {q : Fin n → Fin n → Word X} {g : Fin n → Word X} {x : X}
    (h : ∃ i, g i x = 0) : ∃ i, g i x = 0 ∧ ∀ j, selectRow q g j x = q i j x := by
  have hs : (zeroSet g x).Nonempty := by simpa [zeroSet,Finset.Nonempty] using h
  exact ⟨_,(mem_filter.mp ((zeroSet g x).min'_mem hs)).2,fun _ => dite_eq_left hs⟩

theorem select_cost (hn : 2 ≤ n) (ho : 1 ≤ S)
    (q : Fin n → Fin n → Word X) (g : Fin n → Word X)
    (hq : ∀ i j, q i j ∈ S) (hd : ∀ i, q i i = 0) (hg : ∀ i, g i ∈ S)
    (hz : ∀ x, (∀ i, g i x ≠ 0) → ∀ i j, q i j x = 0) :
    ∃ P, Program S (n-1+n*(n-1)) P ∧ ∀ j, selectRow q g j ∈ P := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨U,p,f,hf,he,hr⟩ := route univ univ_nonempty g hg (one_le.mp ho)
  rw [card_univ,Fintype.card_fin] at p
  have eq (j) : selectRow q g j = ∑ i ∈ univ.erase j, f i*q i j := by
    have ht := sum_erase_add univ (fun i => f i*q i j) (mem_univ j)
    rw [hd,mul_zero,add_zero] at ht
    rw [ht]
    ext x
    rw [Finset.sum_apply]
    by_cases h : (zeroSet g x).Nonempty
    · let i := (zeroSet g x).min' h
      have hi : g i x = 0 := (mem_filter.mp ((zeroSet g x).min'_mem h)).2
      have off (k) (_ : k ∈ univ) (hk : k ≠ i) : f k x = 0 := by
        by_contra hn
        obtain ⟨hk',le⟩ := (hr k (mem_univ _) x hn).2 i (mem_univ _) hi
        exact hk (le_antisymm le (min'_le _ k (mem_filter.mpr ⟨mem_univ _,hk'⟩)))
      have hv := congrFun he x
      rw [Finset.sum_apply,sum_eq_single_of_mem i (mem_univ _) off] at hv
      rw [selectRow,dite_eq_left h,sum_eq_single_of_mem i (mem_univ _)]
      · rw [Pi.mul_apply,hv,Pi.one_apply,one_mul]
      intro k hm hk
      rw [Pi.mul_apply,off k hm hk,zero_mul]
    rw [selectRow,dite_eq_right h]
    have he : ∀ i, g i x ≠ 0 := fun i hi => h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    simp [hz x he]
  have col (j) (_ : j ∈ univ) :
      ∃ P, Program U (n-1) P ∧ ∀ _ : Unit, selectRow q g j ∈ P := by
    obtain ⟨P,r,h⟩ := batch (univ.erase j) (fun i _ => hf i) (fun i _ => p.le (hq i j))
    simp only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at r
    exact ⟨_,r,fun _ => by rw [eq]; exact sum_mem h⟩
  obtain ⟨V,r,h⟩ := repeated univ col
  rw [card_univ,Fintype.card_fin] at r
  exact ⟨_,chain p r le_rfl,fun j => mem_sup_right (h j (mem_univ _) ())⟩

def rowFlag (i : Fin n) : Word (Word (Cube n)) :=
  ∏ j ∈ univ.erase i, (1 + polarEntry i j)

def pivotA (n : ℕ) := selectRow (polarEntry (n := n)) rowFlag
def pivotB (n : ℕ) := selectRow (polarEntry (n := n)) (fun j => 1 + pivotA n j)

theorem polar_diagonal (i : Fin n) : polarEntry i i = 0 := by
  ext y; simp [polarEntry]

theorem flag_zero (i : Fin n) (y : Word (Cube n)) :
    rowFlag i y = 0 ↔ ∃ j, polarEntry i j y = 1 := by
  rw [rowFlag,Finset.prod_apply,prod_eq_zero_iff]
  simp only [Pi.add_apply,Pi.one_apply,show ∀ a : B, 1+a=0 ↔ a=1 by decide]
  refine ⟨fun ⟨j,_,h⟩ => ⟨j,h⟩,fun ⟨j,h⟩ => ⟨j,mem_erase.mpr ⟨?_,mem_univ _⟩,h⟩⟩
  rintro rfl
  simp [polar_diagonal] at h

theorem pivot_live {y : Word (Cube n)} (h : ∃ i j, polarEntry i j y = 1) :
    ∃ i k, polarEntry i k y = 1 ∧ (∀ j, pivotA n j y = polarEntry i j y) ∧
      (∀ j, pivotB n j y = polarEntry k j y) := by
  obtain ⟨i,hi,he⟩ := select_hit (q := polarEntry) (g := rowFlag) (x := y)
    (by simpa only [flag_zero] using h)
  obtain ⟨j,hj⟩ := (flag_zero _ _).mp hi
  have hj' : (1 + pivotA n j) y = 0 := by
    change 1+selectRow _ _ _ _ = _
    rw [he,hj,twice]
  obtain ⟨k,hk,hf⟩ := select_hit (q := polarEntry) (g := fun j => 1+pivotA n j) (x := y) ⟨j,hj'⟩
  refine ⟨i,k,?_,he,hf⟩
  change 1 + selectRow _ _ k y = 0 at hk
  rw [he] at hk
  exact (show ∀ a : B, 1+a=0 → a=1 by decide) _ hk

theorem pivot_dead {y : Word (Cube n)} (h : ¬ ∃ i j, polarEntry i j y = 1) :
    (∀ i j, polarEntry i j y = 0) ∧ (∀ j, pivotA n j y = 0) := by
  push Not at h
  refine ⟨fun i j => (bit _).resolve_right (h i j),fun j => ?_⟩
  unfold pivotA selectRow
  split
  · exact (bit _).resolve_right (h _ _)
  rfl

end RhoFloor.Track84
