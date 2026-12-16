module

public import RhoFloor.Frontier.Track96Fibers
public import RhoFloor.Frontier.Track96Tree

@[expose] public section
namespace RhoFloor.Track96

open Finset
noncomputable section
variable {k : ℕ}

def labels (k : ℕ) := (univ : Finset (Finset (Fin k))).erase ∅
def composite (k : ℕ) := (labels k).filter fun s => 1 < s.card

theorem label_count (k : ℕ) :
    (labels k).card = 2^k-1 ∧ (composite k).card = 2^k-1-k := by
  have h : (labels k).card = 2^k-1 := by simp [labels,card_erase_of_mem]
  let S := (univ : Finset (Fin k)).image fun i => ({i} : Finset (Fin k))
  have hs : S.card = k := by
    unfold S
    rw [card_image_of_injective _ (by intro i j h; simpa using h),card_univ,Fintype.card_fin]
  have he : composite k = labels k \ S := by
    ext s
    simp only [composite,mem_filter,mem_sdiff,S,mem_image,mem_univ,true_and]
    by_cases e : s ∈ labels k
    · have hn : 0 < s.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp e).1)
      have eq : (∃ i, {i} = s) ↔ s.card = 1 := by rw [card_eq_one]; simp [eq_comm]
      simp only [eq,e,true_and]; omega
    simp [e]
  rw [he,card_sdiff_of_subset (by simp [S,labels,subset_iff]),hs,h]
  omega

def pivotCheck (p : Finset (Fin k) → Bit) (s : Finset (Fin k)) :=
  if h : s.Nonempty then p s - p (s.erase (s.min' h)) - p {s.min' h} else 0

def solvePins (demand : Finset (Fin k) → Bit) (x : Fin k → Bit) (s : Finset (Fin k)) : Bit :=
  s.strongInductionOn (p := fun _ => Bit) (fun t prev =>
    if h : t.Nonempty then
      let i := t.min' h
      (if 1 < t.card then demand t else 0) + prev (t.erase i) (erase_ssubset (t.min'_mem h)) + x i
    else 0)

theorem independent (y : Finset (Fin k) → Bit) (x : Fin k → Bit) :
    (∀ s ∈ composite k, pivotCheck (solvePins y x) s = y s) ∧
    (∀ i, solvePins y x {i} = x i) := by
  have hs (i) : solvePins y x {i} = x i := by
    unfold solvePins
    rw [strongInductionOn_eq]
    simp
    rw [strongInductionOn_eq]
    simp
  refine ⟨fun s h => ?_,hs⟩
  have hc := (mem_filter.mp h).2
  have hn : s.Nonempty := card_pos.mp (by omega)
  simp only [pivotCheck,hn,↓reduceDIte,hs]
  unfold solvePins
  rw [strongInductionOn_eq]
  simp only [hn,↓reduceDIte,hc,↓reduceIte]
  ring

theorem pivot_kernel (p : Finset (Fin k) → Bit) (hp : p ∅ = 0) :
    (∀ s ∈ composite k, pivotCheck p s = 0) ↔
    ∀ s, p s = mask s (fun i => p {i}) := by
  constructor
  · intro h s
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with rfl|hn
      · simp [hp,mask]
      rcases eq_or_lt_of_le (show 1 ≤ s.card from card_pos.mpr hn) with he|he
      · obtain ⟨i,rfl⟩ := card_eq_one.mp he.symm
        simp [mask]
      have ht := h s (mem_filter.mpr ⟨mem_erase.mpr ⟨hn.ne_empty,mem_univ _⟩,he⟩)
      simp only [pivotCheck,hn,↓reduceDIte] at ht
      rw [ih _ (erase_ssubset (s.min'_mem hn))] at ht
      unfold mask at *
      rw [← sum_erase_add s _ (s.min'_mem hn)]
      exact sub_eq_iff_eq_add.mp (sub_eq_zero.mp ht) |>.trans (add_comm ..)
  intro h s hs
  have hn := nonempty_iff_ne_empty.mpr (mem_erase.mp (mem_filter.mp hs).1).1
  simp only [pivotCheck,hn,↓reduceDIte]
  rw [h s,h (s.erase _)]
  unfold mask
  rw [← sum_erase_add s _ (s.min'_mem hn)]
  ring

def labelVec (s : Finset (Fin k)) : Fin k → Bit := fun i => if i ∈ s then 1 else 0

theorem label_injection : Function.Injective (labelVec (k := k)) := by
  intro s t h
  ext i
  have e := congrFun h i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all [labelVec]

theorem pivot_line (s : Finset (Fin k)) (i : Fin k) (hi : i ∈ s) :
    labelVec s + labelVec (s.erase i) + labelVec {i} = 0 := by
  have e : (1:Bit)+1 = 0 := by decide
  funext j
  by_cases h : j = i
  · subst j; simp [labelVec,hi,e]
  by_cases hj : j ∈ s <;> simp [labelVec,h,hj,e]

theorem mixed_counts (n k : ℕ) (h : k ≤ n) (hn : 0 < n) :
    let m := n*n+2*n
    let N := n*n+n*(n-k)
    N = 2*n^2-n*k ∧ (N:ℚ)/m = 2-((k:ℚ)+4)/(n+2) := by
  dsimp only
  rw [Nat.mul_sub]
  have hk := Nat.mul_le_mul_left n h
  constructor
  · rw [sq]; omega
  rw [Nat.cast_add,Nat.cast_sub hk]
  push_cast
  field_simp
  ring

theorem densities :
    let n := 31
    let m := n^2+2*n
    let extra := n*(n*(n-1)/6)
    m = 1023 ∧ n^2+n*(n-5) = 1767 ∧
    (∀ c : ℕ, 2 ≤ c → c ≤ 4 → ∃ z ≤ extra, n*(n-5) ≤ z ∧ n^2+z = c*m) := by
  refine ⟨rfl,rfl,?_⟩
  intro c hc hl
  exact ⟨c*1023-961,by omega,by omega,by omega⟩
