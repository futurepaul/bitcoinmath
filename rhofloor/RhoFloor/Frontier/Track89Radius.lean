module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace RhoFloor.Track89
open Finset Matrix
open scoped Matrix

abbrev Bit := ZMod 2

variable {I : Type} {r n w s : ℕ}

def rowErrors (x y : Fin n → Bit) := univ.filter (fun j => x j ≠ y j)

def rowHit (r s : ℕ) (Y : Matrix I (Fin n) Bit) : Prop :=
  ∃ (U : Matrix I (Fin r) Bit) (V : Matrix (Fin r) (Fin n) Bit),
    ∀ i, (rowErrors (Y i) ((U*V) i)).card ≤ s

theorem uv_rank (U : Matrix I (Fin r) Bit) (V : Matrix (Fin r) (Fin n) Bit) :
    (U*V).rank ≤ r := (rank_mul_le_left U V).trans (by simpa using U.rank_le_card_width)

theorem dependent_rows (U : Matrix I (Fin r) Bit) (V : Matrix (Fin r) (Fin n) Bit)
    (e : Fin (r+1) → I) :
    ∃ a : Fin (r+1) → Bit, a ≠ 0 ∧ ∀ j, ∑ i, a i * (U*V) (e i) j = 0 := by
  let f (a : Fin (r+1) → Bit) (k : Fin r) := ∑ i, a i * U (e i) k
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp only [Fintype.card_fun,Fintype.card_fin,Bit,ZMod.card]
    exact pow_lt_pow_right₀ (by decide) (by omega))
  refine ⟨x-y,sub_ne_zero.mpr hne,fun j => ?_⟩
  simp only [Pi.sub_apply,Matrix.mul_apply,Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  simp only [← mul_assoc,← Finset.sum_mul,sub_mul,sum_sub_distrib]
  rw [← sub_mul]
  change (f x k - f y k) * V k j = _
  rw [he,sub_self,zero_mul]

theorem block_lower (Y : Matrix I (Fin n) Bit) (e : Fin (r+1) → I)
    (B : Fin (r+1) → Finset (Fin n)) (hw : ∀ i, (B i).card = w)
    (hd : ∀ i k, i ≠ k → Disjoint (B i) (B k))
    (hy : ∀ i j, Y (e i) j ≠ 0 ↔ j ∈ B i)
    (hit : rowHit r s Y) : w ≤ s := by
  obtain ⟨U,V,he⟩ := hit
  obtain ⟨a,ha,hzero⟩ := dependent_rows U V e
  let A := univ.filter (fun i => a i ≠ 0)
  let E (i) := rowErrors (Y (e i)) ((U*V) (e i))
  have hn : A.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hsub : A.biUnion B ⊆ A.biUnion E := by
    intro j hj
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hj
    by_contra h
    have eq (k) (hk : k ∈ A) : Y (e k) j = (U*V) (e k) j := by
      by_contra heq
      exact h (mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨mem_univ _,heq⟩⟩)
    have hh := hzero j
    rw [sum_eq_single i] at hh
    · rw [← eq i hi] at hh
      exact mul_ne_zero (mem_filter.mp hi).2 ((hy i j).mpr hi') hh
    · intro k _ hki
      by_cases hk : k ∈ A
      · rw [← eq k hk]
        have hz : Y (e k) j = 0 := by
          by_contra hne
          exact disjoint_left.mp (hd k i hki) ((hy k j).mp hne) hi'
        rw [hz,mul_zero]
      have hz : a k = 0 := by simpa [A] using hk
      rw [hz,zero_mul]
    simp
  have ht : A.card*w ≤ A.card*s := calc
    _ = (A.biUnion B).card := by
      rw [card_biUnion (fun i _ k _ h => hd i k h)]
      simp [hw]
    _ ≤ (A.biUnion E).card := card_le_card hsub
    _ ≤ ∑ i ∈ A, (E i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ A, s := sum_le_sum fun i _ => he (e i)
    _ = _ := by simp
  exact Nat.le_of_mul_le_mul_left ht (card_pos.mpr hn)

theorem erase_block (Y : Matrix I (Fin n) Bit) (e : Fin (r+1) → I)
    (hw : (rowErrors (Y (e (Fin.last r))) 0).card ≤ s)
    (hy : ∀ i, Y i = 0 ∨ ∃ k, Y i = Y (e k)) : rowHit r s Y := by
  classical
  let V : Matrix (Fin r) (Fin n) Bit := of (fun k => Y (e k.castSucc))
  have hh (i) : ∃ u : Fin r → Bit, (rowErrors (Y i) (fun j => ∑ k, u k * V k j)).card ≤ s := by
    rcases hy i with h|⟨k,h⟩
    · exact ⟨0,by simp [h,rowErrors]⟩
    rw [h]
    refine Fin.lastCases ?_ (fun l => ?_) k
    · exact ⟨0,by simp only [Pi.zero_apply,zero_mul,sum_const_zero]; exact hw⟩
    refine ⟨Pi.single l 1,?_⟩
    have he (j) : (∑ k, (Pi.single l 1 : Fin r → Bit) k * V k j) = Y (e l.castSucc) j := by
      rw [sum_eq_single l]
      · simp [V]
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk]
      simp
    simp [he,rowErrors]
  choose U hU using hh
  exact ⟨of U,V,hU⟩

theorem disjoint_design (hr : r < n) (hw : (r+1)*w ≤ n) :
    ∃ Y : Matrix (Fin n) (Fin n) Bit, ∀ s, rowHit r s Y ↔ w ≤ s := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (r+1) × Fin w) ≤ Fintype.card (Fin n) by simpa using hw)
  let B (i : Fin (r+1)) := univ.image (fun j : Fin w => f (i,j))
  let e (i : Fin (r+1)) : Fin n := ⟨i.val,by omega⟩
  let Y : Matrix (Fin n) (Fin n) Bit := of (fun i j =>
    if h : i.val < r+1 then if j ∈ B ⟨i.val,h⟩ then 1 else 0 else 0)
  have he (i j) : Y (e i) j = if j ∈ B i then 1 else 0 := by simp only [Y,of_apply,e,dite_eq_left i.isLt]
  have hc (i) : (B i).card = w := by
    unfold B
    rw [card_image_of_injective,card_fin]
    intro a b eq
    exact (Prod.mk.inj (f.injective eq)).2
  refine ⟨Y,fun s => ⟨block_lower Y e B hc ?_ ?_, fun h => erase_block Y e ?_ ?_⟩⟩
  · intro i k h
    apply disjoint_left.mpr
    intro j hj hj'
    obtain ⟨a,_,rfl⟩ := mem_image.mp hj
    obtain ⟨b,_,hb⟩ := mem_image.mp hj'
    exact h (Prod.mk.inj (f.injective hb.symm)).1
  · intro i j
    simp [he]
  · have hE : rowErrors (Y (e (Fin.last r))) 0 = B (Fin.last r) := by
      ext j
      simp [rowErrors,he]
    rwa [hE,hc]
  intro i
  by_cases hi : i.val < r+1
  · exact Or.inr ⟨⟨i.val,hi⟩,rfl⟩
  exact Or.inl (by funext j; simp only [Y,of_apply,dite_eq_right hi,Pi.zero_apply])

theorem floor_design (hr : r < n) :
    ∃ Y : Matrix (Fin n) (Fin n) Bit, ∀ s, rowHit r s Y ↔ n/(r+1) ≤ s :=
  disjoint_design hr (Nat.mul_div_le n (r+1))


private theorem majority (Y : Fin n → Bit) (r : ℕ) (h : r < n) :
    ∃ b : Bit, (univ.filter (fun j : Fin n => r ≤ j.val ∧ Y j ≠ b)).card ≤ (n-r)/2 := by
  let F := Iio (⟨r,h⟩ : Fin n)
  let T := Fᶜ
  have ht : T.card = n-r := by simp [T,F,card_compl,Fin.card_Iio]
  have ht' (j : Fin n) : j ∈ T ↔ r ≤ j.val := by
    simp [T,F,Fin.lt_def]
  have hh := card_filter_add_card_filter_not (s := T) (fun j => Y j ≠ 0)
  rw [ht] at hh
  by_cases h₀ : (T.filter (fun j => Y j ≠ 0)).card ≤ (n-r)/2
  · refine ⟨0, le_trans (card_le_card ?_) h₀⟩
    intro j hj
    exact mem_filter.mpr ⟨(ht' j).mpr (mem_filter.mp hj).2.1,(mem_filter.mp hj).2.2⟩
  refine ⟨1,le_trans (card_le_card (t := T.filter (fun j => ¬ Y j ≠ 0)) ?_) (by omega)⟩
  intro j hj
  obtain ⟨_,hk,hn⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨(ht' j).mpr hk,?_⟩
  exact (by decide : ∀ x : Bit, x ≠ 1 → ¬x ≠ 0) _ hn

theorem universal_hit (Y : Matrix I (Fin n) Bit) (hr : r < n) (hs : (n-r)/2 ≤ s) :
    rowHit (r+1) s Y := by
  choose b hb using fun i => majority (Y i) r hr
  let U : Matrix I (Fin (r+1)) Bit := of fun i =>
    Fin.lastCases (b i) (fun k => Y i ⟨k.val,by omega⟩)
  let V : Matrix (Fin (r+1)) (Fin n) Bit := of
    (Fin.lastCases (fun j => if r ≤ j.val then 1 else 0)
      (fun k j => if j.val = k.val then 1 else 0))
  refine ⟨U,V,fun i => le_trans (card_le_card ?_) ((hb i).trans hs)⟩
  intro j hj
  have hn := (mem_filter.mp hj).2
  rw [Matrix.mul_apply,Fin.sum_univ_castSucc] at hn
  simp only [U,V,of_apply,Fin.lastCases_last,Fin.lastCases_castSucc] at hn
  by_cases hj' : r ≤ j.val
  · have he (k : Fin r) : j.val ≠ k.val := by omega
    simp [he,hj'] at hn
    exact mem_filter.mpr ⟨mem_univ _,hj',hn⟩
  let k : Fin r := ⟨j.val,by omega⟩
  rw [sum_eq_single k] at hn
  · simp [k,hj'] at hn
  · intro l _ hne
    have he : j.val ≠ l.val := fun h => hne (Fin.ext h.symm)
    simp [he]
  simp

theorem rank_one_ceiling (hn : 1 < n) :
    (∀ Y : Matrix (Fin n) (Fin n) Bit, rowHit 1 s Y) ↔ n/2 ≤ s := by
  obtain ⟨Y,hY⟩ := floor_design hn
  exact ⟨fun h => (hY s).mp (h Y),fun hs Y => universal_hit (r := 0) Y (by omega) hs⟩

theorem identity_errors (hr : r < n) :
    rowHit r s (1 : Matrix (Fin n) (Fin n) Bit) ↔ 1 ≤ s := by
  constructor
  · rintro ⟨U,V,h⟩
    by_contra hs
    have e : (1 : Matrix (Fin n) (Fin n) Bit) = U*V := by
      ext i j
      by_contra hne
      have ht : (rowErrors ((1 : Matrix (Fin n) (Fin n) Bit) i) ((U*V) i)).Nonempty :=
        ⟨j,mem_filter.mpr ⟨mem_univ _,hne⟩⟩
      exact hs ((card_pos.mpr ht).trans_le (h i))
    have hk := uv_rank U V
    rw [← e,rank_one,Fintype.card_fin] at hk
    omega
  intro hs
  refine ⟨0,0,fun i => ?_⟩
  rw [Matrix.zero_mul]
  have h : rowErrors ((1 : Matrix (Fin n) (Fin n) Bit) i) 0 = {i} := by
    ext j
    simp [rowErrors,Matrix.one_apply,eq_comm]
  change (rowErrors _ 0).card ≤ _
  rwa [h,card_singleton]
