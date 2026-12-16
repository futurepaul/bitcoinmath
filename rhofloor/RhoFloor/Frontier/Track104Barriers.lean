module
public import RhoFloor.Frontier.Track104Hierarchy

@[expose] public section
noncomputable section
namespace RhoFloor.Track104
open Finset Module
open scoped Classical

variable {R : Type} [Field R] {k : ℕ}

theorem scalar_degree [CharZero R] (P : Polynomial R) (z : P.eval 0 = 0)
    (one : ∀ i : Fin (2^k), P.eval ((i.val: R)+1) = 1) : 2^k ≤ P.natDegree := by
  have ne : P - 1 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h] at z
    simp at z
  let S := univ.image fun i : Fin (2^k) => (i.val : R)+1
  have size : #S = 2^k := by
    rw [show S = _ from rfl,card_image_of_injective]
    · simp
    · intro a b h
      exact Fin.ext (Nat.cast_injective (add_right_cancel h))
  have sub : S ⊆ (P-1).roots.toFinset := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [Multiset.mem_toFinset,Polynomial.mem_roots ne,Polynomial.IsRoot]
    simp [one]
  exact size.ge.trans ((card_le_card sub).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans ((Polynomial.natDegree_sub_le _ _).trans (by simp)))))

theorem mask_lower {X J : Type} (S : Finset X) (M : Finset J) (test : J → X → Prop)
    (hit : ∀ T ⊆ S, T.Nonempty → ∃ i ∈ M, #{x ∈ T | test i x} = 1) : #S ≤ #M := by
  induction S using Finset.strongInductionOn generalizing M with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨i,hi,h⟩ := hit S Subset.rfl ne
      obtain ⟨x,hx⟩ := card_eq_one.mp h
      have xmem : x ∈ S := filter_subset (test i) S (hx.symm ▸ mem_singleton_self x)
      have u : #(S.erase x) ≤ #(M.erase i) := by
        apply ih _ (erase_ssubset xmem)
        intro T sub hn
        obtain ⟨j,hj,ej⟩ := hit T (sub.trans (erase_subset ..)) hn
        refine ⟨j,mem_erase.mpr ⟨?_,hj⟩,ej⟩
        rintro rfl
        obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(T.filter (test j)) by rw [ej]; decide)
        have e := mem_filter.mp hy
        have mem : y ∈ S.filter (test j) := mem_filter.mpr ⟨(mem_erase.mp (sub e.1)).2,e.2⟩
        rw [hx,mem_singleton] at mem
        exact (mem_erase.mp (sub e.1)).1 mem
      rw [card_erase_of_mem xmem,card_erase_of_mem hi] at u
      have := card_pos.mpr (show M.Nonempty from ⟨_,hi⟩)
      omega
    · simp [not_nonempty_iff_eq_empty.mp ne]

-- Columns are indexed by the complement of the second argument.
def supportRow (R : Type) [Field R] (s t : Finset (Fin k)) : R :=
  if s ⊆ t then 0 else 1

theorem support_rank_exact (R : Type) [Field R] (k : ℕ) :
    let B := (univ : Finset (Finset (Fin k))).erase ∅
    #B = 2^k-1 ∧ LinearIndependent R (fun s : ↥B => supportRow R s.val) ∧
    supportRow (k := k) R ∅ = 0 := by
  intro B
  refine ⟨by simp [B,Fintype.card_finset],Fintype.linearIndependent_iff.mpr ?_,by ext; simp [supportRow]⟩
  intro c e j
  by_contra ne
  have col (t : Finset (Fin k)) : (∑ i : ↥B, c i * supportRow R i.val t) = 0 :=
    by simpa [Finset.sum_apply] using congrFun e t
  obtain ⟨s,hs,mi⟩ := exists_min_image (univ.filter fun i => c i ≠ 0) (fun i => #i.val)
    ⟨j,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
  have h := congrArg₂ (· - ·) (col ∅) (col s.val)
  rw [← sum_sub_distrib,sub_self,sum_eq_single_of_mem s (mem_univ _)] at h
  · have a : s.val ≠ ∅ := (mem_erase.mp s.property).1
    simp [supportRow,a] at h
    exact (mem_filter.mp hs).2 h
  intro i _ ni
  by_cases z : c i = 0
  · simp [z]
  have ns : ¬i.val ⊆ s.val := fun sub =>
    ni (Subtype.ext (eq_of_subset_of_card_le sub (mi i (mem_filter.mpr ⟨mem_univ _,z⟩))))
  have a : i.val ≠ ∅ := (mem_erase.mp i.property).1
  simp [supportRow,a,ns]

theorem count_factor (R : Type) [Field R] (s t : Finset (Fin k)) :
    ((#(s ∩ t) : ℕ) : R) = ∑ i : Fin k, (if i ∈ s then 1 else 0 : R) * (if i ∈ t then 1 else 0) ∧
    LinearIndependent R (fun i : Fin k => fun u : Finset (Fin k) => if i ∈ u then (1 : R) else 0) := by
  constructor
  · have h := sum_boole (R := R) (fun i => i ∈ s ∩ t) univ
    rw [filter_mem_eq_inter,univ_inter] at h
    rw [← h]
    exact sum_congr rfl fun i _ => by by_cases a : i ∈ s <;> simp [a]
  · apply Fintype.linearIndependent_iff.mpr
    intro c e i
    simpa [Finset.sum_apply] using congrFun e {i}

theorem rectangle_bound {J : Type} [Fintype J] (A B : J → Fin k → Prop)
    (rep : ∀ i j, (∃ t, A t i ∧ B t j) ↔ i = j) : k ≤ Fintype.card J := by
  choose f hf using fun i => (rep i i).mpr rfl
  have inj : Function.Injective f := fun i j e =>
    (rep i j).mp ⟨f i,(hf i).1,e.symm ▸ (hf j).2⟩
  simpa using Fintype.card_le_of_injective f inj

theorem semiring_split (S : Finset (Fin k)) :
    (S.Nonempty ↔ (∃ i, i ∈ S)) ∧
    (S.Nonempty ↔ (∃ i : Fin k, (if i ∈ S then 0 else 1 : ℕ) = 0)) ∧
    ((2 : Bit) = 0 ∧ (2 : ℂ) ≠ 1) := by
  exact ⟨Iff.rfl,by simp [Finset.Nonempty],by exact ⟨by decide,by norm_num⟩⟩

theorem entropy_ceiling (r d t n : ℝ) (pos : 0 < d) (bound : r ≤ d*t*n) :
    r * Real.sqrt (Real.log r) / d ≤ t*n*Real.sqrt (Real.log r) := by
  rw [div_le_iff₀ pos]
  exact le_trans (mul_le_mul_of_nonneg_right bound (Real.sqrt_nonneg _)) (by apply le_of_eq; ring)

theorem missing_variable {X : Type} [Fintype X] (i : X) (f : Finset X → R)
    (ignore : ∀ s, f (insert i s) = f s) : ∑ s, (-1)^#s * f s = 0 := by
  apply sum_involution (fun s _ => if i ∈ s then s.erase i else insert i s)
  · intro s _
    by_cases e : i ∈ s
    · have h := ignore (s.erase i)
      rw [insert_erase e] at h
      have a := card_insert_of_notMem (notMem_erase i s)
      rw [insert_erase e] at a
      rw [ite_eq_left e,a,pow_succ,h]; ring
    · rw [ite_eq_right e,card_insert_of_notMem e,pow_succ,ignore]; ring
  · intro s _ _
    split
    · exact ne_of_apply_ne (fun t => i ∈ t) (by simp [‹i ∈ s›])
    · exact ne_of_apply_ne (fun t => i ∈ t) (by simp [‹i ∉ s›])
  · intro s _
    by_cases e : i ∈ s <;> simp [e]
  · simp

theorem or_degree {X J : Type} [Fintype X] [Nonempty X] [Fintype J]
    (f : J → Finset X → R) (rep : ∀ s, (∑ j, f j s) = if s = ∅ then 0 else 1) :
    ∃ j, ∀ i, ∃ s, f j (insert i s) ≠ f j s := by
  by_contra! h
  have total : (∑ s : Finset X, (-1:R)^#s * (1 - ∑ j, f j s)) = 0 := by
    simp only [mul_sub,mul_sum,sum_sub_distrib]
    rw [sum_comm (f := fun s j => (-1:R)^#s * f j s)]
    have a := missing_variable (Classical.arbitrary X) (fun _ => (1 : R)) (by simp)
    have b : (∑ j, ∑ s, (-1:R)^#s * f j s) = 0 := by
      apply sum_eq_zero
      intro j _
      obtain ⟨i,e⟩ := h j
      exact missing_variable i _ e
    rw [b,sub_zero]
    exact a
  simp only [rep] at total
  rw [sum_eq_single_of_mem ∅ (mem_univ _) (by intro s _ ne; simp [ne])] at total
  simp at total

end RhoFloor.Track104
