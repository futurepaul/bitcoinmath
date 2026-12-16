module
public import RhoFloor.Frontier.Track116Selection

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

variable {n : ℕ} {V : Type} [DecidableEq V]

def cutSize (n L : ℕ) := 100000*n/L

theorem select_window (read : Fin n → V) (ports : V → Finset V) (fan : V → ℕ)
    (o : V) (G : Finset V) (L J s : ℕ) (big : 128 ≤ L) (hj : 1 ≤ J)
    (logarithm : L+2 ≤ 2^J) (small : penalty L J ≤ n) (cheap : s+penalty L J ≤ 3*n)
    (pruned : ∀ v ∈ G, 2 ≤ fan v) (branch : o ∉ G)
    (count : (∑ v ∈ G, (fan v-1)) + #(univ.image read) ≤ s+2)
    (roots : univ.image read ⊆ insert o G)
    (pins : ∀ i, #(ports i) ≤ fan i)
    (closed : ∀ i ∈ G, (ports i).Nonempty ∧ ports i ⊆ insert o G) :
    Window read ports fan o (cutSize n L) (3*L) := by
  have p : L^2 ≤ penalty L J := Nat.le_mul_of_pos_right _ hj
  by_cases many : #(univ.image read) + 3*L ≤ n
  · exact repeated_reads read ports fan o _ _ ((Nat.le_div_iff_mul_le (by omega)).mpr
      (by nlinarith)) (by simpa)
  let B := (univ.image read).erase o
  have bo : o ∉ B := by simp [B]
  have sub : B ⊆ G := fun v hv =>
    (mem_insert.mp (roots (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1
  let S := B.filter fun v => fan v = 2
  have SB : S ⊆ B := filter_subset ..
  have sb : #S ≤ n := (card_le_card (SB.trans (erase_subset ..))).trans
    (card_image_le.trans (by simp))
  have deg (i) (hi : i ∈ S) : fan i = 2 := (mem_filter.mp hi).2
  let dummy := fun i => if i ∈ S then hide B ports i else {none}
  have agree (u : Finset V) (h : u ⊆ S) : ends dummy u = ends (hide B ports) u :=
    biUnion_congr rfl fun i hi => ite_eq_left (h hi)
  have two (i) : #(dummy i) ≤ 2 := by
    unfold dummy
    split
    · rename_i hi; exact card_image_le.trans ((pins _).trans (deg i hi).le)
    simp
  have live (i) : (dummy i).Nonempty := by
    unfold dummy
    split
    · rename_i hi; exact (closed i (sub (SB hi))).1.image _
    simp
  have cover : ends dummy S ⊆ insert none (((insert o G) \ B).image some) := by
    rw [agree S Subset.rfl]
    intro v hv
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    split
    · exact mem_insert_self ..
    rename_i xb
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_sdiff.mpr
      ⟨(closed i (sub (SB hi))).2 hx,xb⟩))
  have hv := (card_le_card cover).trans ((card_insert_le ..).trans (Nat.add_le_add_right
    (show #(((insert o G) \ B).image some) ≤ #((insert o G) \ B) from card_image_le) 1))
  have h₁ := card_sdiff_add_card_eq_card (show B ⊆ insert o G from sub.trans (subset_insert ..))
  rw [card_insert_of_notMem branch] at h₁
  have h₂ := card_sdiff_add_card_eq_card sub
  have h₃ : #(univ.image read) ≤ #B+1 := by
    by_cases h : o ∈ univ.image read
    · unfold B; rw [card_erase_of_mem h]; omega
    simp [B,h]
  have h₄ := branch_excess B G fan sub pruned
  have excess : 4*#(ends dummy S)+3*penalty L J ≤ 4*#S := by
    have : 100*L ≤ penalty L J := by nlinarith
    unfold S at *
    omega
  obtain ⟨u,us,price,gain⟩ := graph_lemma dummy two live S n L J (by omega) hj logarithm
    small (by omega) excess
  rw [agree u us] at gain
  exact graph_window read ports fan o B u _ _ (erase_subset ..) (us.trans SB) bo
    (fun i hi => deg i (us hi)) pins ((Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)) gain

theorem exact_incidence {I : Type} [Fintype I] (fan : I → ℕ) (raw binary calls arity c : ℕ)
    (live : ∀ i, 1 ≤ fan i) (nodes : Fintype.card I+1 = raw+binary+calls)
    (pins : (∑ i, fan i)+c = 2*binary+arity) :
    (∑ i, (fan i-1))+c+calls+raw = binary+arity+1 :=
  excess_identity _ _ _ _ _ fan live nodes pins

theorem nullary_value (A : Oracle) : fire A 16 [] = A [] := rfl

end RhoFloor.Track116
