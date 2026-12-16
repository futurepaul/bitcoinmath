module
public import RhoFloor.Frontier.Track116Diagonal

@[expose] public section
noncomputable section
namespace RhoFloor.Track118
open Finset Track112 Track116
open scoped Classical

variable {V : Type} [LinearOrder V]

def residue (B : Finset V) (f : V → ℕ) (v : V) :=
  f v - 2 - if v ∈ B ∧ f v ≠ 2 then 1 else 0

theorem branch_bill (G B : Finset V) (f : V → ℕ) (sub : B ⊆ G)
    (live : ∀ i ∈ G, 2 ≤ f i) :
    (∑ i ∈ G, (f i-1)) + #{i ∈ B | f i = 2} =
      2*#B + #(G \ B) + ∑ i ∈ G, residue B f i := by
  have h : (∑ i ∈ G, (f i-1)) + #{i ∈ G | i ∈ B ∧ f i = 2} =
      #G + #{i ∈ G | i ∈ B} + ∑ i ∈ G, residue B f i := by
    rw [card_filter,card_filter,show #G = ∑ _ ∈ G, 1 by simp]
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := live i hi
    unfold residue
    split_ifs <;> grind
  have e : G.filter (· ∈ B) = B := (filter_mem_eq_inter ..).trans (inter_eq_right.mpr sub)
  rw [← filter_filter,e] at h
  have := card_sdiff_add_card_eq_card sub
  omega

-- The output contributes the extra vertex in v. Addition avoids truncated subtraction.
theorem mixed_identity (G B : Finset V) (f : V → ℕ) (sub : B ⊆ G)
    (live : ∀ i ∈ G, 2 ≤ f i) (s c g n : ℕ)
    (pins : (∑ i ∈ G, (f i-1)) + c + g + n = s+1) :
    #{i ∈ B | f i = 2} + s + 2 =
      (#(G \ B)+1) + 2*#B + (∑ i ∈ G, residue B f i) + c + g + n := by
  have := branch_bill G B f sub live
  omega

theorem final_segment (T : Finset V) (k : ℕ) (fit : k ≤ #T) :
    ∃ R ⊆ T, #R = k ∧ ∀ u ∈ R, ∀ v ∈ T, u < v → v ∈ R := by
  induction k generalizing T with
  | zero => exact ⟨∅,by simp⟩
  | succ k ih =>
    let m := T.max' (card_pos.mp (by omega))
    have hm : m ∈ T := max'_mem ..
    obtain ⟨R,hR,c,ord⟩ := ih (T.erase m) (by rw [card_erase_of_mem hm]; omega)
    have nr : m ∉ R := fun h => (mem_erase.mp (hR h)).1 rfl
    refine ⟨insert m R,insert_subset hm (hR.trans (erase_subset ..)),by simp [nr,c],?_⟩
    intro u hu v hv lt
    rcases mem_insert.mp hu with rfl|hr
    · exact (lt.not_ge (le_max' T v hv)).elim
    by_cases e : v = m
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (ord u hr v (mem_erase.mpr ⟨e,hv⟩) lt)

theorem paid_suffix (G B : Finset V) (f : V → ℕ) (a : ℕ) (pos : 0 < a) :
    ∃ R ⊆ G \ B, #R+1 ≤ a ∧ (∑ i ∈ R, f i) ≤ 3*a ∧
      (∀ u ∈ R, ∀ v ∈ G \ B, u < v → v ∈ R) ∧
      (a ≤ (∑ i ∈ G, residue B f i) + #R+1 ∨
        (R = G \ B ∧ (∑ i ∈ G, residue B f i) < a)) := by
  by_cases high : a ≤ ∑ i ∈ G, residue B f i
  · exact ⟨∅,empty_subset _,by simp; omega,by simp,by simp,Or.inl (by simp; omega)⟩
  obtain ⟨R,hR,c,h⟩ := final_segment (G \ B) (min (a-1) #(G \ B)) (min_le_right ..)
  refine ⟨R,hR,by omega,?_,h,?_⟩
  · have fee := sum_le_sum_of_subset (f := residue B f) (hR.trans sdiff_subset)
    have b := sum_le_sum (s := R) (f := f) (g := fun i => 2 + residue B f i)
      (fun i hi => by simp [residue,(mem_sdiff.mp (hR hi)).2]; omega)
    rw [sum_add_distrib,sum_const,smul_eq_mul] at b
    omega
  by_cases l : a-1 ≤ #(G \ B)
  · exact .inl (by omega)
  exact .inr ⟨eq_of_subset_of_card_le hR (by omega),lt_of_not_ge high⟩

-- Apply the ball-growth and repeated contraction proof at the new density.
theorem small_excess {I X : Type} [DecidableEq X] (p : I → Finset X) (S : Finset I)
    (two : ∀ i, #(p i) ≤ 2) (live : ∀ i, (p i).Nonempty)
    (n L : ℕ) (lo : 2 ≤ L) (logn : n ≤ 2^L) (size : #S ≤ n)
    (excess : #(ends p S) + 4*L + n/L + 1 ≤ #S) :
    ∃ U ⊆ S, #U ≤ 4*L*(4*((L+1)*L)+2) ∧ #(ends p U)+4*L ≤ #U := by
  apply accumulate p two live S L L _ (by omega)
  · have := Nat.mul_le_mul_left (2^L) lo
    have hp : 0 < (2:ℕ)^L := by positivity
    rw [mul_comm _ 2] at this
    omega
  have h := Nat.mul_le_mul_left L excess
  have k := Nat.lt_mul_div_succ n (show 0 < L by omega)
  rw [mul_add,mul_add,mul_one] at h
  rw [mul_add,mul_one] at k
  rw [add_mul,one_mul]
  rw [add_assoc _ (L * (n/L)) L] at h
  have a : #(ends p S)+4*L ≤ n := (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (excess.trans size))
  exact lt_of_lt_of_le (Nat.add_lt_add_left (a.trans_lt k) _) h

theorem exposed_heads {n : ℕ} (read : Fin n → V) (ports : V → Finset V) (f : V → ℕ) (o : V)
    (B U R : Finset V) (a L : ℕ) (pos : 1 ≤ L) (priv : B ⊆ univ.image read)
    (ub : U ⊆ B) (bo : o ∉ B) (ro : o ∉ R) (pins : ∀ i, #(ports i) ≤ f i)
    (sealed : ends ports R ⊆ insert o (B ∪ R))
    (small : #U ≤ a) (uCost : (∑ i ∈ U, f i) ≤ 4*a) (rCost : (∑ i ∈ R, f i) ≤ 3*a)
    (gain : #(ends ports U \ insert o (B ∪ R))+4*L ≤ #U) :
    Window read ports f o (20*a) (3*L) := by
  let W := U ∪ R
  let Y := (ends ports W ∩ B) \ U
  let Z := ends ports U \ insert o (B ∪ R)
  have fee : (∑ i ∈ W, f i) ≤ 7*a := by
    have := sum_union_inter (s₁ := U) (s₂ := R) (f := f)
    unfold W
    omega
  have yb : Y ⊆ B := sdiff_subset.trans inter_subset_right
  have yc : #Y ≤ 7*a := (card_le_card (sdiff_subset.trans inter_subset_left)).trans
    (card_biUnion_le.trans ((sum_le_sum fun i _ => pins i).trans fee))
  have zc : #Z + 4*L ≤ #U := gain
  obtain ⟨F,e,c⟩ := representatives read (U ∪ Y) ((union_subset ub yb).trans priv)
  rw [card_union_of_disjoint (disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h)] at c
  change #F = #U + #Y at c
  refine ⟨F,W,insert o (Y ∪ Z),by simp [W,ro,show o ∉ U from fun h => bo (ub h)],
    by omega,?_,?_,?_,by omega⟩
  · have := card_insert_le o (Y ∪ Z)
    have := card_union_le Y Z
    omega
  · rw [e]
    exact union_subset_union subset_union_left (subset_union_left.trans (subset_insert ..))
  have eu : ends ports W = ends ports U ∪ ends ports R := by ext; simp [ends,W]; grind
  unfold Y Z
  rw [eu]
  unfold W
  intro v hv
  have h := fun (q : v ∈ ends ports R) => sealed q
  simp only [mem_sdiff,mem_inter,mem_insert,mem_union] at h hv ⊢
  tauto

end RhoFloor.Track118
