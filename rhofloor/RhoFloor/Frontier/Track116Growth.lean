module
public import RhoFloor.Frontier.Track116Graph

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

variable {I V : Type} [DecidableEq V] (p : I → Finset V)

theorem dense_core (s : Finset I) (d : ℕ) (dense : (d+1)*#(ends p s) < d*#s) :
    ∃ t ⊆ s, t.Nonempty ∧ ∀ b ⊆ ends p t, (d+1)*#b ≤ d*#(touches p t b) := by
  let score := fun a => d*#a - (d+1)*#(ends p a)
  obtain ⟨t,ht,best⟩ := exists_max_image s.powerset score (⟨s,mem_powerset.mpr Subset.rfl⟩)
  have h := best s (by simp)
  have pos : (d+1)*#(ends p t) < d*#t := by unfold score at h; omega
  refine ⟨t,mem_powerset.mp ht,card_pos.mp (by by_contra! z; rw [Nat.eq_zero_of_le_zero z,mul_zero] at pos; omega),?_⟩
  intro b hb
  let a := touches p t b
  have sub : a ⊆ t := filter_subset ..
  have keep : ends p (t \ a) ⊆ ends p t \ b := by
    intro v hv
    refine mem_sdiff.mpr ⟨ends_mono p sdiff_subset hv,fun vb => ?_⟩
    obtain ⟨i,hi,vi⟩ := mem_biUnion.mp hv
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,v,vi,vb⟩)
  have h₁ := best (t \ a) (mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp ht)))
  have h₂ := Nat.mul_le_mul_left (d+1) (card_le_card keep)
  have h₃ := congrArg (d * ·) (card_sdiff_add_card_eq_card sub)
  have h₄ := congrArg ((d+1) * ·) (card_sdiff_add_card_eq_card hb)
  rw [mul_add] at h₃ h₄
  unfold score at h₁
  change _ ≤ d * #a
  omega

theorem local_surplus (two : ∀ i, #(p i) ≤ 2) {s t : Finset I} {b : Finset V} {r : ℕ}
    (h : TreeBall p s r b t) (u : Finset I) (us : u ⊆ s) (ub : ends p u ⊆ b)
    (extra : #b < #u) : ∃ a ⊆ s, #a ≤ 4*r+2 ∧ #(ends p a) < #a := by
  have many : 2 ≤ #(u \ t) := by
    have := card_sdiff_add_card_inter u t
    have := card_le_card (show u ∩ t ⊆ t from inter_subset_right)
    have := h.2.1
    omega
  obtain ⟨z,hz,ez⟩ := exists_subset_card_eq many
  have sub : z ⊆ u := hz.trans sdiff_subset
  obtain ⟨w,wt,hw,tree⟩ := h.2.2 (ends p z) ((ends_mono p sub).trans ub)
  have dis : Disjoint z w := disjoint_left.mpr fun x hx k => (mem_sdiff.mp (hz hx)).2 (wt k)
  refine ⟨z ∪ w,union_subset (sub.trans us) (wt.trans h.1),?_⟩
  rw [ends_union,card_union_of_disjoint dis,ez]
  have le := Nat.mul_le_mul_left r (ends_size p two z)
  rw [ez] at le
  omega

def ball (s : Finset I) (v : V) : ℕ → Finset V
  | 0 => {v}
  | r+1 => let b := ball s v r; b ∪ ends p (touches p s b)

theorem ball_tree (two : ∀ i, #(p i) ≤ 2) {s : Finset I} {v : V} (hv : v ∈ ends p s) (r : ℕ) :
    ball p s v r ⊆ ends p s ∧ ∃ t, TreeBall p s r (ball p s v r) t := by
  induction r with
  | zero =>
    refine ⟨by simpa [ball] using hv,∅,empty_subset _,by simp [ball],fun a ha => ⟨∅,empty_subset _,by simp,?_⟩⟩
    simpa [ends,ball] using card_le_card ha
  | succ r ih =>
    obtain ⟨sub,t,h⟩ := ih
    exact ⟨union_subset sub (ends_mono p (filter_subset ..)),tree_step p two h⟩

theorem growth_blocks (b : ℕ → ℕ) (d j : ℕ) (hd : 0 < d) (start : 0 < b 0)
    (step : ∀ i < (j+1)*d, (d+1)*b i ≤ d*b (i+1)) :
    2^j*d ≤ b ((j+1)*d) := by
  have grow (i : ℕ) (hi : i ≤ (j+1)*d) : i+1 ≤ b i := by
    induction i with
    | zero => exact start
    | succ i ih =>
      have := ih (by omega)
      have e := step i hi
      rw [add_mul,one_mul] at e
      have : b i < b (i+1) := by
        by_contra! bad
        have := Nat.mul_le_mul_left d bad
        omega
      omega
  have part (a k : ℕ) (fit : a+k ≤ (j+1)*d) :
      d*b a+k*b a ≤ d*b (a+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have prev := ih (by omega)
      have mono : b a ≤ b (a+k) := Nat.le_of_mul_le_mul_left (by omega) hd
      have e := step (a+k) (by omega)
      rw [add_mul,one_mul] at e
      rw [Nat.succ_mul,← add_assoc,← add_assoc a k 1]
      linarith
  suffices ∀ i ≤ j, 2^i*d ≤ b ((i+1)*d) from this j le_rfl
  intro i hi
  induction i with
  | zero =>
    have h := grow d (by rw [add_mul,one_mul]; omega)
    simpa using (show d ≤ b d by omega)
  | succ i ih =>
    have h := part ((i+1)*d) d (by rw [← Nat.succ_mul]; gcongr; omega)
    rw [← Nat.succ_mul (i+1)] at h
    have dbl : 2*b ((i+1)*d) ≤ b ((i+1+1)*d) :=
      Nat.le_of_mul_le_mul_left (by linarith) hd
    rw [pow_succ]
    linarith [ih (by omega)]

theorem small_surplus (two : ∀ i, #(p i) ≤ 2) (nonempty : ∀ i, (p i).Nonempty)
    (s : Finset I) (d j : ℕ) (hd : 0 < d)
    (dense : (d+1)*#(ends p s) < d*#s) (size : #s < 2^j*d) :
    ∃ a ⊆ s, #a ≤ 4*((j+1)*d)+2 ∧ #(ends p a) < #a := by
  obtain ⟨t,ts,⟨i,hi⟩,core⟩ := dense_core p s d dense
  obtain ⟨v,hv⟩ := nonempty i
  have mem : v ∈ ends p t := mem_biUnion.mpr ⟨_,hi,hv⟩
  by_contra! bad
  have small (r) (hr : r ≤ (j+1)*d) (u : Finset I) (ut : u ⊆ t)
      (ub : ends p u ⊆ ball p t v r) : #u ≤ #(ball p t v r) := by
    by_contra! h
    obtain ⟨w,hw⟩ := (ball_tree p two mem r).2
    obtain ⟨a,suba,l,k⟩ := local_surplus p two hw u ut ub h
    exact k.not_ge (bad a (suba.trans ts) (by omega))
  have grow := growth_blocks (fun r => #(ball p t v r)) d j hd (by simp [ball]) (by
    intro r hr
    apply (core _ (ball_tree p two mem r).1).trans
    exact Nat.mul_le_mul_left _ (small _ hr _ (filter_subset ..) subset_union_right))
  have ub := card_le_card (ball_tree p two mem ((j+1)*d)).1
  have le := core (ends p t) Subset.rfl
  have cnt := Nat.mul_le_mul_left d (card_le_card ((show touches p t (ends p t) ⊆ t from
    filter_subset ..).trans ts))
  exact (not_lt_of_ge (Nat.le_of_mul_le_mul_left (by rw [add_mul,one_mul] at le; omega) hd))
    (lt_of_lt_of_le size (grow.trans ub))

end RhoFloor.Track116
