module

public import RhoFloor.Frontier.Track71Involution

@[expose] public section

namespace RhoFloor.Track71
open Finset MV
variable {n : ℕ}

theorem sum_cancel_of_sign_reversing_involution {α R : Type} [AddCommGroup R]
    (S : Finset α) (f : α → R) (g : α → α) (closed : ∀ x ∈ S, g x ∈ S)
    (inv : ∀ x ∈ S, g (g x) = x) (free : ∀ x ∈ S, g x ≠ x)
    (flip : ∀ x ∈ S, f (g x) = -f x) : ∑ x ∈ S, f x = 0 :=
  sum_involution (fun x _ => g x) (fun x hx => by rw [flip x hx,add_neg_cancel])
    (fun x hx _ => free x hx) closed inv

theorem cycleCover_all {W : ClowSeq n} (h : isCycleCover W) :
    (verts W.val).toFinset = univ := by
  apply eq_univ_of_card
  rw [Multiset.toFinset_card_of_nodup h,W.property.2,Fintype.card_fin]

noncomputable def cycleCovers (n : ℕ) : Finset (ClowSeq n) := by
  classical
  exact univ.filter isCycleCover

noncomputable def nonCovers (n : ℕ) : Finset (ClowSeq n) := by
  classical
  exact univ.filter fun W => ¬ isCycleCover W

theorem mem_nonCovers (W : ClowSeq n) : W ∈ nonCovers n ↔ ¬ isCycleCover W := by
  classical
  simp [nonCovers]

theorem mv_fixed_free {W : ClowSeq n} (hn : ¬ isCycleCover W) : mvInvolution W ≠ W := by
  intro e
  have h := (mv_exchange hn).count
  rw [e] at h
  omega

theorem mv_noncover_sum_zero {R : Type} [CommRing R] (A : Fin n → Fin n → R) :
    ∑ W ∈ nonCovers n, (clowSign W : R) * clowWeight A W = 0 := by
  refine sum_cancel_of_sign_reversing_involution _ _ mvInvolution ?_
    (fun W _ => mvInvolution_involutive n W) ?_ ?_
  · exact fun W h => (mem_nonCovers _).mpr
      (mvInvolution_preserves_noncover ((mem_nonCovers W).mp h))
  · exact fun W h => mv_fixed_free ((mem_nonCovers W).mp h)
  · intro W h
    rw [mvInvolution_weight_eq,mvInvolution_sign_neg ((mem_nonCovers W).mp h),
      Int.cast_neg,neg_mul]

theorem clow_partition {R : Type} [AddCommMonoid R] (f : ClowSeq n → R) :
    ∑ W ∈ cycleCovers n, f W + ∑ W ∈ nonCovers n, f W = ∑ W, f W := by
  classical
  exact sum_filter_add_sum_filter_not univ isCycleCover f

theorem mv_cover_reduction {R : Type} [CommRing R] (A : Fin n → Fin n → R) :
    ∑ W, (clowSign W : R) * clowWeight A W =
      ∑ W ∈ cycleCovers n, (clowSign W : R) * clowWeight A W := by
  rw [← clow_partition,mv_noncover_sum_zero,add_zero]

noncomputable def clowPermSum (A : Fin n → Fin n → ℤ) := ∑ W, clowWeight A W
noncomputable def permSum (A : Fin n → Fin n → ℤ) :=
  ∑ W ∈ cycleCovers n, clowWeight A W

theorem clowWeight_nonneg {A : Fin n → Fin n → ℤ} (ha : ∀ i j, 0 ≤ A i j)
    (W : ClowSeq n) : 0 ≤ clowWeight A W := by
  unfold clowWeight
  generalize arcs W.val = s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons e s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons]
    exact mul_nonneg (ha _ _) ih

theorem perm_le_clowPerm {A : Fin n → Fin n → ℤ} (ha : ∀ i j, 0 ≤ A i j) :
    permSum A ≤ clowPermSum A := by
  unfold permSum clowPermSum
  rw [← clow_partition]
  exact le_add_of_nonneg_right (sum_nonneg fun W _ => clowWeight_nonneg ha W)

theorem noncover_min_size {V : Type} [LinearOrder V] {S T : Bag V}
    (e : Exchange S T) : 3 ≤ (verts S).card := by
  induction e with
  | act ha h =>
    rw [verts_pack,Multiset.card_cons]
    rcases h with ⟨p,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · simp [visits,Pivot.long]
      omega
    · rw [← p.visits_eq]
      simp [visits,Pivot.long]
      omega
  | skip _ _ _ ih =>
    rw [verts_pack,Multiset.card_cons,visits,Multiset.card_add]
    omega

theorem noncovers_iff : (nonCovers n).Nonempty ↔ 3 ≤ n := by
  constructor
  · rintro ⟨W,h⟩
    have h' := noncover_min_size (mv_exchange ((mem_nonCovers W).mp h))
    rwa [W.property.2] at h'
  intro hn
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Clow (Fin n) := (a,b :: b :: List.replicate (n - 3) b)
  have hab : a < b := by exact Nat.zero_lt_succ _
  have hr : Rooted c := by
    intro x hx
    simp [c,List.mem_replicate] at hx
    rcases hx with rfl|⟨_,rfl⟩ <;> exact hab
  let W : ClowSeq n := ⟨c ::ₘ 0,by simp [Valid,hr],by
    simp [word,c,verts]
    omega⟩
  refine ⟨W,(mem_nonCovers W).mpr ?_⟩
  simp [isCycleCover,W,verts,word,c]

theorem perm_strict_ones (hn : 3 ≤ n) :
    permSum (fun _ _ : Fin n => 1) < clowPermSum (fun _ _ : Fin n => 1) := by
  unfold clowPermSum permSum
  rw [← clow_partition]
  apply lt_add_of_pos_right
  apply sum_pos _ (noncovers_iff.mpr hn)
  intro W _
  have h : clowWeight (fun _ _ : Fin n => (1 : ℤ)) W = 1 :=
    Multiset.prod_eq_one fun _ hx => by
      obtain ⟨_,_,h⟩ := Multiset.mem_map.mp hx
      exact h.symm
  rw [h]
  exact zero_lt_one

end RhoFloor.Track71
