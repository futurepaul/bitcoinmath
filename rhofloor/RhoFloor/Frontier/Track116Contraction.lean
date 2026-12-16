module
public import RhoFloor.Frontier.Track116Growth

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

variable {I V : Type} [DecidableEq V] (p : I → Finset V)
def contract (old : Finset V) (i : I) := (p i).image fun v =>
  if v ∈ old then none else some v

theorem lifting (old : Finset V) (u : Finset I) :
    #(ends p u \ old) ≤ #(ends (contract p old) u) ∧
    #(ends (contract p old) u) ≤ #(ends p u \ old)+1 := by
  have sub : (ends p u \ old).image some ⊆ ends (contract p old) u := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨m,n⟩ := mem_sdiff.mp hx
    obtain ⟨i,hi,xi⟩ := mem_biUnion.mp m
    exact mem_biUnion.mpr ⟨_,hi,mem_image.mpr ⟨_,xi,ite_eq_right n⟩⟩
  have up : ends (contract p old) u ⊆ insert none ((ends p u \ old).image some) := by
    intro v hv
    obtain ⟨i,hi,vi⟩ := mem_biUnion.mp hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp vi
    split
    · exact mem_insert_self ..
    rename_i n
    exact mem_insert_of_mem (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨_,hi,hx⟩,n⟩))
  have eq := card_image_of_injective (ends p u \ old) (show Function.Injective (@some V) from
    fun _ _ h => Option.some.inj h)
  exact ⟨eq ▸ card_le_card sub,(card_le_card up).trans ((card_insert_le ..).trans (by rw [eq]))⟩

theorem accumulate (two : ∀ i, #(p i) ≤ 2) (nonempty : ∀ i, (p i).Nonempty)
    (s : Finset I) (d j k : ℕ) (hd : 0 < d) (size : #s < 2^j*d)
    (slack : (d+1)*(#(ends p s)+k) < d*#s) :
    ∃ a ⊆ s, #a ≤ k*(4*((j+1)*d)+2) ∧ #(ends p a)+k ≤ #a := by
  induction k with
  | zero => exact ⟨∅,empty_subset _,by simp [ends]⟩
  | succ k ih =>
    obtain ⟨w,ws,cost,gain⟩ := ih (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) slack)
    by_cases enough : #(ends p w)+(k+1) ≤ #w
    · exact ⟨w,ws,cost.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),enough⟩
    let f := contract p (ends p w)
    have res : #(ends f (s \ w)) + #(ends p w) ≤ #(ends p s)+1 := by
      have u := (lifting p (ends p w) (s \ w)).2
      have v := card_le_card (sdiff_subset_sdiff (ends_mono p (show s \ w ⊆ s from
        sdiff_subset)) (Subset.rfl (s := ends p w)))
      have z := card_sdiff_add_card_eq_card (ends_mono p ws)
      unfold f
      omega
    have dense : (d+1)*#(ends f (s \ w)) < d*#(s \ w) := by
      have mul := Nat.mul_le_mul_left (d+1) res
      have mul' := Nat.mul_le_mul_left d (show #w ≤ #(ends p w)+k by omega)
      have eq := congrArg (d * ·) (card_sdiff_add_card_eq_card ws)
      simp only [mul_add,add_mul,one_mul,mul_one] at slack mul mul' eq ⊢
      omega
    obtain ⟨u,us,lim,more⟩ := small_surplus f (fun i => card_image_le.trans (two i))
      (fun i => (nonempty i).image _) (s \ w) d j hd dense
      ((card_le_card sdiff_subset).trans_lt size)
    have dis : Disjoint u w := disjoint_left.mpr fun _ h k => (mem_sdiff.mp (us h)).2 k
    refine ⟨u ∪ w,union_subset (us.trans sdiff_subset) ws,?_⟩
    have up := (lifting p (ends p w) u).1.trans_lt more
    rw [card_union_of_disjoint dis,ends_union,Nat.succ_mul]
    have z := card_union_add_card_inter (ends p u) (ends p w)
    have l := card_sdiff_add_card_inter (ends p u) (ends p w)
    omega

def penalty (L J : ℕ) := L^2*J

theorem graph_lemma (two : ∀ i, #(p i) ≤ 2) (nonempty : ∀ i, (p i).Nonempty)
    (s : Finset I) (n L J : ℕ) (large : 16 ≤ L) (hj : 1 ≤ J)
    (logarithm : L+2 ≤ 2^J) (small : penalty L J ≤ n) (size : #s ≤ 3*n)
    (excess : 4*#(ends p s)+3*penalty L J ≤ 4*#s) :
    ∃ u ⊆ s, #u*L ≤ 25000*n ∧ #(ends p u)+3*L ≤ #u := by
  let E := penalty L J
  let d := 12*n/E+1
  have ep : 0 < E := by unfold E penalty; positivity
  have ds : 12*n < d*E := by rw [mul_comm d E]; exact Nat.lt_mul_div_succ _ ep
  have du : d*E ≤ 13*n := by
    unfold d
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (12*n) E
    change E ≤ n at small
    omega
  have hp : J ≤ 2^J := (Nat.lt_two_pow_self).le
  have bound : E ≤ 2^(3*J) := by
    rw [mul_comm 3,pow_mul,show 3 = 2+1 from rfl,pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) hp
  have limit : #s < 2^(3*J)*d := by
    have h := Nat.mul_le_mul_right d bound
    rw [mul_comm E] at h
    omega
  have kl : 12*L ≤ E := by
    unfold E penalty
    nlinarith [Nat.mul_le_mul_left (L^2) hj]
  have slack : (d+1)*(#(ends p s)+3*L) < d*#s := by
    change 4*#(ends p s)+3*E ≤ 4*#s at excess
    have h : 2*(#(ends p s)+3*L)+E ≤ 2*#s := by omega
    have := Nat.mul_le_mul_left d h
    simp only [mul_add,add_mul,one_mul] at this ⊢
    linarith
  obtain ⟨u,us,le,gain⟩ := accumulate p two nonempty s d (3*J) (3*L)
    (Nat.succ_pos _) limit slack
  refine ⟨u,us,?_,gain⟩
  have u₁ := Nat.mul_le_mul_right L le
  have u₂ := Nat.mul_le_mul_left (d*L^2) hj
  have u₃ : L^2 ≤ E := by unfold E penalty; exact Nat.le_mul_of_pos_right _ hj
  unfold E penalty at du u₃
  nlinarith [show L^2 ≤ n from u₃.trans small]

end RhoFloor.Track116
