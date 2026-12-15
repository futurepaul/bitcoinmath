module

public import RhoFloor.Frontier.Track87Mode

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
open Track67 Finset
open scoped Classical

variable {X : Type} {p q : ℝ} {w m : ℕ}

def signBit (x : B) : ℝ := if x = 0 then 1 else -1

theorem sign_add (x y : B) : signBit (x+y) = signBit x * signBit y := by
  rcases bit x with rfl|rfl <;> rcases bit y with rfl|rfl <;> simp [signBit]

def sliceSum (p q : ℝ) (u : Word X) (U : Finset X) (w i : ℕ) :=
  ∑ t ∈ U.powerset, if t.card+i = w then
    signBit (∑ x ∈ t, u x)*p^t.card*q^(U.card-t.card) else 0

private theorem slice_step (u : Word X) (U : Finset X) (a : X) (ha : a ∉ U) (w i : ℕ) :
    sliceSum p q u (insert a U) w i =
      q*sliceSum p q u U w i + signBit (u a)*p*sliceSum p q u U w (i+1) := by
  have dis : Disjoint U.powerset (U.powerset.image (insert a)) := by
    rw [disjoint_left]
    intro t ht he
    obtain ⟨s,_,rfl⟩ := mem_image.mp he
    exact ha ((mem_powerset.mp ht) (mem_insert_self ..))
  have inj : Set.InjOn (insert a) (U.powerset : Set (Finset X)) := by
    intro t ht s hs he
    have h := congrArg (fun v : Finset X => v.erase a) he
    simpa only [erase_insert (notMem_of_mem_powerset_of_notMem ht ha),
      erase_insert (notMem_of_mem_powerset_of_notMem hs ha)] using h
  unfold sliceSum
  rw [powerset_insert,sum_union dis,sum_image inj,mul_sum,mul_sum,card_insert_of_notMem ha]
  congr 1
  · apply sum_congr rfl
    intro t ht
    have hc := card_le_card (mem_powerset.mp ht)
    rw [show U.card+1-t.card = U.card-t.card+1 by omega,pow_succ]
    split <;> ring
  apply sum_congr rfl
  intro t ht
  have hn := notMem_of_mem_powerset_of_notMem ht ha
  rw [sum_insert hn,card_insert_of_notMem hn,Nat.add_sub_add_right,sign_add,pow_succ,
    show t.card+1+i = t.card+(i+1) by omega]
  split <;> ring

private theorem slice_trivial (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1)
    (u : Word X) (U : Finset X) (w i : ℕ) : |sliceSum p q u U w i| ≤ 1 := by
  induction U using Finset.induction_on generalizing i with
  | empty => simp [sliceSum,signBit]; split <;> norm_num
  | @insert a U ha ih =>
    rw [slice_step u U a ha]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos hp,abs_of_pos hq,
      show |signBit (u a)| = 1 by unfold signBit; split <;> norm_num,one_mul]
    nlinarith [ih i,ih (i+1)]

theorem paired_slice (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1)
    (u : Word X) (U : Finset X) (w i : ℕ)
    (h₁ : m ≤ (U.filter fun x => u x = 1).card)
    (h₀ : m ≤ (U.filter fun x => u x = 0).card) :
    |sliceSum p q u U w i| ≤ (q^2+p^2)^m := by
  induction m generalizing U i with
  | zero => simpa using slice_trivial hp hq hs u U w i
  | succ m ih =>
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (U.filter fun x => u x = 1).card)
    obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < (U.filter fun x => u x = 0).card)
    obtain ⟨ha,ea⟩ := mem_filter.mp ha
    obtain ⟨hb,eb⟩ := mem_filter.mp hb
    have ne : b ≠ a := by rintro rfl; simp_all
    let T := (U.erase a).erase b
    have an : a ∉ T := by simp [T]
    have bn : b ∉ T := by simp [T]
    have et : U = insert a (insert b T) := by
      unfold T
      rw [insert_erase (mem_erase.mpr ⟨ne,hb⟩),insert_erase ha]
    have h₁' : m ≤ (T.filter fun x => u x = 1).card := by
      rw [et] at h₁
      simp [filter_insert,ea,eb,an] at h₁
      omega
    have h₀' : m ≤ (T.filter fun x => u x = 0).card := by
      rw [et] at h₀
      simp [filter_insert,ea,eb,bn] at h₀
      omega
    have eq : sliceSum p q u U w i =
        q^2*sliceSum p q u T w i - p^2*sliceSum p q u T w (i+2) := by
      rw [et,slice_step _ _ _ (by simp [an,ne.symm]),slice_step u T b bn,
        slice_step u T b bn,ea,eb]
      simp [signBit]
      ring
    rw [eq,pow_succ' (q^2+p^2)]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg q),abs_of_nonneg (sq_nonneg p),add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _ h₁' h₀') (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (ih _ _ h₁' h₀') (sq_nonneg _))

theorem slice_decay [Fintype X] (u : Word X) (hN : Fintype.card X = 8*m)
    (h₁ : m ≤ (ones u).card) (h₀ : m + (ones u).card ≤ Fintype.card X)
    {b : ℕ} (hb : 8*b ≤ w) (hb' : 8*b+w ≤ Fintype.card X) (hp : 0 < b) :
    |∑ t ∈ (univ : Finset X).powersetCard w, signBit (∑ x ∈ t, u x)| ≤
      (Fintype.card X + 1 : ℝ) * (Fintype.card X).choose w * Real.exp (-(b:ℝ)) := by
  let N := Fintype.card X
  let p := (w:ℝ) / N
  let q := 1-p
  have hn : 0 < N := by unfold N; omega
  have hw : w < N := by unfold N; omega
  have hp' : 0 < p := by
    have : 0 < w := by omega
    unfold p; positivity
  have hq : 0 < q := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast hw))
  have hs : p+q = 1 := by unfold q; ring
  have he : N*p = w := by unfold p; field_simp
  have hz : (univ.filter fun x => u x = 0) = (ones u)ᶜ := by
    ext x
    simp [ones]
    rcases bit (u x) with h|h <;> simp [h]
  have h := paired_slice hp' hq hs u univ w 0 h₁ (by rw [hz,card_compl]; omega)
  have eq : sliceSum p q u univ w 0 =
      (∑ t ∈ (univ : Finset X).powersetCard w, signBit (∑ x ∈ t, u x))*p^w*q^(N-w) := by
    unfold sliceSum
    simp only [Nat.add_zero,← sum_filter,← powersetCard_eq_filter,sum_mul]
    exact sum_congr rfl fun t ht => by rw [(mem_powersetCard.mp ht).2,card_univ]
  rw [eq,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < p^w),
    abs_of_pos (by positivity : 0 < q^(N-w))] at h
  have h' := h.trans (decay hp' hq hs hN he hb hb')
  have hmode := binomial_mode hp' hq hs hw he
  apply le_of_mul_le_mul_right _ (by positivity : 0 < p^w*q^(N-w))
  rw [← mul_assoc]
  apply h'.trans
  convert mul_le_mul_of_nonneg_left hmode (Real.exp_pos (-(b:ℝ))).le using 1 <;> ring

end RhoFloor.Track87
