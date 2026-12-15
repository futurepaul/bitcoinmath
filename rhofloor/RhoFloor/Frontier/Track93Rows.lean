module

public import RhoFloor.Frontier.Track93Matching
public import Mathlib.Data.Finset.Interval

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

variable {n r d k a : ℕ} {X H S : Finset (Cube n)}

def support (x : Cube n) : Finset (Fin n) := univ.filter (fun i => x i = 1)

theorem support_injective : Function.Injective (support (n := n)) := by
  intro x y e
  ext i
  have t : x i = 1 ↔ y i = 1 := by
    simpa [support] using (show i ∈ support x ↔ i ∈ support y by rw [e])
  rcases bit (x i) with h|h <;> rcases bit (y i) with g|g <;> simp_all

theorem mono_value (J : Finset (Fin n)) (w : Cube n) :
    mon (coords id) J w = if J ⊆ support w then 1 else 0 := by
  rw [mon_apply]
  split
  next h => exact prod_eq_one (fun i hi => (mem_filter.mp (h hi)).2)
  next h =>
    obtain ⟨i,hi,he⟩ := not_subset.mp h
    exact prod_eq_zero hi ((bit (w i)).resolve_right fun t => he (mem_filter.mpr ⟨mem_univ _,t⟩))

def dual (a : ℕ) (x : Cube n) : Word (Cube n) :=
  ∑ J ∈ univ.filter (fun J : Finset (Fin n) => support x ⊆ J ∧ J.card ≤ a), mon (coords id) J

theorem dual_degree (x : Cube n) : dual a x ∈ Poly n a :=
  sum_mem fun _ h => mon_mem _ (mem_filter.mp h).2.2

theorem dual_value (x w : Cube n) (hw : (support w).card ≤ a) :
    dual a x w = if x = w then 1 else 0 := by
  simp only [dual,Finset.sum_apply]
  simp_rw [mono_value,← sum_filter]
  have eq : (univ.filter (fun J : Finset (Fin n) => support x ⊆ J ∧ J.card ≤ a)).filter
      (fun J => J ⊆ support w) = Icc (support x) (support w) := by
    ext J
    simp only [mem_filter,mem_univ,true_and,mem_Icc]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(card_le_card h.2).trans hw⟩,h.2⟩⟩
  rw [eq]
  split
  next e => simp [e]
  next e =>
    by_cases h : support x ⊆ support w
    · have lt := card_lt_card (show support x ⊂ support w from
        ⟨h,fun g => e (support_injective (Subset.antisymm h g))⟩)
      rw [sum_const,card_Icc_finset h,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
        show (2 : B) = 0 by decide,zero_pow (by omega),zero_mul]
    exact sum_eq_zero (fun _ hj => (h ((mem_Icc.mp hj).1.trans (mem_Icc.mp hj).2)).elim)

/-- Index the test bits backwards, so the first one has the largest label. -/
def score {l : ℕ} (Q : Fin l → Word (Cube n)) (w : Cube n) :=
  univ.sup fun i => if Q i w = 1 then i.val+1 else 0

theorem first_one {l : ℕ} (Q : Fin l → Word (Cube n)) (hq : ∀ i, Q i ∈ Poly n d)
    (x : Cube n) : ∃ f ∈ Poly n d, f x = 1 ∧ ∀ w, f w = 1 → score Q x ≤ score Q w := by
  by_cases hz : score Q x = 0
  · exact ⟨1,by simpa using pow_up (aff_one (coords (id : Cube n → Cube n))) (Nat.zero_le d),rfl,by simp [hz]⟩
  have ne : (univ : Finset (Fin l)).Nonempty := by
    by_contra he
    exact hz (by simp [score,not_nonempty_iff_eq_empty.mp he])
  obtain ⟨i,hi,ei⟩ := exists_mem_eq_sup _ ne (fun i => if Q i x = 1 then i.val+1 else 0)
  have hit : Q i x = 1 := by by_contra h; exact hz (ei.trans (ite_eq_right h))
  refine ⟨Q i,hq i,hit,fun w hw => ?_⟩
  unfold score
  rw [ei,ite_eq_left hit]
  exact le_trans (ite_eq_left hw).symm.le (le_sup (f := fun j => if Q j w = 1 then j.val+1 else 0) hi)

theorem block_product {l m : ℕ} (Q : Fin m → Fin l → Word (Cube n))
    (hq : ∀ i j, Q i j ∈ Poly n d) (x : Cube n) :
    ∃ q ∈ Poly n (d*m), q x = 1 ∧ ∀ w, q w = 1 →
      ∑ i, score (Q i) x ≤ ∑ i, score (Q i) w := by
  choose f hf hx hw using fun i => first_one (Q i) (hq i) x
  refine ⟨∏ i, f i,?_,by simp [hx],?_⟩
  · suffices ∀ t : Finset (Fin m), (∏ i ∈ t, f i) ∈ Poly n (d*t.card) by
      simpa using this univ
    intro t
    induction t using Finset.induction_on with
    | empty => simp [Poly]
    | @insert i t hi ih =>
      rw [prod_insert hi,card_insert_of_notMem hi,Nat.mul_succ,Nat.add_comm,Poly,pow_add]
      exact mul_mem_mul (hf i) ih
  intro w he
  apply sum_le_sum
  intro i hi
  apply hw
  simp at he
  exact he i

def Interpolates (X H : Finset (Cube n)) (r : ℕ) : Prop :=
  ∀ u : Word (Cube n), ∃ f ∈ Poly n r, (∀ y ∈ H, f y = 0) ∧ ∀ x ∈ X, f x = u x

theorem tagless (wt : ∀ x ∈ X, (support x).card ≤ a)
    (sep : ∀ x ∈ X, ∃ q ∈ Poly n d, q x = 1 ∧ ∀ y ∈ H, q y = 0)
    (budget : d+a ≤ r) :
    Interpolates X H r ∧ ∃ F ∈ Poly n r, (∀ y ∈ H, F y = 0) ∧ (∀ x ∈ X, F x = 1) ∧
      ∀ x ∈ X, ∃ E ∈ Poly n r, (∀ y ∈ H, E y = 0) ∧
        (∀ w, (support w).card ≤ a → E w = if x = w then 1 else 0) ∧
        (∀ w ∈ X, (F + E) w = if x = w then 0 else 1) ∧
        ∃ f ∈ Poly n r, f x = 1 ∧ (∀ y ∈ H, f y = 0) ∧ ∀ w, f w = 1 → support x ⊆ support w := by
  choose! q hq hx hy using sep
  let E (x : Cube n) := q x * dual a x
  have deg (x) (h : x ∈ X) (f) (hf : f ∈ Poly n a) : q x * f ∈ Poly n r := by
    apply pow_up (aff_one _) budget
    rw [pow_add]; exact mul_mem_mul (hq x h) hf
  have ev (x) (h : x ∈ X) (w) (hw : (support w).card ≤ a) :
      E x w = if x = w then 1 else 0 := by
    simp only [E,Pi.mul_apply,dual_value _ _ hw]; split <;> simp_all only [mul_one,mul_zero]
  have interp : Interpolates X H r := by
    intro u
    refine ⟨∑ x ∈ X, u x • E x, sum_mem fun x h =>
      smul_mem _ _ (deg _ h _ (dual_degree _)),?_,?_⟩
    · intro y h
      simp only [Finset.sum_apply]; exact sum_eq_zero fun x he => by simp [E,hy x he y h]
    intro w hw
    simp only [Finset.sum_apply]
    rw [sum_eq_single_of_mem w hw]
    · simp [ev _ hw w (wt _ hw)]
    intro x he ne
    simp [ev x he w (wt _ hw),ne]
  obtain ⟨F,mF,zF,oF⟩ := interp 1
  refine ⟨interp,F,mF,zF,oF,fun x h => ⟨E x,deg _ h _ (dual_degree _),
    fun y he => by simp [E,hy x h y he],ev x h,?_,?_⟩⟩
  · intro w hw
    rw [Pi.add_apply,oF w hw,ev x h w (wt w hw)]
    split <;> simp
  refine ⟨_,deg x h _ (mon_mem _ (wt x h)),by rw [Pi.mul_apply,mono_value,ite_eq_left (Subset.refl _),hx x h,one_mul],
    fun y he => by simp [hy x h y he],?_⟩
  intro w e
  by_contra ne
  rw [Pi.mul_apply,mono_value,ite_eq_right ne,mul_zero] at e
  exact zero_ne_one e

theorem dense_overlap {x y : Cube n} (hx : x ∈ X) (hy : y ∈ X) (ne : x ≠ y) :
    ((X.erase x).erase y).card = X.card - 2 := by
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hy⟩),card_erase_of_mem hx]; omega

theorem four_conditions (hs : S ⊆ X) (hd : Disjoint X H) (hn : 2 ≤ H.card)
    (hc : H.card ≤ S.card + 1) (hb : (X \ S).Nonempty)
    (global : ∀ w U, Flat n (k+1) w U → ∃ y ∈ H, y ∈ U)
    (center : ∀ w ∈ S, ∀ U, Flat n (k+1) w U → ∃ b ∈ X \ S, b ∈ U)
    (ip : Interpolates X H r) (gap : r+k+1 < n) :
    ∃ P : Equiv.Perm (Cube n), Equiv.Perm.sign P = 1 ∧ Detects P r k ∧
      2*n+k-r-2 ≤ Tclean P := by
  obtain ⟨P,ev,prop,fix⟩ := even_matching _ _ _ hs hd hn hc hb
  have det : Detects P r k := by
    intro h cheap zero
    have edges (x) (hx : x ∈ X) : h x = h (P x) := by
      obtain ⟨f,hf,hz,he⟩ := ip (Pi.single x 1)
      have z := zero _ hf
      rw [no_returns fix hf (cheap_degree cheap) gap hz,sum_eq_single_of_mem x hx] at z
      · simp [he x hx] at z
        exact add_right_cancel (z.trans (twice (h (P x))).symm)
      intro y hy ne
      simp [he y hy,Pi.single_eq_of_ne ne]
    obtain ⟨c,common⟩ := prop h edges fun w hw => by
      obtain ⟨U,hu,he⟩ := cheap_flat cheap w
      obtain ⟨b,mb,bU⟩ := center w hw _ hu
      exact ⟨b,mb,(he b bU).symm⟩
    have all (w) : h w = c := by
      obtain ⟨U,hu,he⟩ := cheap_flat cheap w
      obtain ⟨y,hy,yU⟩ := global _ _ hu
      exact (he y yU).symm.trans (common _ (mem_union_right _ hy))
    exact fun x y => (all x).trans (all y).symm
  exact ⟨P,ev,det,detector_price (by omega) det⟩

end RhoFloor.Track93
