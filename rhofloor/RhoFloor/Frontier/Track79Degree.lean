module

public import RhoFloor.Frontier.Track79Origin

@[expose] public section
namespace RhoFloor.Track79
noncomputable section
open Track58 Track70 Finset

section Degree
variable {I J : Type} [DecidableEq I] [Fintype I]

def mprod (L : List I) (p : Word I) := (L.map p).prod
def Vanish (S : Finset (Word I)) (d : ℕ) :=
  ∀ L : List I, L.length < d → ∑ p ∈ S, mprod L p = 0

omit [Fintype I] in
theorem mprod_eq (L : List I) (p : Word I) :
    mprod L p = ∏ i ∈ L.toFinset, p i := by
  induction L with
  | nil => simp [mprod]
  | cons a l ih =>
    rw [show mprod (a::l) p = p a*mprod l p by simp [mprod],ih,List.toFinset_cons]
    by_cases ha : a ∈ l.toFinset
    · rw [insert_eq_of_mem ha,← mul_prod_erase _ _ ha,← mul_assoc,bit_sq]
    · rw [prod_insert ha]

omit [DecidableEq I] [Fintype I] in
theorem mprod_list (H : Finset I) (p : Word I) :
    mprod H.toList p = ∏ i ∈ H, p i := by
  classical
  simp [mprod_eq]

/-- The Möbius coefficient at the monomial supported on the complement of H. -/
def coef (S : Finset (Word I)) (H : Finset I) : Bit :=
  ∑ p ∈ S, ∏ i ∈ H, (1+p i)

def anfDegree (S : Finset (Word I)) :=
  (univ.filter fun H => coef S H ≠ 0).sup (fun H => Fintype.card I - H.card)

omit [DecidableEq I] [Fintype I] in
theorem coef_complement (S : Finset (Word I)) (H : Finset I) :
    coef S H = ∑ T ∈ H.powerset, ∑ p ∈ S, ∏ i ∈ T, p i := by
  simp only [coef,prod_one_add]
  rw [sum_comm]

omit [DecidableEq I] [Fintype I] in
theorem coef_inverse (S : Finset (Word I)) (H : Finset I) :
    ∑ p ∈ S, ∏ i ∈ H, p i = ∑ T ∈ H.powerset, coef S T := by
  unfold coef
  rw [sum_comm]
  simp only [← prod_one_add,← add_assoc,twice,zero_add]

omit [DecidableEq I] in
theorem anf_upper {S : Finset (Word I)} {d : ℕ} (h : Vanish S d) :
    anfDegree S ≤ Fintype.card I - d := by
  apply Finset.sup_le
  intro H hH
  refine Nat.sub_le_sub_left ?_ _
  by_contra! hn
  apply (mem_filter.mp hH).2
  rw [coef_complement]
  exact sum_eq_zero fun T ht => by
    simpa only [mprod_list] using h T.toList (by
      rw [length_toList]; exact (card_le_card (mem_powerset.mp ht)).trans_lt hn)

theorem anf_vanish {S : Finset (Word I)} : Vanish S (Fintype.card I - anfDegree S) := by
  intro L hl
  simp only [mprod_eq]
  rw [coef_inverse]
  apply sum_eq_zero
  intro T ht
  by_contra hn
  have hh : Fintype.card I - T.card ≤ anfDegree S :=
    le_sup (f := fun T : Finset I => Fintype.card I - T.card) (mem_filter.mpr ⟨mem_univ _,hn⟩)
  have h' := (card_le_card (mem_powerset.mp ht)).trans (List.toFinset_card_le (l := L))
  omega

theorem anf_lower {S : Finset (Word I)} (L : List I) (h : ∑ p ∈ S, mprod L p = 1) :
    Fintype.card I - L.length ≤ anfDegree S := by
  by_contra! hn
  exact one_ne_zero (h.symm.trans (anf_vanish L (by omega)))

theorem vanish_affine {S : Finset (Word I)} {d : ℕ} (h : Vanish S d)
    (l : List (BoolFn (Word I))) (hl : ∀ f ∈ l, f ∈ RM (Word I) 1)
    (L : List I) (hd : l.length + L.length < d) :
    ∑ p ∈ S, (l.map fun f => f p).prod * mprod L p = 0 := by
  induction l generalizing L with
  | nil => simpa using h L (by simpa using hd)
  | cons f l ih =>
    have hf := hl f (by simp)
    have ht (g) (hg : g ∈ l) := hl g (List.mem_cons_of_mem _ hg)
    have he (p : Word I) : f p = f 0 + ∑ i, (slope f hf (unitBit i)) * p i := by
      have hp : ∑ i, p i • unitBit i = p := by
        funext j; simp [unitBit,Pi.single_apply]
      have hx := slope_step hf 0 p
      conv_rhs at hx => rhs; rw [← hp,map_sum]
      simpa [mul_comm] using hx
    have eq (p : Word I) : ((f::l).map (fun g => g p)).prod * mprod L p =
        f 0 * ((l.map fun g => g p).prod * mprod L p) +
        ∑ i, slope f hf (unitBit i) * ((l.map fun g => g p).prod * mprod (i::L) p) := by
      rw [List.map_cons,List.prod_cons,he,add_mul,add_mul,sum_mul,sum_mul,mul_assoc]
      congr 1
      apply sum_congr rfl
      intro i _
      simp only [mprod,List.map_cons,List.prod_cons]; ring
    rw [List.length_cons] at hd
    simp only [eq,sum_add_distrib,← mul_sum,ih ht L (by omega),mul_zero,zero_add]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    rw [← mul_sum,ih ht _ (by simp; omega),mul_zero]

theorem vanish_map [DecidableEq J] {S : Finset (Word I)} {T : Finset (Word J)} {d : ℕ}
    (h : Vanish S d) (φ : Word I → Word J) (ha : ∀ j, (fun p => φ p j) ∈ RM (Word I) 1)
    (hb : Set.BijOn φ S T) : Vanish T d := by
  intro l hl
  have he := vanish_affine h (l.map fun j p => φ p j)
    (by intro f hf; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf; exact ha i) []
    (by simpa using hl)
  rw [← sum_bij (fun p _ => φ p) (fun p hp => hb.1 hp)
    (fun _ ha _ hb' e => hb.2.1 ha hb' e)
    (fun y hy => by obtain ⟨x,hx,e⟩ := hb.2.2 hy; exact ⟨x,hx,e⟩)
    (fun p _ => rfl : ∀ p ∈ S, mprod l (φ p) = mprod l (φ p))]
  simpa [mprod,Function.comp_def] using he

end Degree

namespace Grass
variable {J : Type} [LinearOrder J] [Fintype J] {k : ℕ}

theorem cone_vanish (hk : 0 < k) (hn : k < Fintype.card J) :
    Vanish (points J k) (Fintype.card J) := by
  intro L hl
  simp only [mprod_eq]
  by_cases h : L.toFinset.Nonempty
  · exact small_moment L.toFinset h (lt_of_le_of_lt (List.toFinset_card_le L) hl) hk hn
  · rw [not_nonempty_iff_eq_empty.mp h]
    simpa only [prod_empty] using origin_parity (J := J) hk hn.le

theorem grassmannian_upper (hk : 0 < k) (hn : k < Fintype.card J) :
    anfDegree (points J k) ≤ (Fintype.card J).choose k - Fintype.card J := by
  rw [← Fintype.card_finset_len]
  exact anf_upper (cone_vanish hk hn)

end Grass

end
end RhoFloor.Track79
