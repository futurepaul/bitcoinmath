module

public import RhoFloor.Frontier.Track89Boolean

@[expose] public section
namespace RhoFloor.Track89
open Finset Matrix MvPolynomial
open scoped Matrix
noncomputable section
variable {m n r : ℕ} {s : ℤ}

def bitRow (Y : Matrix (Fin m) (Fin n) Bit) (i : Label m n) (S : Mono m n r) :=
  (∑ k : Fin r, point S (.inl (i.1,k)) * point S (.inr (k,i.2))) + Y i.1 i.2

def transformed (p : Chain m n r) : Chain m n r := fun e => coefficient (p e)

/-- The mark offset supplies the diagonal Boolean syzygy. -/
def bd (Y : Matrix (Fin m) (Fin n) Bit) (p : Chain m n r) : Chain m n r :=
  fun e S => ∑ i, (bitRow Y i S + (e i : Bit)) * p (e+mark i) S

variable (Y : Matrix (Fin m) (Fin n) Bit) (p q : Chain m n r)

theorem bd_add : bd Y (p+q) = bd Y p + bd Y q := by
  funext e S
  simp [bd,mul_add,sum_add_distrib]

theorem bd_square : bd Y (bd Y p) = 0 := by
  funext e S
  simp only [bd,Finset.mul_sum,Pi.zero_apply]
  rw [← Fintype.sum_prod_type']
  apply sum_involution (fun a _ => a.swap)
  · rintro ⟨i,j⟩ _
    by_cases he : i = j
    · subst j
      exact CharTwo.add_self_eq_zero _
    simp only [Prod.swap_prod_mk,Pi.add_apply,mark,Pi.single_eq_of_ne he,
      Pi.single_eq_of_ne (Ne.symm he),add_zero]
    rw [add_right_comm e,mul_left_comm,CharTwo.add_self_eq_zero]
  · rintro ⟨i,j⟩ _ hn he
    obtain rfl : i = j := (Prod.mk.inj he).1.symm
    apply hn
    have hz (a : Bit) : a*(a+1) = 0 := by revert a; decide
    simp only [Pi.add_apply,mark,Pi.single_eq_same,Nat.cast_add,Nat.cast_one,
      ← add_assoc,← mul_assoc,hz,zero_mul]
  · intro a _
    exact Prod.swap_swap _
  exact fun _ _ => mem_univ _

private theorem pair_symbol (i : Label m n) (k : Fin r) (f : Mono m n r → Bit)
    (h : ∀ S, s < S.card → coefficient f S = 0)
    (S : Mono m n r) (hs : s+1 < S.card) :
    coefficient (fun T => (point T (.inl (i.1,k)) * point T (.inr (k,i.2))) * f T) S =
      if atomPair i k ⊆ S then coefficient f (S \ atomPair i k) else 0 := by
  have h₀ := h S (by omega)
  have he (x) : coefficient f (S.erase x) = 0 := by
    apply h
    by_cases hx : x ∈ S
    · rw [card_erase_of_mem hx]; omega
    rw [erase_eq_of_notMem hx]; omega
  simp only [mul_assoc,coeff_bit]
  simp only [atomPair,insert_subset_iff,singleton_subset_iff,mem_erase,
    sdiff_insert,sdiff_singleton_eq_erase]
  simp only [h₀,he,zero_add,ite_self,Finset.erase_right_comm]
  split_ifs <;> grind

theorem transform_add : transformed (p+q) = transformed p + transformed q := by
  funext e S
  exact coeff_add _ _ _


theorem principal_symbol (hp : low s (transformed p)) (e S) (hs : s+1 < S.card) :
    transformed (bd Y p) e S = diff univ (transformed p) e S := by
  rw [d_apply]
  unfold transformed bd
  rw [coeff_sum]
  refine sum_congr rfl fun i _ => ?_
  have ht : coefficient (fun T => (Y i.1 i.2 + (e i : Bit)) * p (e+mark i) T) S = 0 := by
    unfold coefficient
    rw [← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (hp _ S (by omega))
  simp only [bitRow,add_assoc,add_mul (∑ _k : Fin r, _),Finset.sum_mul]
  rw [show (fun T => (∑ k : Fin r,
        point T (.inl (i.1,k)) * point T (.inr (k,i.2)) * p (e+mark i) T) +
        (Y i.1 i.2 + (e i : Bit)) * p (e+mark i) T) = _ + _ from
      (rfl : _ = (fun T => ∑ k : Fin r,
        point T (.inl (i.1,k)) * point T (.inr (k,i.2)) * p (e+mark i) T) +
        (fun T => (Y i.1 i.2 + (e i : Bit)) * p (e+mark i) T)),
      coeff_add,ht,add_zero,coeff_sum]
  exact sum_congr rfl fun k _ => pair_symbol i k _ (hp _) S hs

theorem bd_low (hp : low s (transformed p)) : low (s+2) (transformed (bd Y p)) := by
  intro e S hs
  rw [principal_symbol Y p hp e S (by omega)]
  exact d_low univ hp e S hs

def leading (s : ℤ) (p : Chain m n r) : Chain m n r :=
  fun e S => if S.card = s then p e S else 0

theorem leading_cycle (hp : low s (transformed p)) (hb : low (s+1) (transformed (bd Y p))) :
    localZero univ (diff univ (leading s (transformed p))) := by
  intro e S _
  by_cases he : (S.card : ℤ) = s+2
  · have h := hb e S (by omega)
    rw [principal_symbol Y p hp e S (by omega)] at h
    refine Eq.trans ?_ h
    rw [d_apply,d_apply]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    split
    · rename_i hsub
      have ht := card_sdiff_add_card_eq_card hsub
      rw [atom_card] at ht
      unfold leading
      rw [ite_eq_left (by omega : ((S \ atomPair i k).card : ℤ) = s)]
    rfl
  rw [d_apply]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro k _
  split
  · rename_i hsub
    have ht := card_sdiff_add_card_eq_card hsub
    rw [atom_card] at ht
    unfold leading
    rw [ite_eq_right (by omega : ((S \ atomPair i k).card : ℤ) ≠ s)]
  rfl

theorem filtered_drop (hs : s < r) (hp : low s (transformed p))
    (hb : low (s+1) (transformed (bd Y p))) :
    ∃ q, bd Y q = bd Y p ∧ low (s-1) (transformed q) := by
  have hl : low s (leading s (transformed p)) := by
    intro e S h
    simp [leading,hp e S h]
  obtain ⟨v,hv,hz⟩ := square_zero_exact m n univ univ s _
    (by simpa using hs) hl (leading_cycle Y p hp hb)
  choose w hw using fun e => coeff_surj (v e)
  have he : transformed w = v := funext hw
  have hw' : low (s-2) (transformed w) := he.symm ▸ hv
  let u := p + bd Y w
  let q : Chain m n r := fun e S => if e = 0 then 0 else u e S
  refine ⟨q,?_,?_⟩
  · have h : bd Y q = bd Y u := by
      funext e S
      unfold bd
      apply sum_congr rfl
      intro i _
      have hn : e + mark i ≠ 0 := by
        intro eq
        have := congrFun eq i
        simp [mark] at this
      simp [q,hn]
    rw [h]
    unfold u
    rw [bd_add,bd_square,add_zero]
  intro e S hS
  by_cases hn : e = 0
  · simp [transformed,coefficient,q,hn]
  have hwt : weightJ univ e ≠ 0 := by
    intro h0
    apply hn
    funext i
    exact (sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (e j))).mp h0 i (mem_univ _)
  obtain ⟨i,hi,t,rfl⟩ := weight_exists hwt
  have hq : transformed q (t+mark i) S = transformed u (t+mark i) S := by
    simp [transformed,coefficient,q,hn]
  rw [hq]
  unfold u
  rw [transform_add,Pi.add_apply,Pi.add_apply]
  by_cases ht : s < S.card
  · have hd := bd_low Y w hw'
    rw [hp _ _ ht,hd _ _ (by omega),add_zero]
  rw [principal_symbol Y w hw' _ _ (by omega),he]
  have hh := hz i hi t S (fun _ _ => mem_univ _)
  simpa only [shift,Pi.add_apply,leading,show (S.card:ℤ) = s by omega,ite_true] using hh
