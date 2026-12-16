module

public import RhoFloor.Frontier.Track95Bucket

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88
open Finset hiding val
open scoped BigOperators

theorem binomial_bill (D p : ℕ) :
    (masks D p).card = ∑ j ∈ range (D+1), if j < p then D.choose j else 0 := by
  rw [masks,Finset.card_filter, sum_powerset_apply_card (fun i => if i < p then (1:ℕ) else 0)]
  simp [mul_ite]

theorem weighted_masks (D p : ℕ) :
    (masks D (p+1)).card * 128^D ≤ 128^p*129^D := by
  let s : Finset (Fin D) := univ
  have eq : (129:ℕ)^D = ∑ a ∈ s.powerset, 128^(D-a.card) := by
    have h := prod_add (fun _ => (1:ℕ)) (fun _ => 128) s
    simp only [prod_const,one_pow,one_mul,show s.card = D by simp [s]] at h
    refine h.trans (sum_congr rfl ?_)
    intro a ha
    rw [card_sdiff_of_subset (mem_powerset.mp ha),show s.card = D by simp [s]]
  rw [eq,mul_sum,← smul_eq_mul,← sum_const]
  refine (sum_le_sum (g := fun a : Finset (Fin D) => 128^p*128^(D-a.card)) ?_).trans
    (sum_le_sum_of_subset (filter_subset _ _))
  intro a ha
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := (mem_filter.mp ha).2; omega)

private theorem block_bound (D m : ℕ) (h : D ≤ 256*m) :
    (129:ℕ)^D ≤ 2^(3*m)*128^D := by
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℕ) < 128^(256*m-D))
  rw [mul_assoc,← pow_add,Nat.add_sub_of_le h]
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 128 ≤ 129) _)) ?_
  rw [← pow_add,Nat.add_sub_of_le h,pow_mul,pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

theorem balanced_bound (D k e : ℕ) (h : D ≤ 256*(k/128+e)) :
    (masks D (2*(k/128)+2)).card ≤ 2^(17*(k/128)+7+3*e) ∧
    128*(2*(k-k/128)) ≤ 127*(2*k)+254 ∧
    128*17 ≤ 134*128*128/1000 := by
  refine ⟨?_,by omega,by decide⟩
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℕ) < 128^D)
  refine (weighted_masks D (2*(k/128)+1)).trans ?_
  refine (Nat.mul_le_mul_left _ (block_bound D _ h)).trans_eq ?_
  rw [← mul_assoc,show (128:ℕ) = 2^7 by decide,← pow_mul,← pow_add]
  congr 2
  omega

theorem unequal_masks (D p : ℕ) : (masks D p).card ≤ (D+1)^p := by
  induction p with
  | zero => simp [masks]
  | succ p ih =>
    by_cases zero : p = 0
    · subst p
      simp [binomial_bill]
    let f : Finset (Fin D) × Option (Fin D) → Finset (Fin D) :=
      fun x => x.2.elim x.1 (fun i => insert i x.1)
    have sub : masks D (p+1) ⊆ ((masks D p) ×ˢ univ).image f := by
      intro s hs
      have lt := (mem_filter.mp hs).2
      rcases eq_empty_or_nonempty s with rfl|⟨i,hi⟩
      · exact mem_image.mpr ⟨(∅,none),by simp [masks,Nat.pos_of_ne_zero zero],rfl⟩
      exact mem_image.mpr ⟨(s.erase i,some i),by
        simp [masks,card_erase_of_mem hi]; omega,by simp [f,hi]⟩
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    rw [card_product,card_univ,Fintype.card_option,Fintype.card_fin,pow_succ]
    exact Nat.mul_le_mul_right _ ih

theorem unequal_bound (D k q : ℕ) (h : D+1 ≤ 2^q) :
    let b := k/(64*q)
    (masks D (2*b+2)).card ≤ 2^(k/32+2*q) ∧ 64*q*b ≤ k := by
  intro b
  have hb : 64*q*b ≤ k := Nat.mul_div_le _ _
  refine ⟨(unequal_masks ..).trans ((Nat.pow_le_pow_left h _).trans ?_),hb⟩
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [mul_add,mul_comm q 2,← mul_assoc,mul_comm q 2]; nlinarith [Nat.mod_add_div k 32,
    Nat.mod_lt k (by decide : 0 < 32)]

theorem rectangle_slack (q k b ℓ d : ℕ) (hk : 64*q ≤ k) (hb : 64*b ≤ k)
    (hd : 2*d ≤ k) (hℓ : k-d ≤ ℓ) (hp : 0 < k) :
    1000*(k/32+2*q) < 172*(ℓ-b) ∧ ℓ+k/32+3*q < 2*(ℓ-b) := by omega

end RhoFloor.Track95
