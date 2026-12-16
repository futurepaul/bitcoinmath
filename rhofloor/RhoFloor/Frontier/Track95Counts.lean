module

public import RhoFloor.Frontier.Track88Masks
public import RhoFloor.Frontier.Track88Transfer

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88
open Finset hiding val
open scoped BigOperators

open scoped Classical

variable {n p k h t : ℕ}

def gateHits (U : Directions n p) : Finset (Cube n × Cube n) :=
  let s := univ.filter fun x => x ∈ U.val
  (s ×ˢ univ) ∪ (univ ×ˢ s)

def coverEvent (U : Directions n p) (s : Finset (Fin h)) :=
  Fintype.piFinset fun i : Fin h => if i ∈ s then gateHits U else univ

theorem cover_event (U : Directions n p) (s : Finset (Fin h)) (x : Fin h → Cube n × Cube n) :
    x ∈ coverEvent U s ↔ ∀ i ∈ s, (x i).1 ∈ U.val ∨ (x i).2 ∈ U.val := by
  rw [coverEvent,Fintype.mem_piFinset]
  constructor
  · intro e i hi
    simpa [hi,gateHits] using e i
  intro e i
  by_cases hi : i ∈ s
  · simpa [hi,gateHits] using e i hi
  simp [hi]

theorem fixed_cover (U : Directions n p) (s : Finset (Fin h)) :
    (coverEvent U s).card ≤ (2*2^p*2^n)^s.card * (2^n*2^n)^(h-s.card) := by
  have hu : (univ.filter fun x => x ∈ U.val).card = 2^p := by
    let := Fintype.ofFinite U.val
    rw [← Fintype.card_subtype,Module.card_eq_pow_finrank (K := F),U.property,
      show Fintype.card F = 2 by decide]
  have e : (gateHits U).card ≤ 2*2^p*2^n := by
    refine (card_union_le ..).trans_eq ?_
    rw [card_product,card_product,hu,card_univ,cube_size]
    ring
  rw [coverEvent,Fintype.card_piFinset]
  simp_rw [apply_ite Finset.card,card_univ,Fintype.card_prod,cube_size]
  rw [prod_ite,prod_const,prod_const,show univ.filter (fun i => i ∈ s) = s by ext; simp,
    show univ.filter (fun i => i ∉ s) = univ \ s by ext; simp,
    card_sdiff_of_subset (subset_univ s),card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left e _)

theorem all_cuts (hp : p+k = n) (h t : ℕ) :
    let _ := Fintype.ofFinite (Directions n p)
    let covered := univ.biUnion fun U : Directions n p =>
      ((univ : Finset (Fin h)).powersetCard (p+t)).biUnion (coverEvent U)
    covered.card ≤ 4*2^(p*k)*h.choose (p+t)*
      ((2*2^p*2^n)^(p+t)*(2^n*2^n)^(h-(p+t))) := by
  intro inst covered
  let bill := (2*2^p*2^n)^(p+t)*(2^n*2^n)^(h-(p+t))
  have point (U : Directions n p) :
      (((univ : Finset (Fin h)).powersetCard (p+t)).biUnion (coverEvent U)).card ≤
      h.choose (p+t)*bill := by
    refine card_biUnion_le.trans ?_
    have e (s : Finset (Fin h)) (hs : s ∈ univ.powersetCard (p+t)) :
        (coverEvent U s).card ≤ bill := by
      simpa only [(mem_powersetCard.mp hs).2] using fixed_cover U s
    simpa [card_powersetCard] using sum_le_sum e
  have dirs : Fintype.card (Directions n p) ≤ 4*2^(p*k) := by
    rw [← Nat.card_eq_fintype_card]
    simpa only [show n-p = k by omega] using direction_bound (d := p) (n := n) (by omega)
  refine card_biUnion_le.trans ((sum_le_sum fun U _ => point U).trans ?_)
  rw [sum_const,card_univ,smul_eq_mul,mul_assoc (4*2^(p*k))]
  exact Nat.mul_le_mul_right _ dirs

theorem mixed_count (U : Directions n p) (V : Directions n k) (x : Fin h → Cube n × Cube n)
    (u v : ℕ)
    (hu : (univ.filter fun i => x i ∈ gateHits U).card ≤ u)
    (hv : (univ.filter fun i => x i ∈ gateHits V).card ≤ v) :
    h-(u+v) ≤ (univ.filter fun i => x i ∉ gateHits U ∧ x i ∉ gateHits V).card := by
  let a := univ.filter fun i => x i ∈ gateHits U
  let b := univ.filter fun i => x i ∈ gateHits V
  rw [show univ.filter (fun i => x i ∉ gateHits U ∧ x i ∉ gateHits V) =
    univ \ (a ∪ b) by ext; simp [a,b],card_sdiff_of_subset (subset_univ _),card_univ,
    Fintype.card_fin]
  exact Nat.sub_le_sub_left ((card_union_le ..).trans (Nat.add_le_add hu hv)) _

end RhoFloor.Track95
