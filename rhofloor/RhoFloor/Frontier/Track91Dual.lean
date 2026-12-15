module
public import RhoFloor.Frontier.Track91Spatial

@[expose] public section
noncomputable section
namespace RhoFloor.Track91
open RhoFloor.Frontier.Track52 Finset

variable {k s : ℕ}

private theorem square_sum {X : Type} (a : X → F4) (r : Finset X) :
    (∑ i ∈ r, a i)^2 = ∑ i ∈ r, a i ^ 2 := by
  classical
  induction r using Finset.induction_on with
  | empty => simp
  | insert i r hi ih =>
    rw [sum_insert hi,sum_insert hi,← ih]
    exact (show ∀ x y : F4, (x+y)^2 = x^2+y^2 by
      rintro ⟨a,b⟩ ⟨c,d⟩; revert a b c d; decide +kernel) _ _

private theorem wave_square (f x : Site k) : wave 1 (-f) x ^ 2 = wave 1 f x := by
  have h (g y : V3 k) : phase 1 (-g) y ^ 2 = phase 1 g y := by
    rw [phase,phase,neg_dotProduct,one_mul,one_mul]
    exact (show ∀ t : ZMod 3, f4OmegaPow (-t)^2 = f4OmegaPow t by decide +kernel) _
  rw [wave,wave,mul_pow]
  exact congrArg₂ (· * ·) (h _ _) (h _ _)

def plane (t : Bool) (d : Image k) (p : Site k) := embed (unpack d (t,p))

theorem plane_spectrum (t : Bool) (d : Image k) (f : Site k) :
    spec 1 (plane t d) f = (if t then 1 else f4Omega^2) * spec 1 d f +
      (if t then 1 else f4Omega) * spec 1 d (-f)^2 := by
  have hh (x) : plane t d x = (if t then 1 else f4Omega^2) * d x +
      (if t then 1 else f4Omega) * (d x)^2 := by
    unfold plane unpack
    generalize d x = a
    rcases a with ⟨a,b⟩
    exact (show ∀ (t : Bool) (a b : ZMod 2), embed (if t then b else a) =
      (if t then 1 else f4Omega^2)*(⟨a,b⟩ : F4) + (if t then 1 else f4Omega)*(⟨a,b⟩ : F4)^2
        by decide +kernel) _ _ _
  unfold spec
  rw [square_sum,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [hh,mul_pow,wave_square,mul_add]
  ac_rfl

theorem axes (t : Bool) (d : Image k) (f : V3 k) :
    halfFT (rows (unpack d) t) f = spec 1 (plane t d) (f,0) ∧
    halfFT (cols (unpack d) t) f = spec 1 (plane t d) (0,f) := by
  have hz (x : V3 k) : phase 1 0 x = 1 := by rw [phase,zero_dotProduct,mul_zero]; rfl
  constructor
  · simp only [spec,Fintype.sum_prod_type,wave,hz,mul_one,plane,halfFT,rows,map_sum,Finset.mul_sum]
  simp only [spec,Fintype.sum_prod_type,wave,hz,one_mul,plane,halfFT,cols,map_sum,Finset.mul_sum]
  rw [sum_comm]

theorem spectral_sparsity (b : Image k) (hb : (nz b).card ≤ s) :
    (nz (S (unpack (spec (-1) b)))).card ≤ 4*s^2 ∧
    (nz (S (unpack (spec (-1) b)))).card ≤ 8*s^2 := by
  let d := spec (-1) b
  let U := nz b ∪ (nz b).image Neg.neg
  have hu : U.card ≤ 2*s := by
    rw [two_mul]
    exact (card_union_le ..).trans (Nat.add_le_add hb (card_image_le.trans hb))
  have h (t) (f : Site k) (hf : spec 1 (plane t d) f ≠ 0) : f ∈ U := by
    by_contra hn
    have h₁ : b f = 0 := by
      by_contra ne; exact hn (mem_union_left _ (in_nz.mpr ne))
    have h₂ : b (-f) = 0 := by
      by_contra ne; exact hn (mem_union_right _ (mem_image.mpr ⟨_,in_nz.mpr ne,neg_neg f⟩))
    rw [plane_spectrum,show spec 1 d = b from spec_inverse one_ne_zero b,h₁,h₂] at hf
    simp at hf
  have hs : nz (S (unpack d)) ⊆ U.image Prod.fst ×ˢ U.image Prod.snd := by
    rintro ⟨f,g⟩ ha
    have hh := in_nz.mp ha
    rw [S,half_product] at hh
    obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero hh
    have hw := right_ne_zero_of_mul ht
    rw [(axes t d f).1,(axes t d g).2] at hw
    exact mem_product.mpr ⟨mem_image.mpr ⟨_,h _ _ (left_ne_zero_of_mul hw),rfl⟩,
      mem_image.mpr ⟨_,h _ _ (right_ne_zero_of_mul hw),rfl⟩⟩
  have he := card_le_card hs
  rw [card_product] at he
  have hl := he.trans (Nat.mul_le_mul (card_image_le.trans hu) (card_image_le.trans hu))
  rw [show 2*s*(2*s) = 4*s^2 by ring] at hl
  exact ⟨hl,hl.trans (Nat.mul_le_mul_right _ (by decide))⟩

def tests (k s : ℕ) (c : V3 k) :=
  univ.filter fun f : V3 k => (nz (f-c)).card ≤ Nat.log 2 (s+s)

private theorem modulate {e : ZMod 3} (a : V3 k → F4) (c f : V3 k) :
    dft e (fun x => phase e c x * a x) f = dft e a (f+c) := by
  simp only [dft,phase_add,mul_assoc]

theorem translated_unique {e : ZMod 3} (he : e ≠ 0) (c : V3 k)
    {a b : V3 k → F4} (ha : (nz a).card ≤ s) (hb : (nz b).card ≤ s)
    (h : ∀ f ∈ tests k s c, dft e a f = dft e b f) : a = b := by
  let w := fun x => phase e c x * (a-b) x
  have hs : nz w ⊆ nz a ∪ nz b := by
    intro x hx
    by_contra hn
    simp only [mem_union,in_nz,not_or,not_not] at hn
    exact in_nz.mp hx (by simp [w,hn])
  have hw : w = 0 := by
    by_contra hn
    obtain ⟨f,hf,hz⟩ := low_weight_sample he hn
      ((card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add ha hb)))
    apply hz
    rw [show dft e w f = _ from modulate (a-b) c f]
    have hl := h (f+c) (mem_filter.mpr ⟨mem_univ _,by simpa using hf⟩)
    simpa only [dft,Pi.sub_apply,mul_sub,sum_sub_distrib,sub_eq_zero] using hl
  funext x
  have hp : phase e c x ≠ 0 := (show ∀ t : ZMod 3, f4OmegaPow t ≠ 0 by decide +kernel) _
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show phase e c x * (a x-b x) = 0 from
    congrFun hw x)).resolve_left hp)

open scoped Classical
def decode (s : ℕ) (c : V3 k) (y : V3 k → F4) : V3 k → F4 :=
  Classical.epsilon fun a => (nz a).card ≤ s ∧ ∀ f ∈ tests k s c, dft (-1) a f = y f

def votes (s : ℕ) (c : Fin (2*s+1) → V3 k) (y a : V3 k → F4) :=
  (univ.filter fun i => decode s (c i) y = a).card

theorem majority (c : Fin (2*s+1) → V3 k)
    (hd : ∀ i j, i ≠ j → Disjoint (tests k s (c i)) (tests k s (c j)))
    (a b : V3 k → F4) (ha : (nz a).card ≤ s) (hb : (nz b).card ≤ s) :
    ∀ z, s < votes s c (a + dft (-1) b) z ↔ z = b := by
  let y := a + dft (-1) b
  let bad := univ.filter fun i => decode s (c i) y ≠ b
  have hit (i) (hi : i ∈ bad) : ∃ f ∈ tests k s (c i), f ∈ nz a := by
    by_contra! hn
    have eq (f) (hf : f ∈ tests k s (c i)) : dft (-1) b f = y f := by
      have hz := not_not.mp (mt in_nz.mpr (hn f hf))
      simp [y,hz]
    have h : (nz (decode s (c i) y)).card ≤ s ∧
        ∀ f ∈ tests k s (c i), dft (-1) (decode s (c i) y) f = y f :=
      Classical.epsilon_spec (p := fun z => (nz z).card ≤ s ∧
        ∀ f ∈ tests k s (c i), dft (-1) z f = y f) ⟨b,hb,eq⟩
    exact (mem_filter.mp hi).2 (translated_unique (by decide : (-1 : ZMod 3) ≠ 0) _
      h.1 hb (fun f hf => (h.2 f hf).trans (eq f hf).symm))
  have hc : bad.card ≤ s := by
    choose! f hf hg using hit
    apply le_trans _ ha
    apply card_le_card_of_injOn f (fun i hi => hg i hi)
    intro i hi j hj eq
    by_contra h
    exact disjoint_left.mp (hd i j h) (hf i hi) (eq.symm ▸ hf j hj)
  intro z
  constructor
  · intro hz
    by_contra h
    apply hz.not_ge
    exact (card_le_card (show (univ.filter fun i => decode s (c i) y = z) ⊆ bad from
      fun i hi => mem_filter.mpr ⟨mem_univ _,fun e => h ((mem_filter.mp hi).2.symm.trans e)⟩)).trans hc
  rintro rfl
  have hh : votes s c y z + bad.card = 2*s+1 := by
    simpa [votes,bad] using card_filter_add_card_filter_not
      (s := univ) (fun i => decode s (c i) y = z)
  change s < votes s c y z
  omega

end RhoFloor.Track91
