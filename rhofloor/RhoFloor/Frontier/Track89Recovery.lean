module

public import RhoFloor.Frontier.Track89Polar

@[expose] public section
namespace RhoFloor.Track89
open Matrix Finset
open scoped Matrix
noncomputable section

variable {n r : ℕ}

def oriented (q : Input n r → Rect n n) (P : Input n r → Input n r) (x y : Input n r) :=
  polar q (P x) (y-P y)

def leftSide (L : Input n r ≃ₗ[Bit] Input n r) (x : Input n r) :=
  L.symm ((L x).1,0)

theorem oriented_product (L : Input n r ≃ₗ[Bit] Input n r)
    (T : Rect n n ≃ₗ[Bit] Rect n n) (x y : Input n r) :
    oriented (scrambled L T) (leftSide L) x y = T ((L x).1 * (L y).2) := by
  simp [oriented,leftSide,polar_scramble,beta]

theorem reject_linear (L : Input n r ≃ₗ[Bit] Input n r)
    (T : Rect n n ≃ₗ[Bit] Rect n n) (E : Input n r →ₗ[Bit] Rect n n) (he : E ≠ 0) :
    let q := fun x => scrambled L T x + E x
    polar q = polar (scrambled L T) ∧ ∃ x, q x ≠ oriented q (leftSide L) x x := by
  intro q
  have h : polar q = polar (scrambled L T) := by
    funext x y
    simp only [polar,q,map_add]
    abel
  refine ⟨h,?_⟩
  by_contra! hn
  apply he
  apply LinearMap.ext
  intro x
  have e := hn x
  unfold oriented at e
  rw [h] at e
  have w := oriented_product L T x x
  unfold oriented at w
  rw [w] at e
  exact add_left_cancel (show scrambled L T x + E x = scrambled L T x + 0 by rw [add_zero]; exact e)

def verified (q : Input n r → Rect n n) (P : Input n r → Input n r)
    (F : Input n r →ₗ[Bit] Input n r) (T : Rect n n ≃ₗ[Bit] Rect n n) :=
  (∀ x y, oriented q P x y = T ((F x).1 * (F y).2)) ∧
  (∀ x, q x = oriented q P x x) ∧ (∀ x, (∀ y, polar q x y = 0) → x = 0)

theorem recognize (hn : 0 < n) (q : Input n r → Rect n n)
    (T : Rect n n ≃ₗ[Bit] Rect n n) :
    (∃ P F, verified q P F T) ↔ ∃ L : Input n r ≃ₗ[Bit] Input n r, q = scrambled L T := by
  constructor
  · rintro ⟨P,F,hf,hq,hr⟩
    have eq (x) : q x = T ((F x).1 * (F x).2) := (hq x).trans (hf x x)
    have h (x) (hx : F x = 0) : x = 0 := by
      apply hr
      intro y
      simp [polar,eq,hx]
    have hi : Function.Injective F := fun x y e =>
      sub_eq_zero.mp (h _ (by rw [map_sub,e,sub_self]))
    exact ⟨LinearEquiv.ofInjectiveEndo F hi,funext eq⟩
  rintro ⟨L,rfl⟩
  refine ⟨leftSide L,L.toLinearMap,oriented_product L T,fun x => (oriented_product L T x x).symm,?_⟩
  intro x hx
  apply L.injective
  rw [map_zero]
  apply beta_radical hn
  intro y
  apply T.injective
  simpa [polar_scramble] using hx (L.symm y)

theorem recover_word (hr : r < n) (q : Input n r → Rect n n)
    (P : Input n r → Input n r) (F : Input n r →ₗ[Bit] Input n r)
    (T : Rect n n ≃ₗ[Bit] Rect n n) (hv : verified q P F T) :
    (T.symm (T 1)).rank = n ∧ ∀ x, q x ≠ T 1 := by
  obtain ⟨L,rfl⟩ := (recognize (by omega) q T).mp ⟨P,F,hv⟩
  refine ⟨by simp [rank_one],fun x e => ?_⟩
  have he : (L x).1 * (L x).2 = 1 := T.injective e
  have h := uv_rank (L x).1 (L x).2
  rw [he,rank_one,Fintype.card_fin] at h
  omega

theorem recovered_basis (L : Input n r ≃ₗ[Bit] Input n r)
    (T : Rect n n ≃ₗ[Bit] Rect n n) (k : Fin r) :
    let B := fun i j => polar (scrambled L T) (L.symm (probeU i k)) (L.symm (probeV k j))
    (∀ i j, B i j = T (single i j 1)) ∧ ∑ i, B i i = T 1 := by
  intro B
  have h (i j) : B i j = T (single i j 1) := by simp [B,polar_scramble,unit_probe]
  exact ⟨h,by simp only [h,← map_sum,sum_single_one]⟩

/-- Select the first successful output chart in a fixed ordering of all words. -/
def chartWords (q : Input n r → Rect n n) : Finset (Rect n n) := by
  classical
  exact univ.filter (fun y => ∃ P F T, verified q P F T ∧ T 1 = y)

theorem deterministic_recovery (hr : r < n) (q : Input n r → Rect n n)
    (h : ∃ L T, q = scrambled L T) (index : Rect n n ≃ Fin (Fintype.card (Rect n n))) :
    ∃! y, y ∈ chartWords q ∧ (∀ z ∈ chartWords q, index y ≤ index z) ∧ ∀ x, q x ≠ y := by
  classical
  have hn : (chartWords q).Nonempty := by
    obtain ⟨L,T,hq⟩ := h
    obtain ⟨P,F,hv⟩ := (recognize (by omega) q T).mpr ⟨L,hq⟩
    exact ⟨T 1,mem_filter.mpr ⟨mem_univ _,P,F,T,hv,rfl⟩⟩
  obtain ⟨y,hy,he⟩ := exists_min_image _ index hn
  refine ⟨y,⟨hy,he,?_⟩,fun z hz => index.injective (le_antisymm (hz.2.1 y hy) (he z hz.1))⟩
  obtain ⟨P,F,T,hv,rfl⟩ := (mem_filter.mp hy).2
  exact (recover_word hr q P F T hv).2
