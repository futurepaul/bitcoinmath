module

public import RhoFloor.Frontier.Track80Weighted

/-! Encodings for the two weighted variants. The subset-mask charge is retained. -/

@[expose] public section
noncomputable section
namespace RhoFloor.Track80.Strata
open RhoFloor.Track67 Finset Submodule Module
open scoped Classical

variable {n k m s : ℕ} {f : Signal n}

theorem encode_weighted (hf : Weighted f s) :
    ∃ k m, k+m ≤ s ∧ ∃ c : Code n k m, decode c = f := by
  obtain ⟨I,fin,C,D,p,hc,hC,hd,hp,ef⟩ := hf
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe C)
  let q (j : Fin C.card) : Q n := ⟨(e.symm j).val,hC _ (e.symm j).property⟩
  let index (i : I) (a : D i) : Fin C.card := e ⟨a.val,hd i a.property⟩
  let t (i : I) : Finset (Fin C.card) × A n :=
    ((D i).attach.image (index i),⟨p i,hp i⟩)
  let r := (Fintype.equivFin I).symm
  refine ⟨_,_,hc,(q,t ∘ r),Eq.trans ?_ ef⟩
  apply Fintype.sum_equiv r
  intro j
  let i := r j
  change p i * (∏ l ∈ (D i).attach.image (index i), (q l).val) =
    p i * (∏ a ∈ D i, a)
  have inj : Function.Injective (index i) := fun a b h =>
    Subtype.ext (congrArg (fun t : C => t.val) (e.injective h))
  rw [prod_image inj.injOn]
  have z (a : D i) : (q (index i a)).val = a.val := by simp [q,index]
  simp_rw [z]
  exact congrArg (p i * ·) (prod_attach (D i) id)

/-- Basis compression reduces an arbitrary system of affine equations to at most n+1. -/
theorem compress (D : Finset (Signal n)) (h : ∀ q ∈ D, q ∈ A n) :
    ∃ a : Fin (n+1) → A n, ∀ x, holds D x ↔ ∀ j, (a j).val x = 0 := by
  let U : Bank n := span B ((fun q => q+1) '' (D : Set (Signal n)))
  have le : U ≤ A n := by
    apply span_le.mpr
    rintro _ ⟨q,hq,rfl⟩
    exact add_mem (h _ hq) (one_le.mp unitA)
  have d : finrank B U ≤ n+1 := (finrank_mono le).trans dim_A.le
  let b := finBasis B U
  let p (j : Fin (n+1)) : U := if e : j.val < finrank B U then b ⟨j.val,e⟩ else 0
  refine ⟨fun j => ⟨(p j).val,le (p j).property⟩,fun x => ?_⟩
  have eq : holds D x ↔ ∀ q ∈ U, q x = 0 := by
    constructor
    · intro hx q hq
      induction hq using Submodule.span_induction with
      | mem q hq =>
        obtain ⟨t,ht,rfl⟩ := hq
        simp [hx _ ht]
      | zero => rfl
      | add _ _ _ _ h1 h2 => simp [h1,h2]
      | smul _ _ _ ih => simp [ih]
    intro hx q hq
    have e : (q+1) x = 0 := hx _ (subset_span ⟨q,hq,rfl⟩)
    exact add_right_cancel (e.trans (twice (1 : B)).symm)
  rw [eq]
  constructor
  · exact fun hx j => hx _ (p j).property
  intro hx q hq
  have hb (j : Fin (finrank B U)) : (b j).val x = 0 := by
    have hz : (p (j.castLE d)).val x = 0 := hx _
    simpa [p,j.isLt] using hz
  have z : ∀ a : U, a ∈ span B (Set.range b) → a.val x = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha => obtain ⟨j,rfl⟩ := ha; exact hb _
    | zero => rfl
    | add _ _ _ _ h1 h2 => simp [h1,h2]
    | smul _ _ _ ih => simp [ih]
  exact z ⟨q,hq⟩ (by rw [b.span_eq]; exact mem_top)

abbrev Pieces (n m : ℕ) := Fin m → (Fin (n+1) → A n) × Q n

def readPieces (c : Pieces n m) : Signal n := fun x =>
  ∑ i, if ∀ j, ((c i).1 j).val x = 0 then (c i).2.val x else 0

theorem encode_partition (D : Fin m → Finset (Signal n)) (p : Fin m → Signal n)
    (hd : ∀ i q, q ∈ D i → q ∈ A n) (hp : ∀ i, p i ∈ Q n)
    (hu : ∀ x, ∃! i, holds (D i) x) (he : ∀ i x, holds (D i) x → f x = p i x) :
    ∃ c : Pieces n m, readPieces c = f := by
  choose a ha using fun i => compress (D i) (hd i)
  refine ⟨fun i => (a i,⟨p i,hp i⟩),?_⟩
  ext x
  obtain ⟨i,hi,eq⟩ := hu x
  unfold readPieces
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · exact (ite_eq_left ((ha i x).mp hi)).trans (he _ _ hi).symm
  intro j _ hn
  exact ite_eq_right fun h => hn (eq _ ((ha j x).mpr h))

theorem partition_count (n m : ℕ) :
    (univ.image (readPieces (n := n) (m := m))).card ≤ 2^((2*(n+1)^2)*m) := by
  apply card_image_le.trans
  have h (S : Bank n) : Fintype.card S = 2^dim S := by
    rw [Module.card_eq_pow_finrank (K := B),show Fintype.card B = 2 from ZMod.card _]
  rw [card_univ,Fintype.card_fun,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin,h,h,dim_A,← pow_mul,← pow_add,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_right
  rw [← sq,two_mul]
  exact Nat.add_le_add_left (Counting.quad_dim n) _

end RhoFloor.Track80.Strata
