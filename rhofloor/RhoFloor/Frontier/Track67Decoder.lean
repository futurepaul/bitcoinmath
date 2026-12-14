module

public import RhoFloor.Frontier.Track67Prescription

/-!
# Local recovery of each swap and the Moore minor formula

Paper proofs from cave-math/geometry/reverse/ (commit 00150da).
-/

@[expose] public section
noncomputable section
namespace RhoFloor.Track67
open Finset Module Submodule

open Equiv
variable {n r k d : ℕ}

theorem minor_formula (s : Layer (Fin (2*k)) d) (t : Layer (Fin n) d) :
    wedgeBits n k d (column n k t) s =
      (Matrix.of fun i j : Fin d =>
        let a := Set.powersetCard.ofFinEmbEquiv.symm t i
        let l := Set.powersetCard.ofFinEmbEquiv.symm s j
        sample (Equiv.refl _) (coords id a) ^ (2^l.val)).det := by
  rw [wedgeBits,Basis.equivFun_apply,exteriorPower.basis_repr_apply,column,minorCol,
    exteriorPower.ιMulti_family,exteriorPower.ιMultiDual_apply_ιMulti]
  congr 1

namespace Layout
variable (L : Layout n r k)

def fits (x : Cube n) (l : Label n k) :=
  dist (L.code.encode l) (x ∘ L.header) ≤ k+1

theorem fits_point (a : Key n k) (p : L.Data a) (z i) :
    L.fits (L.point a p z i) (label a i) := by
  unfold fits dist
  rw [← card_image_of_injective _ L.header.injective]
  apply le_trans _ (L.face_size a i)
  apply card_le_card
  intro j hj
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
  by_contra hn
  exact (mem_filter.mp hl).2 (L.read_header a p z i l hn).symm

theorem unique_tag {x : Cube n} {s t : Label n k} (hs : L.fits x s) (ht : L.fits x t) : s = t := by
  by_contra hn
  let a (l : Label n k) := univ.filter (fun i => L.code.encode l i ≠ x (L.header i))
  have he : dist (L.code.encode s) (L.code.encode t) ≤ (a s ∪ a t).card := by
    apply card_le_card
    intro i hi
    have h := (mem_filter.mp hi).2
    by_cases h' : L.code.encode s i = x (L.header i)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun hh => h (h'.trans hh.symm)⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h'⟩)
  have sum : (a s).card + (a t).card ≤ 2*(k+1) := (Nat.add_le_add hs ht).trans (two_mul _).ge
  exact (L.code.far s t hn).not_ge (he.trans ((card_union_le ..).trans sum))

/-- Recover the data by dividing the second symbol by the first. -/
def unpack (a : Key n k) (z y : Cube (U r k)) : L.Data a :=
  let e := fieldBits (r+k+2)
  Function.invFun (L.pack a) (e (e.symm y / e.symm z))

theorem unpack_scramble (a : Key n k) (p : L.Data a) (z : Salt r k) :
    L.unpack a z.val (L.scramble a p z.val) = p := by
  let e := fieldBits (r+k+2)
  have hn : e.symm z.val ≠ 0 := fun he => z.property (e.symm.injective (he.trans (map_zero _).symm))
  change Function.invFun (L.pack a)
    (e (e.symm (e (e.symm z.val * e.symm (L.pack a p))) / e.symm z.val)) = p
  rw [LinearEquiv.symm_apply_apply,mul_div_cancel_left₀ _ hn,LinearEquiv.apply_symm_apply]
  exact Function.leftInverse_invFun (L.pack a).injective _

def first (x : Cube n) (a : Key n k) (i : Fin 3) : Cube (U r k) :=
  fun j => x (L.loc a i (.inl j))

def second (x : Cube n) (a : Key n k) (i : Fin 3) : Cube (U r k) :=
  fun j => x (L.loc a i (.inr j))

def candidate (x : Cube n) (a : Key n k) (i : Fin 3) : Option L.Address :=
  let z := L.first x a i
  if h : z ≠ 0 then some ⟨a,L.unpack a z (L.second x a i),⟨z,h⟩,i⟩ else none

theorem candidate_point (a : Key n k) (p : L.Data a) (z : Salt r k) (i) :
    L.candidate (L.point a p z.val i) a i = some ⟨a,p,z,i⟩ := by
  have h₁ : L.first (L.point a p z.val i) a i = z.val :=
    funext fun j => L.read_payload _ _ _ _ (.inl j)
  have h₂ : L.second (L.point a p z.val i) a i = L.scramble a p z.val :=
    funext fun j => L.read_payload _ _ _ _ (.inr j)
  simp [candidate,h₁,h₂,z.property,unpack_scramble]

open scoped Classical in
def decode (x : Cube n) : Option L.Address :=
  if h : ∃ l, L.fits x l then
    let l := h.choose
    (L.candidate x (l.1,l.2.1) l.2.2).filter (fun q => decide (L.encode q = x))
  else none

theorem decode_encode (q : L.Address) : L.decode (L.encode q) = some q := by
  obtain ⟨a,p,z,i⟩ := q
  have hf := L.fits_point a p z.val i
  have he : ∃ l, L.fits (L.point a p z.val i) l := ⟨_,hf⟩
  unfold decode encode
  rw [dite_eq_left he]
  have ht := L.unique_tag he.choose_spec hf
  simp [ht,label,candidate_point]

theorem decode_outside (x : Cube n) (hx : x ∉ Set.range L.encode) : L.decode x = none := by
  unfold decode
  split
  · dsimp only
    cases he : L.candidate _ _ _ with
    | none => rfl
    | some q => simp [show L.encode q ≠ x from fun h => hx ⟨q,h⟩]
  · rfl

def localEval (T : Table n k) (inv : Bool) (x : Cube n) :=
  match L.decode x with
  | none => x
  | some q =>
    if inv then L.encode (L.leg T 1 2 (L.leg T 0 1 q))
    else L.encode (L.leg T 0 1 (L.leg T 1 2 q))

theorem local_correct (T : Table n k) (x : Cube n) :
    L.localEval T false x = L.perm T x ∧ L.localEval T true x = L.inverse T x := by
  by_cases hx : x ∈ Set.range L.encode
  · obtain ⟨q,rfl⟩ := hx
    simp [localEval,decode_encode,perm,inverse,exchange_on]
  · simp [localEval,L.decode_outside _ hx,perm,inverse,exchange_off _ _ _ _ hx]

end Layout

end RhoFloor.Track67
