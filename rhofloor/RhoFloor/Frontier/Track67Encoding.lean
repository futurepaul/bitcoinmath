module

public import RhoFloor.Frontier.Track67Parameters

/-!
# Disjoint support via robust tags and two field symbols

Paper proofs from cave-math/geometry/reverse/ (commit 00150da).
-/

@[expose] public section
noncomputable section
namespace RhoFloor.Track67
open Finset Module Submodule

variable {n r k u : ℕ} {I J : Type}

def fieldBits (n : ℕ) : GaloisField 2 (width n) ≃ₗ[B] Cube (width n) :=
  (tower (Nat.clog 2 n)).bits

/-- Zero padding along an injection. -/
def pad (e : I ↪ J) (x : Word I) : Word J := Function.extend e x 0
theorem pad_at (e : I ↪ J) (x : Word I) (i) : pad e x (e i) = x i :=
  e.injective.extend_apply _ _ _
theorem pad_off (e : I ↪ J) (x : Word I) (i) (hi : i ∉ Set.range e) : pad e x i = 0 :=
  Function.extend_apply' (f := e) x (0 : Word J) _ hi

def padMap (e : I ↪ J) : Word I →ₗ[B] Word J where
  toFun := pad e
  map_add' := by
    intro x y; ext i
    by_cases h : i ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h; simp [pad_at]
    · simp [pad_off _ _ _ h]
  map_smul' := by
    intro c x; ext i
    by_cases h : i ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h; simp [pad_at]
    · simp [pad_off _ _ _ h]

def mask (s : Finset I) (p : Word s) : Word I := pad (Function.Embedding.subtype _) p
theorem mask_at (s : Finset I) (p : Word s) (i : s) : mask s p i = p i :=
  pad_at (Function.Embedding.subtype _) _ i
theorem mask_off (s : Finset I) (p : Word s) (i) (hi : i ∉ s) : mask s p i = 0 := by
  apply pad_off
  rintro ⟨x,rfl⟩
  exact hi x.property

abbrev Key (n k : ℕ) := Row n k × Col n k
abbrev U (r k : ℕ) := width (r+k+2)

namespace Layout
variable (L : Layout n r k)
def left (a : Key n k) := (L.row a.1).val
def right (a : Key n k) := a.2.val
theorem left_size (a : Key n k) : (L.left a).card = r := (L.row a.1).property
theorem right_size (a : Key n k) : (right a).card ≤ k+1 := (mem_filter.mp a.2.property).2
abbrev Data (a : Key n k) := Word (L.left a) × Word (right a)
abbrev Salt (r k : ℕ) := {z : Cube (U r k) // z ≠ 0}
abbrev Address := (a : Key n k) × L.Data a × Salt r k × Fin 3
def label (a : Key n k) (i : Fin 3) : Label n k := (a.1,a.2,i)

def subIndex (s : Finset (Fin n)) : Word s ≃ Fin (2^s.card) :=
  (Equiv.arrowCongr (s.orderIsoOfFin rfl).symm.toEquiv (Equiv.refl B)).trans (bitsIndex _)

def pack (a : Key n k) : L.Data a ↪ Cube (U r k) :=
  let h : 2^(L.left a).card * 2^(right a).card ≤ 2^(U r k) := by
    rw [← pow_add,left_size]
    exact Nat.pow_le_pow_right (by decide) (le_trans (by have := right_size a; omega)
      (width_ge (r+k+2)))
  ((pairIndex (subIndex (L.left a)).toEmbedding (subIndex (right a)).toEmbedding).trans
    (Fin.castLEEmb h)).trans (bitsIndex _).symm.toEmbedding

def header : Fin L.t ↪ Fin n := Fin.castLEEmb (by have := L.room; omega)

def face (a : Key n k) (i : Fin 3) : Finset (Fin n) :=
  if i = 0 then L.left a else if i = 1 then right a else ∅

def patch (a : Key n k) (p : L.Data a) (i : Fin 3) : Cube n :=
  if i = 0 then mask (L.left a) p.1 else if i = 1 then mask (right a) p.2 else 0

theorem patch_off (a : Key n k) (p : L.Data a) (i : Fin 3) (j) (h : j ∉ L.face a i) :
    L.patch a p i j = 0 := by
  unfold face at h; unfold patch
  split_ifs at h ⊢
  · exact mask_off _ _ _ h
  · exact mask_off _ _ _ h
  · rfl

theorem face_size (a : Key n k) (i) : (L.face a i).card ≤ k+1 := by
  unfold face; split_ifs
  · rw [left_size]; exact L.rank
  · exact right_size a
  · simp

def vacant (a : Key n k) (i) := (univ.image L.header ∪ L.face a i)ᶜ

def slots (a : Key n k) (i) : (Fin (U r k) ⊕ Fin (U r k)) ↪ ↥(L.vacant a i) := by
  refine (finSumFinEquiv.toEmbedding.trans (Fin.castLEEmb
    (show U r k + U r k ≤ (L.vacant a i).card from ?_))).trans
      (L.vacant a i |>.orderIsoOfFin rfl).toEquiv.toEmbedding
  rw [vacant,card_compl,Fintype.card_fin]
  have hc := card_union_le (univ.image L.header) (L.face a i)
  rw [card_image_of_injective _ L.header.injective,card_univ,Fintype.card_fin] at hc
  have := L.face_size a i
  have := L.room
  unfold U; omega

def loc (a : Key n k) (i) := (L.slots a i).trans (Function.Embedding.subtype _)

theorem free (a : Key n k) (i j) :
    L.loc a i j ∉ Set.range L.header ∧ L.loc a i j ∉ L.face a i := by
  have h : L.loc a i j ∈ L.vacant a i := (L.slots a i j).property
  simpa [vacant,Set.mem_range] using h

/-- Multiplication by the packed data is linear in the salt. -/
def scramble (a : Key n k) (p : L.Data a) : Cube (U r k) →ₗ[B] Cube (U r k) :=
  let e := fieldBits (r+k+2)
  (e.toLinearMap.comp (LinearMap.mulRight B (e.symm (L.pack a p)))).comp e.symm.toLinearMap

def payload (a : Key n k) (p : L.Data a) : Cube (U r k) →ₗ[B] Word (Fin (U r k) ⊕ Fin (U r k)) :=
  LinearMap.pi (Sum.elim (fun j => LinearMap.proj j)
    (fun j => (LinearMap.proj j).comp (L.scramble a p)))

def base (a : Key n k) (i) := pad L.header (L.code.encode (label a i))

def point (a : Key n k) (p : L.Data a) (z : Cube (U r k)) (i : Fin 3) :=
  L.base a i + L.patch a p i + padMap (L.loc a i) (L.payload a p z)

theorem at_zero (a : Key n k) (p : L.Data a) (i) :
    L.point a p 0 i = L.base a i + L.patch a p i := by simp [point]

theorem read_payload (a : Key n k) (p : L.Data a) (z i j) :
    L.point a p z i (L.loc a i j) = L.payload a p z j := by
  obtain ⟨h₁,h₂⟩ := L.free a i j
  simp [point,base,padMap,pad_off _ _ _ h₁,patch_off _ _ _ _ _ h₂,pad_at]

theorem read_header (a : Key n k) (p : L.Data a) (z i j)
    (hj : L.header j ∉ L.face a i) : L.point a p z i (L.header j) = L.code.encode (label a i) j := by
  have hn : L.header j ∉ Set.range (L.loc a i) := by
    rintro ⟨x,hx⟩
    exact (L.free a i x).1 ⟨_,hx.symm⟩
  simp [point,base,padMap,pad_off _ _ _ hn,patch_off _ _ _ _ _ hj,pad_at]

theorem recover_tag {a b : Key n k} {p : L.Data a} {q : L.Data b} {z w i j}
    (h : L.point a p z i = L.point b q w j) : a = b ∧ i = j := by
  have he : label a i = label b j := by
    by_contra hn
    let s := univ.filter fun l => L.code.encode (label a i) l ≠ L.code.encode (label b j) l
    have hs : s.image L.header ⊆ L.face a i ∪ L.face b j := by
      intro t ht
      obtain ⟨l,hl,rfl⟩ := mem_image.mp ht
      by_contra hno
      rw [mem_union,not_or] at hno
      exact (mem_filter.mp hl).2 ((L.read_header a p z i l hno.1).symm.trans
        ((congrFun h _).trans (L.read_header b q w j l hno.2)))
    have hc := (card_le_card hs).trans (card_union_le ..)
    rw [card_image_of_injective _ L.header.injective] at hc
    have hd : 2*(k+1) < s.card := L.code.far _ _ hn
    have := L.face_size a i; have := L.face_size b j
    omega
  simp only [label,Prod.mk.injEq] at he
  exact ⟨Prod.ext he.1 he.2.1,he.2.2⟩

theorem recover_data {a : Key n k} {p q : L.Data a} {z w : Salt r k} {i}
    (h : L.point a p z.val i = L.point a q w.val i) : p = q ∧ z = w := by
  have hp : L.payload a p z.val = L.payload a q w.val := by
    ext j; rw [← L.read_payload _ _ _ i,← L.read_payload _ _ _ i,h]
  have hz : z = w := Subtype.ext (funext fun j => congrFun hp (.inl j))
  subst w
  let e := fieldBits (r+k+2)
  have hn : e.symm z.val ≠ 0 := fun he => z.property (e.symm.injective (he.trans (map_zero _).symm))
  have hh : e (e.symm z.val * e.symm (L.pack a p)) = e (e.symm z.val * e.symm (L.pack a q)) :=
    funext fun j => congrFun hp (.inr j)
  exact ⟨(L.pack a).injective (e.symm.injective (mul_left_cancel₀ hn (e.injective hh))),rfl⟩

def encode (x : L.Address) := L.point x.1 x.2.1 x.2.2.1.val x.2.2.2

theorem disjoint : Function.Injective L.encode := by
  rintro ⟨a,p,z,i⟩ ⟨b,q,w,j⟩ h
  change L.point a p z.val i = L.point b q w.val j at h
  obtain ⟨rfl,rfl⟩ := L.recover_tag h
  obtain ⟨rfl,rfl⟩ := L.recover_data h
  rfl

end Layout

end RhoFloor.Track67
