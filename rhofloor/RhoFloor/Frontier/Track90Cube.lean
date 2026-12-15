module

public import RhoFloor.Frontier.Track90Inverse

@[expose] public section
namespace RhoFloor.Track90
open Finset


/-- Carryless field arithmetic, with reduction by X^5 + X^2 + 1. -/
def xtime5 (x : ℕ) := (x*2) ^^^ (if x < 16 then 0 else 37)

def fieldMul5 (x y : ℕ) : ℕ :=
  ((List.range 5).foldl (fun r i =>
    xtime5 r ^^^ (if y.testBit (4-i) then x else 0)) 0)

def fieldCube5 (x : ℕ) := fieldMul5 (fieldMul5 x x) x

def decode5 (l : List ℕ) (i : ℕ) : ℕ :=
  l.foldr (fun x r => Nat.bit (x.testBit i) r) 0

theorem field_tables :
    inputMasks = [4294967295,2863311530,3435973836,4042322160,4278255360,4294901760] ∧
    (∀ x : Fin 32, decode5 inputMasks.tail x = x.val ∧
      decode5 cubeMasks x = fieldCube5 x ∧ fieldCube5 x < 32 ∧
      decode5 inverseMasks (fieldCube5 x) = x.val ∧
      fieldCube5 (decode5 inverseMasks x) = x.val) ∧
    (∀ x : Fin 32, x ≠ 0 → ∃ y : Fin 32, fieldMul5 x y = 1) := by
  decide +kernel

def placeBits (p : List ℕ) (x : ℕ) : ℕ :=
  p.foldr (fun i r => Nat.bit (x.testBit i) r) 0

private theorem place_xor (p : List ℕ) (x y : ℕ) :
    placeBits p (x ^^^ y) = placeBits p x ^^^ placeBits p y := by
  induction p with
  | nil => simp [placeBits]
  | cons i p ih =>
    change Nat.bit _ (placeBits p (x ^^^ y)) =
      Nat.bit _ (placeBits p x) ^^^ Nat.bit _ (placeBits p y)
    rw [ih]
    apply Nat.eq_of_testBit_eq
    rintro (_|j) <;> simp only [Nat.testBit_xor,Nat.testBit_bit_zero,Nat.testBit_bit_succ]

private theorem place_and (p : List ℕ) (x y : ℕ) :
    placeBits p (x &&& y) = placeBits p x &&& placeBits p y := by
  induction p with
  | nil => simp [placeBits]
  | cons i p ih =>
    change Nat.bit _ (placeBits p (x &&& y)) =
      Nat.bit _ (placeBits p x) &&& Nat.bit _ (placeBits p y)
    rw [ih]
    apply Nat.eq_of_testBit_eq
    rintro (_|j) <;> simp only [Nat.testBit_and,Nat.testBit_bit_zero,Nat.testBit_bit_succ]

def scalings := ((List.range 32).drop 1).map fun a => (List.range 32).map (fieldMul5 a)

private theorem scale_inputs (p : List ℕ) (hp : p ∈ scalings) :
    ∀ x ∈ affinePool, placeBits p x ∈ affinePool := by
  have e : scalings.all (fun s => inputMasks.all fun a => affine5.contains (placeBits s a)) = true := by
    decide +kernel
  have aux (l : List ℕ) (h : ∀ x ∈ l, placeBits p x ∈ affinePool) :
      ∀ x ∈ tables l, placeBits p x ∈ affinePool := by
    induction l with
    | nil =>
      have h0 : placeBits p 0 = 0 := by simpa using place_xor p 0 0
      simpa [tables,h0] using affine_spec.1.1
    | cons a l ih =>
      specialize ih (fun _ hx => h _ (.tail _ hx))
      intro x hx
      change x ∈ tables l ++ (tables l).map (fun y => y ^^^ a) at hx
      rcases List.mem_append.mp hx with hx|hx
      · exact ih _ hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      rw [place_xor]
      exact affine_spec.1.2 _ (ih _ hy) _ (h _ (.head _))
  exact fun _ hx => aux inputMasks (fun a ha => List.mem_toFinset.mpr
    (List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp e _ hp) _ ha)))
    _ (List.mem_toFinset.mp hx)

variable {k : ℕ} {V : Finset ℕ}

private theorem scale_program (p : List ℕ) (hp : p ∈ scalings) (g : XorGates affinePool k V) :
    ∃ W, XorGates affinePool k W ∧ ∀ x ∈ V, placeBits p x ∈ W := by
  induction g with
  | start => exact ⟨_,.start,scale_inputs p hp⟩
  | @step k S a b h ha hb ih =>
    obtain ⟨W,hw,hm⟩ := ih
    refine ⟨_,.step hw (hm _ ha) (hm _ hb),fun x hx => ?_⟩
    rcases joined_mem.mp hx with hx|⟨y,hy,rfl⟩
    · exact joined_sub _ _ (hm _ hx)
    rw [place_xor,place_and]
    exact joined_mem.mpr (.inr ⟨_,hm _ hy,rfl⟩)

theorem pad_gates {S : Finset ℕ} (h : closedXor S) (p : XorGates S k V) (j : ℕ) (hk : k ≤ j) :
    XorGates S j V := by
  induction j,hk using Nat.le_induction with
  | base => exact p
  | succ j _ ih =>
    have hv := (gates_spec h p).2.1
    have e := XorGates.step ih hv.1 hv.1
    have eq : joined V (0 &&& 0) = V :=
      Subset.antisymm (joined_le hv Subset.rfl hv.1) (joined_sub ..)
    rwa [eq] at e

def inverseCode := tables inverseMasks

theorem inverse_scalar_exact {u : ℕ} (hu : u ∈ inverseCode) (hn : u ≠ 0) :
    tableCost affinePool 4 [u] ∧ ∀ j, tableCost affinePool j [u] → 4 ≤ j := by
  have test : inverseCode.all (fun a => decide (a = 0) ||
      ((scalings.any fun p => decide (placeBits p a = 4196241618)) &&
       (scalings.any fun p => decide (placeBits p 4196241618 = a)))) = true := by decide +kernel
  have e := List.all_eq_true.mp test _ hu
  simp only [Bool.or_eq_true,decide_eq_true_eq,hn,false_or,Bool.and_eq_true,List.any_eq_true] at e
  obtain ⟨⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩ := e
  constructor
  · obtain ⟨S,hg,ho⟩ := inverse_four
    obtain ⟨W,hw,hm⟩ := scale_program q hq hg
    exact ⟨W,hw,by simpa [eq] using hm _ (ho _ (.head _))⟩
  intro j h
  obtain ⟨S,hg,ho⟩ := h
  obtain ⟨W,hw,hm⟩ := scale_program p hp hg
  by_contra! h
  exact inverse_low_exclusion (pad_gates affine_spec.1 hw 3 (by omega))
    (ep ▸ hm _ (ho _ (.head _)))

theorem inverse_vector_lower (h : tableCost affinePool k inverseMasks) : 8 ≤ k := by
  obtain ⟨V,hv,ho⟩ := h
  by_contra! hn
  obtain ⟨P,hp,hg,hd⟩ := prefix_gates (pad_gates affine_spec.1 hv 7 (by omega)) 3 (by decide)
  have hc := (gates_spec affine_spec.1 hv).2.1
  have hi : ∀ x ∈ inverseCode.toFinset, x ∈ P → x = 0 := by
    intro x hx hxp
    by_contra h
    exact (by decide : ¬4 ≤ 3) ((inverse_scalar_exact (List.mem_toFinset.mp hx) h).2 _
      ⟨_,hg,by simpa using hxp⟩)
  have hsub : binarySum inverseCode.toFinset P ⊆ V := by
    intro x hx
    obtain ⟨u,hu,a,ha,rfl⟩ := binary_mem.mp hx
    exact hc.2 _ (tables_le hc ho _ (List.mem_toFinset.mp hu)) _ (hp ha)
  have hP := (gates_spec affine_spec.1 hg).2.1
  have hle := (card_le_card hsub).trans hd
  unfold inverseCode at hle
  rw [binary_card (tables_closed _) hP hi,show (tables inverseMasks).toFinset.card = 32
    by decide +kernel] at hle
  exact (by decide : ¬32 ≤ 2^(7-3)) (Nat.le_of_mul_le_mul_right hle (card_pos.mpr ⟨_,hP.1⟩))

end RhoFloor.Track90
