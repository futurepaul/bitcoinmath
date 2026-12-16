module
public import RhoFloor.Frontier.Track116Intervention

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

abbrev Slot (n : ℕ) := Fin (32*n+1)
abbrev Shape (n : ℕ) := Slot n → Fin 32
variable {n : ℕ}

-- A postfix piece. Code 0 reads its assigned pin. Code 1 increments the
-- pending arity, 2..17 fire binary tables, 18 calls the one actual oracle.
-- Code 31 separates pieces. Unused commands are inert.
def instruction (A : Oracle) (state : ℕ × List Bool) (token : Fin 32 × Bool) :=
  let (a,stack) := state
  let (c,b) := token
  if c = 0 then (a,b::stack)
  else if c = 1 then (a+1,stack)
  else if c.val ≤ 17 then
    (0,fire A ⟨(c.val-2)%16,by omega⟩ (stack.take 2).reverse :: stack.drop 2)
  else if c = 18 then (0,A (stack.take a).reverse :: stack.drop a)
  else state

def owner (t : Shape n) (j : Slot n) : Slot n :=
  ⟨#{i | i < j ∧ t i = 31},by
    have h : (univ.filter fun i => i < j ∧ t i = 31) ⊆ Iio j :=
      fun _ hi => mem_Iio.mpr (mem_filter.mp hi).2.1
    exact (card_le_card h).trans_lt (by simpa using j.isLt)⟩

def piece (A : Oracle) (t : Shape n) (i : Slot n) (b : Row (32*n+1)) :=
  let stream := List.ofFn fun j => (if owner t j = i then t j else 30, b j)
  (stream.foldl (instruction A) (0,[])).2.headD false

def lookup (A : Oracle) (t : Shape n) (c : Slot n → Bool)
    (r : Finset (Fin n × Slot n)) (w : Finset (Slot n × Slot n))
    (i : Slot n) (x : Row n) (z : Slot n → Bool) :=
  piece A t i fun j => decide (owner t j = i ∧ (c j = true ∨
    (∃ k, (k,j) ∈ r ∧ x k = true) ∨ ∃ k, (k,j) ∈ w ∧ z k = true))

def taps (raw : Fin n → Slot n) (F : Finset (Fin n)) := F.image fun i => (i,raw i)
def links (wire : Slot n → Finset (Slot n)) (U : Finset (Slot n)) :=
  U.biUnion fun v => (wire v).image fun j => (v,j)

theorem taps_iff (raw : Fin n → Slot n) (F : Finset (Fin n)) (k j) :
    (k,j) ∈ taps raw F ↔ k ∈ F ∧ raw k = j := by simp [taps]

theorem links_iff (wire : Slot n → Finset (Slot n)) (U : Finset (Slot n)) (k j) :
    (k,j) ∈ links wire U ↔ k ∈ U ∧ j ∈ wire k := by simp [links]

theorem named_leaf_cost (wire : Slot n → Finset (Slot n)) (U : Finset (Slot n)) :
    #(links wire U) = ∑ v ∈ U, #(wire v) := by
  unfold links
  rw [card_biUnion]
  · apply sum_congr rfl
    intro i _
    exact card_image_of_injective _ fun _ _ eq => (Prod.mk.inj eq).2
  intro i _ j _ ne
  exact disjoint_left.mpr fun x hi hj => by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,eq⟩ := mem_image.mp hj
    exact ne (Prod.mk.inj eq.symm).1

theorem piece_partition (t : Shape n) (gates : Finset (Slot n)) :
    (∑ v, #{j ∈ gates | owner t j = v}) = #gates := by
  simpa using sum_card_fiberwise_eq_card_filter gates univ (owner t)

def compiled (A : Oracle) (t : Shape n) (c : Slot n → Bool) (raw : Fin n → Slot n)
    (wire : Slot n → Finset (Slot n)) :=
  lookup A t c (taps raw univ) (links wire univ)

theorem formula_local (A : Oracle) (t : Shape n) (c : Slot n → Bool)
    (raw : Fin n → Slot n) (wire : Slot n → Finset (Slot n)) :
    Local (owner t ∘ raw) (fun v => (wire v).image (owner t)) (compiled A t c raw wire) := by
  intro i x y z w hr hw
  unfold compiled lookup
  apply congrArg (piece A t i)
  funext j
  by_cases ji : owner t j = i
  · have e (k) (h : raw k = j) : x k = y k := hr k (by simp [h,ji])
    have d (k) (h : j ∈ wire k) : z k = w k := (hw k (mem_image.mpr ⟨_,h,ji⟩)).2
    simp only [taps_iff,links_iff,mem_univ,true_and]
    congr 1
    apply propext
    grind
  simp [ji]

def frozenPins (c : Slot n → Bool) (wire : Slot n → Finset (Slot n))
    (U : Finset (Slot n)) (b : Slot n → Bool) (j : Slot n) :=
  decide (c j = true ∨ ∃ v ∉ U, j ∈ wire v ∧ b v = true)

theorem substitution (A : Oracle) (t : Shape n) (c : Slot n → Bool)
    (raw : Fin n → Slot n) (wire : Slot n → Finset (Slot n))
    (F : Finset (Fin n)) (U H : Finset (Slot n)) (b : Slot n → Bool) :
    checks F U H b (compiled A t c raw wire) =
    checks F U H b (lookup A t (frozenPins c wire U b) (taps raw F) (links wire U)) := by
  have eq (x) (hx : fixedOff F x) (z : Slot n → Bool) (hz : ∀ i ∉ U, z i = b i) (i) :
      compiled A t c raw wire i x z =
      lookup A t (frozenPins c wire U b) (taps raw F) (links wire U) i x z := by
    unfold compiled lookup
    apply congrArg (piece A t i)
    funext j
    simp only [frozenPins,decide_eq_true_eq,taps_iff,links_iff,mem_univ,true_and]
    congr 1
    apply propext
    unfold fixedOff at hx
    grind
  ext x
  simp only [checks,mem_filter,mem_univ,true_and]
  apply and_congr_right
  intro hx
  apply exists_congr
  intro z
  apply and_congr_right
  intro hz
  simp_rw [eq x hx z hz]

end RhoFloor.Track116
