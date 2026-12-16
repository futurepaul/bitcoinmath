module
public import RhoFloor.Frontier.Track120Field

@[expose] public section
namespace RhoFloor.Track120
open Track113

-- Three cyclic orders modulo rotation and reflection. Read the cell in the
-- new order, with exterior legs a,b,c,d in decreasing significance.
def orderedOnes (p : ℕ) : ℕ := if p = 0 then 0xB716 else if p = 1 then 0xD716 else 0x9F16
def missing (p : ℕ) : ℕ := if p = 2 then 13 else 11

def gate (p : ℕ) (d j i : Bool) :=
  both fun a => both fun b => both fun c =>
    let n := word4 a b c d
    if (orderedOnes p).testBit n || n == missing p then full 24 else full 24 ^^^ triple a b c i j

def viable (p : ℕ) :=
  both fun a => both fun b => both fun c => both fun d =>
    if (orderedOnes p).testBit (word4 a b c d) then
      eitherBit fun i => eitherBit fun j => triple a b c i j &&& gate p d j i
    else full 24

-- Compare each site's byte to its wire swap from most significant bit down.
-- Normalize the last site first (both ends), then the two remaining left ends.
def larger (base flip : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let a := stripe 24 (base+n)
    let b := stripe 24 (base+(n ^^^ flip))
    (a &&& (full 24 ^^^ b)) ||| ((full 24 ^^^ (a ^^^ b)) &&& larger base flip n)

def normal := full 24 ^^^ (larger 16 1 8 ||| larger 16 2 8 ||| larger 16 3 8 |||
  larger 8 2 8 ||| larger 0 2 8)

def present (r : ℕ) (a b c i j u v : Bool) :=
  r.testBit (4*a.toNat+2*i.toNat+u.toNat) &&
  r.testBit (8+4*b.toNat+2*u.toNat+v.toNat) &&
  r.testBit (16+4*c.toNat+2*v.toNat+j.toNat)

def sliceOK (p r : ℕ) (d : Bool) (m : ℕ) :=
  ∀ a b c : Bool, let n := word4 a b c d
                   let path := ∃ i j u v : Bool, present r a b c i j u v ∧ m.testBit (2*j.toNat+i.toNat)
                   n ≠ missing p → ((orderedOnes p).testBit n = true ↔ path)

theorem viable_of_slices (p r : ℕ) (hr : r < 2^24) (m : Bool → ℕ)
    (ok : ∀ d, sliceOK p r d (m d)) (hole : (orderedOnes p).testBit (missing p) = false) :
    (viable p).testBit r := by
  have allBit (f : Bool → ℕ) : (both f).testBit r = true ↔ ∀ i, (f i).testBit r := by
    simp [both,Bool.forall_bool]
  have someBit (f : Bool → ℕ) : (eitherBit f).testBit r = true ↔ ∃ i, (f i).testBit r := by
    simp [eitherBit,Bool.exists_bool]
  have hf : (full 24).testBit r := by rw [full_bit,decide_eq_true hr]
  have t (a b c i j) : (triple a b c i j).testBit r = true ↔
      ∃ u v, present r a b c i j u v := by
    have e (k) (hk : k < 24) : (stripe 24 k).testBit r = r.testBit k := by
      rw [stripe_bit _ _ _ hk,decide_eq_true hr,Bool.true_and]
    have each (k : ℕ) (hk : k ≤ 16) (x y z : Bool) :
        (entry k x y z).testBit r = r.testBit (k+4*x.toNat+2*y.toNat+z.toNat) := by
      exact e _ (by have := Bool.toNat_le x; have := Bool.toNat_le y; have := Bool.toNat_le z; omega)
    simp only [triple,someBit,Nat.testBit_and,each 0 (by decide),each 8 (by decide),
      each 16 (by decide),zero_add,present]
  simp only [viable,allBit]
  intro a b c d
  split
  next yes =>
    have ne : word4 a b c d ≠ missing p := by intro h; rw [h,hole] at yes; contradiction
    obtain ⟨i,j,u,v,path,last⟩ := (ok d a b c ne).mp yes
    simp only [someBit,Nat.testBit_and,Bool.and_eq_true]
    refine ⟨i,j,(t ..).mpr ⟨u,v,path⟩,?_⟩
    simp only [gate,allBit,Bool.or_eq_true,beq_iff_eq]
    intro x y z
    split
    · exact hf
    next no =>
      have zero : (triple x y z i j).testBit r = false := by
        apply Bool.eq_false_iff.mpr
        intro e
        obtain ⟨u,v,path⟩ := (t ..).mp e
        exact no (.inl ((ok d x y z (fun e => no (.inr e))).mpr ⟨i,j,u,v,path,last⟩))
      rw [Nat.testBit_xor,hf,zero]; rfl
  exact hf

def reps (p : ℕ) := if p = 1 then [1467748,1468772,1469732,1469796]
  else [1466740,1467748,1467764,1468788,1469796,1469812,1488056,1488226,1488312,1488568,1488738,1488824]

def flags (rs : List ℕ) := rs.foldr (fun r bits => (1 <<< r) ||| bits) 0

private theorem order0 : viable 0 &&& normal = flags (reps 0) := by decide +kernel
private theorem order1 : viable 1 &&& normal = flags (reps 1) := by decide +kernel
private theorem order2 : viable 2 &&& normal = flags (reps 2) := by decide +kernel

theorem triple_catalog (p r : ℕ) (hp : p < 3) (hr : r < 2^24) (h : normal.testBit r)
    (m : Bool → ℕ) (ok : ∀ d, sliceOK p r d (m d)) : r ∈ reps p := by
  have hole : (orderedOnes p).testBit (missing p) = false := by interval_cases p <;> decide
  have v := viable_of_slices p r hr m ok hole
  have eq : viable p &&& normal = flags (reps p) := by
    interval_cases p
    · exact order0
    · exact order1
    · exact order2
  have u : (flags (reps p)).testBit r := by rw [← eq,Nat.testBit_and,h,v]; rfl
  generalize reps p = rs at *
  clear eq
  induction rs with
  | nil => simp [flags] at u
  | cons t ts ih =>
    change ((1 <<< t) ||| flags ts).testBit r = true at u
    rw [Nat.testBit_or,Bool.or_eq_true] at u
    rcases u with u|u
    · simp [Nat.shiftLeft_eq,Nat.testBit_two_pow] at u
      exact List.mem_cons.mpr (.inl (by omega))
    exact List.mem_cons_of_mem _ (ih u)

end RhoFloor.Track120
