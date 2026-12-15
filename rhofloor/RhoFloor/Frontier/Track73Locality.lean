module

public import RhoFloor.Frontier.Track73Cliff
public import RhoFloor.Frontier.Track73Cover

@[expose] public section
namespace RhoFloor.Track73.Oracle

def zeroBound (k : TT) :=
  ∀ f, ¬MCSP f → ∃ m : TT, m.cpop ≤ k ∧ ¬partialTest f m

theorem cliff : zeroBound 9 ∧ ¬zeroBound 8 := by
  constructor
  · intro f hf
    apply Classical.byContradiction
    intro h
    apply hf
    apply (cover_exact f).mp
    intro m hm
    have h9 := List.all_eq_true.mp widths.2 m hm
    apply Classical.byContradiction
    exact fun hn => h ⟨m,by rw [eq_of_beq h9]; decide,hn⟩
  intro h
  obtain ⟨m,hm,he⟩ := h hard negative
  exact he (lower m hm)

/-- Gates may use arbitrary predicates on the masked table. No bound on their number. -/
theorem no_eight {J : Type} (mask : J → TT) (gate : J → TT → Prop)
    (h : ∀ i, (mask i).cpop ≤ 8) :
    ¬ ∀ f, MCSP f ↔ ∀ i, gate i (f &&& mask i) := by
  intro hc
  apply negative
  apply (hc hard).mpr
  intro i
  obtain ⟨g,hg,he⟩ := lower _ (h i)
  rw [he]
  exact (hc g).mp hg i

theorem nine : masks.length = 12 ∧ (∀ m ∈ masks, m.cpop = 9) ∧
    ∀ f, MCSP f ↔ ∀ m ∈ masks, partialTest f m :=
  ⟨widths.1, fun m hm => eq_of_beq (List.all_eq_true.mp widths.2 m hm),
    fun f => (cover_exact f).symm⟩

def parity9 (a b c d e f g h i : Bool) := a ^^ b ^^ c ^^ d ^^ e ^^ f ^^ g ^^ h ^^ i

def first (x : TT) := parity9 x[0] x[1] x[2] x[3] x[4] x[5] x[6] x[7] false

def twoOracles (x : TT) := parity9 (first x) x[8] x[9] x[10] x[11] x[12] x[13] x[14] x[15]

def fifteenXors (x : TT) :=
  x[0] ^^ x[1] ^^ x[2] ^^ x[3] ^^ x[4] ^^ x[5] ^^ x[6] ^^ x[7] ^^
  x[8] ^^ x[9] ^^ x[10] ^^ x[11] ^^ x[12] ^^ x[13] ^^ x[14] ^^ x[15]

def parRec (x : TT) : ℕ → Bool
  | 0 => false
  | n + 1 => parRec x n ^^ x.getLsbD n

theorem par_count (x : TT) (n : ℕ) : (x.cpopNatRec n 0).testBit 0 = parRec x n := by
  induction n with
  | zero => simp [parRec]
  | succ n ih =>
    rw [BitVec.cpopNatRec_succ,BitVec.cpopNatRec_eq,parRec,← ih]
    cases x.getLsbD n
    · simp
    simp only [Bool.toNat_true,zero_add,Bool.xor_true]
    rw [Nat.add_comm]
    exact Nat.testBit_two_pow_add_eq _ 0

theorem parity_collapse (x : TT) :
    fifteenXors x = x.cpop[0] ∧ twoOracles x = x.cpop[0] := by
  have hp : x.cpop[0] = parRec x 16 := by
    rw [BitVec.getElem_eq_testBit_toNat,BitVec.cpop,BitVec.toNat_ofNat,
      Nat.testBit_mod_two_pow,par_count]; rfl
  rw [hp]
  unfold fifteenXors twoOracles first parity9
  simp [← BitVec.getLsbD_eq_getElem,parRec]
