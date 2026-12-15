module

public import RhoFloor.Frontier.Track73Decode
public import Mathlib.Logic.Equiv.Basic

@[expose] public section
namespace RhoFloor.Track73.Atlas

def rewire (p : Equiv.Perm (Fin 4)) (z x : Four) : Four := fun i => x (p i) ^^ z i

def NPN (f g : Four → Bool) :=
  ∃ p z b, ∀ x, g x = (f (rewire p z x) ^^ b)

variable {f g h : Four → Bool}

theorem NPN.refl (f) : NPN f f :=
  ⟨Equiv.refl _,fun _ => false,false,fun x => by unfold rewire; simp⟩

theorem NPN.trans (a : NPN f g) (b : NPN g h) : NPN f h := by
  obtain ⟨p,z,c,hp⟩ := a
  obtain ⟨q,w,d,hq⟩ := b
  refine ⟨p.trans q,fun i => w (p i) ^^ z i,c ^^ d,fun x => ?_⟩
  rw [hq,hp,Bool.xor_assoc]
  unfold rewire; simp

def validMove (lo d : ℕ) (p : Equiv.Perm (Fin 4)) (z : Four) :=
  ∀ x : Four,
    let i := encode x
    let j := encode (rewire p z x)
    let a := lo.testBit i
    let b := decide (i ≥ d) && lo.testBit (i-d)
    (!(a && b)) = true ∧ j = if a then d+i else if b then i-d else i

theorem exchange_npn (t lo d : ℕ) (p : Equiv.Perm (Fin 4)) (z : Four)
    (hm : validMove lo d p z) : NPN (table t) (table (exchange t lo d)) := by
  refine ⟨p,z,false,fun x => ?_⟩
  obtain ⟨hab,he⟩ := hm x
  simp only [table,exchange,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,he]
  have step (a b c d e l : Bool) (h : (!(a && (b && c))) = true) :
      (d ^^ ((d ^^ e) && a) ^^ (b && ((l ^^ d) && c))) =
      ((if a then e else if b && c then l else d) ^^ false) := by
    revert a b c d e l; decide
  by_cases hh : encode x ≥ d
  · rw [Nat.add_sub_of_le hh]
    simpa only [apply_ite (Nat.testBit t)] using step _ _ _ (t.testBit (encode x))
      (t.testBit (d+encode x)) (t.testBit (encode x-d)) hab
  simp only [decide_eq_false hh, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split <;> simp_all

theorem both_npn (t u : ℕ) (h : (both t).testBit u = true) : NPN (table t) (table u) := by
  simp only [both,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,
    Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with rfl|rfl
  · exact NPN.refl _
  refine ⟨Equiv.refl _,fun _ => false,true,fun x => ?_⟩
  have he : ∀ y : Four, Nat.testBit 65535 (encode y) = true := by decide +kernel
  unfold rewire; simp [table,Nat.testBit_xor,he]

theorem flip0_npn (t u : ℕ) (h : (flip0 t).testBit u = true) : NPN (table t) (table u) := by
  simp only [flip0,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  · exact both_npn _ _ h
  · exact (exchange_npn t 0x5555 1 (Equiv.refl _) (fun i => decide (i = 0))
      (by unfold validMove; decide +kernel)).trans (both_npn _ _ h)

theorem flip1_npn (t u : ℕ) (h : (flip1 t).testBit u = true) : NPN (table t) (table u) := by
  simp only [flip1,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  · exact flip0_npn _ _ h
  · exact (exchange_npn t 0x3333 2 (Equiv.refl _) (fun i => decide (i = 1))
      (by unfold validMove; decide +kernel)).trans (flip0_npn _ _ h)

theorem flip2_npn (t u : ℕ) (h : (flip2 t).testBit u = true) : NPN (table t) (table u) := by
  simp only [flip2,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  · exact flip1_npn _ _ h
  · exact (exchange_npn t 0xf0f 4 (Equiv.refl _) (fun i => decide (i = 2))
      (by unfold validMove; decide +kernel)).trans (flip1_npn _ _ h)

theorem flip3_npn (t u : ℕ) (h : (flip3 t).testBit u = true) : NPN (table t) (table u) := by
  simp only [flip3,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  · exact flip2_npn _ _ h
  · exact (exchange_npn t 0xff 8 (Equiv.refl _) (fun i => decide (i = 3))
      (by unfold validMove; decide +kernel)).trans (flip2_npn _ _ h)

theorem perm1_npn (t u : ℕ) (h : (perm1 t).testBit u = true) : NPN (table t) (table u) := by
  simp only [perm1,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  · exact flip3_npn _ _ h
  · exact (exchange_npn t 0x2222 1 (Equiv.swap 0 1) (fun _ => false)
      (by unfold validMove; decide +kernel)).trans (flip3_npn _ _ h)

theorem perm2_npn (t u : ℕ) (h : (perm2 t).testBit u = true) : NPN (table t) (table u) := by
  simp only [perm2,Nat.testBit_or,Bool.or_eq_true, or_assoc] at h
  rcases h with h|h|h
  · exact perm1_npn _ _ h
  · exact (exchange_npn t 0xa0a 3 (Equiv.swap 0 2) (fun _ => false)
      (by unfold validMove; decide +kernel)).trans (perm1_npn _ _ h)
  · exact (exchange_npn t 0xc0c 2 (Equiv.swap 1 2) (fun _ => false)
      (by unfold validMove; decide +kernel)).trans (perm1_npn _ _ h)

theorem orbit_npn (t u : ℕ) (h : (orbit t).testBit u = true) : NPN (table t) (table u) := by
  simp only [orbit,Nat.testBit_or,Bool.or_eq_true, or_assoc] at h
  rcases h with h|h|h|h
  · exact perm2_npn _ _ h
  · exact (exchange_npn t 0xaa 7 (Equiv.swap 0 3) (fun _ => false)
      (by unfold validMove; decide +kernel)).trans (perm2_npn _ _ h)
  · exact (exchange_npn t 0xcc 6 (Equiv.swap 1 3) (fun _ => false)
      (by unfold validMove; decide +kernel)).trans (perm2_npn _ _ h)
  · exact (exchange_npn t 0xf0 4 (Equiv.swap 2 3) (fun _ => false)
      (by unfold validMove; decide +kernel)).trans (perm2_npn _ _ h)

theorem all_tables (u : ℕ) (hu : u < 65536) :
    ∃ r ∈ rows, NPN (table r.rep) (table u) := by
  have bitSet : (unionMask rows).testBit u = true := by
    rw [exhaustive]
    have hh (n i : ℕ) : ((1 <<< n : ℕ) - 1).testBit i = decide (i < n) := by
      rw [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
    exact (hh 65536 u).trans (decide_eq_true hu)
  have aux (l : List Row) (v : ℕ)
      (h : (l.foldl (fun a r => a ||| orbit r.rep) v).testBit u = true) :
      v.testBit u = true ∨ ∃ r ∈ l, (orbit r.rep).testBit u = true := by
    induction l generalizing v with
    | nil => exact Or.inl h
    | cons r rs ih =>
      rcases ih _ h with ht|⟨a,ha,ht⟩
      · rw [Nat.testBit_or,Bool.or_eq_true] at ht
        exact ht.imp_right (fun hh => ⟨r,List.mem_cons_self ..,hh⟩)
      exact Or.inr ⟨a,List.mem_cons_of_mem _ ha,ht⟩
  obtain ⟨r,hr,h⟩ := (aux rows 0 bitSet).resolve_left (by simp)
  exact ⟨r,hr,orbit_npn _ _ h⟩
