module
-- Shared finite lemmas adapted from Track 109. See the Track 113 proof draft.
public import Mathlib.Data.Nat.Bits

@[expose] public section
namespace RhoFloor.Track113

abbrev Four := Bool → Bool → Bool → Bool → Bool
abbrev Site := Bool → Bool → Bool → Bool

def word4 (a b c d : Bool) := 8*a.toNat + 4*b.toNat + 2*c.toNat + d.toNat
def target : Four := fun a b c d => Nat.testBit 0x17A9 (word4 a b c d)

/-- The last site is free. Its maximal legal support is the complement of
the union of boundary supports on forbidden inputs. -/
def HasCycle (f : Four) : Prop :=
  ∃ A B C D : Site, ∀ a b c d, f a b c d = true ↔
    ∃ i j u v, A a i u ∧ B b u v ∧ C c v j ∧ D d j i

-- In bit position r we try the three truth tables encoded by r.
def full (n : ℕ) := (1 <<< (2^n)) - 1
def stripe : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    fun n r k => if k = n then full n <<< (2^n) else r k ||| (r k <<< (2^n))

private theorem stripe_step (n k : ℕ) :
    stripe (n+1) k = if k = n then full n <<< (2^n)
      else stripe n k ||| (stripe n k <<< (2^n)) := rfl

def entry (offset : ℕ) (x i j : Bool) :=
  stripe 24 (offset + 4*x.toNat + 2*i.toNat + j.toNat)

def both (g : Bool → ℕ) := g false &&& g true
def eitherBit (g : Bool → ℕ) := g false ||| g true

def triple (a b c i j : Bool) :=
  eitherBit fun u => eitherBit fun v =>
    entry 0 a i u &&& entry 8 b u v &&& entry 16 c v j

def legal (f : Four) (d j i : Bool) :=
  both fun a => both fun b => both fun c =>
    if f a b c d then full 24 else full 24 ^^^ triple a b c i j

def candidates (f : Four) :=
  both fun a => both fun b => both fun c => both fun d =>
    if f a b c d then eitherBit fun i => eitherBit fun j =>
      triple a b c i j &&& legal f d j i
    else full 24

private theorem abcd : candidates target = 0 := by decide +kernel
private theorem abdc : candidates (fun a b d c => target a b c d) = 0 := by decide +kernel
private theorem acbd : candidates (fun a c b d => target a b c d) = 0 := by decide +kernel


theorem full_bit (n r : ℕ) : (full n).testBit r = decide (r < 2^n) := by
  simp [full, Nat.shiftLeft_eq]

theorem stripe_bit (n k r : ℕ) (hk : k < n) :
    (stripe n k).testBit r = (decide (r < 2^n) && r.testBit k) := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    rw [stripe_step, Nat.pow_succ]
    by_cases he : k = n
    · subst k
      simp only [ite_true, Nat.testBit_shiftLeft, full_bit]
      by_cases hl : r < 2^n
      · simp [Nat.testBit_lt_two_pow hl, Nat.not_le_of_gt hl]
      have hr : r = 2^n + (r-2^n) := by omega
      by_cases hu : r < 2^n * 2
      · have hf : r.testBit n = true := by
          conv => lhs; rw [hr, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]
          rfl
        simp [hf,hu, show r ≥ 2^n by omega, show r-2^n < 2^n by omega]
      simp [hu, show ¬ r-2^n < 2^n by omega]
    · have h : k < n := by omega
      simp only [ite_eq_right he, Nat.testBit_or, Nat.testBit_shiftLeft, ih _ h]
      by_cases hl : r < 2^n
      · simp [hl, Nat.not_le_of_gt hl, show r < 2^n * 2 by omega]
      have hr : r.testBit k = (r-2^n).testBit k := by
        conv => lhs; rw [show r = 2^n + (r-2^n) by omega, Nat.testBit_two_pow_add_gt h]
      simp [hl,hr,show r ≥ 2^n by omega, show r-2^n < 2^n ↔ r < 2^n * 2 by omega]

theorem pack (n : ℕ) (g : ℕ → Bool) :
    ∃ r < 2^n, ∀ k < n, Nat.testBit r k = g k := by
  induction n generalizing g with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨r,hr,he⟩ := ih (fun i => g (i+1))
    refine ⟨Nat.bit (g 0) r,?_,?_⟩
    · rw [Nat.pow_succ]
      cases g 0 <;> simp [Nat.bit] <;> omega
    · rintro (_|k) hk
      · exact Nat.testBit_bit_zero ..
      · rw [Nat.testBit_bit_succ, he k (by omega)]

private theorem tables (A B C : Site) :
    ∃ r < 2^24, ∀ x i j,
      (entry 0 x i j).testBit r = A x i j ∧
      (entry 8 x i j).testBit r = B x i j ∧
      (entry 16 x i j).testBit r = C x i j := by
  let g := fun k : ℕ =>
    (if k < 8 then A else if k < 16 then B else C) (k.testBit 2) (k.testBit 1) (k.testBit 0)
  obtain ⟨r, hr, he⟩ := pack 24 g
  refine ⟨r,hr,?_⟩
  have h (k) (hk : k < 24) : (stripe 24 k).testBit r = g k := by
    rw [stripe_bit _ _ _ hk,he k hk,decide_eq_true hr,Bool.true_and]
  intro x i j
  cases x <;> cases i <;> cases j <;>
    exact ⟨h _ (by decide), h _ (by decide), h _ (by decide)⟩

private theorem all_bit (r : ℕ) (g : Bool → ℕ) :
    (both g).testBit r = true ↔ ∀ i, (g i).testBit r = true := by
  simp [both, Bool.forall_bool]

private theorem some_bit (r : ℕ) (g : Bool → ℕ) :
    (eitherBit g).testBit r = true ↔ ∃ i, (g i).testBit r = true := by
  simp [eitherBit, Bool.exists_bool]

theorem cycle_check (f : Four) (vanish : candidates f = 0) : ¬ HasCycle f := by
  rintro ⟨A,B,C,D,H⟩
  obtain ⟨r,hr,E⟩ := tables A B C
  have ht (a b c i j : Bool) : (triple a b c i j).testBit r = true ↔
      ∃ u v, A a i u ∧ B b u v ∧ C c v j := by
    simp only [triple,some_bit,Nat.testBit_and,Bool.and_eq_true,
      fun x i j => (E x i j).1, fun x i j => (E x i j).2.1, fun x i j => (E x i j).2.2,
      and_assoc]
  have hf : (full 24).testBit r = true := by rw [full_bit,decide_eq_true hr]
  suffices (candidates f).testBit r = true by simp [vanish] at this
  simp only [candidates,all_bit]
  intro a b c d
  split
  next yes =>
    obtain ⟨i,j,u,v,hA,hB,hC,hD⟩ := (H a b c d).mp yes
    simp only [some_bit,Nat.testBit_and,Bool.and_eq_true]
    refine ⟨i,j,(ht ..).mpr ⟨u,v,hA,hB,hC⟩,?_⟩
    simp only [legal,all_bit]
    intro x y z
    split
    · exact hf
    next no =>
      have he : (triple x y z i j).testBit r = false := by
        apply Bool.eq_false_iff.mpr
        intro e
        obtain ⟨p,q,hp,hq,hs⟩ := (ht ..).mp e
        exact no ((H ..).mpr ⟨i,j,p,q,hp,hq,hs,hD⟩)
      rw [Nat.testBit_xor,hf,he]
      rfl
  · exact hf

theorem forbidden_cycle :
    ¬ HasCycle target ∧ ¬ HasCycle (fun a b d c => target a b c d) ∧
    ¬ HasCycle (fun a c b d => target a b c d) :=
  ⟨cycle_check _ abcd,cycle_check _ abdc,cycle_check _ acbd⟩

def punctured (fill : Bool) : Four := fun a b c d =>
  if a && b && c && d then fill else Nat.testBit 0x1EE7 (word4 a b c d)

theorem forbidden_punctured (x : Bool) :
    ¬ HasCycle (punctured x) ∧ ¬ HasCycle (fun a b d c => punctured x a b c d) ∧
      ¬ HasCycle (fun a c b d => punctured x a b c d) := by
  cases x <;> exact ⟨cycle_check _ (by decide +kernel),cycle_check _ (by decide +kernel),
    cycle_check _ (by decide +kernel)⟩

end RhoFloor.Track113
