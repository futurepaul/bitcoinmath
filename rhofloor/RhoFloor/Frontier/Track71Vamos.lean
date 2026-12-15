module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace RhoFloor.Track71

/-- Subsets of A,B,C,D in low-bit-first order. Join is bitwise OR. -/
abbrev BlockSet := BitVec 4
abbrev Rank4 := BlockSet → ℚ

def Polymatroid4 (h : Rank4) : Prop :=
  h 0 = 0 ∧ (∀ a b, h a ≤ h (a ||| b)) ∧
  ∀ a b, h (a &&& b) + h (a ||| b) ≤ h a + h b

def VamosConstraints (h : Rank4) (R : ℚ) : Prop :=
  (2*R ≤ h 1 ∧ h 1 ≤ 2) ∧ (2*R ≤ h 2 ∧ h 2 ≤ 2) ∧
  (2*R ≤ h 4 ∧ h 4 ≤ 2) ∧ (2*R ≤ h 8 ∧ h 8 ≤ 2) ∧
  h 3 ≤ 3 ∧ h 5 ≤ 3 ∧ h 9 ≤ 3 ∧ h 6 ≤ 3 ∧ h 10 ≤ 3 ∧
  h 12 = 4*R ∧ h 7 = 4*R ∧ h 11 = 4*R ∧ h 13 = 4*R ∧ h 14 = 4*R ∧ h 15 = 4*R

def info (h : Rank4) (a b : BlockSet) := h a + h b - h (a ||| b)

def condInfo (h : Rank4) (a b c : BlockSet) :=
  h (a ||| c) + h (b ||| c) - h c - h (a ||| b ||| c)

def ZY98At (h : Rank4) (a b c d : BlockSet) : Prop :=
  2 * info h a b ≤ info h c d + info h c (a ||| b) +
    3 * condInfo h a b c + condInfo h a b d

def IngletonAt (h : Rank4) (a b c d : BlockSet) : Prop :=
  info h a b ≤ condInfo h a b c + condInfo h a b d + info h c d

def singletonBlock (i : Fin 4) : BlockSet := 1 <<< i.val

def AllBlockOrders (P : BlockSet → BlockSet → BlockSet → BlockSet → Prop) : Prop :=
  ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    P (singletonBlock i) (singletonBlock j) (singletonBlock k) (singletonBlock l)

def SatisfiesZY98Blocks (h : Rank4) := AllBlockOrders (ZY98At h)
def SatisfiesIngletonBlocks (h : Rank4) := AllBlockOrders (IngletonAt h)

variable {h : Rank4} {R : ℚ}

theorem vamos_shannon_upper (hc : VamosConstraints h R) : R ≤ 1 := by
  linarith [hc.1.1,hc.1.2]

theorem vamos_zy_upper (hc : VamosConstraints h R) (hz : SatisfiesZY98Blocks h) :
    R ≤ 33 / 34 := by
  have hi := hz 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change 2 * (h 1 + h 2 - h 3) ≤ h 4 + h 8 - h 12 + (h 4 + h 3 - h 7) +
    3 * (h 5 + h 6 - h 4 - h 7) + (h 9 + h 10 - h 8 - h 11) at hi
  unfold VamosConstraints at hc
  linarith

theorem vamos_ingleton_upper (hc : VamosConstraints h R) (hi : SatisfiesIngletonBlocks h) :
    R ≤ 15 / 16 := by
  have hb := hi 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change h 1 + h 2 - h 3 ≤ (h 5 + h 6 - h 4 - h 7) +
    (h 9 + h 10 - h 8 - h 11) + (h 4 + h 8 - h 12) at hb
  unfold VamosConstraints at hc
  linarith

/-- Singleton value s, five tight pairs, CD and all larger sets at t. -/
def vamosRank (s t : ℚ) (x : BlockSet) : ℚ :=
  match x.toNat with
  | 0 => 0
  | 1 | 2 | 4 | 8 => s
  | 3 | 5 | 6 | 9 | 10 => 3
  | _ => t

def vamosH := vamosRank 2 4
def vamosZYH := vamosRank (33/17) (66/17)
def vamosIngH := vamosRank (15/8) (15/4)

section
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 1024

theorem vamos_shannon_attains : Polymatroid4 vamosH ∧ VamosConstraints vamosH 1 := by
  unfold Polymatroid4 VamosConstraints
  decide +kernel

theorem vamos_violations : ¬ ZY98At vamosH 1 2 4 8 ∧ ¬ IngletonAt vamosH 1 2 4 8 := by
  unfold ZY98At IngletonAt
  decide +kernel

theorem vamos_zy_attains : Polymatroid4 vamosZYH ∧ VamosConstraints vamosZYH (33/34) ∧
    SatisfiesZY98Blocks vamosZYH := by
  unfold Polymatroid4 VamosConstraints SatisfiesZY98Blocks AllBlockOrders ZY98At
  decide +kernel

theorem vamos_ingleton_attains : Polymatroid4 vamosIngH ∧ VamosConstraints vamosIngH (15/16) ∧
    SatisfiesIngletonBlocks vamosIngH := by
  unfold Polymatroid4 VamosConstraints SatisfiesIngletonBlocks AllBlockOrders IngletonAt
  decide +kernel

end

theorem vamos_strict : (15 : ℚ)/16 < 33/34 ∧ (33 : ℚ)/34 < 1 := by norm_num

theorem vamos_optima :
    IsGreatest {r | ∃ f, Polymatroid4 f ∧ VamosConstraints f r} 1 ∧
    IsGreatest {r | ∃ f, Polymatroid4 f ∧ VamosConstraints f r ∧ SatisfiesZY98Blocks f} (33/34) ∧
    IsGreatest {r | ∃ f, Polymatroid4 f ∧ VamosConstraints f r ∧ SatisfiesIngletonBlocks f}
      (15/16) := by
  refine ⟨⟨⟨_,vamos_shannon_attains⟩,?_⟩,⟨⟨_,vamos_zy_attains⟩,?_⟩,⟨_,vamos_ingleton_attains⟩,?_⟩
  · rintro _ ⟨_,_,hc⟩
    exact vamos_shannon_upper hc
  · rintro _ ⟨_,_,hc,hz⟩
    exact vamos_zy_upper hc hz
  · rintro _ ⟨_,_,hc,hi⟩
    exact vamos_ingleton_upper hc hi

end RhoFloor.Track71
