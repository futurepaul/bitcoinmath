module

public import RhoFloor.Frontier.Track89Hyperbola
public import RhoFloor.Frontier.Track89Condition

@[expose] public section
namespace RhoFloor.Track89

open Finset
noncomputable section
variable {n r : ℕ}

def onGate (p : Address n) (g : ℕ) (a : Wire n r) :=
  a.2 = p ∧ 2*g ≤ a.1.val ∧ a.1.val ≤ 2*g+2

def pathSign (Y : Fin n → Fin n → Bit) (r : ℕ) (p : Address n) (g : ℕ) :=
  match p with
  | (some i,some j) => if g+3 = r then signBit (Y i j) else 1
  | _ => 1

def pathGate (Y : Fin n → Fin n → Bit) (a b c : Wire n r) (s : ℝ) :=
  isMask a ∧ isMask b ∧ isMask c ∧ a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.1 ≠ c.1 ∧
  ∃ g, g+3 ≤ r ∧ onGate a.2 g a ∧ onGate a.2 g b ∧ onGate a.2 g c ∧
    s = pathSign Y r a.2 g

theorem path_unique {Y : Fin n → Fin n → Bit} {a b c x y z : Wire n r} {s t : ℝ}
    (hg : pathGate Y a b c s) (hj : pathGate Y x y z t)
    (hx : x ∈ ({a,b,c} : Set (Wire n r))) (hy : y ∈ ({a,b,c} : Set (Wire n r))) :
    z ∈ ({a,b,c} : Set (Wire n r)) ∧ s = t := by
  obtain ⟨_,_,_,ab,ac,bc,g,_,ga,gb,gc,rfl⟩ := hg
  obtain ⟨_,_,_,xy,_,_,j,_,jx,jy,jz,rfl⟩ := hj
  have gx : onGate a.2 g x := by simp at hx; rcases hx with rfl|rfl|rfl <;> assumption
  have gy : onGate a.2 g y := by simp at hy; rcases hy with rfl|rfl|rfl <;> assumption
  simp only [Ne,Fin.ext_iff] at xy ab ac bc
  have ej : g = j := by unfold onGate at *; omega
  subst j
  have e := gx.1
  rw [e] at jz ⊢
  refine ⟨?_,rfl⟩
  have hh : z.1 = a.1 ∨ z.1 = b.1 ∨ z.1 = c.1 := by unfold onGate at *; simp only [Fin.ext_iff]; omega
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  rcases hh with h|h|h
  · exact .inl (Prod.ext h jz.1)
  · exact .inr (.inl (Prod.ext h (jz.1.trans gb.1.symm)))
  exact .inr (.inr (Prod.ext h (jz.1.trans gc.1.symm)))

abbrev Draw (n r : ℕ) := Slot r → Seed n

def spinAt (a : Wire n r) (x : Draw n r) := spinValue a (x a.1)

def initialThree (S : Set (Wire n r)) : ℝ := by
  classical
  exact average (tensor seedWeight) (fun x : Draw n r => ∏ a ∈ S.toFinset, spinAt a x)

theorem initial_zero (a b w : Wire n r) (ha : isMask a) (hb : isMask b)
    (hab : a.1 ≠ b.1) (hwa : w ≠ a) (hwb : w ≠ b) : initialThree {a,b,w} = 0 := by
  classical
  have hn : a ≠ b := fun h => hab (congrArg Prod.fst h)
  simp only [initialThree,Set.toFinset_insert,Set.toFinset_singleton]
  simp [hn,hwa.symm,hwb.symm]
  by_cases h : a.1 = w.1
  · have he := tensor_zero seedWeight (spinValue b) (spinValue a) (spinValue w)
      b.1 a.1 w.1 hab.symm (by rw [← h]; exact hab.symm) (mask_fair b hb)
    simpa only [spinAt,mul_assoc,mul_left_comm,mul_comm] using he
  simpa only [spinAt,mul_assoc] using tensor_zero seedWeight (spinValue a) (spinValue b)
    (spinValue w) a.1 b.1 w.1 hab h (mask_fair a ha)

def hyperLaw (r : ℕ) (Y : Fin n → Fin n → Bit) :
    PathLaw (Wire n r) (Slot r) (Address n) where
  color := Prod.fst
  entry := Prod.snd
  mask := isMask
  gate := pathGate Y
  mean a := average (tensor seedWeight) (spinAt a)
  corr a b := average (tensor seedWeight) (fun x => spinAt a x * spinAt b x)
  old := initialThree
  layout := by
    intro a b c s hg
    obtain ⟨ma,mb,mc,ab,ac,bc,g,_,_,gb,gc,rfl⟩ := hg
    refine ⟨ma,mb,mc,gc.1.symm,gb.1.trans gc.1.symm,ab,ac,bc,?_⟩
    unfold pathSign
    split <;> simp [signBit]
  privateSlot := fun _ _ _ _ he hc => Prod.ext hc he
  unique := path_unique
  fair := fun a h => (tensor_eval seedWeight (spinValue a) seed_normal a.1).trans (mask_fair a h)
  unit := by
    intro a
    simp only [average,spinAt,← pow_two,spin_unit,mul_one,tensor_one _ seed_normal]
  independent := by
    intro a w ha h
    simpa only [spinAt,mul_one] using tensor_zero seedWeight (spinValue a) (spinValue w)
      (fun _ => 1) a.1 w.1 w.1 h h (mask_fair a ha)
  centered := initial_zero
  valid := by
    intro a b ha
    exact probability_budget _ (spinAt a) (spinAt b) (fun _ => prod_nonneg fun _ _ => seed_pos _)
      (tensor_one _ seed_normal) (fun _ => spin_unit _ _) (fun _ => spin_unit _ _)
      ((tensor_eval _ _ seed_normal a.1).trans (mask_fair a ha))


theorem product_literal (k : Slot r) (hk : ¬privateIndex k) (i j : Fin n) (x : Draw n r) :
    2*spinAt (k,some i,some j) x =
      1+spinAt (k,some i,none) x+spinAt (k,none,some j) x-
        spinAt (k,some i,none) x*spinAt (k,none,some j) x := by
  cases h : (x k).1 i <;> cases g : (x k).2.1 j <;> norm_num [spinAt,spinValue,h,g,hk]

theorem hyper_psd (c : ℝ) (a : Wire n r → ℝ) :
    0 ≤ average (tensor seedWeight) (fun x : Draw n r => (c + ∑ i, a i * spinAt i x)^2) :=
  affine_psd _ (fun _ => prod_nonneg fun _ _ => seed_pos _) spinAt c a

theorem hyper_pair (Y : Fin n → Fin n → Bit) (a b : Wire n r) (h : isMask a) (e : a.1 ≠ b.1) :
    (hyperLaw r Y).corr a b = 0 := (hyperLaw r Y).independent a b h e

theorem path_present (Y : Fin n → Fin n → Bit) (i j : Fin n) (g : ℕ) (h : g+3 ≤ r) :
    let p : Address n := (some i,some j)
    let a : Wire n r := (⟨2*g,by omega⟩,p)
    let b : Wire n r := (⟨2*g+1,by omega⟩,p)
    let c : Wire n r := (⟨2*g+2,by omega⟩,p)
    let s := pathSign Y r p g
    pathGate Y a b c s ∧ pathGate Y b c a s ∧ pathGate Y c a b s := by
  intro p a b c s
  simp only [pathGate,isMask,a,b,c,p,s,Option.isSome_some,Ne,Fin.ext_iff,onGate]
  refine ⟨?_,?_,?_⟩ <;>
    refine ⟨by simp,by simp,by simp,by omega,by omega,by omega,g,h,?_,?_,?_,by simp⟩ <;>
    exact ⟨trivial,by omega,by omega⟩
