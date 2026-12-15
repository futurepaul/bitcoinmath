module
public import RhoFloor.Frontier.Track52Characters
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace RhoFloor.Track91
open RhoFloor.Frontier.Track52 Finset

variable {k j : ℕ} {e : ZMod 3}

theorem field_model : Fintype.card F4 = 4 ∧ f4Omega^2 + f4Omega + 1 = 0 ∧
    f4Omega ≠ 1 ∧ (∀ a b c d : ZMod 2, (⟨a,b⟩ : F4)*⟨c,d⟩ =
      ⟨a*c + b*d,a*c + (a+b)*(c+d)⟩) := by
  refine ⟨f4_card,?_⟩
  decide +kernel

def nz {X Y : Type} [Fintype X] [Zero Y] [DecidableEq Y] (a : X → Y) :=
  univ.filter fun x => a x ≠ 0

theorem in_nz {X Y : Type} [Fintype X] [Zero Y] [DecidableEq Y] {a : X → Y} {x : X} :
    x ∈ nz a ↔ a x ≠ 0 := by simp [nz]

def phase (e : ZMod 3) (f x : V3 k) := f4OmegaPow (e * (f ⬝ᵥ x))

def dft (e : ZMod 3) (a : V3 k → F4) (f : V3 k) := ∑ x, phase e f x * a x

theorem phase_add (e : ZMod 3) (f g x : V3 k) :
    phase e (f+g) x = phase e f x * phase e g x := by
  rw [phase,add_dotProduct,mul_add,f4OmegaPow_add]; rfl

theorem phase_symm (e : ZMod 3) (f x : V3 k) : phase e f x = phase e x f := by
  rw [phase,phase,dotProduct_comm]

theorem phase_prod (e : ZMod 3) (f x : V3 k) :
    phase e f x = ∏ i, f4OmegaPow (e*(f i*x i)) := by
  unfold phase dotProduct
  rw [Finset.mul_sum]
  have h (s : Finset (Fin k)) : f4OmegaPow (∑ i ∈ s, e*(f i*x i)) =
      ∏ i ∈ s, f4OmegaPow (e*(f i*x i)) := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty,prod_empty]; rfl
    | insert i s hi ih => rw [sum_insert hi,prod_insert hi,f4OmegaPow_add,ih]
  exact h _

theorem delta (he : e ≠ 0) (x a : ZMod 3) :
    ∑ t : ZMod 3, f4OmegaPow (e*(t*x)) * f4OmegaPow (-(e*(t*a))) =
      if x=a then 1 else 0 := by
  rw [sum_z3]
  revert x a he
  revert e
  decide +kernel

theorem orthogonality (he : e ≠ 0) (f g : V3 k) :
    ∑ x, phase e f x * phase (-e) x g = if f=g then 1 else 0 := by
  have hh (x : V3 k) : phase e f x * phase (-e) x g =
      ∏ i, f4OmegaPow (e*(x i*f i)) * f4OmegaPow (-(e*(x i*g i))) := by
    rw [phase_symm e,phase_prod,phase_prod,prod_mul_distrib]
    simp only [neg_mul]
  simp only [hh]
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => ZMod 3)
    (fun i t => f4OmegaPow (e*(t*f i)) * f4OmegaPow (-(e*(t*g i))))]
  simp only [delta he]
  split
  · subst g; simp
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem inversion (he : e ≠ 0) (a : V3 k → F4) : dft e (dft (-e) a) = a := by
  funext f
  unfold dft
  simp only [Finset.mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← Finset.sum_mul,orthogonality he,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

def part (a : V3 k → F4) (i : Fin k) (z : ZMod 3) (x : V3 k) :=
  if x i = z then a x else 0

theorem slice_dft (he : e ≠ 0) (a : V3 k → F4) (i : Fin k) (z : ZMod 3) (f : V3 k) :
    dft e (part a i z) f =
      ∑ t, dft e a (f + Pi.single i t) * f4OmegaPow (-(e*(t*z))) := by
  unfold dft
  simp only [Finset.sum_mul,phase_add]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have hh (t : ZMod 3) : phase e (Pi.single i t) x = f4OmegaPow (e*(t*x i)) := by
    rw [phase,single_dotProduct]
  simp only [hh,mul_right_comm (phase e f x) _ (a x),mul_assoc (phase e f x * a x),
    ← Finset.mul_sum,delta he]
  by_cases h : x i = z <;> simp [part,h]

private theorem split_support {a : V3 k → F4} (ha : a ≠ 0) (hz : dft e a 0 = 0) :
    ∃ x ∈ nz a, ∃ y ∈ nz a, x ≠ y := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ha
  change a x ≠ 0 at hx
  refine ⟨x,in_nz.mpr hx,?_⟩
  by_contra! h
  apply hx
  have hu : ∑ z, a z = 0 := by
    simpa [dft,phase,show f4OmegaPow 0 = 1 from rfl] using hz
  rwa [Fintype.sum_eq_single x (fun y hy => Classical.byContradiction fun hn =>
    hy (h y (in_nz.mpr hn)).symm)] at hu

private theorem slice_zero (he : e ≠ 0) {a : V3 k → F4}
    (hz : ∀ f, (nz f).card ≤ j+1 → dft e a f = 0)
    (i : Fin k) (z : ZMod 3) : ∀ f, (nz f).card ≤ j → dft e (part a i z) f = 0 := by
  intro f hf
  rw [slice_dft he]
  apply sum_eq_zero
  intro t _
  have hs : nz (f+Pi.single i t) ⊆ insert i (nz f) := by
    intro l hl
    by_cases h : l=i
    · exact mem_insert.mpr (Or.inl h)
    have hn := in_nz.mp hl
    rw [Pi.add_apply,Pi.single_eq_of_ne h,add_zero] at hn
    exact mem_insert_of_mem (in_nz.mpr hn)
  rw [hz _ ((card_le_card hs).trans ((card_insert_le ..).trans (Nat.succ_le_succ hf))),zero_mul]

theorem vanishing_size (he : e ≠ 0) (a : V3 k → F4) (ha : a ≠ 0)
    (hz : ∀ f, (nz f).card ≤ j → dft e a f = 0) : 2^(j+1) ≤ (nz a).card := by
  induction j generalizing a with
  | zero =>
    obtain ⟨x,hx,y,hy,hxy⟩ := split_support ha (hz 0 (by simp [nz]))
    exact one_lt_card.mpr ⟨x,hx,y,hy,hxy⟩
  | succ j ih =>
    obtain ⟨x,hx,y,hy,hxy⟩ := split_support ha (hz 0 (by simp [nz]))
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
    have lb (w) (hw : w ∈ nz a) : 2^(j+1) ≤ (nz (part a i (w i))).card :=
      ih _ (fun eq => in_nz.mp hw (by simpa [part] using congrFun eq w)) (slice_zero he hz _ _)
    have aux {w z} (hw : w ∈ nz (part a i z)) : w ∈ nz a ∧ w i = z := by
      by_cases h : w i = z
      · exact ⟨in_nz.mpr (by simpa [part,h] using in_nz.mp hw),h⟩
      exact (in_nz.mp hw (ite_eq_right h)).elim
    have hd : Disjoint (nz (part a i (x i))) (nz (part a i (y i))) :=
      disjoint_left.mpr fun _ h g => hi ((aux h).2.symm.trans (aux g).2)
    rw [pow_succ,mul_two]
    apply (Nat.add_le_add (lb _ hx) (lb _ hy)).trans
    rw [← card_union_of_disjoint hd]
    exact card_le_card (union_subset (fun _ h => (aux h).1) (fun _ h => (aux h).1))

theorem low_weight_sample (he : e ≠ 0) {u : ℕ} {a : V3 k → F4} (ha : a ≠ 0)
    (hu : (nz a).card ≤ u) : ∃ f, (nz f).card ≤ Nat.log 2 u ∧ dft e a f ≠ 0 := by
  by_contra! h
  exact (Nat.lt_pow_succ_log_self (show 1 < 2 by decide) u).not_ge
    ((vanishing_size he a ha h).trans hu)

def differences (k : ℕ) (x : V3 k) : F4 :=
  if x ∈ Fintype.piFinset (fun _ : Fin k => ({0,1} : Finset (ZMod 3))) then 1 else 0

theorem sampling_sharp (j : ℕ) (e : ZMod 3) :
    (nz (differences (j+1))).card = 2^(j+1) ∧
    ∀ f, (nz f).card ≤ j → dft e (differences (j+1)) f = 0 := by
  let p := fun _ : Fin (j+1) => ({0,1} : Finset (ZMod 3))
  have hn : nz (differences (j+1)) = Fintype.piFinset p := by
    ext x
    rw [in_nz]
    change (if x ∈ Fintype.piFinset p then (1 : F4) else 0) ≠ 0 ↔ _
    split <;> simp_all
  refine ⟨by rw [hn,Fintype.card_piFinset]; simp [p],?_⟩
  intro f hf
  have hv : ∃ i, f i = 0 := by
    by_contra! h
    have : nz f = univ := eq_univ_of_forall (fun i => in_nz.mpr (h i))
    rw [this,card_univ,Fintype.card_fin] at hf
    omega
  obtain ⟨i,hi⟩ := hv
  have eq : dft e (differences (j+1)) f = ∑ x ∈ Fintype.piFinset p, phase e f x := by
    unfold dft differences
    simp only [mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
    rfl
  rw [eq]
  simp only [phase_prod]
  rw [← prod_univ_sum p (fun i t => f4OmegaPow (e*(f i*t)))]
  apply prod_eq_zero (mem_univ i)
  rw [show p i = {0,1} from rfl,sum_insert (by decide),sum_singleton,hi,zero_mul,zero_mul,f4_double]

end RhoFloor.Track91
