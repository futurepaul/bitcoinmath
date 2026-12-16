module

public import RhoFloor.Frontier.Track96Pads
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
namespace RhoFloor.Track96

open Finset
noncomputable section
abbrev Source (I : Type) := I ⊕ I
abbrev Pin (I : Type) := I × I
abbrev Wire (I : Type) := Source I ⊕ Pin I
abbrev Sample (I : Type) := Source I → Bool

variable {I : Type} [Fintype I] [DecidableEq I]

def prob : Source I → ℝ := Sum.elim (fun _ => 2/3) (fun _ => 3/4)
def bit (i : Source I) (x : Sample I) : ℝ := if x i then 1 else 0
def density (x : Sample I) := ∏ i, if x i then prob i else 1-prob i
def avg (f : Sample I → ℝ) := ∑ x, density x * f x
def spin (w : Wire I) (x : Sample I) : ℝ :=
  w.elim (fun i => 1-2*bit i x) (fun p => 1-2*bit (.inl p.1) x*bit (.inr p.2) x)
def mean (w : Wire I) := avg (spin w)
def pair (u v : Wire I) := avg (fun x => spin u x * spin v x)
def base (u v w : Wire I) := avg (fun x => spin u x * spin v x * spin w x)

def Inc (i : Source I) (p : Pin I) := i = .inl p.1 ∨ i = .inr p.2
def Apart (p q : Pin I) := p.1 ≠ q.1 ∧ p.2 ≠ q.2
def Far (p : Pin I) : Wire I → Prop := Sum.elim (fun i => ¬Inc i p) (Apart p)

omit [Fintype I] [DecidableEq I] in
theorem spin_sq (w : Wire I) (x : Sample I) : spin w x ^ 2 = 1 := by
  rcases w with i|p
  · cases e : x i <;> norm_num [spin,bit,e]
  cases a : x (.inl p.1) <;> cases b : x (.inr p.2) <;> norm_num [spin,bit,a,b]

omit [DecidableEq I] in
theorem density_pos (x : Sample I) : 0 < density x := by
  apply prod_pos
  rintro (i|i) _
  all_goals unfold prob; split <;> norm_num

theorem total_mass : (∑ x : Sample I, density x) = 1 := by
  let f := fun i : Source I => fun b : Bool => if b then prob i else 1-prob i
  change (∑ x : Sample I, ∏ i, f i (x i)) = 1
  rw [← Fintype.prod_sum f]
  exact prod_eq_one fun i _ => by simp [f]

def toggle (i : Source I) (x : Sample I) := Function.update x i (!x i)

theorem factor (i : Source I) (f : Sample I → ℝ) (h : ∀ x, f (toggle i x) = f x) :
    avg (fun x => bit i x * f x) = prob i * avg f := by
  let e : Sample I ≃ Sample I := Function.Involutive.toPerm (toggle i) (by
    intro x
    simp [toggle])
  let g := fun x => density x * ((bit i x-prob i)*f x)
  have anti (x) : g (e x) = -g x := by
    change g (toggle i x) = _
    unfold g density
    rw [h,← prod_erase_mul _ _ (mem_univ i),← prod_erase_mul univ
      (fun j => if x j then prob j else 1-prob j) (mem_univ i)]
    have eq : (∏ j ∈ univ.erase i, if toggle i x j then prob j else 1-prob j) =
        ∏ j ∈ univ.erase i, if x j then prob j else 1-prob j := by
      apply prod_congr rfl
      intro j hj
      simp [toggle,(mem_erase.mp hj).1]
    rw [eq]
    cases hx : x i <;> simp [bit,toggle,hx] <;> ring
  have he := Equiv.sum_comp e g
  simp only [anti,sum_neg_distrib] at he
  have hz : (∑ x, g x) = 0 := by linarith
  unfold avg
  rw [mul_sum,← sub_eq_zero,← sum_sub_distrib]
  exact (sum_congr rfl (g := g) (by intro x _; unfold g; ring)).trans hz

theorem bit_avg (i : Source I) : avg (bit i) = prob i := by
  simpa [avg,total_mass] using factor i (fun _ => 1) (by simp)

theorem pin_fair (p : Pin I) : mean (.inr p) = 0 := by
  have he := factor (.inl p.1) (bit (.inr p.2)) (by simp [bit,toggle])
  rw [bit_avg] at he
  unfold avg at he
  simp only [mean,spin,Sum.elim_inr,avg,mul_sub,mul_one,sum_sub_distrib,total_mass]
  have eq : (∑ x, density x * (2*bit (.inl p.1) x*bit (.inr p.2) x)) =
      2*∑ x, density x * (bit (.inl p.1) x*bit (.inr p.2) x) := by
    rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
  rw [eq,he]
  norm_num [prob]

theorem fair_factor (p : Pin I) (f : Sample I → ℝ)
    (hl : ∀ x, f (toggle (.inl p.1) x) = f x)
    (hr : ∀ x, f (toggle (.inr p.2) x) = f x) :
    avg (fun x => spin (.inr p) x*f x) = 0 := by
  have he := factor (.inl p.1) (fun x => bit (.inr p.2) x*f x)
    (by intro x; rw [hl]; simp [bit,toggle])
  rw [factor _ f hr] at he
  have eq : avg (fun x => spin (.inr p) x*f x) = avg f -
      2 * avg (fun x => bit (.inl p.1) x * (bit (.inr p.2) x*f x)) := by
    unfold avg
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => by simp only [spin,Sum.elim_inr]; ring)
  rw [eq,he]
  simp only [prob,Sum.elim_inl,Sum.elim_inr]
  ring

omit [Fintype I] in
private theorem unchanged {p : Pin I} {w : Wire I} (h : Far p w) (i : Source I)
    (hi : Inc i p) (x : Sample I) : spin w (toggle i x) = spin w x := by
  rcases w with j|q
  · have hn : j ≠ i := by rintro rfl; exact h hi
    simp [spin,bit,toggle,hn]
  change Apart p q at h
  rcases hi with rfl|rfl <;> simp [spin,bit,toggle,h.1.symm,h.2.symm]

theorem disjoint_pair (p : Pin I) (w : Wire I) (h : Far p w) : pair (.inr p) w = 0 :=
  fair_factor p _ (unchanged h _ (Or.inl rfl)) (unchanged h _ (Or.inr rfl))

theorem disjoint_triple (p : Pin I) (v w : Wire I) (hv : Far p v) (hw : Far p w) :
    base (.inr p) v w = 0 := by
  simp only [base,mul_assoc]
  apply fair_factor
  · intro x
    rw [unchanged hv _ (Or.inl rfl),unchanged hw _ (Or.inl rfl)]
  intro x
  rw [unchanged hv _ (Or.inr rfl),unchanged hw _ (Or.inr rfl)]

theorem pair_flip (u v : Wire I) : pair u v = pair v u := by simp only [pair,mul_comm]
theorem pair_self (u : Wire I) : pair u u = 1 := by
  simp only [pair,← sq,spin_sq,avg,mul_one,total_mass]

private theorem incident_bit (p : Pin I) (i : Source I) (hi : Inc i p) :
    avg (fun x => bit i x * spin (.inr p) x) = prob i - 1 := by
  have eq : avg (fun x => bit i x * spin (.inr p) x) =
      avg (bit i) + mean (.inr p) - (∑ x : Sample I, density x) := by
    unfold mean avg
    rw [← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    rcases hi with rfl|rfl
    · cases h : x (.inl p.1) <;> simp [spin,bit,h]
    cases h : x (.inr p.2) <;> simp [spin,bit,h]
  rw [eq,bit_avg,pin_fair,total_mass,add_zero]

theorem shared_left (p q : Pin I) (hl : p.1 = q.1) (hr : p.2 ≠ q.2) :
    pair (.inr p) (.inr q) = 1/2 := by
  have he := factor (.inr p.2) (fun x => bit (.inl q.1) x*spin (.inr q) x)
    (by simp [spin,bit,toggle,Ne.symm hr])
  rw [incident_bit q _ (Or.inl rfl)] at he
  have eq : pair (.inr p) (.inr q) = mean (.inr q) -
      2*avg (fun x => bit (.inr p.2) x * (bit (.inl q.1) x*spin (.inr q) x)) := by
    unfold pair mean avg
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl (fun x _ => by simp only [spin,Sum.elim_inr,hl]; ring)
  rw [eq,he,pin_fair]
  norm_num [prob]

theorem shared_right (p q : Pin I) (hr : p.2 = q.2) (hl : p.1 ≠ q.1) :
    pair (.inr p) (.inr q) = 1/3 := by
  have he := factor (.inl p.1) (fun x => bit (.inr q.2) x*spin (.inr q) x)
    (by simp [spin,bit,toggle,Ne.symm hl])
  rw [incident_bit q _ (Or.inr rfl)] at he
  have eq : pair (.inr p) (.inr q) = mean (.inr q) -
      2*avg (fun x => bit (.inl p.1) x * (bit (.inr q.2) x*spin (.inr q) x)) := by
    unfold pair mean avg
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl (fun x _ => by simp only [spin,Sum.elim_inr,hr]; ring)
  rw [eq,he,pin_fair]
  norm_num [prob]
