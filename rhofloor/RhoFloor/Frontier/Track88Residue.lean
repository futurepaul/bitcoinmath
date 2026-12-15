module

public import RhoFloor.Frontier.Track88Degree

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

variable {n m : ℕ}

def wt {k : ℕ} (x : Cube n) : ZMod k := ∑ i, if x i = 0 then 0 else 1

theorem wt_step {k : ℕ} (x : Cube n) (a : F) :
    wt (k := k) (push a x) = (if a = 0 then 0 else 1) + wt x := by
  simp [wt,push,Fin.sum_univ_succ]

def modThree (a : ZMod 3) (x : Cube n) : F := if wt x = a then 1 else 0

theorem residue_parity (m : ℕ) (hm : 0 < m) (a : ZMod 3) :
    ∑ x : Cube m, modThree a x = if (m : ZMod 3) - 2*a = 0 then 0 else 1 := by
  induction m generalizing a with
  | zero => omega
  | succ m ih =>
    rw [cube_sum]
    have e (x : Cube m) : modThree a (push 1 x) = modThree (a-1) x := by
      simp [modThree,wt_step,eq_sub_iff_add_eq,add_comm]
    have e' (x : Cube m) : modThree a (push 0 x) = modThree a x := by simp [modThree,wt_step]
    simp_rw [e,e']
    by_cases h : 0 < m
    · rw [ih h,ih h,Nat.cast_succ]
      exact (show ∀ i a : ZMod 3,
        (if i-2*a = 0 then (0:F) else 1) + (if i-2*(a-1) = 0 then 0 else 1) =
          if i+1-2*a = 0 then 0 else 1 by decide) m a
    · have : m = 0 := by omega
      subst m
      simp [modThree,wt]
      revert a
      decide

theorem modular_witness (n m : ℕ) (hn : 0 < n) (hm : m = (n+1)/2) :
    2*m ≤ n+1 ∧ ∃ (Q : Cube n → Cube m) (a : ZMod 3), QuadraticList Q ∧
      (m : ZMod 3) - 2*a ≠ 0 ∧ ∀ d, Deg d (modThree a ∘ Q) → n ≤ d := by
  obtain ⟨Q,hq,hp⟩ := pair_route n m hm
  obtain ⟨a,ha⟩ := (show ∀ i : ZMod 3, ∃ a, i-2*a ≠ 0 by decide) m
  refine ⟨by omega,Q,a,hq,ha,?_⟩
  intro d hd
  by_contra! lt
  have h := parity_zero hd lt
  simp only [Function.comp_apply,hp,residue_parity m (by omega),ite_eq_right ha] at h
  exact one_ne_zero h

def wave (i : ZMod 4) : ℝ := if i = 0 then 1 else if i = 2 then -1 else 0

def spectrum (a : Cube n) (r : ZMod 4) := ∑ x, wave (wt x+r)*chi a x

theorem chi_step (a : Cube (n+1)) (b : F) (x : Cube n) :
    chi a (push b x) = sign (a 0*b) * chi (drop a) x := by
  simp [chi,dot,Fin.sum_univ_succ,push,drop,sign_add]

theorem wave_flip (i : ZMod 4) : wave (i+2) = -wave i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases h with rfl|rfl|rfl|rfl <;> simp +decide [wave]

theorem wave_step (a : Cube (n+1)) (r : ZMod 4) :
    spectrum a r = spectrum (drop a) r + sign (a 0) * spectrum (drop a) (r+1) := by
  unfold spectrum
  rw [cube_sum,mul_sum]
  simp [wt_step,chi_step,add_comm,add_assoc,mul_comm,mul_assoc]

theorem quarter_energy (a : Cube n) (r : ZMod 4) :
    spectrum a r ^ 2 + spectrum a (r+1) ^ 2 = 2^n ∧
    (if n % 2 = 1 then spectrum a r ^ 2 = spectrum a (r+1)^2
      else spectrum a r * spectrum a (r+1) = 0) := by
  induction n with
  | zero =>
    simp [spectrum,wt,chi,dot]
    have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by revert r; decide
    rcases h with rfl|rfl|rfl|rfl <;> simp +decide [wave]
  | succ n ih =>
    have e : spectrum (drop a) (r+1+1) = -spectrum (drop a) r := by
      simp [spectrum,← neg_mul,← sum_neg_distrib,← wave_flip,
        show ∀ i : ZMod 4, i+(r+1+1) = i+r+2 from fun i => by ring]
    obtain ⟨h,k⟩ := ih (drop a)
    rw [wave_step,wave_step a (r+1),e,pow_succ (2:ℝ) n]
    split at k <;> split <;> try omega
    all_goals rcases bit (a 0) with h'|h' <;> rw [h'] <;> simp only [Track74.sign_zero,Track74.sign_one] <;>
      constructor <;> nlinarith

end RhoFloor.Track88
