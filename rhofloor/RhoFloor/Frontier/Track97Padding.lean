module
public import RhoFloor.Frontier.Track97Processor

@[expose] public section
noncomputable section
namespace RhoFloor.Track97
open Real Filter

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Language := (n : ℕ) → Word n → ZMod 2

-- The supplied machine semantics count accepting paths, with one fixed code per language.
def ParityClass (paths : ℕ → (m : ℕ) → Word m → ℕ)
    (work : ℕ → ℕ → ℕ) (L : Language) : Prop :=
  ∃ code p : ℕ, ∀ m : ℕ, work code m ≤ (m+2)^p ∧
    ∀ x, L m x = (paths code m x : ZMod 2)

theorem processor_member {paths : ℕ → (m : ℕ) → Word m → ℕ} {work : ℕ → ℕ → ℕ}
    {V : Language} (code : ℕ) (jobs : ℕ → ℕ)
    (budget : ∀ m, work code m ≤ (m+2)^100)
    (test : (m : ℕ) → Word m → Fin (jobs m) → Word m → ZMod 2)
    (operational : ∀ m x, V m x = ∏ i, ∑ p, test m x i p)
    (joint : ∀ m x, (paths code m x : ZMod 2) =
      ∑ f : Fin (jobs m) → Word m, ∏ i, test m x i (f i)) :
    ParityClass paths work V := by
  refine ⟨code,100,fun m => ⟨budget m,?_⟩⟩
  intro x
  rw [joint,parity_paths,operational]

theorem power_padding {γ : ℝ} (hg : 0 < γ) (p : ℕ) :
    ∃ K : ℕ, p ≤ K ∧ ∀ m : ℕ,
      (m+2)^p ≤ ⌊(((m+2)^K:ℕ):ℝ)^γ⌋₊ ∧ (m+2)^p ≤ ((m+2)^K)^20 ∧
      (m+2)^p ≤ (m+2)^K := by
  obtain ⟨K,hK⟩ := exists_nat_gt (max (p:ℝ) (p/γ))
  rw [max_lt_iff, div_lt_iff₀ hg] at hK
  have h : p ≤ K := by exact_mod_cast hK.1.le
  refine ⟨K,h,?_⟩
  intro m
  have hk : (m+2)^p ≤ (m+2)^K := Nat.pow_le_pow_right (by omega) h
  refine ⟨Nat.le_floor ?_,hk.trans (Nat.le_self_pow (by decide) _),hk⟩
  rw [Nat.cast_pow, Nat.cast_pow, ← rpow_natCast_mul (by positivity), ← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (by norm_cast; omega) hK.2.le

-- Printing one padded job is charged to the builder clock, including canonical fill.
abbrev Printer := (code n m : ℕ) → Word m → Word n

def Reduces (print : Printer) (ticks : ℕ → ℕ → ℕ → ℕ) (L V : Language) : Prop :=
  ∃ code K d : ℕ, ∀ m, ticks code ((m+2)^K) m ≤ (m+2)^d ∧
    ∀ x, L m x = V ((m+2)^K) (print code _ m x)

theorem parity_complete {γ : ℝ} (hg : 0 < γ)
    (paths : ℕ → (m : ℕ) → Word m → ℕ) (work : ℕ → ℕ → ℕ) (V : Language)
    (member : ParityClass paths work V)
    (print : Printer) (ticks : ℕ → ℕ → ℕ → ℕ)
    (fast : ∀ code K, ∃ d : ℕ, ∀ m : ℕ, ticks code ((m+2)^K) m ≤ (m+2)^d)
    (simulate : ∀ code n m, work code m ≤ n → work code m ≤ ⌊(n:ℝ)^γ⌋₊ →
      work code m ≤ n^20 → ∀ x, V n (print code n m x) = (paths code m x : ZMod 2)) :
    ParityClass paths work V ∧ ∀ L, ParityClass paths work L → Reduces print ticks L V := by
  refine ⟨member,?_⟩
  rintro L ⟨code,p,h⟩
  obtain ⟨K,_,pad⟩ := power_padding hg p
  obtain ⟨d,time⟩ := fast code K
  refine ⟨code,K,d,fun m => ⟨time m,?_⟩⟩
  intro x
  obtain ⟨guess,run,space⟩ := pad m
  have hw := (h m).1
  exact ((h m).2 x).trans (simulate code _ m (hw.trans space) (hw.trans guess)
    (hw.trans run) x).symm

theorem volume_upper (vol : ℕ → ℕ → ℕ) (gates pins : ℕ → ℕ) (d : ℕ)
    (unroll : ∀ n, gates n + pins n ≤ n^d)
    (union : ∀ n t, vol n t ≤ t * (4*(gates n + 2*gates n + pins n))) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, vol n t ≤ t * n^(d+1) := by
  filter_upwards [eventually_ge_atTop 12] with n hn
  intro t
  refine (union n t).trans (Nat.mul_le_mul_left _ ?_)
  rw [pow_succ]
  have := Nat.mul_le_mul_left (n^d) hn
  have := unroll n
  omega

end RhoFloor.Track97
