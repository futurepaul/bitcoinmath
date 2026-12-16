module
public import RhoFloor.Frontier.Track120Oracle

@[expose] public section
noncomputable section
namespace RhoFloor.Track120
open Track113 Track117 Finset Filter MeasureTheory
open scoped Classical ENNReal

theorem rounds (k h : ℕ) (hk : 1 ≤ k) :
    h+(k-1) = (k+h)-1 ∧ k+h-(h+(k-1)) = 1 := by omega

-- A new row is drawn with its own law after every successful history.
theorem fresh_round {H R : Type} [Fintype H] [Fintype R] (past : H → ℝ)
    (next : R → ℝ) (ok : H → Prop) (bad : H → R → Prop) (δ : ℝ)
    (nn : ∀ h, 0 ≤ past h) (bound : ∀ h, ok h → (∑ r, if bad h r then next r else 0) ≤ δ) :
    (∑ h, ∑ r, if ok h ∧ bad h r then past h * next r else 0) ≤
      (∑ h, if ok h then past h else 0) * δ := by
  rw [sum_mul]
  apply sum_le_sum
  intro h _
  by_cases o : ok h
  · simpa [o,mul_sum] using mul_le_mul_of_nonneg_left (bound h o) (nn h)
  simp [o]

-- Store the old subset index, answer and end-of-batch marker alongside
-- each literal position. The recovered term determines the row.
def decodeRows {R : Type} (w q : ℕ) (atPos : Fin q → Fin w → R)
    (log : Record w q) (fixed : R → Bool × Fin (w+1)) (r : R) :=
  if hx : ∃ i, atPos i (log i).1 = r then
    (true, (log (Classical.choose hx)).2.1) else fixed r

theorem restore_rows {R : Type} (w q : ℕ) (atPos : Fin q → Fin w → R)
    (log : Record w q) (orig fixed : R → Bool × Fin (w+1))
    (live : ∀ i, orig (atPos i (log i).1) = (true,(log i).2.1))
    (unchanged : ∀ r, (∀ i, atPos i (log i).1 ≠ r) → fixed r = orig r) :
    decodeRows w q atPos log fixed = orig := by
  funext r
  unfold decodeRows
  split
  next h =>
    have u := live (Classical.choose h)
    rw [Classical.choose_spec h] at u
    exact u.symm
  next h => exact unchanged r (by simpa using h)

theorem recover_batches (q : ℕ) (old new : ℕ → ℕ → Prop) (term : ℕ → ℕ)
    (first : ∀ t < q, ∀ j < term t, ¬old t j)
    (refine : ∀ t < q, ∀ j, new t j → old t j)
    (retain : ∀ t < q, new t (term t)) :
    ∀ t < q, IsLeast {i | new t i} (term t) :=
  fun t h => recover_first _ _ _ (first t h) (refine t h) (retain t h)

-- Counts and the common address factor determine the mass ratio.
theorem projection_bound {R : Type} [Fintype R] (w t : ℕ) (p : ℝ) (hp : 0 < p) (small : p < 1)
    (weight : R → ℝ) (pos : ∀ r, 0 ≤ weight r) (unit : ∑ r, weight r = 1)
    (long : Finset R) (len : R → ℕ) (batch : ∀ r ∈ long, len r ∈ Ico t (t+w))
    (code : ∀ q, R → R × Record w q) (decode : ∀ q, R × Record w q → R)
    (restore : ∀ r ∈ long, decode (len r) (code (len r) r) = r)
    (counts : ∀ r ∈ long, ∃ a b : ℕ, ∃ c : ℝ,
      weight r = c*(p^(a+len r)*(1-p)^b) ∧
      weight (code (len r) r).1 = c*(p^a*(1-p)^(b+len r))) :
    ∑ r ∈ long, weight r ≤ ∑ q ∈ Ico t (t+w), switchBase w p ^ q := by
  apply switching_bound w t p hp small weight pos unit long len batch code decode restore
  intro r hr
  obtain ⟨a,b,c,x,y⟩ := counts r hr
  rw [x,y,mass_ratio p small]; ring

theorem batch_margin (b w M : ℝ) (size : 0 ≤ b) (many : 1 < M)
    (room : 4*w*(b-1) ≤ M-1) :
    b/4 ≤ b/3*(1-w*(b-1)/(M-1)) := by
  have h : w*(b-1)/(M-1) ≤ 1/4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  nlinarith

theorem protected_probability {B : Type} [Fintype B] (μ z : B → ℝ) (b : ℝ) (pos : 0 < b)
    (nn : ∀ i, 0 ≤ μ i) (total : ∑ i, μ i = 1) (cap : ∀ i, z i ≤ b)
    (mean : b/4 ≤ ∑ i, μ i*z i) :
    1/8 ≤ ∑ i, if b/8 ≤ z i then μ i else 0 := by
  have e (i) : μ i*z i ≤ μ i*(b/8) + (if b/8 ≤ z i then μ i else 0)*b := by
    have h := nn i
    split <;> nlinarith [cap i]
  have t := mean.trans (sum_le_sum (s := univ) (fun i _ => e i))
  rw [sum_add_distrib,← sum_mul,← sum_mul,total] at t
  exact le_of_mul_le_mul_right (by linarith) pos

theorem protected_finish (b w hits cert : ℕ) (few : 32*hits < b) (many : b ≤ 8*cert) :
    3*b ≤ 32*(cert-hits) ∧ (hits + b)*w ≤ 2*b*w := by
  exact ⟨by omega,Nat.mul_le_mul_right _ (by omega)⟩

theorem discovery (K Q : ℝ) (pos : 0 < K) (room : 2*Q ≤ K) : 1/(K-Q) ≤ 2/K := by
  rw [div_le_div_iff₀ (by linarith) pos]; linarith

theorem posterior (m a : ℝ) (pos : 0 < m) (room : 2*a ≤ m) :
    m/(m+(m-a)) = 1/(2-a/m) ∧ 1/(2-a/m) ≤ 2/3 := by
  have t : a/m ≤ 1/2 := by rw [div_le_iff₀ pos]; linarith
  constructor
  · have e : 0 < 2-a/m := by linarith
    have d : 0 < m+(m-a) := by linarith
    rw [div_eq_div_iff d.ne' e.ne']
    field_simp
    ring
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem posterior_product {I : Type} (s : Finset I) (p : I → ℝ)
    (nn : ∀ i ∈ s, 0 ≤ p i) (h : ∀ i ∈ s, p i ≤ 2/3) :
    ∏ i ∈ s, p i ≤ (2/3:ℝ)^s.card := by
  simpa only [prod_const] using prod_le_prod₀ nn h

-- The index 0 stands for unrestricted level one. Positive indices encode
-- machines with bounded query length or bounded syntactic dependency depth.
def trial (k h m : ℕ) := Nat.pair k (Nat.pair h m)

theorem one_oracle {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : ℕ) (raw : Ω → Row → ℕ) (sat : Ω → Rule)
    (NP UP : Ω → Set Language) (Sigma : ℕ → Ω → Set Language)
    (target : ℕ → Ω → Language) (co : Ω → Set Language)
    (bounded : ℕ → ℕ → Ω → Set Language)
    (codes : ∀ o, ∀ L ∈ NP o, ∃ c : Input → Row,
      (∀ x, raw o (c x) < 2^((c x).1^D)) ∧
      (∀ x, L x = true ↔ active D (raw o) (sat o) (c x)) ∧
      (∀ U : Language, (∀ x, U x = true ↔
        ∃! a : Fin (2^((c x).1^D)), answers D (raw o) (sat o) (c x) a) → U ∈ UP o))
    (forget : ∀ o, UP o ⊆ NP o) (trees : ∀ d ≥ 1, ∀ o, target d o ∈ Sigma d o)
    (success : ℕ → ℕ → Set Ω)
    (unrestricted : ∀ o, target 1 o ∈ co o → ∃ m, ∀ᶠ n in atTop, o ∈ success (trial 0 0 m) n)
    (access : ∀ k ≥ 1, ∀ h o, target (k+h) o ∈ bounded k h o →
      ∃ m, ∀ᶠ n in atTop, o ∈ success (trial k h m) n)
    (tails : ∀ j, ∀ᶠ n in atTop, μ (success j n) ≤ ENNReal.ofReal (2*(1/2:ℝ)^n)) :
    ∃ o, NP o = UP o ∧ (∀ d ≥ 1, target d o ∈ Sigma d o) ∧ target 1 o ∉ co o ∧
      (∀ k ≥ 1, ∀ h, target (k+h) o ∉ bounded k h o) ∧
      ∀ j, ∀ᶠ n in atTop, o ∉ success j n := by
  obtain ⟨o,ho⟩ := simultaneous_failure μ success tails
  refine ⟨o,Set.Subset.antisymm ?_ (forget o),fun d hd => trees d hd o,?_,?_,ho⟩
  · intro L h
    obtain ⟨c,hc,rep,compile⟩ := codes o L h
    exact compile L fun x => (rep x).trans (unique_witness D _ _ _ (hc x)).symm
  · intro h
    obtain ⟨m,a⟩ := unrestricted o h
    obtain ⟨n,b,c⟩ := (a.and (ho (trial 0 0 m))).exists
    exact c b
  intro k hk h bad
  obtain ⟨m,a⟩ := access k hk h o bad
  obtain ⟨n,b,c⟩ := (a.and (ho (trial k h m))).exists
  exact c b

end RhoFloor.Track120
