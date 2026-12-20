module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Sharp field-scalar group sums for multiplicative-derivative phases

Fix a modulus `p ≥ 1` (`NeZero p`; primality is never used), `n`, and write
`e_p(u) = exp(2πi u/p)`. For pairwise disjoint coordinate groups `G_j ⊆ Fin n` (`j ∈ J`,
`|J| = k`), scalars `h_j ≠ 0` and weights `|c_{j,t}| ≤ 1` put
`ψ_j(z) = ∑_{t ∈ G_j} c_{j,t} e_p(-h_j z_t)` and `L(F) = E_z F(z) ∏_{j ∈ J} ψ_j(z)`.
`PhaseDeg r F` is the multiplicative-derivative class: `F` is a constant of modulus `≤ 1` for
`r = 0`, and `‖F‖ ≤ 1` with every `z ↦ F(z+w) conj F(z)` in `PhaseDeg (r-1)` otherwise.

The modulus `p = 1` is allowed but degenerate: `ZMod 1` is trivial, so no scalar `h_j ≠ 0`
exists and `Admissible` data with `|J| = k ≥ 1` cannot exist. Every statement with `k ≥ 1` is
therefore vacuous at `p = 1`, and the nontrivial regime is `p ≥ 2`.

Results (all kernel-checked here, axioms `propext`, `Classical.choice`, `Quot.sound`).

1. `norm_gsum_le`: `PhaseDeg r F → |L(F)| ≤ H(r,k) = (4·3^r)^k √(k!)`, uniformly in `n`.
2. `phaseDeg_ep_eval`: `e_p(P)` with `deg P ≤ r` lies in `PhaseDeg r` (every commutative-ring
   degree drop `deg(P(·+w) - P) ≤ deg P - 1`). Hence `norm_fourier_groupsum_le`, the bound in the
   frequency form `|∑_i (∏_j c_{j,i_j}) F̂(∑_j h_j e_{i_j})| ≤ (4·3^r)^k √(k!)` (`gsum_eq_fourier`),
   and the level-one case `sum_norm_Fhat_single_poly_le`: `∑_{t ∈ G} |F̂(h e_t)| ≤ 4·3^r`.
3. Ingredients: one-group Bessel (`bessel_grp`) peeled across groups (`norm_Qf_le`), so no
   multi-index Bessel inequality is assumed; freezing (`PhaseDeg.freeze`, `Fr_gsum`); the
   coloring decoupling of the off-diagonal part (`off_diag`, `offdiag_term`); the derivative
   split into `2k` groups (`deriv_split`, `admissible_split`); and the closing arithmetic
   `4^k H(r,2k) ≤ (8/9) H(r+1,k)²`, `∑_{∅ ≠ S ⊆ J} H(r,k-|S|)² ≤ H(r,k)²/15`.

The proof is the sharp product closure of Seam 63X, Loop 1: expand `|L|²` by inclusion–exclusion
over forced coincidences, bound each coincidence energy by freezing and Bessel, and bound the
fully distinct part by a random coloring followed by the field derivative, which lowers the
degree and doubles the number of groups.

Relation to earlier formal work. Round 62L-B (Lane 55X) proves the derivative identity and
conditional step lemmas whose box and fixed-index bounds are hypotheses, with recursion bound
`CF r k ≤ 2^{2^r (k+3)²}`. It does not close the induction for polynomial phases. Here the
induction is closed unconditionally, and the constant is singly exponential in `r`
(`4·3^r` against `2^{16·2^r}` at `k = 1`). Informally, with `r = (p-1)d` this is the
field-scalar input that the Seam 63X program needs for degree `d = o(log n)` at `p = 2` and
`d = o(√log n)` for fixed odd `p`. That application is unformalized context: no asymptotic
statement in `d` or `n` is proved in this file.

Scope. This is only the field-scalar half of the 63X growing-degree engine. The singular
Boolean diagonal for the punctured block measures (63X Loops 2–3) is not formalized, so no
Boolean isolation bound is derived here. Nothing here gives depth-two `AC⁰[p]` isolation above
`1/3`, unrestricted formula isolation, or any statement about width-two semantic refutations
(Lane N). The class `PhaseDeg r` is larger than classical phases: for example
`z ↦ i^{z_1 + ⋯ + z_n}` on `(ℤ/2)^n` has multiplicative degree two (not formalized here). The
theorem applies to every member of the class, but no consequence for non-classical phases is
claimed beyond the stated bound.
-/

@[expose] public section

namespace RhoFloor.PhaseGroupSumIsolation

open Finset

/-! ## §1 The additive character `e_p` -/

section Character

variable {p : ℕ} [NeZero p]

/-- `e_p(z) = exp(2πi z/p)` on `ZMod p`, as a complex number of modulus one. -/
noncomputable def ep (p : ℕ) [NeZero p] (z : ZMod p) : ℂ := (ZMod.toCircle z : ℂ)

theorem norm_ep (z : ZMod p) : ‖ep p z‖ = 1 := Circle.norm_coe _

theorem ep_add (a b : ZMod p) : ep p (a + b) = ep p a * ep p b := by
  simp only [ep, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem ep_zero : ep p 0 = 1 := by simp [ep, AddChar.map_zero_eq_one]

theorem star_ep (z : ZMod p) : star (ep p z) = ep p (-z) := by
  rw [ep, ep, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rfl

theorem ep_ne_one {h : ZMod p} (hh : h ≠ 0) : ep p h ≠ 1 := by
  intro h1
  have h0 : ep p h = ep p 0 := by rw [h1, ep_zero]
  exact hh (ZMod.injective_toCircle (Subtype.ext h0))

end Character

/-! ## §2 Uniform averages -/

section Avg

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Uniform average of a complex function on a finite type. -/
noncomputable def avg (f : α → ℂ) : ℂ := (Fintype.card α : ℂ)⁻¹ * ∑ x, f x

/-- Uniform average of a real function on a finite type. -/
noncomputable def ravg (f : α → ℝ) : ℝ := (Fintype.card α : ℝ)⁻¹ * ∑ x, f x

theorem ofReal_ravg (f : α → ℝ) : ((ravg f : ℝ) : ℂ) = avg (fun x => (f x : ℂ)) := by
  simp [ravg, avg, Complex.ofReal_sum]

theorem avg_add (f g : α → ℂ) : avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, mul_add]

theorem avg_sub (f g : α → ℂ) : avg (fun x => f x - g x) = avg f - avg g := by
  simp only [avg, Finset.sum_sub_distrib, mul_sub]

theorem mul_avg (a : ℂ) (f : α → ℂ) : a * avg f = avg (fun x => a * f x) := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem avg_mul_const (f : α → ℂ) (a : ℂ) : avg f * a = avg (fun x => f x * a) := by
  rw [mul_comm, mul_avg]
  simp only [mul_comm]

theorem avg_sum {ι : Type*} (s : Finset ι) (f : ι → α → ℂ) :
    avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg (f i) := by
  simp only [avg]
  rw [Finset.sum_comm, Finset.mul_sum]

theorem ravg_sum {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) :
    ravg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, ravg (f i) := by
  simp only [ravg]
  rw [Finset.sum_comm, Finset.mul_sum]

theorem mul_ravg (a : ℝ) (f : α → ℝ) : a * ravg f = ravg (fun x => a * f x) := by
  simp only [ravg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem star_avg (g : α → ℂ) : star (avg g) = avg (fun x => star (g x)) := by
  simp only [avg, star_mul', star_sum, star_inv₀, star_natCast]

theorem avg_comm (f : α → β → ℂ) :
    avg (fun x => avg (fun y => f x y)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

theorem avg_avg_mul_left (a : ℂ) (X : α → β → ℂ) :
    avg (fun x => avg (fun y => a * X x y)) = a * avg (fun x => avg (fun y => X x y)) := by
  rw [mul_avg]
  congr 1
  funext x
  rw [mul_avg]

theorem avg3_comm {γ : Type*} [Fintype γ] (Φ : α → β → γ → ℂ) :
    avg (fun x => avg (fun y => avg (fun s => Φ x y s)))
      = avg (fun s => avg (fun x => avg (fun y => Φ x y s))) := by
  calc avg (fun x => avg (fun y => avg (fun s => Φ x y s)))
      = avg (fun x => avg (fun s => avg (fun y => Φ x y s))) := by
        congr 1; funext x; exact avg_comm _
    _ = avg (fun s => avg (fun x => avg (fun y => Φ x y s))) := avg_comm _

theorem avg_mul_star (f : α → ℂ) (g : β → ℂ) :
    avg f * star (avg g) = avg (fun x => avg (fun y => f x * star (g y))) := by
  rw [avg_mul_const]
  congr 1
  funext x
  rw [star_avg, mul_avg]

theorem avg_equiv (e : α ≃ α) (f : α → ℂ) : avg (fun x => f (e x)) = avg f := by
  simp only [avg]
  rw [Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)]

theorem norm_avg_le_ravg (f : α → ℂ) : ‖avg f‖ ≤ ravg (fun x => ‖f x‖) := by
  rw [avg, ravg, norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

theorem ravg_nonneg {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ ravg f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hf x)

theorem ravg_mono {f g : α → ℝ} (hfg : ∀ x, f x ≤ g x) : ravg f ≤ ravg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hfg x) (by positivity)

theorem ravg_const [Nonempty α] (a : ℝ) : ravg (fun _ : α => a) = a := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [ravg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem avg_const [Nonempty α] (a : ℂ) : avg (fun _ : α => a) = a := by
  have hc : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem ravg_le_of_le [Nonempty α] {f : α → ℝ} {B : ℝ} (hf : ∀ x, f x ≤ B) : ravg f ≤ B :=
  (ravg_mono hf).trans_eq (ravg_const B)

theorem norm_avg_le [Nonempty α] {f : α → ℂ} {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B) : ‖avg f‖ ≤ B :=
  (norm_avg_le_ravg f).trans (ravg_le_of_le hf)

/-- **Cauchy–Schwarz for averages.** -/
theorem norm_avg_mul_star_sq_le (f g : α → ℂ) :
    ‖avg (fun x => f x * star (g x))‖ ^ 2 ≤
      ravg (fun x => ‖f x‖ ^ 2) * ravg (fun x => ‖g x‖ ^ 2) := by
  have h1 : ‖avg (fun x => f x * star (g x))‖ ≤ ravg (fun x => ‖f x‖ * ‖g x‖) := by
    refine (norm_avg_le_ravg _).trans (le_of_eq ?_)
    simp only [norm_mul, norm_star]
  have h0 : 0 ≤ ‖avg (fun x => f x * star (g x))‖ := norm_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α) (fun x => ‖f x‖)
    (fun x => ‖g x‖)
  set c : ℝ := (Fintype.card α : ℝ)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  calc ‖avg (fun x => f x * star (g x))‖ ^ 2
      ≤ ravg (fun x => ‖f x‖ * ‖g x‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = c ^ 2 * (∑ x, ‖f x‖ * ‖g x‖) ^ 2 := by rw [ravg, mul_pow]
    _ ≤ c ^ 2 * ((∑ x, ‖f x‖ ^ 2) * ∑ x, ‖g x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = ravg (fun x => ‖f x‖ ^ 2) * ravg (fun x => ‖g x‖ ^ 2) := by rw [ravg, ravg]; ring

end Avg

/-! ## §3 Coordinate substitution, freezing and independence -/

section Pw

variable {n : ℕ} {X : Type*}

/-- `pw T z y` takes the coordinates in `T` from `z` and all others from `y`. -/
def pw (T : Finset (Fin n)) (z y : Fin n → X) : Fin n → X := fun i => if i ∈ T then z i else y i

theorem pw_of_mem {T : Finset (Fin n)} {i : Fin n} (hi : i ∈ T) (z y : Fin n → X) :
    pw T z y i = z i := by simp [pw, hi]

theorem pw_of_not_mem {T : Finset (Fin n)} {i : Fin n} (hi : i ∉ T) (z y : Fin n → X) :
    pw T z y i = y i := by simp [pw, hi]

theorem pw_empty (z y : Fin n → X) : pw ∅ z y = y :=
  funext fun i => pw_of_not_mem (by simp) z y

/-- The swap `(z, y) ↦ (pw T z y, pw T y z)` is an involution of pairs. -/
def pwEquiv (T : Finset (Fin n)) : ((Fin n → X) × (Fin n → X)) ≃ ((Fin n → X) × (Fin n → X)) where
  toFun x := (pw T x.1 x.2, pw T x.2 x.1)
  invFun x := (pw T x.1 x.2, pw T x.2 x.1)
  left_inv x := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> by_cases hi : i ∈ T <;>
      simp [pw, hi]
  right_inv x := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> by_cases hi : i ∈ T <;>
      simp [pw, hi]

/-- Freezing the coordinates in `T` to a uniform `z` and the rest to a uniform `y` gives a
uniform point. -/
theorem sum_sum_pw [Fintype X] {M : Type*} [AddCommMonoid M] (T : Finset (Fin n))
    (f : (Fin n → X) → M) : ∑ z, ∑ y, f (pw T z y) = ∑ z, ∑ _y : Fin n → X, f z := by
  rw [← Fintype.sum_prod_type' (fun z y => f (pw T z y)),
    ← Fintype.sum_prod_type' (fun z (_ : Fin n → X) => f z)]
  exact Fintype.sum_equiv (pwEquiv T) _ _ fun _ => rfl

theorem avg_avg_pw [Fintype X] [Nonempty X] (T : Finset (Fin n)) (f : (Fin n → X) → ℂ) :
    avg (fun z => avg (fun y => f (pw T z y))) = avg f := by
  have hc : (Fintype.card (Fin n → X) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg]
  rw [← Finset.mul_sum, sum_sum_pw T f]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  field_simp

theorem ravg_ravg_pw [Fintype X] [Nonempty X] (T : Finset (Fin n)) (f : (Fin n → X) → ℝ) :
    ravg (fun z => ravg (fun y => f (pw T z y))) = ravg f := by
  have hc : (Fintype.card (Fin n → X) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [ravg]
  rw [← Finset.mul_sum, sum_sum_pw T f]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  field_simp

/-- `f` reads only the coordinates in `S`. -/
def DepOn (S : Set (Fin n)) {M : Type*} (f : (Fin n → X) → M) : Prop :=
  ∀ z z', (∀ i ∈ S, z i = z' i) → f z = f z'

theorem DepOn.mono {S S' : Set (Fin n)} {M : Type*} {f : (Fin n → X) → M} (h : S ⊆ S')
    (hf : DepOn S f) : DepOn S' f := fun z z' hz => hf z z' fun i hi => hz i (h hi)

/-- **Independence.** Functions of complementary coordinate sets are uncorrelated. -/
theorem avg_mul_of_depOn [Fintype X] [Nonempty X] (T : Finset (Fin n))
    {u v : (Fin n → X) → ℂ} (hu : DepOn (↑T) u) (hv : DepOn (↑T)ᶜ v) :
    avg (fun z => u z * v z) = avg u * avg v := by
  rw [← avg_avg_pw T]
  have h1 : ∀ z y, u (pw T z y) = u z := fun z y =>
    hu _ _ fun i hi => pw_of_mem (Finset.mem_coe.1 hi) z y
  have h2 : ∀ z y, v (pw T z y) = v y := fun z y =>
    hv _ _ fun i hi => pw_of_not_mem hi z y
  simp only [h1, h2]
  rw [avg_mul_const]
  congr 1
  funext z
  rw [mul_avg]

/-- **Independence over disjoint blocks.** -/
theorem avg_prod_of_depOn [Fintype X] [Nonempty X] {κ : Type*} [DecidableEq κ] (J : Finset κ)
    (A : κ → Finset (Fin n)) (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (A i) (A j))
    (f : κ → (Fin n → X) → ℂ) (hf : ∀ j ∈ J, DepOn (↑(A j)) (f j)) :
    avg (fun z => ∏ j ∈ J, f j z) = ∏ j ∈ J, avg (f j) := by
  induction J using Finset.induction_on with
  | empty => simp [avg_const]
  | insert j0 J hj0 ih =>
    simp only [Finset.prod_insert hj0]
    have hv : DepOn (↑(A j0))ᶜ (fun z => ∏ j ∈ J, f j z) := by
      intro z z' hz
      refine Finset.prod_congr rfl fun j hj => ?_
      refine hf j (Finset.mem_insert_of_mem hj) z z' fun i hi => hz i ?_
      have hne : j0 ≠ j := fun h => hj0 (h ▸ hj)
      have hd := hdisj j0 (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) hne
      exact fun hi0 => Finset.disjoint_left.1 hd hi0 (Finset.mem_coe.1 hi)
    rw [avg_mul_of_depOn (A j0) (hf j0 (Finset.mem_insert_self _ _)) hv]
    rw [ih (fun i hi j hj hij => hdisj i (Finset.mem_insert_of_mem hi) j
      (Finset.mem_insert_of_mem hj) hij) (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

end Pw


/-! ## §4 Group test functions, the derivative class `PhaseDeg`, and the envelope `Hb` -/

section Class

variable {p n : ℕ}

/-- **Multiplicative-derivative degree.** `PhaseDeg 0 F`: `F` is a constant of modulus `≤ 1`.
`PhaseDeg (r+1) F`: `‖F‖ ≤ 1` and every derivative `z ↦ F(z+w) conj F(z)` is in `PhaseDeg r`.
Classical phases `e_p(P)` with `deg P ≤ r` belong to `PhaseDeg r` (`phaseDeg_ep_eval`). -/
def PhaseDeg : ℕ → ((Fin n → ZMod p) → ℂ) → Prop
  | 0, F => (∀ z, ‖F z‖ ≤ 1) ∧ ∀ z z', F z = F z'
  | r + 1, F => (∀ z, ‖F z‖ ≤ 1) ∧ ∀ w, PhaseDeg r (fun z => F (z + w) * star (F z))

theorem PhaseDeg.bdd : ∀ {r : ℕ} {F : (Fin n → ZMod p) → ℂ}, PhaseDeg r F → ∀ z, ‖F z‖ ≤ 1
  | 0, _, h => h.1
  | _ + 1, _, h => h.1

/-- Admissible group data on the index set `J`: pairwise disjoint coordinate groups, nonzero
scalars and weights of modulus `≤ 1`. -/
structure Admissible {κ : Type*} (J : Finset κ) (G : κ → Finset (Fin n)) (h : κ → ZMod p)
    (c : κ → Fin n → ℂ) : Prop where
  disj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (G i) (G j)
  ne : ∀ j ∈ J, h j ≠ 0
  bdd : ∀ j ∈ J, ∀ t, ‖c j t‖ ≤ 1

theorem Admissible.mono {κ : Type*} {J J' : Finset κ} {G : κ → Finset (Fin n)}
    {h : κ → ZMod p} {c : κ → Fin n → ℂ} (hJ : J' ⊆ J) (H : Admissible J G h c) :
    Admissible J' G h c :=
  ⟨fun i hi j hj hij => H.disj i (hJ hi) j (hJ hj) hij, fun j hj => H.ne j (hJ hj),
    fun j hj => H.bdd j (hJ hj)⟩

end Class

/-- The envelope `H(r, k) = (4·3^r)^k √(k!)`. -/
noncomputable def Hb (r k : ℕ) : ℝ := ((4 : ℝ) * 3 ^ r) ^ k * Real.sqrt (k.factorial : ℝ)

theorem Hb_nonneg (r k : ℕ) : 0 ≤ Hb r k := by unfold Hb; positivity

theorem Hb_zero (r : ℕ) : Hb r 0 = 1 := by simp [Hb]

theorem Hb_one (r : ℕ) : Hb r 1 = 4 * 3 ^ r := by simp [Hb]

theorem Hb_sq (r k : ℕ) : Hb r k ^ 2 = ((4 : ℝ) * 3 ^ r) ^ (2 * k) * (k.factorial : ℝ) := by
  unfold Hb
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm k 2]

section Groups

variable {p : ℕ} [NeZero p] {n : ℕ}

theorem star_ofReal' (x : ℝ) : star (x : ℂ) = x := by
  rw [← starRingEnd_apply, Complex.conj_ofReal]

theorem mul_star_self' (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← starRingEnd_apply, Complex.mul_conj']
  push_cast
  ring

theorem star_mul_self' (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_self']

/-- The single-coordinate character `z ↦ e_p(-h z_t)`. -/
noncomputable def chi (h : ZMod p) (t : Fin n) (z : Fin n → ZMod p) : ℂ := ep p (-(h * z t))

theorem norm_chi (h : ZMod p) (t : Fin n) (z : Fin n → ZMod p) : ‖chi h t z‖ = 1 := norm_ep _

theorem chi_pw_of_mem {T : Finset (Fin n)} {t : Fin n} (ht : t ∈ T) (h : ZMod p)
    (z y : Fin n → ZMod p) : chi h t (pw T z y) = chi h t z := by
  rw [chi, chi, pw_of_mem ht]

theorem chi_pw_of_not_mem {T : Finset (Fin n)} {t : Fin n} (ht : t ∉ T) (h : ZMod p)
    (z y : Fin n → ZMod p) : chi h t (pw T z y) = chi h t y := by
  rw [chi, chi, pw_of_not_mem ht]

theorem chi_add_single_self (h : ZMod p) (t : Fin n) (z : Fin n → ZMod p) :
    chi h t (z + Pi.single t 1) = ep p (-h) * chi h t z := by
  simp only [chi, Pi.add_apply, Pi.single_eq_same, mul_add, mul_one, neg_add, ep_add]
  ring

theorem chi_add_single_ne {s t : Fin n} (hst : t ≠ s) (h a : ZMod p) (z : Fin n → ZMod p) :
    chi h t (z + Pi.single s a) = chi h t z := by
  simp [chi, hst]

/-- **Orthogonality.** If `u` is invariant under the unit shift of coordinate `t` and `h ≠ 0`,
then `E_z e_p(-h z_t) u(z) = 0`. -/
theorem avg_chi_mul_eq_zero {h : ZMod p} (hh : h ≠ 0) (t : Fin n)
    (u : (Fin n → ZMod p) → ℂ) (hu : ∀ z, u (z + Pi.single t 1) = u z) :
    avg (fun z => chi h t z * u z) = 0 := by
  have hshift : avg (fun z => chi h t z * u z) = ep p (-h) * avg (fun z => chi h t z * u z) := by
    conv_lhs => rw [← avg_equiv (Equiv.addRight (Pi.single t 1)) (fun z => chi h t z * u z)]
    simp only [Equiv.coe_addRight, chi_add_single_self, hu]
    rw [mul_avg]
    congr 1
    funext z
    ring
  have hne : ep p (-h) ≠ 1 := ep_ne_one (neg_ne_zero.2 hh)
  have h0 : (1 - ep p (-h)) * avg (fun z => chi h t z * u z) = 0 := by
    linear_combination hshift
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact absurd (sub_eq_zero.1 h1).symm hne
  · exact h1

theorem avg_star_chi_mul_chi {h : ZMod p} (hh : h ≠ 0) (t t' : Fin n) :
    avg (fun y => star (chi h t y) * chi h t' y) = if t = t' then 1 else 0 := by
  split_ifs with htt
  · subst htt
    have : ∀ y : Fin n → ZMod p, star (chi h t y) * chi h t y = 1 := fun y => by
      rw [chi, star_ep, ← ep_add, neg_add_cancel, ep_zero]
    simp only [this, avg_const]
  · have h0 := avg_chi_mul_eq_zero hh t' (fun y => star (chi h t y))
      (fun z => by simp only [chi_add_single_ne htt])
    rw [show (fun y => star (chi h t y) * chi h t' y)
        = fun y => chi h t' y * star (chi h t y) from funext fun y => mul_comm _ _]
    exact h0

/-- The group test function `ψ(z) = ∑_{t ∈ G} c_t e_p(-h z_t)`. -/
noncomputable def grp (G : Finset (Fin n)) (h : ZMod p) (c : Fin n → ℂ) (z : Fin n → ZMod p) :
    ℂ :=
  ∑ t ∈ G, c t * chi h t z

theorem grp_pw_of_disjoint {G T : Finset (Fin n)} (hGT : Disjoint G T) (h : ZMod p)
    (c : Fin n → ℂ) (z y : Fin n → ZMod p) : grp G h c (pw T z y) = grp G h c y :=
  Finset.sum_congr rfl fun t ht => by
    rw [chi_pw_of_not_mem (Finset.disjoint_left.1 hGT ht)]

theorem grp_add_single_of_not_mem {G : Finset (Fin n)} {s : Fin n} (hs : s ∉ G) (h a : ZMod p)
    (c : Fin n → ℂ) (z : Fin n → ZMod p) : grp G h c (z + Pi.single s a) = grp G h c z :=
  Finset.sum_congr rfl fun t ht => by
    rw [chi_add_single_ne (by rintro rfl; exact hs ht)]

theorem grp_shift (G : Finset (Fin n)) (h : ZMod p) (c : Fin n → ℂ) (z w : Fin n → ZMod p) :
    grp G h c (z + w) = grp G h (fun t => c t * ep p (-(h * w t))) z :=
  Finset.sum_congr rfl fun t _ => by
    simp only [chi, Pi.add_apply, mul_add, neg_add, ep_add]
    ring

theorem star_grp (G : Finset (Fin n)) (h : ZMod p) (c : Fin n → ℂ) (z : Fin n → ZMod p) :
    star (grp G h c z) = grp G (-h) (fun t => star (c t)) z := by
  rw [grp, grp, star_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [star_mul', chi, chi, star_ep, neg_mul]

/-- The `k`-group sum `L = E_z F(z) ∏_{j ∈ J} ψ_j(z)`. -/
noncomputable def gsum {κ : Type*} (F : (Fin n → ZMod p) → ℂ) (J : Finset κ)
    (G : κ → Finset (Fin n)) (h : κ → ZMod p) (c : κ → Fin n → ℂ) : ℂ :=
  avg (fun z => F z * ∏ j ∈ J, grp (G j) (h j) (c j) z)

/-- **Bessel for one group.** For `h ≠ 0` and weights `0 ≤ w_t ≤ 1`,
`∑_{t ∈ G} w_t |E_y f(y) e_p(-h y_t)|² ≤ E_y |f(y)|²`. -/
theorem bessel_grp (f : (Fin n → ZMod p) → ℂ) (G : Finset (Fin n)) {h : ZMod p} (hh : h ≠ 0)
    (w : Fin n → ℝ) (hw0 : ∀ t, 0 ≤ w t) (hw1 : ∀ t, w t ≤ 1) :
    ∑ t ∈ G, w t * ‖avg (fun y => f y * chi h t y)‖ ^ 2 ≤ ravg (fun y => ‖f y‖ ^ 2) := by
  set a : Fin n → ℂ := fun t => avg (fun y => f y * chi h t y) with ha
  set X : ℝ := ∑ t ∈ G, w t * ‖a t‖ ^ 2 with hX
  set φ : (Fin n → ZMod p) → ℂ := fun y => ∑ t ∈ G, (w t : ℂ) * a t * star (chi h t y) with hφ
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun t _ => mul_nonneg (hw0 t) (by positivity)
  have hi : (X : ℂ) = avg (fun y => f y * star (φ y)) := by
    have hpt : ∀ y, f y * star (φ y) = ∑ t ∈ G, (w t : ℂ) * star (a t) * (f y * chi h t y) := by
      intro y
      rw [hφ, star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [star_mul', star_mul', star_star, star_ofReal']
      ring
    simp only [hpt]
    rw [avg_sum]
    simp only [← mul_avg]
    rw [hX]
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_assoc, star_mul_self']
    push_cast
    ring
  have hii : ravg (fun y => ‖φ y‖ ^ 2) ≤ X := by
    have hc : ((ravg (fun y => ‖φ y‖ ^ 2) : ℝ) : ℂ)
        = ((∑ t ∈ G, w t ^ 2 * ‖a t‖ ^ 2 : ℝ) : ℂ) := by
      rw [ofReal_ravg]
      have hpt : ∀ y, ((‖φ y‖ ^ 2 : ℝ) : ℂ) = ∑ t ∈ G, ∑ t' ∈ G,
          ((w t : ℂ) * a t * (w t' : ℂ) * star (a t')) * (star (chi h t y) * chi h t' y) := by
        intro y
        rw [← mul_star_self', hφ, star_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
        rw [star_mul', star_mul', star_star, star_ofReal']
        ring
      simp only [hpt]
      rw [avg_sum]
      simp only [avg_sum, ← mul_avg, avg_star_chi_mul_chi hh, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq]
      push_cast
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only [ht, ↓reduceIte]
      rw [mul_assoc (w t : ℂ) (a t) (w t : ℂ), mul_comm (a t) (w t : ℂ), ← mul_assoc,
        mul_assoc _ (a t), mul_star_self']
      push_cast
      ring
    have hc' := Complex.ofReal_injective hc
    rw [hc', hX]
    refine Finset.sum_le_sum fun t _ => ?_
    have h1 : w t ^ 2 ≤ w t := by nlinarith [hw0 t, hw1 t]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hR0 : 0 ≤ ravg (fun y => ‖f y‖ ^ 2) := ravg_nonneg fun _ => by positivity
  have hsq : X ^ 2 ≤ ravg (fun y => ‖f y‖ ^ 2) * X := by
    calc X ^ 2 = ‖(X : ℂ)‖ ^ 2 := by rw [Complex.norm_of_nonneg hX0]
      _ = ‖avg (fun y => f y * star (φ y))‖ ^ 2 := by rw [hi]
      _ ≤ ravg (fun y => ‖f y‖ ^ 2) * ravg (fun y => ‖φ y‖ ^ 2) :=
          norm_avg_mul_star_sq_le f φ
      _ ≤ ravg (fun y => ‖f y‖ ^ 2) * X := mul_le_mul_of_nonneg_left hii hR0
  rcases eq_or_lt_of_le hX0 with h0 | hpos
  · rw [← h0]; exact hR0
  · nlinarith

/-- Averaging out the coordinates outside `T`. -/
noncomputable def Fr (T : Finset (Fin n)) (g : (Fin n → ZMod p) → ℂ) (z : Fin n → ZMod p) : ℂ :=
  avg (fun y => g (pw T z y))

theorem avg_mul_chi_eq_Fr {G : Finset (Fin n)} {t : Fin n} (ht : t ∈ G) (h : ZMod p)
    (f : (Fin n → ZMod p) → ℂ) :
    avg (fun y => f y * chi h t y) = avg (fun y => Fr G f y * chi h t y) := by
  simp only [Fr, avg_mul_const]
  have : ∀ y y' : Fin n → ZMod p, f (pw G y y') * chi h t y
      = (fun x => f x * chi h t x) (pw G y y') := fun y y' => by
    simp only [chi_pw_of_mem ht]
  simp only [this]
  rw [avg_avg_pw G (fun x => f x * chi h t x)]

/-- The diagonal kernel `Δ(z,z') = ∑_t |c_t|² e_p(-h z_t) conj e_p(-h z'_t)`. -/
noncomputable def Dk (G : Finset (Fin n)) (h : ZMod p) (c : Fin n → ℂ)
    (z z' : Fin n → ZMod p) : ℂ :=
  ∑ t ∈ G, ((‖c t‖ ^ 2 : ℝ) : ℂ) * (chi h t z * star (chi h t z'))

/-- The forced-coincidence energy `Q_S(g) = E_{z,z'} g(z) conj g(z') ∏_{j ∈ S} Δ_j(z,z')`. -/
noncomputable def Qf {κ : Type*} (S : Finset κ) (G : κ → Finset (Fin n)) (h : κ → ZMod p)
    (c : κ → Fin n → ℂ) (g : (Fin n → ZMod p) → ℂ) : ℂ :=
  avg (fun z => avg (fun z' => g z * star (g z') * ∏ j ∈ S, Dk (G j) (h j) (c j) z z'))

theorem Qf_empty {κ : Type*} (G : κ → Finset (Fin n)) (h : κ → ZMod p) (c : κ → Fin n → ℂ)
    (g : (Fin n → ZMod p) → ℂ) : Qf ∅ G h c g = avg g * star (avg g) := by
  simp only [Qf, Finset.prod_empty, mul_one]
  rw [avg_mul_star]

theorem Qf_insert {κ : Type*} [DecidableEq κ] {S : Finset κ} {j0 : κ} (hj0 : j0 ∉ S)
    (G : κ → Finset (Fin n)) (h : κ → ZMod p) (c : κ → Fin n → ℂ)
    (g : (Fin n → ZMod p) → ℂ) :
    Qf (insert j0 S) G h c g = ∑ t ∈ G j0, ((‖c j0 t‖ ^ 2 : ℝ) : ℂ) *
      Qf S G h c (fun z => g z * chi (h j0) t z) := by
  have hpt : ∀ z z' : Fin n → ZMod p,
      g z * star (g z') * ∏ j ∈ insert j0 S, Dk (G j) (h j) (c j) z z'
        = ∑ t ∈ G j0, ((‖c j0 t‖ ^ 2 : ℝ) : ℂ) * ((g z * chi (h j0) t z) *
            star (g z' * chi (h j0) t z') * ∏ j ∈ S, Dk (G j) (h j) (c j) z z') := by
    intro z z'
    rw [Finset.prod_insert hj0, Dk, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [star_mul']
    ring
  simp only [Qf, hpt, avg_sum, ← mul_avg]

/-- **Bessel peel.** `|Q_S(g)| ≤ E_z |E_y g(z on T, y off T)|²`, `T = ⋃_{j ∈ S} G_j`. -/
theorem norm_Qf_le {κ : Type*} [DecidableEq κ] (S : Finset κ) (G : κ → Finset (Fin n))
    (h : κ → ZMod p) (c : κ → Fin n → ℂ) (hadm : Admissible S G h c)
    (g : (Fin n → ZMod p) → ℂ) :
    ‖Qf S G h c g‖ ≤ ravg (fun z => ‖Fr (S.biUnion G) g z‖ ^ 2) := by
  induction S using Finset.induction_on generalizing g with
  | empty =>
    rw [Qf_empty, norm_mul, norm_star, ← sq]
    have hfr : ∀ z, Fr ((∅ : Finset κ).biUnion G) g z = avg g := fun z => by
      simp only [Finset.biUnion_empty, Fr, pw_empty]
    simp only [hfr, ravg_const, le_refl]
  | insert j0 S hj0 ih =>
    rw [Qf_insert hj0]
    have hadmS : Admissible S G h c := hadm.mono (Finset.subset_insert _ _)
    have hj0m : j0 ∈ insert j0 S := Finset.mem_insert_self _ _
    set T' := S.biUnion G with hT'
    have hdisj : Disjoint (G j0) T' := by
      rw [hT', Finset.disjoint_biUnion_right]
      intro j hj
      exact hadm.disj j0 hj0m j (Finset.mem_insert_of_mem hj) (fun he => hj0 (he ▸ hj))
    have hw1 : ∀ t, ‖c j0 t‖ ^ 2 ≤ 1 := fun t => by
      have := hadm.bdd j0 hj0m t
      nlinarith [norm_nonneg (c j0 t)]
    calc ‖∑ t ∈ G j0, ((‖c j0 t‖ ^ 2 : ℝ) : ℂ) * Qf S G h c (fun z => g z * chi (h j0) t z)‖
        ≤ ∑ t ∈ G j0, ‖c j0 t‖ ^ 2 * ‖Qf S G h c (fun z => g z * chi (h j0) t z)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
          rw [norm_mul, Complex.norm_of_nonneg (by positivity)]
      _ ≤ ∑ t ∈ G j0, ‖c j0 t‖ ^ 2 *
            ravg (fun z => ‖Fr T' (fun z => g z * chi (h j0) t z) z‖ ^ 2) :=
          Finset.sum_le_sum fun t _ =>
            mul_le_mul_of_nonneg_left (ih hadmS _) (by positivity)
      _ = ravg (fun z => ∑ t ∈ G j0, ‖c j0 t‖ ^ 2 *
            ‖avg (fun y => Fr (G j0) (fun y => g (pw T' z y)) y * chi (h j0) t y)‖ ^ 2) := by
          rw [ravg_sum]
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [mul_ravg]
          congr 1
          funext z
          congr 3
          rw [Fr, ← avg_mul_chi_eq_Fr ht]
          congr 1
          funext y
          rw [chi_pw_of_not_mem (Finset.disjoint_left.1 hdisj ht)]
      _ ≤ ravg (fun z => ravg (fun y => ‖Fr (G j0) (fun y => g (pw T' z y)) y‖ ^ 2)) :=
          ravg_mono fun z => bessel_grp _ (G j0) (hadm.ne j0 hj0m) (fun t => ‖c j0 t‖ ^ 2)
            (fun t => by positivity) hw1
      _ = ravg (fun x => ‖Fr ((insert j0 S).biUnion G) g x‖ ^ 2) := by
          rw [Finset.biUnion_insert, ← hT']
          have hcomp : ∀ z y : Fin n → ZMod p, Fr (G j0) (fun y => g (pw T' z y)) y
              = Fr (G j0 ∪ T') g (pw T' z y) := fun z y => by
            simp only [Fr]
            congr 1
            funext y'
            congr 1
            funext i
            by_cases h1 : i ∈ T' <;> by_cases h2 : i ∈ G j0 <;> simp [pw, h1, h2]
          simp only [hcomp]
          exact ravg_ravg_pw T' (fun x => ‖Fr (G j0 ∪ T') g x‖ ^ 2)

end Groups


/-! ## §5 Random colorings decouple the off-diagonal part -/

section Coloring

variable {p : ℕ} [NeZero p] {n : ℕ}

/-- The indices of `G` with color `b` under `σ`. -/
def colr (σ : Fin n → Bool) (b : Bool) (G : Finset (Fin n)) : Finset (Fin n) :=
  G.filter (fun t => σ t = b)

theorem colr_subset (σ : Fin n → Bool) (b : Bool) (G : Finset (Fin n)) : colr σ b G ⊆ G :=
  Finset.filter_subset _ _

theorem disjoint_colr (σ : Fin n → Bool) (G : Finset (Fin n)) :
    Disjoint (colr σ true G) (colr σ false G) :=
  Finset.disjoint_filter.2 fun t _ h1 h2 => by simp [h1] at h2

/-- Flip the color of one coordinate. -/
def flipEquiv (t : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun σ := Function.update σ t (!σ t)
  invFun σ := Function.update σ t (!σ t)
  left_inv σ := by funext i; by_cases hi : i = t <;> simp [Function.update, hi]
  right_inv σ := by funext i; by_cases hi : i = t <;> simp [Function.update, hi]

theorem avg_ind (t : Fin n) (b : Bool) :
    avg (fun σ : Fin n → Bool => if σ t = b then (1 : ℂ) else 0) = 1 / 2 := by
  have hflip : avg (fun σ : Fin n → Bool => if σ t = b then (1 : ℂ) else 0)
      = avg (fun σ : Fin n → Bool => if σ t = !b then (1 : ℂ) else 0) := by
    rw [← avg_equiv (flipEquiv t) (fun σ : Fin n → Bool => if σ t = !b then (1 : ℂ) else 0)]
    congr 1
    funext σ
    simp [flipEquiv]
  have hsum : avg (fun σ : Fin n → Bool => if σ t = b then (1 : ℂ) else 0)
      + avg (fun σ : Fin n → Bool => if σ t = !b then (1 : ℂ) else 0) = 1 := by
    rw [← avg_add]
    have : ∀ σ : Fin n → Bool,
        ((if σ t = b then (1 : ℂ) else 0) + if σ t = !b then (1 : ℂ) else 0) = 1 := by
      intro σ
      cases hσ : σ t <;> cases b <;> simp
    simp only [this, avg_const]
  rw [← hflip] at hsum
  linear_combination hsum / 2

theorem avg_pair_ind (t t' : Fin n) :
    avg (fun σ : Fin n → Bool =>
        (if σ t = true then (1 : ℂ) else 0) * (if σ t' = false then (1 : ℂ) else 0))
      = if t = t' then 0 else 1 / 4 := by
  split_ifs with htt
  · subst htt
    have : ∀ σ : Fin n → Bool,
        (if σ t = true then (1 : ℂ) else 0) * (if σ t = false then (1 : ℂ) else 0) = 0 := by
      intro σ
      cases σ t <;> simp
    simp only [this, avg_const]
  · have hu : DepOn (↑({t} : Finset (Fin n)))
        (fun σ : Fin n → Bool => if σ t = true then (1 : ℂ) else 0) := by
      intro σ σ' hσ
      simp only [hσ t (by simp)]
    have hv : DepOn (↑({t} : Finset (Fin n)))ᶜ
        (fun σ : Fin n → Bool => if σ t' = false then (1 : ℂ) else 0) := by
      intro σ σ' hσ
      simp only [hσ t' (by simpa using Ne.symm htt)]
    rw [avg_mul_of_depOn {t} hu hv, avg_ind, avg_ind]
    norm_num

/-- **Off-diagonal identity.** `ψ(z) conj ψ(z') - Δ(z,z') = 4 E_σ ψ_σ^T(z) conj ψ_σ^F(z')`. -/
theorem off_diag (G : Finset (Fin n)) (h : ZMod p) (c : Fin n → ℂ) (z z' : Fin n → ZMod p) :
    grp G h c z * star (grp G h c z') - Dk G h c z z'
      = 4 * avg (fun σ : Fin n → Bool =>
          grp (colr σ true G) h c z * star (grp (colr σ false G) h c z')) := by
  set K : Fin n → Fin n → ℂ := fun t t' => (c t * chi h t z) * star (c t' * chi h t' z')
    with hK
  have hpt : ∀ σ : Fin n → Bool,
      grp (colr σ true G) h c z * star (grp (colr σ false G) h c z')
        = ∑ t ∈ G, ∑ t' ∈ G, ((if σ t = true then (1 : ℂ) else 0) *
            (if σ t' = false then (1 : ℂ) else 0)) * K t t' := by
    intro σ
    simp only [grp, colr, Finset.sum_filter, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    by_cases h1 : σ t = true <;> by_cases h2 : σ t' = false <;> simp [h1, h2, hK]
  simp only [hpt, avg_sum, ← avg_mul_const, avg_pair_ind]
  have hL : grp G h c z * star (grp G h c z') = ∑ t ∈ G, ∑ t' ∈ G, K t t' := by
    rw [grp, grp, star_sum, Finset.sum_mul_sum]
  have hD : Dk G h c z z' = ∑ t ∈ G, K t t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hK]
    rw [star_mul', ← mul_star_self' (c t)]
    ring
  rw [hL, hD, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have : ∀ t', (if t = t' then (0 : ℂ) else 1 / 4) * K t t'
      = 1 / 4 * K t t' - (if t = t' then 1 / 4 * K t t' else 0) := fun t' => by
    split_ifs <;> ring
  simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, ht, ↓reduceIte, ← Finset.mul_sum]
  ring

theorem prod_off_diag {κ : Type*} [DecidableEq κ] (J : Finset κ) (G : κ → Finset (Fin n))
    (h : κ → ZMod p) (c : κ → Fin n → ℂ)
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (G i) (G j)) (z z' : Fin n → ZMod p) :
    ∏ j ∈ J, (grp (G j) (h j) (c j) z * star (grp (G j) (h j) (c j) z')
        - Dk (G j) (h j) (c j) z z')
      = 4 ^ J.card * avg (fun σ : Fin n → Bool => ∏ j ∈ J,
          (grp (colr σ true (G j)) (h j) (c j) z *
            star (grp (colr σ false (G j)) (h j) (c j) z'))) := by
  rw [avg_prod_of_depOn J G hdisj _ fun j _ => ?_]
  · rw [Finset.prod_congr rfl fun j _ => off_diag (G j) (h j) (c j) z z',
      Finset.prod_mul_distrib, Finset.prod_const]
  · intro σ σ' hσ
    have hc : ∀ b, colr σ b (G j) = colr σ' b (G j) := fun b =>
      Finset.filter_congr fun t ht => by rw [hσ t (Finset.mem_coe.2 ht)]
    simp only [hc]

/-- The off-diagonal term equals `4^k` times an average of left/right product pairs. -/
theorem offdiag_term {κ : Type*} [DecidableEq κ] (F : (Fin n → ZMod p) → ℂ) (J : Finset κ)
    (G : κ → Finset (Fin n)) (h : κ → ZMod p) (c : κ → Fin n → ℂ)
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (G i) (G j)) :
    avg (fun z => avg (fun z' => F z * star (F z') * ∏ j ∈ J,
        (grp (G j) (h j) (c j) z * star (grp (G j) (h j) (c j) z')
          - Dk (G j) (h j) (c j) z z')))
      = 4 ^ J.card * avg (fun σ : Fin n → Bool =>
          gsum F J (fun j => colr σ true (G j)) h c *
            star (gsum F J (fun j => colr σ false (G j)) h c)) := by
  have hpt : ∀ z z' : Fin n → ZMod p, F z * star (F z') * ∏ j ∈ J,
        (grp (G j) (h j) (c j) z * star (grp (G j) (h j) (c j) z')
          - Dk (G j) (h j) (c j) z z')
      = 4 ^ J.card * avg (fun σ : Fin n → Bool => F z * star (F z') * ∏ j ∈ J,
          (grp (colr σ true (G j)) (h j) (c j) z *
            star (grp (colr σ false (G j)) (h j) (c j) z'))) := by
    intro z z'
    rw [prod_off_diag J G h c hdisj, mul_left_comm, mul_avg (F z * star (F z'))]
  simp only [hpt]
  rw [avg_avg_mul_left]
  congr 1
  rw [avg3_comm]
  congr 1
  funext σ
  rw [gsum, gsum, avg_mul_star]
  congr 1
  funext z
  congr 1
  funext z'
  rw [star_mul', star_prod, Finset.prod_mul_distrib]
  ring

end Coloring

/-! ## §6 The field derivative and the two-sided split -/

section Derivative

variable {p : ℕ} [NeZero p] {n : ℕ}

/-- The `2k` groups of a colored split: `(j, true)` is the left color class of `G_j` with
scalar `h_j` and shifted weights, `(j, false)` the right class with scalar `-h_j` and
conjugate weights. -/
noncomputable def splitData {κ : Type*} (GT GF : κ → Finset (Fin n)) (h : κ → ZMod p)
    (c : κ → Fin n → ℂ) (w : Fin n → ZMod p) :
    (κ × Bool → Finset (Fin n)) × (κ × Bool → ZMod p) × (κ × Bool → Fin n → ℂ) :=
  (fun jb => if jb.2 then GT jb.1 else GF jb.1,
   fun jb => if jb.2 then h jb.1 else -h jb.1,
   fun jb t => if jb.2 then c jb.1 t * ep p (-(h jb.1 * w t)) else star (c jb.1 t))

/-- **Derivative split.** `L^T conj L^F = E_w L_{2k}(Δ_w F)`. -/
theorem deriv_split {κ : Type*} [DecidableEq κ] (F : (Fin n → ZMod p) → ℂ) (J : Finset κ)
    (GT GF : κ → Finset (Fin n)) (h : κ → ZMod p) (c : κ → Fin n → ℂ) :
    gsum F J GT h c * star (gsum F J GF h c)
      = avg (fun w => gsum (fun z => F (z + w) * star (F z)) (J ×ˢ (Finset.univ : Finset Bool))
          (splitData GT GF h c w).1 (splitData GT GF h c w).2.1
          (splitData GT GF h c w).2.2) := by
  rw [gsum, gsum, avg_mul_star, avg_comm]
  have hshift : ∀ z' : Fin n → ZMod p,
      avg (fun z => F z * (∏ j ∈ J, grp (GT j) (h j) (c j) z) *
          star (F z' * ∏ j ∈ J, grp (GF j) (h j) (c j) z'))
        = avg (fun w => F (z' + w) * (∏ j ∈ J, grp (GT j) (h j) (c j) (z' + w)) *
          star (F z' * ∏ j ∈ J, grp (GF j) (h j) (c j) z')) := fun z' =>
    (avg_equiv (Equiv.addLeft z') (fun z => F z * (∏ j ∈ J, grp (GT j) (h j) (c j) z) *
      star (F z' * ∏ j ∈ J, grp (GF j) (h j) (c j) z'))).symm
  simp only [hshift]
  rw [avg_comm]
  congr 1
  funext w
  rw [gsum]
  congr 1
  funext z'
  simp only [Finset.prod_product, Fintype.prod_bool, splitData, ↓reduceIte, Bool.false_eq_true,
    ← grp_shift, ← star_grp]
  rw [Finset.prod_mul_distrib, star_mul', star_prod]
  ring

theorem admissible_split {κ : Type*} [DecidableEq κ] {J : Finset κ} {G : κ → Finset (Fin n)}
    {h : κ → ZMod p} {c : κ → Fin n → ℂ} (H : Admissible J G h c) (σ : Fin n → Bool)
    (w : Fin n → ZMod p) :
    Admissible (J ×ˢ (Finset.univ : Finset Bool))
      (splitData (fun j => colr σ true (G j)) (fun j => colr σ false (G j)) h c w).1
      (splitData (fun j => colr σ true (G j)) (fun j => colr σ false (G j)) h c w).2.1
      (splitData (fun j => colr σ true (G j)) (fun j => colr σ false (G j)) h c w).2.2 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, b⟩ hi ⟨j, b'⟩ hj hne
    simp only [Finset.mem_product, Finset.mem_univ, and_true] at hi hj
    by_cases hij : i = j
    · subst hij
      have hb : b ≠ b' := fun hb => hne (by rw [hb])
      cases b <;> cases b' <;> simp only [splitData, ↓reduceIte, Bool.false_eq_true] <;>
        first | exact absurd rfl hb | exact disjoint_colr σ (G i) |
          exact (disjoint_colr σ (G i)).symm
    · have hd := H.disj i hi j hj hij
      cases b <;> cases b' <;> simp only [splitData, ↓reduceIte, Bool.false_eq_true] <;>
        exact hd.mono (colr_subset _ _ _) (colr_subset _ _ _)
  · rintro ⟨j, b⟩ hj
    simp only [Finset.mem_product, Finset.mem_univ, and_true] at hj
    cases b <;> simp [splitData, H.ne j hj]
  · rintro ⟨j, b⟩ hj t
    simp only [Finset.mem_product, Finset.mem_univ, and_true] at hj
    cases b
    · simpa [splitData] using H.bdd j hj t
    · simpa [splitData, norm_ep] using H.bdd j hj t

end Derivative

/-! ## §7 Freezing, base cases and the closing arithmetic -/

section Closing

variable {p : ℕ} [NeZero p] {n : ℕ}

omit [NeZero p] in
theorem pw_add (T : Finset (Fin n)) (z y w : Fin n → ZMod p) :
    pw T z (y + w) = pw T z y + pw T 0 w :=
  funext fun i => by by_cases hi : i ∈ T <;> simp [pw, hi]

omit [NeZero p] in
/-- **Freezing preserves the class.** -/
theorem PhaseDeg.freeze : ∀ {r : ℕ} {F : (Fin n → ZMod p) → ℂ}, PhaseDeg r F →
    ∀ (T : Finset (Fin n)) (z : Fin n → ZMod p), PhaseDeg r (fun y => F (pw T z y))
  | 0, _, hF, _, _ => ⟨fun _ => hF.1 _, fun _ _ => hF.2 _ _⟩
  | _ + 1, F, hF, T, z => ⟨fun _ => hF.1 _, fun w => by
      have e : (fun y => F (pw T z (y + w)) * star (F (pw T z y)))
          = fun y => (fun x => F (x + pw T 0 w) * star (F x)) (pw T z y) :=
        funext fun y => by rw [pw_add]
      rw [e]
      exact PhaseDeg.freeze (hF.2 (pw T 0 w)) T z⟩

theorem Fr_gsum {κ : Type*} (F : (Fin n → ZMod p) → ℂ) (J : Finset κ)
    (G : κ → Finset (Fin n)) (h : κ → ZMod p) (c : κ → Fin n → ℂ) (T : Finset (Fin n))
    (hT : ∀ j ∈ J, Disjoint (G j) T) (z : Fin n → ZMod p) :
    Fr T (fun y => F y * ∏ j ∈ J, grp (G j) (h j) (c j) y) z
      = gsum (fun y => F (pw T z y)) J G h c := by
  simp only [Fr, gsum]
  congr 1
  funext y
  congr 1
  exact Finset.prod_congr rfl fun j hj => grp_pw_of_disjoint (hT j hj) _ _ _ _

theorem gsum_empty {κ : Type*} (F : (Fin n → ZMod p) → ℂ) (G : κ → Finset (Fin n))
    (h : κ → ZMod p) (c : κ → Fin n → ℂ) : gsum F (∅ : Finset κ) G h c = avg F := by
  simp [gsum]

/-- **Degree zero.** A constant has no nonzero group frequencies. -/
theorem gsum_const_eq_zero {κ : Type*} [DecidableEq κ] {J : Finset κ} (hJ : J.Nonempty)
    {G : κ → Finset (Fin n)} {h : κ → ZMod p} {c : κ → Fin n → ℂ} (H : Admissible J G h c)
    (a : ℂ) : gsum (fun _ => a) J G h c = 0 := by
  obtain ⟨j0, hj0⟩ := hJ
  have hpt : ∀ z : Fin n → ZMod p, a * ∏ j ∈ J, grp (G j) (h j) (c j) z
      = ∑ t ∈ G j0, (a * c j0 t) *
          (chi (h j0) t z * ∏ j ∈ J.erase j0, grp (G j) (h j) (c j) z) := by
    intro z
    rw [← Finset.mul_prod_erase J _ hj0, grp, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  simp only [gsum, hpt, avg_sum, ← mul_avg]
  refine Finset.sum_eq_zero fun t ht => ?_
  rw [avg_chi_mul_eq_zero (H.ne j0 hj0) t _ fun z => ?_, mul_zero]
  refine Finset.prod_congr rfl fun j hj => grp_add_single_of_not_mem ?_ _ _ _ _
  obtain ⟨hne, hjJ⟩ := Finset.mem_erase.1 hj
  exact Finset.disjoint_left.1 (H.disj j0 hj0 j hjJ (Ne.symm hne)) ht

theorem geom16 (k : ℕ) : 15 * ∑ s ∈ Finset.range k, (1 / 16 : ℝ) ^ (s + 1) = 1 - (1 / 16) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-- **Diagonal arithmetic.** `∑_{∅ ≠ S ⊆ J} H(r, k-|S|)² ≤ H(r,k)²/15`. -/
theorem diag_arith (r : ℕ) {κ : Type*} [DecidableEq κ] (J : Finset κ) :
    ∑ S ∈ J.powerset.erase ∅, Hb r (J.card - S.card) ^ 2 ≤ (1 / 15) * Hb r J.card ^ 2 := by
  classical
  set k := J.card with hk
  set B : ℝ := 4 * 3 ^ r with hB
  have hB4 : (4 : ℝ) ≤ B := by
    rw [hB]
    have : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    nlinarith
  have hfull := Finset.add_sum_erase J.powerset (fun S => Hb r (k - S.card) ^ 2)
    (Finset.empty_mem_powerset J)
  rw [Finset.sum_powerset_apply_card (fun m => Hb r (k - m) ^ 2), ← hk,
    Finset.sum_range_succ'] at hfull
  simp only [Finset.card_empty, Nat.sub_zero, Nat.choose_zero_right, one_smul] at hfull
  have hterm : ∀ s ∈ Finset.range k, k.choose (s + 1) • Hb r (k - (s + 1)) ^ 2
      ≤ Hb r k ^ 2 * (1 / 16 : ℝ) ^ (s + 1) := by
    intro s hs
    have hsk : s + 1 ≤ k := Finset.mem_range.1 hs
    rw [nsmul_eq_mul, Hb_sq, Hb_sq, ← hB]
    set j := s + 1
    set m := k - j
    have hmj : m + j = k := Nat.sub_add_cancel hsk
    have hfac : (k.choose j : ℝ) * (m.factorial : ℝ) ≤ (k.factorial : ℝ) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial hsk
      have h2 : k.choose j * m.factorial ≤ k.factorial := by
        calc k.choose j * m.factorial ≤ k.choose j * j.factorial * m.factorial :=
              Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.factorial_pos j))
          _ = k.factorial := h1
      exact_mod_cast h2
    have hpow : B ^ (2 * m) * (16 : ℝ) ^ j ≤ B ^ (2 * k) := by
      have h16 : (16 : ℝ) ^ j ≤ B ^ (2 * j) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by nlinarith) j
      calc B ^ (2 * m) * (16 : ℝ) ^ j ≤ B ^ (2 * m) * B ^ (2 * j) :=
            mul_le_mul_of_nonneg_left h16 (by positivity)
        _ = B ^ (2 * k) := by rw [← pow_add, ← hmj]; ring_nf
    have hpow' : B ^ (2 * m) ≤ B ^ (2 * k) * (1 / 16 : ℝ) ^ j := by
      rw [one_div, inv_pow]
      rw [le_mul_inv_iff₀ (by positivity)]
      exact hpow
    calc (k.choose j : ℝ) * (B ^ (2 * m) * (m.factorial : ℝ))
        = B ^ (2 * m) * ((k.choose j : ℝ) * (m.factorial : ℝ)) := by ring
      _ ≤ (B ^ (2 * k) * (1 / 16 : ℝ) ^ j) * (k.factorial : ℝ) :=
          mul_le_mul hpow' hfac (by positivity) (by positivity)
      _ = B ^ (2 * k) * (k.factorial : ℝ) * (1 / 16 : ℝ) ^ j := by ring
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hg := geom16 k
  have hg' : ∑ s ∈ Finset.range k, (1 / 16 : ℝ) ^ (s + 1) ≤ 1 / 15 := by
    have : (0 : ℝ) ≤ (1 / 16) ^ k := by positivity
    linarith
  have hH : 0 ≤ Hb r k ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left hg' hH
  linarith

/-- **Off-diagonal arithmetic.** `4^k H(r, 2k) ≤ (8/9) H(r+1, k)²` for `k ≥ 1`. -/
theorem offdiag_arith (r k : ℕ) (hk : 1 ≤ k) :
    (4 : ℝ) ^ k * Hb r (2 * k) ≤ (8 / 9) * Hb (r + 1) k ^ 2 := by
  set B : ℝ := 4 * 3 ^ r with hB
  have hfact : ((2 * k).factorial : ℝ) ≤ ((2 : ℝ) ^ k * (k.factorial : ℝ)) ^ 2 := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k - k = k by omega] at h1
    have h2 : (2 * k).choose k ≤ 4 ^ k := by
      rw [← Nat.centralBinom_eq_two_mul_choose]; exact Nat.centralBinom_le_four_pow k
    have h3 : (2 * k).factorial ≤ 4 ^ k * k.factorial * k.factorial := by
      rw [← h1]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
    have h4 : (((2 * k).factorial : ℕ) : ℝ) ≤ ((4 ^ k * k.factorial * k.factorial : ℕ) : ℝ) := by
      exact_mod_cast h3
    calc ((2 * k).factorial : ℝ) ≤ ((4 ^ k * k.factorial * k.factorial : ℕ) : ℝ) := h4
      _ = ((2 : ℝ) ^ k * (k.factorial : ℝ)) ^ 2 := by
          push_cast
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
          ring
  have hsqrt : Real.sqrt ((2 * k).factorial : ℝ) ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) := by
    calc Real.sqrt ((2 * k).factorial : ℝ) ≤ Real.sqrt (((2 : ℝ) ^ k * (k.factorial : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt hfact
      _ = (2 : ℝ) ^ k * (k.factorial : ℝ) := Real.sqrt_sq (by positivity)
  have h89 : (8 : ℝ) ^ k ≤ (8 / 9) * 9 ^ k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ, pow_succ]
    have : (8 : ℝ) ^ j ≤ 9 ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
    nlinarith
  have hL : (4 : ℝ) ^ k * Hb r (2 * k) ≤ (8 : ℝ) ^ k * (B ^ (2 * k) * (k.factorial : ℝ)) := by
    rw [Hb, ← hB]
    calc (4 : ℝ) ^ k * (B ^ (2 * k) * Real.sqrt ((2 * k).factorial : ℝ))
        ≤ (4 : ℝ) ^ k * (B ^ (2 * k) * ((2 : ℝ) ^ k * (k.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt (by positivity))
            (by positivity)
      _ = (8 : ℝ) ^ k * (B ^ (2 * k) * (k.factorial : ℝ)) := by
          rw [show (8 : ℝ) ^ k = 4 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
          ring
  have hR : Hb (r + 1) k ^ 2 = (9 : ℝ) ^ k * (B ^ (2 * k) * (k.factorial : ℝ)) := by
    rw [Hb_sq, hB, pow_succ, show (4 : ℝ) * (3 ^ r * 3) = 3 * (4 * 3 ^ r) by ring, mul_pow,
      pow_mul (3 : ℝ), show (3 : ℝ) ^ 2 = 9 by norm_num]
    ring
  rw [hR]
  calc (4 : ℝ) ^ k * Hb r (2 * k) ≤ (8 : ℝ) ^ k * (B ^ (2 * k) * (k.factorial : ℝ)) := hL
    _ ≤ ((8 / 9) * 9 ^ k) * (B ^ (2 * k) * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right h89 (by positivity)
    _ = (8 / 9) * ((9 : ℝ) ^ k * (B ^ (2 * k) * (k.factorial : ℝ))) := by ring

end Closing


/-! ## §8 The sharp group-sum theorem -/

section Main

variable {p : ℕ} [NeZero p]

/-- **Main theorem (sharp field-scalar group sums).** For every modulus `p ≥ 1`, every `n`,
every `F` of multiplicative-derivative degree `≤ r` (`PhaseDeg r F`), every family of `k`
pairwise disjoint coordinate groups with nonzero scalars and weights of modulus `≤ 1`,
`|E_z F(z) ∏_j ∑_{t ∈ G_j} c_{j,t} e_p(-h_j z_t)| ≤ (4·3^r)^k √(k!)`. -/
theorem norm_gsum_le (r : ℕ) : ∀ (k n : ℕ) (κ : Type) [DecidableEq κ] (J : Finset κ),
    J.card = k → ∀ (F : (Fin n → ZMod p) → ℂ) (G : κ → Finset (Fin n)) (h : κ → ZMod p)
    (c : κ → Fin n → ℂ), PhaseDeg r F → Admissible J G h c → ‖gsum F J G h c‖ ≤ Hb r k := by
  induction r with
  | zero =>
    intro k n κ _ J hk F G h c hF H
    rcases J.eq_empty_or_nonempty with hJ | hJ
    · subst hJ
      rw [Finset.card_empty] at hk
      subst hk
      rw [gsum_empty, Hb_zero]
      exact norm_avg_le hF.bdd
    · have hconst : F = fun _ => F 0 := funext fun z => hF.2 z 0
      rw [hconst, gsum_const_eq_zero hJ H, norm_zero]
      exact Hb_nonneg _ _
  | succ r ihr =>
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
    intro n κ _ J hk F G h c hF H
    rcases J.eq_empty_or_nonempty with hJ | hJ
    · subst hJ
      rw [Finset.card_empty] at hk
      subst hk
      rw [gsum_empty, Hb_zero]
      exact norm_avg_le hF.bdd
    have hkpos : 1 ≤ k := hk ▸ Finset.card_pos.2 hJ
    -- `|L|² = E_{z,z'} F(z) conj F(z') ∏_j ψ_j(z) conj ψ_j(z')`
    have hLL : gsum F J G h c * star (gsum F J G h c)
        = avg (fun z => avg (fun z' => F z * star (F z') *
            ∏ j ∈ J, (grp (G j) (h j) (c j) z * star (grp (G j) (h j) (c j) z')))) := by
      rw [gsum, avg_mul_star]
      congr 1; funext z; congr 1; funext z'
      rw [star_mul', star_prod, Finset.prod_mul_distrib]
      ring
    -- inclusion–exclusion over forced coincidences
    have hprod : ∀ z z' : Fin n → ZMod p,
        ∏ j ∈ J, (grp (G j) (h j) (c j) z * star (grp (G j) (h j) (c j) z'))
          = ∏ j ∈ J, (grp (G j) (h j) (c j) z * star (grp (G j) (h j) (c j) z')
              - Dk (G j) (h j) (c j) z z')
            - ∑ S ∈ J.powerset.erase ∅, (∏ j ∈ S, -Dk (G j) (h j) (c j) z z') *
                ∏ j ∈ J \ S, (grp (G j) (h j) (c j) z * star (grp (G j) (h j) (c j) z')) := by
      intro z z'
      have h1 := Finset.prod_add (fun j => -Dk (G j) (h j) (c j) z z')
        (fun j => grp (G j) (h j) (c j) z * star (grp (G j) (h j) (c j) z')) J
      have h2 := Finset.add_sum_erase J.powerset (fun S => (∏ j ∈ S, -Dk (G j) (h j) (c j) z z') *
        ∏ j ∈ J \ S, (grp (G j) (h j) (c j) z * star (grp (G j) (h j) (c j) z')))
        (Finset.empty_mem_powerset J)
      simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty] at h2
      have h3 : ∏ j ∈ J, (grp (G j) (h j) (c j) z * star (grp (G j) (h j) (c j) z')
            - Dk (G j) (h j) (c j) z z')
          = ∏ j ∈ J, (-Dk (G j) (h j) (c j) z z' +
              grp (G j) (h j) (c j) z * star (grp (G j) (h j) (c j) z')) :=
        Finset.prod_congr rfl fun j _ => by ring
      rw [h3, h1, ← h2]
      ring
    have hsplit : gsum F J G h c * star (gsum F J G h c)
        = avg (fun z => avg (fun z' => F z * star (F z') *
            ∏ j ∈ J, (grp (G j) (h j) (c j) z * star (grp (G j) (h j) (c j) z')
              - Dk (G j) (h j) (c j) z z')))
          - ∑ S ∈ J.powerset.erase ∅, avg (fun z => avg (fun z' => F z * star (F z') *
              ((∏ j ∈ S, -Dk (G j) (h j) (c j) z z') *
                ∏ j ∈ J \ S, (grp (G j) (h j) (c j) z * star (grp (G j) (h j) (c j) z'))))) := by
      rw [hLL]
      simp only [hprod, mul_sub, Finset.mul_sum, avg_sub, avg_sum]
    -- the off-diagonal term
    have hX : ‖avg (fun z => avg (fun z' => F z * star (F z') *
            ∏ j ∈ J, (grp (G j) (h j) (c j) z * star (grp (G j) (h j) (c j) z')
              - Dk (G j) (h j) (c j) z z')))‖ ≤ 4 ^ k * Hb r (2 * k) := by
      rw [offdiag_term F J G h c H.disj, norm_mul, norm_pow, hk]
      have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
      rw [h4]
      refine mul_le_mul_of_nonneg_left (norm_avg_le fun σ => ?_) (by positivity)
      rw [deriv_split]
      refine norm_avg_le fun w => ?_
      refine ihr (2 * k) n (κ × Bool) (J ×ˢ (Finset.univ : Finset Bool)) ?_ _ _ _ _
        (hF.2 w) (admissible_split H σ w)
      rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, hk, mul_comm]
    -- the forced-coincidence terms
    have hY : ∀ S ∈ J.powerset.erase ∅, ‖avg (fun z => avg (fun z' => F z * star (F z') *
              ((∏ j ∈ S, -Dk (G j) (h j) (c j) z z') *
                ∏ j ∈ J \ S, (grp (G j) (h j) (c j) z *
                  star (grp (G j) (h j) (c j) z')))))‖ ≤ Hb (r + 1) (k - S.card) ^ 2 := by
      intro S hS
      obtain ⟨hS0, hSJ⟩ : S ≠ ∅ ∧ S ⊆ J := by
        simpa [Finset.mem_erase, Finset.mem_powerset] using hS
      set g : (Fin n → ZMod p) → ℂ := fun z => F z * ∏ j ∈ J \ S, grp (G j) (h j) (c j) z
        with hg
      have hYQ : avg (fun z => avg (fun z' => F z * star (F z') *
              ((∏ j ∈ S, -Dk (G j) (h j) (c j) z z') *
                ∏ j ∈ J \ S, (grp (G j) (h j) (c j) z * star (grp (G j) (h j) (c j) z')))))
          = (-1) ^ S.card * Qf S G h c g := by
        rw [Qf, mul_avg]
        congr 1; funext z
        rw [mul_avg]
        congr 1; funext z'
        rw [Finset.prod_neg, Finset.prod_mul_distrib, hg, star_mul', star_prod]
        ring
      rw [hYQ, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine (norm_Qf_le S G h c (H.mono hSJ) g).trans (ravg_le_of_le fun z => ?_)
      have hdisj : ∀ j ∈ J \ S, Disjoint (G j) (S.biUnion G) := by
        intro j hj
        rw [Finset.disjoint_biUnion_right]
        intro i hi
        obtain ⟨hjJ, hjS⟩ := Finset.mem_sdiff.1 hj
        exact H.disj j hjJ i (hSJ hi) fun he => hjS (he ▸ hi)
      rw [hg, Fr_gsum F (J \ S) G h c _ hdisj z]
      have hcard : 1 ≤ S.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hS0)
      have hlt : k - S.card < k := by omega
      have hbound := ihk (k - S.card) hlt n κ (J \ S)
        (by rw [Finset.card_sdiff_of_subset hSJ, hk]) _ G h c
        (hF.freeze (S.biUnion G) z) (H.mono Finset.sdiff_subset)
      exact pow_le_pow_left₀ (norm_nonneg _) hbound 2
    have hdiag := diag_arith (r + 1) J
    rw [hk] at hdiag
    have hoff := offdiag_arith r k hkpos
    have hsq : ‖gsum F J G h c‖ ^ 2 ≤ Hb (r + 1) k ^ 2 := by
      calc ‖gsum F J G h c‖ ^ 2 = ‖gsum F J G h c * star (gsum F J G h c)‖ := by
            rw [norm_mul, norm_star, sq]
        _ ≤ 4 ^ k * Hb r (2 * k) + ∑ S ∈ J.powerset.erase ∅, Hb (r + 1) (k - S.card) ^ 2 := by
            rw [hsplit]
            refine (norm_sub_le _ _).trans (add_le_add hX ?_)
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum hY)
        _ ≤ (8 / 9) * Hb (r + 1) k ^ 2 + (1 / 15) * Hb (r + 1) k ^ 2 := add_le_add hoff hdiag
        _ ≤ Hb (r + 1) k ^ 2 := by nlinarith [sq_nonneg (Hb (r + 1) k)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Hb_nonneg _ _) two_ne_zero).1 hsq

/-- Normalized Fourier coefficient `F̂(α) = E_z F(z) e_p(-α·z)`. -/
noncomputable def Fhat {n : ℕ} (F : (Fin n → ZMod p) → ℂ) (α : Fin n → ZMod p) : ℂ :=
  avg (fun z => F z * ep p (-(α ⬝ᵥ z)))

/-- **Level-one corollary.** For `PhaseDeg r F`, any coordinate set `G` and `h ≠ 0`,
`∑_{t ∈ G} |F̂(h e_t)| ≤ 4·3^r`, uniformly in `n`. -/
theorem sum_norm_Fhat_single_le {r n : ℕ} {F : (Fin n → ZMod p) → ℂ} (hF : PhaseDeg r F)
    (G : Finset (Fin n)) {h : ZMod p} (hh : h ≠ 0) :
    ∑ t ∈ G, ‖Fhat F (Pi.single t h)‖ ≤ 4 * 3 ^ r := by
  set a : Fin n → ℂ := fun t => Fhat F (Pi.single t h) with ha
  set c : Unit → Fin n → ℂ := fun _ t => if a t = 0 then 0 else star (a t) / (‖a t‖ : ℂ) with hc
  have hca : ∀ t, c () t * a t = ((‖a t‖ : ℝ) : ℂ) := by
    intro t
    by_cases h0 : a t = 0
    · simp [hc, h0]
    · have hn : (‖a t‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 h0)
      simp only [hc, h0, ↓reduceIte]
      rw [div_mul_eq_mul_div, star_mul_self', div_eq_iff hn]
      push_cast
      ring
  have hcb : ∀ t, ‖c () t‖ ≤ 1 := by
    intro t
    by_cases h0 : a t = 0
    · simp [hc, h0]
    · have hpos : 0 < ‖a t‖ := norm_pos_iff.2 h0
      simp only [hc, h0, ↓reduceIte, norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_norm]
      rw [div_self hpos.ne']
  have H : Admissible ({()} : Finset Unit) (fun _ => G) (fun _ => h) c :=
    ⟨by simp, by simp [hh], fun _ _ t => hcb t⟩
  have hmain := norm_gsum_le r 1 n Unit {()} (by simp) F (fun _ => G) (fun _ => h) c hF H
  rw [Hb_one] at hmain
  have hg : gsum F {()} (fun _ => G) (fun _ => h) c = ((∑ t ∈ G, ‖a t‖ : ℝ) : ℂ) := by
    simp only [gsum, Finset.prod_singleton, grp, Finset.mul_sum, avg_sum]
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← hca t]
    simp only [ha, Fhat]
    rw [mul_avg]
    congr 1
    funext z
    rw [chi, single_dotProduct]
    ring
  rw [hg, Complex.norm_of_nonneg (Finset.sum_nonneg fun t _ => norm_nonneg _)] at hmain
  exact hmain

end Main


/-! ## §9 Classical polynomial phases and the Fourier form -/

section Poly

open MvPolynomial

variable {R : Type*} [CommRing R] {σ : Type*}

theorem totalDegree_X_le_one' (s : σ) : (X s : MvPolynomial σ R).totalDegree ≤ 1 := by
  simpa [X] using totalDegree_monomial_le (Finsupp.single s 1) (1 : R)

/-- `deg((X_a + c)^e - X_a^e) ≤ e - 1`. -/
theorem totalDegree_shift_pow_sub (a : σ) (c : R) (e : ℕ) :
    ((X a + C c : MvPolynomial σ R) ^ e - X a ^ e).totalDegree ≤ e - 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hXe : (X a ^ e : MvPolynomial σ R).totalDegree ≤ e :=
      (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left e (totalDegree_X_le_one' (R := R) a))
    have hsplit : (X a + C c : MvPolynomial σ R) ^ (e + 1) - X a ^ (e + 1)
        = ((X a + C c) ^ e - X a ^ e) * (X a + C c) + X a ^ e * C c := by ring
    have hXC : (X a + C c : MvPolynomial σ R).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (max_le (totalDegree_X_le_one' a) (by simp))
    rw [hsplit]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rcases Nat.eq_zero_or_pos e with he | he
      · subst he; simp
      · exact (totalDegree_mul _ _).trans (by omega)
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)

theorem totalDegree_shift_prod_sub [DecidableEq σ] (c : σ → R) (e : σ → ℕ) (s : Finset σ) :
    (∏ i ∈ s, (X i + C (c i) : MvPolynomial σ R) ^ e i - ∏ i ∈ s, X i ^ e i).totalDegree
      ≤ (∑ i ∈ s, e i) - 1 := by
  have hdegX : ∀ i k, ((X i : MvPolynomial σ R) ^ k).totalDegree ≤ k := fun i k =>
    (totalDegree_pow _ _).trans
      (by simpa using Nat.mul_le_mul_left k (totalDegree_X_le_one' (R := R) i))
  have hdegXC : ∀ i k, ((X i + C (c i) : MvPolynomial σ R) ^ k).totalDegree ≤ k := fun i k =>
    (totalDegree_pow _ _).trans (by
      simpa using Nat.mul_le_mul_left k ((totalDegree_add _ _).trans
        (max_le (totalDegree_X_le_one' (R := R) i) (by simp))))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    set U := (X a + C (c a) : MvPolynomial σ R) ^ e a
    set V := ∏ i ∈ s, (X i + C (c i) : MvPolynomial σ R) ^ e i
    set W := ∏ i ∈ s, (X i : MvPolynomial σ R) ^ e i
    have hV : V.totalDegree ≤ ∑ i ∈ s, e i :=
      (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => hdegXC i (e i))
    rcases Nat.eq_zero_or_pos (e a) with hea | hea
    · have hU : U = 1 := by simp [U, hea]
      rw [hU, hea, pow_zero, one_mul, one_mul, zero_add]
      exact ih
    · rcases Nat.eq_zero_or_pos (∑ i ∈ s, e i) with hes | hes
      · have he0 : ∀ i ∈ s, e i = 0 := (Finset.sum_eq_zero_iff).1 hes
        have hVW : V = 1 ∧ W = 1 := ⟨Finset.prod_eq_one fun i hi => by simp [he0 i hi],
          Finset.prod_eq_one fun i hi => by simp [he0 i hi]⟩
        rw [hVW.1, hVW.2, mul_one, mul_one, hes, add_zero]
        exact totalDegree_shift_pow_sub a (c a) (e a)
      · have hsplit : U * V - X a ^ e a * W = (U - X a ^ e a) * V + X a ^ e a * (V - W) := by
          ring
        rw [hsplit]
        refine (totalDegree_add _ _).trans (max_le ?_ ?_)
        · refine (totalDegree_mul _ _).trans ?_
          have h1 : (U - X a ^ e a).totalDegree ≤ e a - 1 :=
            totalDegree_shift_pow_sub (R := R) a (c a) (e a)
          omega
        · refine (totalDegree_mul _ _).trans ?_
          have := hdegX a (e a)
          omega

/-- **Field derivative degree drop.** Over every commutative ring, `P(z + h) - P(z)` has total
degree at most `deg P - 1`. -/
theorem shift_degree_drop [DecidableEq σ] (P : MvPolynomial σ R) (h : σ → R) (d : ℕ)
    (hP : P.totalDegree ≤ d) :
    (aeval (fun i => X i + C (h i)) P - P).totalDegree ≤ d - 1 := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [aeval_monomial, monomial_eq, algebraMap_eq, Finsupp.prod, Finsupp.prod, ← mul_sub]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_shift_prod_sub h m m.support).trans ?_
  have := (le_totalDegree hm).trans hP
  have hsum : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  omega

theorem eval_shift {p n : ℕ} (P : MvPolynomial (Fin n) (ZMod p)) (h z : Fin n → ZMod p) :
    eval z (aeval (fun i => X i + C (h i)) P) = eval (z + h) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add q r hq hr => simp only [map_add, hq, hr]
  | mul_X q i hq => simp only [map_mul, hq, aeval_X, eval_X, map_add, eval_C, Pi.add_apply]

/-- **Bridge.** A classical phase `e_p(P)` with `deg P ≤ r` has multiplicative-derivative
degree `≤ r`. -/
theorem phaseDeg_ep_eval {p n : ℕ} [NeZero p] :
    ∀ (r : ℕ) (P : MvPolynomial (Fin n) (ZMod p)), P.totalDegree ≤ r →
      PhaseDeg r (fun z => ep p (eval z P))
  | 0, P, hP => by
    refine ⟨fun z => (norm_ep _).le, fun z z' => ?_⟩
    have h0 : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hP)
    rw [h0]
    simp only [eval_C]
  | r + 1, P, hP => by
    refine ⟨fun z => (norm_ep _).le, fun w => ?_⟩
    have hQ := shift_degree_drop P w (r + 1) hP
    have e : (fun z => ep p (eval (z + w) P) * star (ep p (eval z P)))
        = fun z => ep p (eval z (aeval (fun i => X i + C (w i)) P - P)) := funext fun z => by
      rw [star_ep, ← ep_add, map_sub, eval_shift, sub_eq_add_neg]
    rw [e]
    exact phaseDeg_ep_eval r _ (by simpa using hQ)

end Poly

section Fourier

variable {p : ℕ} [NeZero p] {n : ℕ}

theorem ep_sum {α : Type*} (s : Finset α) (f : α → ZMod p) :
    ep p (∑ a ∈ s, f a) = ∏ a ∈ s, ep p (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ep_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ep_add, ih]

/-- **Fourier form.** For groups indexed by `Fin k`, the group sum is the frequency sum
`∑_{i ∈ ∏_j G_j} (∏_j c_{j,i_j}) F̂(∑_j h_j e_{i_j})` of 63X, eq. (1). -/
theorem gsum_eq_fourier {k : ℕ} (F : (Fin n → ZMod p) → ℂ) (G : Fin k → Finset (Fin n))
    (hg : Fin k → ZMod p) (c : Fin k → Fin n → ℂ) :
    gsum F Finset.univ G hg c = ∑ i ∈ Fintype.piFinset G,
      (∏ j, c j (i j)) * Fhat F (∑ j, Pi.single (i j) (hg j)) := by
  simp only [gsum, grp, Finset.prod_univ_sum, Finset.mul_sum, avg_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fhat, mul_avg]
  congr 1
  funext z
  have hchi : ∏ j, chi (hg j) (i j) z = ep p (-((∑ j, Pi.single (i j) (hg j)) ⬝ᵥ z)) := by
    rw [sum_dotProduct, ← Finset.sum_neg_distrib, ep_sum]
    simp only [chi, single_dotProduct]
  rw [← hchi, Finset.prod_mul_distrib]
  ring

/-- **Headline, Fourier form, classical phases.** Every prime (indeed every modulus `p ≥ 1`),
every `n`, `deg P ≤ r`, pairwise disjoint `G_j`, `h_j ≠ 0`, `|c| ≤ 1`:
`|∑_{i} (∏_j c_{j,i_j}) F̂(∑_j h_j e_{i_j})| ≤ (4·3^r)^k √(k!)` for `F = e_p(P)`. -/
theorem norm_fourier_groupsum_le {k r : ℕ} (P : MvPolynomial (Fin n) (ZMod p))
    (hP : P.totalDegree ≤ r) (G : Fin k → Finset (Fin n))
    (hdisj : ∀ i j, i ≠ j → Disjoint (G i) (G j)) (hg : Fin k → ZMod p) (hg0 : ∀ j, hg j ≠ 0)
    (c : Fin k → Fin n → ℂ) (hc : ∀ j t, ‖c j t‖ ≤ 1) :
    ‖∑ i ∈ Fintype.piFinset G, (∏ j, c j (i j)) *
        Fhat (fun z => ep p (MvPolynomial.eval z P)) (∑ j, Pi.single (i j) (hg j))‖
      ≤ ((4 : ℝ) * 3 ^ r) ^ k * Real.sqrt (k.factorial : ℝ) := by
  rw [← gsum_eq_fourier]
  have H : Admissible (Finset.univ : Finset (Fin k)) G hg c :=
    ⟨fun i _ j _ hij => hdisj i j hij, fun j _ => hg0 j, fun j _ t => hc j t⟩
  simpa [Hb] using norm_gsum_le r k n (Fin k) Finset.univ (by simp) _ G hg c
    (phaseDeg_ep_eval r P hP) H

/-- **Level-one headline, classical phases.** `∑_{t ∈ G} |F̂(h e_t)| ≤ 4·3^r` for
`F = e_p(P)`, `deg P ≤ r`, `h ≠ 0`, uniformly in `n`. -/
theorem sum_norm_Fhat_single_poly_le {r : ℕ} (P : MvPolynomial (Fin n) (ZMod p))
    (hP : P.totalDegree ≤ r) (G : Finset (Fin n)) {h : ZMod p} (hh : h ≠ 0) :
    ∑ t ∈ G, ‖Fhat (fun z => ep p (MvPolynomial.eval z P)) (Pi.single t h)‖ ≤ 4 * 3 ^ r :=
  sum_norm_Fhat_single_le (phaseDeg_ep_eval r P hP) G hh

end Fourier

end RhoFloor.PhaseGroupSumIsolation
