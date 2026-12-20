import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Finset
noncomputable section
namespace RhoFloor.Round67L.Lane66F

/-! ## Reserve all pool positions before differentiating

The light rows are R. Large blocks are already fixed and removed from the
domain of the coloring. Color none is V, some h gives the h-th anchor pool. -/
section Coloring
variable {R H W : Type} [Fintype R] [DecidableEq R] [DecidableEq H]
  (large : Finset R) (paint : ↥(univ \ large) → Option H)

def pool (c : Option H) : Finset R :=
  (univ.filter fun i => paint i = c).map (Function.Embedding.subtype _)

theorem pool_partition (i : R) :
    (∃ c, i ∈ pool large paint c) ↔ i ∉ large := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨j, _, rfl⟩ := mem_map.mp hc
    exact (mem_sdiff.mp j.property).2
  · intro hi
    let j : ↥(univ \ large) := ⟨i, mem_sdiff.mpr ⟨mem_univ i, hi⟩⟩
    exact ⟨paint j, mem_map.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩⟩

theorem pool_disjoint {a b : Option H} (hab : a ≠ b) :
    Disjoint (pool large paint a) (pool large paint b) := by
  apply disjoint_left.mpr
  intro i h₁ h₂
  obtain ⟨j, hj, rfl⟩ := mem_map.mp h₁
  obtain ⟨l, hl, he⟩ := mem_map.mp h₂
  have : l = j := Subtype.ext he
  subst l
  exact hab ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hl).2)

theorem pool_size (c : Option H) (s : ℕ) (h : Fintype.card R ≤ s) :
    (pool large paint c).card ≤ s := (card_le_univ _).trans h

omit [DecidableEq R] in
theorem row_count (wt : R → ℕ) (s : ℕ) (used : ∀ i, 1 ≤ wt i) (budget : ∑ i, wt i ≤ s) :
    Fintype.card R ≤ s := by
  simpa using (sum_le_sum (s := univ) fun i _ => used i).trans budget

def empirical (h : H) (X : R → W) (s : ℝ) (U f : W → ℝ) [Fintype W] : ℝ :=
  s * (∑ y, U y * f y) + ∑ i ∈ pool large paint (some h), f (X i)

/-- All measures, including those of deleted slots, survive changes in V. -/
theorem frozen_empirical [Fintype W] (X Y : R → W)
    (fixed : ∀ i ∉ pool large paint none, X i = Y i) (h : H) (s : ℝ) (U f : W → ℝ) :
    empirical large paint h X s U f = empirical large paint h Y s U f := by
  unfold empirical
  congr 1
  exact sum_congr rfl fun i hi => congrArg f (fixed i
    (disjoint_left.mp (pool_disjoint large paint (a := some h) (b := none) (by simp)) hi))

/-- Count extensions of any injective remaining tuple by splitting off unused rows.
Take P = Fin u ⊕ H ⊕ H, with the last H assigned the distinct anchor colors. -/
theorem coloring_multiplicity {P T : Type} [Fintype P] [Fintype T] [DecidableEq P]
    [DecidableEq T] [Fintype H] (e : P ⊕ T ≃ ↥(univ \ large)) (want : P → Option H) :
    Fintype.card {c : ↥(univ \ large) → Option H // ∀ p, c (e (.inl p)) = want p} *
      (Fintype.card H + 1) ^ Fintype.card P =
    Fintype.card (↥(univ \ large) → Option H) := by
  classical
  let E : {c : ↥(univ \ large) → Option H // ∀ p, c (e (.inl p)) = want p} ≃
      (T → Option H) :=
    { toFun := fun c t => c.val (e (.inr t))
      invFun := fun f => ⟨fun i => Sum.elim want f (e.symm i), by simp⟩
      left_inv := by
        intro c
        apply Subtype.ext
        funext i
        obtain ⟨p | t, rfl⟩ := e.surjective i
        · simp [c.property]
        · simp
      right_inv := by intro f; funext t; simp }
  rw [Fintype.card_congr E, Fintype.card_fun, Fintype.card_fun,
    ← Fintype.card_congr e, Fintype.card_sum, Fintype.card_option, pow_add, mul_comm]

/-- A tilted base law and a possibly sample-dependent section. The second
term on the right is the contribution of the unchanged corner in (5). -/
theorem anchor_centering [Fintype W] (U ρ : W → ℝ) (F : W → W → ℝ)
    (normalized : ∑ x, U x * ρ x = 1) (positive : ∀ x, 0 < ρ x) :
    (∑ x, U x * ρ x * ∑ y, U y * (F y y - F x y)) =
    ∑ x, U x * ρ x * (F x x / ρ x - ∑ y, U y * F x y) := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, normalized, one_mul]
  congr 1
  apply sum_congr rfl
  intro x _
  field_simp [(positive x).ne']

end Coloring

/-! ## Four rational prices and both likelihood conventions -/
def Feasible (v γ : ℚ) : Prop :=
  2*v - γ ≤ 1 ∧ 3*v ≤ 2 ∧ 5*v + 2*γ ≤ 4 ∧ 4*v + 4*γ ≤ 4

theorem summit_binds :
    let v : ℚ := 2/3
    let γ : ℚ := 1/3
    Feasible v γ ∧ 2*v - γ = 1 ∧ 3*v = 2 ∧ 5*v + 2*γ = 4 ∧ 4*v + 4*γ = 4 := by
  norm_num [Feasible]

theorem heavy_terminal_dual (v γ : ℚ) :
    (1/3)*(2*v - γ - 1) + (1/12)*(4*v + 4*γ - 4) = v - 2/3 := by ring

theorem heavy_release_dual (v γ : ℚ) :
    (2/9)*(2*v - γ - 1) + (1/9)*(5*v + 2*γ - 4) = v - 2/3 := by ring

theorem price_converse {v γ : ℚ} (h : Feasible v γ) :
    v ≤ 2/3 ∧ (v = 2/3 → γ = 1/3) := by
  constructor
  · linarith only [heavy_terminal_dual v γ, h.1, h.2.2.2]
  · intro hv
    linarith only [hv, h.1, h.2.2.2]

theorem feasible_iff (v : ℚ) : (∃ γ, Feasible v γ) ↔ v ≤ 2/3 := by
  constructor
  · rintro ⟨γ, h⟩
    exact (price_converse h).1
  · intro hv
    exact ⟨1/3, by unfold Feasible; exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

theorem no_cap_above {v : ℚ} (hv : 2/3 < v) : ¬∃ γ, Feasible v γ :=
  mt (feasible_iff v).mp (not_le.mpr hv)

/-- Exact simultaneous improvements required to gain ε in v. H, S, R, T
are additive relaxations in the four original row units, respectively.
Choosing the smallest allowed cap realizes sufficiency. -/
theorem gain_iff (ε H S R T : ℚ) :
    let v : ℚ := 2/3 + ε
    (∃ γ, 2*v - γ ≤ 1+H ∧ 3*v ≤ 2+S ∧ 5*v + 2*γ ≤ 4+R ∧ 4*v + 4*γ ≤ 4+T) ↔
      3*ε ≤ S ∧ 9*ε ≤ 2*H+R ∧ 12*ε ≤ 4*H+T := by
  dsimp
  constructor
  · rintro ⟨γ, h₁, h₂, h₃, h₄⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨1/3 + 2*ε - H, by linarith, by linarith, by linarith, by linarith⟩

/-- r released and z terminal pairs. The denominator is four, k is log N. -/
def price (k v γ u r z b e : ℚ) : ℚ :=
  u*(3*v-2*k) + r*(5*v+2*γ-4*k) + z*(4*v+4*γ-4*k) + 4*b*(v-k) + 4*e*k

theorem price_expansion (k v γ u r z b e : ℚ) :
    4*(b*v - (r+z+b-e)*k) + 2*(r+z)*γ - 2*u*k + 2*v*(u+r+z)
      + u*v + 3*v*r + 2*(v+γ)*z = price k v γ u r z b e := by
  unfold price
  ring

theorem price_discount (k δ η u r z b e : ℚ) :
    price k (2*k/3 - δ) (k/3 - η) u r z b e =
      4*k*(3*e-b)/3 - δ*(3*u+5*r+4*z+4*b) - η*(2*r+4*z) := by
  unfold price
  ring

theorem triple_charge (ε b : ℚ) :
    price 1 (2/3 + ε) (1/3) 0 0 0 (3*b) b = 12*b*ε := by
  unfold price
  ring

theorem likelihood (u r z b : ℕ) :
    let ℓ : ℚ := r + (z : ℚ)
    let a : ℚ := u + 2*ℓ + b
    ℓ + (u + (r : ℚ))/2 + z/2 = (u+3*ℓ)/2 ∧
    ℓ + (u + (r : ℚ))/2 ≤ a ∧ (u+3*ℓ)/2 ≤ a ∧
    a ≤ 3*u+5*(r : ℚ)+4*z+4*b := by
  dsimp
  have hu : (0 : ℚ) ≤ u := by positivity
  have hr : (0 : ℚ) ≤ r := by positivity
  have hz : (0 : ℚ) ≤ z := by positivity
  have hb : (0 : ℚ) ≤ b := by positivity
  exact ⟨by ring, by linarith, by linarith, by linarith⟩

/-- Integer floors, the actual 128p discount, au/2 sign loss, an explicit
8pa allowance and the full 4s cell cost at the last order. -/
theorem finite_bit_budget (k u r z b e : ℕ) (hk : 4 ≤ k) (hb : 3*e ≤ b)
    (ha : 0 < u + 2*(r+z) + b) (hp : u + 2*(r+z) + b ≤ k.sqrt) :
    let a : ℚ := ↑(u + 2*(r+z) + b)
    let p : ℚ := ↑k.sqrt
    let v : ℚ := ↑(2*k/3) - 128*p
    let γ : ℚ := ↑(k/3)
    price k v γ u r z b e / 4 + a*u/2 + 8*p*a +
      (if a = p then 2 + v else 0) < 0 := by
  let a : ℚ := ↑(u + 2*(r+z) + b)
  let p : ℚ := ↑k.sqrt
  let v : ℚ := ↑(2*k/3) - 128*p
  let γ : ℚ := ↑(k/3)
  change price k v γ u r z b e / 4 + a*u/2 + 8*p*a + (if a = p then 2 + v else 0) < 0
  have hpa : a ≤ p := by dsimp [a, p]; exact_mod_cast hp
  have hap : 0 < a := by dsimp [a]; exact_mod_cast ha
  have hu : (u : ℚ) ≤ a := by
    dsimp [a]
    exact_mod_cast (show u ≤ u + 2*(r+z) + b by omega)
  have hvs : v ≤ 2*k/3 - 128*p := by
    have h : (↑(2*k/3) : ℚ)*3 ≤ 2*k := by exact_mod_cast Nat.div_mul_le_self (2*k) 3
    unfold v
    linarith
  have hγ : γ ≤ (k : ℚ)/3 := by
    have h : γ*3 ≤ k := by unfold γ; exact_mod_cast Nat.div_mul_le_self k 3
    linarith
  have hd : a ≤ 3*(u : ℚ)+5*r+4*z+4*b := by
    simpa [a, add_assoc] using (likelihood u r z b).2.2.2
  have he : 3*(e : ℚ) ≤ b := by exact_mod_cast hb
  have hprice : price k v γ u r z b e ≤ -128*p*a := by
    have h := price_discount k (2*k/3-v) (k/3-γ) u r z b e
    rw [sub_sub_cancel, sub_sub_cancel] at h
    have h₁ := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℚ) k)
    have h₂ := mul_le_mul (show 128*p ≤ 2*k/3-v by linarith) hd hap.le
      (show 0 ≤ 2*k/3-v by linarith [hap.trans_le hpa])
    have h₃ := mul_nonneg (sub_nonneg.mpr hγ) (show 0 ≤ 2*(r : ℚ)+4*z by positivity)
    linarith only [h, h₁, h₂, h₃]
  have hsign := mul_le_mul_of_nonneg_left (hu.trans hpa) hap.le
  have hpos := mul_pos (hap.trans_le hpa) hap
  split
  · rename_i heq
    have hsq : (k : ℚ) < (p+1)*(p+1) := by
      unfold p
      exact_mod_cast (Nat.sqrt_lt.mp (Nat.lt_succ_self k.sqrt))
    have hk' : (4 : ℚ) ≤ k := by exact_mod_cast hk
    rw [heq] at hprice hsign hpos hap ⊢
    nlinarith only [hprice, hsign, hpos, hap, hvs, hsq, hk', sq_nonneg (p-1)]
  · linarith

/-! ## Energy at fixed pools

I indexes only V minus the already chosen copy rows. φ is a one-row
orthonormal system, with label zero for the constant. A tensor expansion
is supplied by its coefficients. No lower bound on their norm is needed. -/
section Fresh
variable {I W M : Type} [Fintype I] [Fintype W] [Fintype M] [DecidableEq I]
    [DecidableEq M] [Zero M]

structure RowLaw (I W M : Type) [Fintype W] [DecidableEq M] [Zero M] where
  μ : I → W → ℝ
  nn : ∀ i x, 0 ≤ μ i x
  mass : ∀ i, ∑ x, μ i x = 1
  φ : I → M → W → ℝ
  mean : ∀ i a, ∑ x, μ i x * φ i a x = if a = 0 then 1 else 0
  gram : ∀ i a b, ∑ x, μ i x * (φ i a x * φ i b x) = if a = b then 1 else 0

variable (D : RowLaw I W M)

def rowFactor (J : Finset I) (i : I) (a : M) (z : W × W) : ℝ :=
  if i ∈ J then D.φ i a z.2 - D.φ i a z.1 else D.φ i a z.1

def mark (J : Finset I) (i : I) (a : M) : ℝ :=
  if i ∈ J then (if a = 0 then 0 else 2) else 1

omit [Fintype I] [Fintype M] in
theorem row_gram (J : Finset I) (i : I) (a b : M) :
    ∑ z : W × W, (D.μ i z.1 * D.μ i z.2) *
        (rowFactor D J i a z * rowFactor D J i b z) =
    if a = b then mark J i a else 0 := by
  rw [Fintype.sum_prod_type]
  by_cases hi : i ∈ J
  · simp only [rowFactor, hi, ite_true]
    have point (x y : W) :
        D.μ i x * D.μ i y * ((D.φ i a y - D.φ i a x) * (D.φ i b y - D.φ i b x)) =
        D.μ i x * (D.μ i y * (D.φ i a y * D.φ i b y)) +
        D.μ i x * (D.φ i a x * D.φ i b x) * D.μ i y -
        D.μ i x * D.φ i a x * (D.μ i y * D.φ i b y) -
        D.μ i x * D.φ i b x * (D.μ i y * D.φ i a y) := by ring
    simp only [point, sum_sub_distrib, sum_add_distrib, ← mul_sum, D.mass,
      D.mean, D.gram, mul_one, ← sum_mul]
    by_cases hab : a = b
    · subst b
      by_cases ha : a = 0 <;> norm_num [ha, hi, mark]
    · by_cases ha : a = 0
      · subst a
        simp [hab, Ne.symm hab]
      · simp [hab, ha]
  · have point (x y : W) :
        D.μ i x * D.μ i y * (D.φ i a x * D.φ i b x) =
        D.μ i x * (D.φ i a x * D.φ i b x) * D.μ i y := by ring
    simp only [rowFactor, hi, ite_false, point, ← mul_sum, D.mass, mul_one, D.gram, mark]

def productLaw (ν : I → W → ℝ) (x : I → W × W) : ℝ :=
  ∏ i, D.μ i (x i).1 * ν i (x i).2

def tensor (J : Finset I) (a : I → M) (x : I → W × W) : ℝ :=
  ∏ i, rowFactor D J i (a i) (x i)

def supp (a : I → M) := univ.filter fun i => a i ≠ 0

omit [Fintype M] in
theorem tensor_gram (J : Finset I) (a b : I → M) :
    ∑ x, productLaw D D.μ x * (tensor D J a x * tensor D J b x) =
      if a = b then (if J ⊆ supp a then (2 : ℝ)^J.card else 0) else 0 := by
  unfold productLaw tensor
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i z => D.μ i z.1 * D.μ i z.2 *
    (rowFactor D J i (a i) z * rowFactor D J i (b i) z))]
  simp only [row_gram]
  by_cases hab : a = b
  · subst b
    simp only [ite_true]
    by_cases hs : J ⊆ supp a
    · rw [ite_eq_left hs]
      calc
        _ = ∏ i, if i ∈ J then (2 : ℝ) else 1 := by
          refine prod_congr rfl fun i _ => ?_
          by_cases hi : i ∈ J
          · simp [mark, hi, (mem_filter.mp (hs hi)).2]
          · simp [mark, hi]
        _ = _ := by rw [Fintype.prod_ite_mem, prod_const]
    · rw [ite_eq_right hs]
      obtain ⟨i, hi, hn⟩ := not_subset.mp hs
      simp [supp] at hn
      exact prod_eq_zero (mem_univ i) (by simp [mark, hi, hn])
  · rw [ite_eq_right hab]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    exact prod_eq_zero (mem_univ i) (by simp [hi])

def delta (c : (I → M) → ℝ) (J : Finset I) (x : I → W × W) : ℝ :=
  ∑ a, c a * tensor D J a x

def energy (ν : I → W → ℝ) (c : (I → M) → ℝ) (J : Finset I) : ℝ :=
  ∑ x, productLaw D ν x * delta D c J x ^ 2

theorem fresh_square (c : (I → M) → ℝ) (J : Finset I) :
    energy D D.μ c J =
    ∑ a, if J ⊆ supp a then 2^J.card * (c a)^2 else 0 := by
  unfold energy delta
  simp only [sq, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  have gram (b : I → M) :
      (∑ x, productLaw D D.μ x * (c a * tensor D J a x * (c b * tensor D J b x))) =
      c a * c b * (if a = b then (if J ⊆ supp a then (2 : ℝ)^J.card else 0) else 0) := by
    rw [← tensor_gram D J a b, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [gram, mul_ite, mul_zero, Fintype.sum_ite_eq]
  split <;> ring

def chosen {n : ℕ} (J : Fin n ↪ I) := univ.map J

omit [Fintype I] [DecidableEq I] in
theorem chosen_card {n : ℕ} (J : Fin n ↪ I) : (chosen J).card = n := by
  simp [chosen]

/-- Ordered distinct tuples supported inside S are injections into S. -/
theorem ordered_count (S : Finset I) (n : ℕ) :
    (univ.filter fun J : Fin n ↪ I => chosen J ⊆ S).card = S.card.descFactorial n := by
  let E : {J : Fin n ↪ I // chosen J ⊆ S} ≃ (Fin n ↪ ↥S) :=
    { toFun := fun J =>
        ⟨fun j => ⟨J.val j, J.property (mem_map.mpr ⟨j, mem_univ _, rfl⟩)⟩,
          fun _ _ h => J.val.injective (congrArg Subtype.val h)⟩
      invFun := fun f => ⟨f.trans (Function.Embedding.subtype _), by
        intro i hi
        obtain ⟨j, _, rfl⟩ := mem_map.mp hi
        exact (f j).property⟩
      left_inv := by intro J; rfl
      right_inv := by intro f; rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr E, Fintype.card_embedding_eq,
    Fintype.card_coe, Fintype.card_fin]

/-- Equation (12), with each support decomposed into its tensor modes. -/
theorem fresh_identity (c : (I → M) → ℝ) (n : ℕ) :
    (∑ J : Fin n ↪ I, energy D D.μ c (chosen J)) =
    2^n * ∑ a, ((supp a).card.descFactorial n : ℝ) * (c a)^2 := by
  simp only [fresh_square, chosen_card]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter, sum_const, ordered_count, nsmul_eq_mul]
  ring

/-- Grouping all tensor modes by exact support gives the vector identity
after summing the separate component energies. -/
theorem support_identity {C : Type} [Fintype C] (c : C → (I → M) → ℝ) (n : ℕ) :
    (∑ j, ∑ J : Fin n ↪ I, energy D D.μ (c j) (chosen J)) =
      2^n * ∑ S : Finset I, (S.card.descFactorial n : ℝ) *
        ∑ j, ∑ a : {a : I → M // supp a = S}, (c j a)^2 := by
  simp only [fresh_identity, ← mul_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset (Finset I)))]
  refine sum_congr rfl fun j _ => ?_
  rw [← Fintype.sum_fiberwise (supp (I := I) (M := M))
    (fun a => ((supp a).card.descFactorial n : ℝ) * (c j a)^2)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun a _ => by rw [a.property]

theorem base_energy (c : (I → M) → ℝ) :
    energy D D.μ c ∅ = ∑ a, (c a)^2 := by
  simp [fresh_square]

/-- The factored tensor differences really are the signed replacement
corners of the same section for every choice of J. -/
theorem delta_corners (c : (I → M) → ℝ) (J : Finset I) (x : I → W × W) :
    delta D c J x =
    ∑ T ∈ J.powerset, (-1 : ℝ)^T.card *
      delta D c ∅ (fun i => (if i ∈ J \ T then (x i).2 else (x i).1, (x i).2)) := by
  unfold delta
  simp only [mul_sum]
  rw [sum_comm (s := J.powerset)]
  refine sum_congr rfl fun a _ => ?_
  have fac : tensor D J a x =
      (∏ i ∈ J, (D.φ i (a i) (x i).2 - D.φ i (a i) (x i).1)) *
      ∏ i ∈ Jᶜ, D.φ i (a i) (x i).1 := by
    unfold tensor
    rw [← prod_mul_prod_compl J]
    congr 1
    · exact prod_congr rfl fun i hi => by simp [rowFactor, hi]
    · exact prod_congr rfl fun i hi => by simp [rowFactor, mem_compl.mp hi]
  rw [fac, prod_sub, sum_mul, mul_sum]
  refine sum_congr rfl fun T ht => ?_
  let g := fun i => D.φ i (a i) (if i ∈ J \ T then (x i).2 else (x i).1)
  have fac' : (∏ i, g i) = ((∏ i ∈ J \ T, D.φ i (a i) (x i).2) *
      ∏ i ∈ T, D.φ i (a i) (x i).1) * ∏ i ∈ Jᶜ, D.φ i (a i) (x i).1 := by
    rw [← prod_mul_prod_compl J, ← prod_sdiff (mem_powerset.mp ht)]
    congr 1
    · congr 1
      · exact prod_congr rfl fun i hi => by simp only [g, hi, ite_true]
      · exact prod_congr rfl fun i hi => by simp [g, hi]
    · exact prod_congr rfl fun i hi => by simp [g, mem_compl.mp hi]
  simp only [tensor, rowFactor, notMem_empty, ite_false]
  unfold g at fac'
  rw [fac']
  ring

def alternatives (U : W → ℝ) (J : Finset I) (i : I) :=
  if i ∈ J then U else D.μ i

theorem change_law (t : ℝ) (ht : 0 ≤ 1-t) (U : W → ℝ) (hu : ∀ x, 0 ≤ U x)
    (dom : ∀ i x, (1-t)*U x ≤ D.μ i x) (c : (I → M) → ℝ) (J : Finset I) :
    (1-t)^J.card * energy D (alternatives D U J) c J ≤ energy D D.μ c J := by
  unfold energy
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have factor : (1-t)^J.card = ∏ i, if i ∈ J then 1-t else 1 := by
    rw [Fintype.prod_ite_mem, prod_const]
  unfold productLaw
  rw [factor, ← prod_mul_distrib]
  apply prod_le_prod₀
  · intro i _
    by_cases hi : i ∈ J
    · simpa only [hi, ite_true, alternatives] using
        mul_nonneg ht (mul_nonneg (D.nn i (x i).1) (hu (x i).2))
    · simp only [hi, ite_false, alternatives, one_mul]
      exact mul_nonneg (D.nn _ _) (D.nn _ _)
  · intro i _
    by_cases hi : i ∈ J
    · simp only [hi, ite_true, alternatives]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (dom i _) (D.nn _ _)
    · simp [hi, alternatives]

def tailMass (c : (I → M) → ℝ) (d : ℕ) :=
  ∑ a, if d < (supp a).card then (c a)^2 else 0

theorem relative_energy (t : ℝ) (ht : 0 ≤ 1-t) (U : W → ℝ) (hu : ∀ x, 0 ≤ U x)
    (dom : ∀ i x, (1-t)*U x ≤ D.μ i x) (c : (I → M) → ℝ) (n d : ℕ) :
    (1-t)^n * (∑ J : Fin n ↪ I, energy D (alternatives D U (chosen J)) c (chosen J)) ≤
    (2*(d : ℝ))^n * energy D D.μ c ∅ +
    (2*(Fintype.card I : ℝ))^n * tailMass c d := by
  rw [mul_sum]
  refine le_trans (b := ∑ J : Fin n ↪ I, energy D D.μ c (chosen J))
    (sum_le_sum fun J _ => by
      simpa only [chosen_card] using change_law D t ht U hu dom c (chosen J)) ?_
  rw [fresh_identity, base_energy, tailMass, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have bound (b : ℕ) (hb : (supp a).card ≤ b) :
      (2:ℝ)^n * ((↑((supp a).card.descFactorial n) : ℝ) * c a ^ 2) ≤
      (2*(b:ℝ))^n * c a ^ 2 := by
    rw [mul_pow, ← mul_assoc]
    have h := (Nat.descFactorial_le_pow (supp a).card n).trans (Nat.pow_le_pow_left hb n)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by exact_mod_cast h) (by positivity)) (sq_nonneg _)
  split
  · exact (bound _ (card_le_univ _)).trans (le_add_of_nonneg_left (by positivity))
  · rename_i h
    simpa using bound d (le_of_not_gt h)

/-- Equation (11) after summing components, copy choices and sample atoms
in B with their actual weights. The only spectral input is a tail norm. -/
theorem fixed_pool_reduction {B : Type} [Fintype B] (t N : ℝ) (hN : 0 < N)
    (cut : (N^4)⁻¹ ≤ 1-t) (U : W → ℝ) (hu : ∀ x, 0 ≤ U x)
    (dom : ∀ i x, (1-t)*U x ≤ D.μ i x) (c : B → (I → M) → ℝ)
    (w : B → ℝ) (hw : ∀ b, 0 ≤ w b) (n d p : ℕ)
    (tail : (2*(Fintype.card I : ℝ))^n * (∑ b, w b * tailMass (c b) d) ≤ (N^(100*p))⁻¹) :
    (1-t)^n * (∑ b, w b * ∑ J : Fin n ↪ I,
      energy D (alternatives D U (chosen J)) (c b) (chosen J)) ≤
    (2*(d : ℝ))^n * (∑ b, w b * energy D D.μ (c b) ∅) + (N^(100*p))⁻¹ := by
  refine le_trans ?_ (add_le_add le_rfl tail)
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  rw [mul_left_comm, mul_left_comm ((2*(d : ℝ))^n), mul_left_comm ((2*(Fintype.card I : ℝ))^n),
    ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (relative_energy D t (le_trans (by positivity) cut) U hu dom (c b) n d) (hw b)

end Fresh

/-! ## Complete marginal trimming

A indexes positions, with padding of mass zero allowed. A sampled position
has unit weight. The other positions carry sU. Distinct positions can carry
the same word. There is no independence requirement on the realized lists. -/
section Trim
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

def joint (w : I → A → ℝ) (C : (I → A) → ℝ) (x : I → A) : ℝ :=
  (∏ i, w i (x i)) * C x

def charge (w : I → A → ℝ) (C : (I → A) → ℝ) (i : I) (P : Finset A) : ℝ :=
  ∑ x : I → A, if x i ∈ P then joint w C x else 0

def release (s : ℝ) (w : I → A → ℝ) (C : (I → A) → ℝ)
    (sample : I → Finset A) (i : I) := charge w C i (sample i)ᶜ / s

def Regular (L : ℝ) (w : I → A → ℝ) (C : (I → A) → ℝ)
    (sample tag : I → Finset A) : Prop :=
  ∀ i, tag i ⊆ sample i ∧ ((tag i).card : ℝ) ≤ 6*L ∧
    (∀ y ∈ sample i, w i y = 1) ∧
    charge w C i (sample i \ tag i) ≤ 5 * charge w C i (sample i)ᶜ

/-- Full marginal at a position, with its own factor removed and no
truncation in any of the other slots. -/
def marginal (w : I → A → ℝ) (C : (I → A) → ℝ) (i : I) (y : A) :=
  ∑ x : I → A, if x i = y then (∏ j ∈ univ.erase i, w j (x j))*C x else 0

theorem charge_marginal (w : I → A → ℝ) (C : (I → A) → ℝ) (i : I) (P : Finset A) :
    charge w C i P = ∑ y ∈ P, w i y * marginal w C i y := by
  unfold charge marginal
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_ite, mul_zero, sum_ite_eq]
  by_cases hx : x i ∈ P
  · simp only [hx, ite_true, joint, ← mul_assoc, mul_prod_erase _ (fun j => w j (x j)) (mem_univ i)]
  · simp [hx]

def tags (L : ℝ) (w : I → A → ℝ) (C : (I → A) → ℝ) (sample : I → Finset A)
    (i : I) : Finset A :=
  (sample i).filter fun y =>
    0 < charge w C i (sample i)ᶜ ∧ charge w C i (sample i)ᶜ / L < marginal w C i y

/-- Exactly the two sample estimates needed, stated on individual positions.
The strict comparison keeps threshold ties. Zero uniform mass makes no tags. -/
theorem regular_of_marginals (L : ℝ) (w : I → A → ℝ) (C : (I → A) → ℝ)
    (sample : I → Finset A) (unit : ∀ i y, y ∈ sample i → w i y = 1)
    (count : ∀ i, ((tags L w C sample i).card : ℝ) ≤ 6*L)
    (small : ∀ i, (∑ y ∈ sample i \ tags L w C sample i, marginal w C i y) ≤
      5 * charge w C i (sample i)ᶜ) :
    Regular L w C sample (tags L w C sample) := by
  intro i
  refine ⟨filter_subset _ _, count i, unit i, ?_⟩
  rw [charge_marginal]
  refine le_trans (le_of_eq ?_) (small i)
  exact sum_congr rfl fun y hy => by rw [unit i y (mem_sdiff.mp hy).1, one_mul]

/-- Off a list, the whole uniform part is retained along with the small
sample positions. Other coordinates always keep their complete measures. -/
theorem off_list {s L : ℝ} (hs : 0 < s) (w : I → A → ℝ) (C : (I → A) → ℝ)
    (sample tag : I → Finset A) (reg : Regular L w C sample tag) (i : I) :
    charge w C i (tag i)ᶜ ≤ 6*s * release s w C sample i := by
  have h : charge w C i (tag i)ᶜ =
      charge w C i (sample i)ᶜ + charge w C i (sample i \ tag i) := by
    unfold charge
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x i ∈ tag i
    · simp [hx, (reg i).1 hx]
    · by_cases hy : x i ∈ sample i <;> simp [hx, hy]
  rw [h, release, mul_assoc, mul_div_cancel₀ _ hs.ne']
  linarith only [(reg i).2.2.2]

/-- The product of tag counts, proved by summing indicators. -/
theorem box_mass (tag : I → Finset A) (L : ℝ) (small : ∀ i, ((tag i).card : ℝ) ≤ 6*L) :
    (∑ x : I → A, ∏ i, if x i ∈ tag i then (1:ℝ) else 0) ≤ (6*L)^Fintype.card I := by
  rw [← Fintype.prod_sum (fun i y => if y ∈ tag i then (1:ℝ) else 0)]
  calc
    _ = ∏ i, ((tag i).card : ℝ) := by simp
    _ ≤ ∏ _i : I, 6*L := prod_le_prod₀ (fun _ _ => by positivity) fun i _ => small i
    _ = _ := by simp

/-- Equation (13) on the good sample event. B is any pointwise upper bound. -/
theorem trimming_core {s L B : ℝ} (hs : 0 < s) (hB : 0 ≤ B)
    (w : I → A → ℝ) (hw : ∀ i y, 0 ≤ w i y) (C : (I → A) → ℝ)
    (hc : ∀ x, 0 ≤ C x) (cap : ∀ x, C x ≤ B)
    (sample tag : I → Finset A) (reg : Regular L w C sample tag) :
    (∑ x, joint w C x) ≤
      6*s * (∑ i, release s w C sample i) + (6*L)^Fintype.card I * B := by
  have nonneg (x : I → A) : 0 ≤ joint w C x :=
    mul_nonneg (prod_nonneg fun i _ => hw i _) (hc x)
  have off (x : I → A) (i : I) :
      0 ≤ if x i ∈ (tag i)ᶜ then joint w C x else 0 := by
    split
    · exact nonneg x
    · exact le_rfl
  calc
    _ ≤ ∑ x : I → A, ((∑ i, if x i ∈ (tag i)ᶜ then joint w C x else 0) +
        (∏ i, if x i ∈ tag i then (1:ℝ) else 0)*B) := by
      refine sum_le_sum fun x _ => ?_
      by_cases inside : ∀ i, x i ∈ tag i
      · have one : ∏ i, w i (x i) = 1 :=
          prod_eq_one fun i _ => (reg i).2.2.1 _ ((reg i).1 (inside i))
        refine le_add_of_nonneg_of_le (sum_nonneg fun i _ => off x i) ?_
        simpa [joint, one, inside] using cap x
      · obtain ⟨i, hi⟩ := not_forall.mp inside
        have h := single_le_sum (f := fun j => if x j ∈ (tag j)ᶜ then joint w C x else 0)
          (fun j _ => off x j) (mem_univ i)
        refine le_add_of_le_of_nonneg (by simpa only [mem_compl, hi, not_false_eq_true,
          ite_true] using h) ?_
        exact mul_nonneg (prod_nonneg fun j _ => by split <;> norm_num) hB
    _ = (∑ i, charge w C i (tag i)ᶜ) +
        (∑ x : I → A, ∏ i, if x i ∈ tag i then (1:ℝ) else 0)*B := by
      rw [sum_add_distrib, sum_comm, ← sum_mul]
      rfl
    _ ≤ _ := by
      rw [mul_sum]
      exact add_le_add (sum_le_sum fun i _ => off_list hs w C sample tag reg i)
        (mul_le_mul_of_nonneg_right (box_mass tag L fun i => (reg i).2.1) hB)

omit [DecidableEq A] in
/-- A bound for the failure event using the total masses. -/
theorem crude_mass {s B : ℝ} (w : I → A → ℝ) (hw : ∀ i y, 0 ≤ w i y)
    (hm : ∀ i, ∑ y, w i y ≤ 2*s) (C : (I → A) → ℝ) (cap : ∀ x, C x ≤ B) (hB : 0 ≤ B) :
    (∑ x, joint w C x) ≤ (2*s)^Fintype.card I * B := by
  calc
    _ ≤ ∑ x : I → A, (∏ i, w i (x i))*B :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (cap x) (prod_nonneg fun i _ => hw i _)
    _ = (∏ i, ∑ y, w i y)*B := by rw [← sum_mul, Fintype.prod_sum]
    _ ≤ (∏ _i : I, 2*s)*B := mul_le_mul_of_nonneg_right
      (prod_le_prod₀ (fun i _ => sum_nonneg fun y _ => hw i y) (fun i _ => hm i)) hB
    _ = _ := by simp

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Released (i : I) (V : Type) :=
  Σ K : {j : I // j ≠ i} ↪ V, ↥(Set.range K)ᶜ

/-- Removing slot i really produces an ordered copy tuple and one fresh
row outside its image. -/
def splitSlot (i : I) : (I ↪ V) ≃ Released i V :=
  (Equiv.embeddingCongr (Equiv.optionSubtypeNe i).symm (Equiv.refl V)).trans
    (Function.Embedding.optionEmbeddingEquiv _ _)

omit [Fintype I] [Fintype V] [DecidableEq V] in
theorem splitSlot_row (i : I) (K : I ↪ V) : ((splitSlot i K).2 : V) = K i := rfl

omit [Fintype I] [Fintype V] [DecidableEq V] in
theorem splitSlot_other (i : I) (K : I ↪ V) (j : {j : I // j ≠ i}) :
    (splitSlot i K).1 j = K j := rfl


theorem reindex_slot (i : I) (f : (I ↪ V) → ℝ) :
    (∑ K, f K) = ∑ K : {j : I // j ≠ i} ↪ V, ∑ j : ↥(Set.range K)ᶜ,
      f ((splitSlot i).symm ⟨K, j⟩) := by
  classical
  rw [← Fintype.sum_sigma (fun t : Released i V => f ((splitSlot i).symm t))]
  exact (Equiv.sum_comp (splitSlot i).symm f).symm

/-- Positional mass assumptions used on failure. -/
theorem complete_mass {s : ℝ} (w : A → ℝ) (sample : Finset A) (h : (sample.card : ℝ) ≤ s)
    (uni : ∑ y ∈ sampleᶜ, w y = s) (atom : ∀ y ∈ sample, w y = 1) :
    ∑ y, w y ≤ 2*s := by
  classical
  rw [← sum_add_sum_compl sample, uni, sum_congr rfl atom, sum_const, nsmul_eq_mul, mul_one]
  linarith

variable {X : Type} [Fintype X]

/-- Equation (14). Z includes all bases, including those outside the
copy tuple. Failure is charged before any new difference is taken. -/
theorem trim_recursion {s L N : ℝ} (p : ℕ) (hs : 0 < s) (hL : 0 ≤ L)
    (hv : (Fintype.card V : ℝ) ≤ s) (μ : X → ℝ) (hn : ∀ x, 0 ≤ μ x)
    (norm : ∑ x, μ x = 1)
    (w : X → I → A → ℝ) (hw : ∀ x i y, 0 ≤ w x i y)
    (hm : ∀ x i, ∑ y, w x i y ≤ 2*s)
    (C : (I ↪ V) → X → (I → A) → ℝ) (hc : ∀ K x y, 0 ≤ C K x y)
    (cap : ∀ K x y, C K x y ≤ 4^Fintype.card I)
    (sample : I → Finset A) (tag : (I ↪ V) → X → I → Finset A)
    (bad : (I ↪ V) → X → Bool)
    (good : ∀ K x, bad K x = false → Regular L (w x) (C K x) sample (tag K x))
    (rare : (∑ K, ∑ x, μ x * (if bad K x then
      (2*s)^Fintype.card I * 4^Fintype.card I else 0)) ≤ (N^(100*p))⁻¹) :
    let E₁ := fun i (K : I ↪ V) => ∑ x, μ x * release s (w x) (C K x) sample i
    (∑ K, ∑ x, μ x * ∑ y, joint (w x) (C K x) y) ≤
      6*s * (∑ i, ∑ K : {j : I // j ≠ i} ↪ V, ∑ j : ↥(Set.range K)ᶜ,
        E₁ i ((splitSlot i).symm ⟨K, j⟩)) + (24*s*L)^Fintype.card I + (N^(100*p))⁻¹ := by
  classical
  intro E₁
  let r := Fintype.card I
  let err := fun K x => if bad K x then (2*s)^r * 4^r else 0
  have point (K : I ↪ V) (x : X) :
      (∑ y, joint (w x) (C K x) y) ≤
      6*s * (∑ i, release s (w x) (C K x) sample i) + (6*L)^r * 4^r + err K x := by
    cases hb : bad K x with
    | false =>
      simpa only [err, hb, Bool.false_eq_true, ite_false, add_zero] using
        trimming_core hs (by positivity) (w x) (hw x) (C K x) (hc K x)
          (cap K x) sample (tag K x) (good K x hb)
    | true =>
      have rel (i : I) : 0 ≤ release s (w x) (C K x) sample i := by
        apply div_nonneg _ hs.le
        refine sum_nonneg fun y _ => ?_
        split
        · exact mul_nonneg (prod_nonneg fun j _ => hw x j _) (hc K x y)
        · exact le_rfl
      have hsum := sum_nonneg (s := univ) (fun i _ => rel i)
      apply le_add_of_nonneg_of_le (by positivity)
      simpa only [err, hb, ite_true] using
        crude_mass (w x) (hw x) (hm x) (C K x) (cap K x) (by positivity)
  have integrated (K : I ↪ V) :
      (∑ x, μ x * ∑ y, joint (w x) (C K x) y) ≤
        6*s * (∑ i, E₁ i K) + (6*L)^r * 4^r + ∑ x, μ x * err K x := by
    refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (point K x) (hn x)).trans_eq ?_
    simp only [mul_add, sum_add_distrib]
    rw [← sum_mul, norm, one_mul]
    congr 2
    simp only [E₁, mul_left_comm (μ _) (6*s), ← mul_sum]
    rw [sum_comm]
    simp only [mul_sum]
  have count : (Fintype.card (I ↪ V) : ℝ) ≤ s^r := by
    rw [Fintype.card_embedding_eq]
    exact le_trans (b := (Fintype.card V : ℝ)^r)
      (by exact_mod_cast Nat.descFactorial_le_pow (Fintype.card V) (Fintype.card I))
      (pow_le_pow_left₀ (by positivity) hv r)
  have terminal : (∑ _K : I ↪ V, (6*L)^r * 4^r) ≤ (24*s*L)^r := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right count (by positivity)).trans_eq ?_
    rw [← mul_pow, ← mul_pow]
    ring
  refine (sum_le_sum fun K _ => integrated K).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_comm]
  refine add_le_add (add_le_add (le_of_eq ?_) terminal) rare
  exact congrArg (fun t => 6*s*t) (sum_congr rfl fun i _ => reindex_slot i (E₁ i))

end Trim

/-! ## Iteration on the tilted interval -/

/-- The density bounds used by both the replacement and the sample estimates. -/
theorem tilt_bounds {t N z : ℝ} (ht : 0 ≤ t) (hN : 0 < N)
    (cut : (N^4)⁻¹ ≤ 1-t) (hz : z = 1 ∨ z = -1) :
    0 < 1-t ∧ 1-t ≤ 1+t*z ∧ 1+t*z ≤ 2 ∧ (1-t)⁻¹ ≤ N^4 := by
  have h : 0 < 1-t := lt_of_lt_of_le (by positivity) cut
  refine ⟨h, ?_, ?_, ?_⟩
  · rcases hz with rfl | rfl <;> linarith
  · rcases hz with rfl | rfl <;> linarith
  · simpa using (one_div_le_one_div_of_le (by positivity) cut)

/-- Apply (11) with n = 1 to the entire sum in (14). -/
theorem release_step {I : Type} [Fintype I] (p : ℕ) (hp : Fintype.card I ≤ p)
    {s d L N t E B : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (hb : 0 ≤ B) (hN : 0 < N)
    (cut : (N^4)⁻¹ ≤ 1-t) (F : I → ℝ)
    (trim : E ≤ 6*s * (∑ i, F i) + (24*s*L)^Fintype.card I + (N^(100*p))⁻¹)
    (fresh : ∀ i, (1-t)*F i ≤ 2*d*B + (N^(100*p))⁻¹) :
    E ≤ (12*p*s*d/(1-t))*B + (24*s*L)^Fintype.card I +
        (1 + 6*p*s/(1-t))*(N^(100*p))⁻¹ := by
  have ht : 0 < 1-t := lt_of_lt_of_le (by positivity) cut
  have total : (∑ i, F i) ≤ (p : ℝ) * ((2*d*B + (N^(100*p))⁻¹)/(1-t)) := by
    have each (i : I) : F i ≤ (2*d*B + (N^(100*p))⁻¹)/(1-t) :=
      (le_div_iff₀ ht).mpr (by rw [mul_comm]; exact fresh i)
    refine (sum_le_sum fun i _ => each i).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by positivity)
  have h := mul_le_mul_of_nonneg_left total (show 0 ≤ 6*s by positivity)
  refine trim.trans ((add_le_add (add_le_add h le_rfl) le_rfl).trans_eq ?_)
  ring

/-- Unroll with a separate error envelope. The terminal branch is paid once. -/
theorem iterate_releases (E : ℕ → ℝ) {A B D : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 ≤ D) (base : E 0 ≤ 1)
    (r : ℕ) (step : ∀ j < r, E (j+1) ≤ A * E j + B^(j+1) + D) :
    E r ≤ (A+B)^r + (1+A)^r * D := by
  induction r with
  | zero => simpa using base.trans (le_add_of_nonneg_right hd)
  | succ r ih =>
    have prev := ih fun j hj => step j (by omega)
    have h₁ := mul_le_mul_of_nonneg_left prev ha
    have h₂ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hb (le_add_of_nonneg_left ha) r) hb
    have h₃ := mul_le_mul_of_nonneg_right (one_le_pow₀ (show 1 ≤ 1+A by linarith) (n := r)) hd
    rw [pow_succ, pow_succ]
    have next := step r (by omega)
    rw [pow_succ] at next
    linarith only [h₁, h₂, h₃, next]

/-- Bound the error envelope with a finite cutoff, uniformly at every depth. -/
theorem cutoff_error {t s d N : ℝ} (p r : ℕ) (hr : r ≤ p) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hN : 0 < N) (cut : (N^4)⁻¹ ≤ 1-t) :
    (1 + 12*p*s*d/(1-t))^r * ((1 + 6*p*s/(1-t))*(N^(100*p))⁻¹) ≤
    (1 + 12*p*s*d*N^4)^p * ((1 + 6*p*s*N^4)*(N^(100*p))⁻¹) := by
  have ht : 0 < 1-t := lt_of_lt_of_le (by positivity) cut
  have h : (1-t)⁻¹ ≤ N^4 := by simpa using (one_div_le_one_div_of_le (by positivity) cut)
  simp only [div_eq_mul_inv]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))) r).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hr)
  · exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left h (by positivity))) (by positivity)


/-! ## Integer moments and the local failure sum -/

def floor18 (Q h : ℕ) : ℝ := (32*(Q : ℝ)) ^ (-1 / ((h : ℝ) - 1))

/-- Finite Hölder step in (18). Use the integer power form of (2) with
bracket at most 32. No independence of events is used. -/
theorem moment_sum {V : Type} [Fintype V] [Nonempty V] (h : ℕ) (hh : 2 ≤ h)
    (x y : V → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (cover : 1 ≤ ∑ i, y i) (moment : ∀ i, y i ^ h ≤ 32 * x i ^ (h-1)) :
    floor18 (Fintype.card V) h ≤ ∑ i, x i := by
  have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
  have h1 : 0 < (h:ℝ) - 1 := by linarith
  let t : ℝ := ((h:ℝ) - 1)⁻¹
  have ht : 0 < t := inv_pos.mpr h1
  have ht1 : ((h:ℝ)-1)*t = 1 := mul_inv_cancel₀ h1.ne'
  have q : (h:ℝ)*t - 1 = t := by linarith
  have each (i : V) : (y i)^((h:ℝ)*t) ≤ (32:ℝ)^t * x i := by
    have H := Real.rpow_le_rpow (pow_nonneg (hy i) h) (moment i) ht.le
    rw [← Real.rpow_natCast_mul (hy i), Real.mul_rpow (by norm_num)
      (pow_nonneg (hx i) _), ← Real.rpow_natCast_mul (hx i),
      Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one, ht1, Real.rpow_one] at H
    exact H
  have H := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (f := y) univ
    (show 1 ≤ (h:ℝ)*t by linarith) (fun i _ => hy i)
  rw [q, card_univ] at H
  have S := (Real.one_le_rpow cover (show 0 ≤ (h:ℝ)*t by positivity)).trans H
  have U := S.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => each i) (by positivity))
  rw [← mul_sum, ← mul_assoc, mul_comm _ ((32:ℝ)^t), ← Real.mul_rpow (by norm_num)
    (by positivity)] at U
  unfold floor18
  rw [neg_div, one_div, Real.rpow_neg (by positivity)]
  exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by rw [mul_comm]; exact U)

open scoped Classical

def bit (a : Prop) : ℝ := if a then 1 else 0

theorem bit_nonneg (a : Prop) : 0 ≤ bit a := by
  unfold bit
  split <;> norm_num

def prob {X : Type} (S : Finset X) (E : X → Prop) : ℝ :=
  (∑ x ∈ S, bit (E x)) / S.card

theorem prob_nonneg {X : Type} (S : Finset X) (E : X → Prop) : 0 ≤ prob S E :=
  div_nonneg (sum_nonneg fun _ _ => bit_nonneg _) (by positivity)

theorem prob_cover {X V : Type} [Fintype V] (S : Finset X) (hne : S.Nonempty)
    (E : V → X → Prop) (covers : ∀ x ∈ S, ∃ v, E v x) : 1 ≤ ∑ v, prob S (E v) := by
  unfold prob
  rw [← sum_div, sum_comm, le_div_iff₀ (by exact_mod_cast card_pos.mpr hne : 0 < (S.card : ℝ))]
  calc
    _ = ∑ _x ∈ S, (1:ℝ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨v, hv⟩ := covers x hx
      have t := single_le_sum (f := fun v => bit (E v x)) (fun _ _ => bit_nonneg _) (mem_univ v)
      simpa only [bit, hv, ite_true] using t

abbrev Inputs := Bool → Bool
abbrev Gate := Inputs → Bool
abbrev Relation := Bool → Bool → Prop

/-- Unused holes have one possible pair of values. -/
def absent : Relation := fun a b => a = false ∧ b = false

def fails (A A' : Gate) (R : Relation) (children : Bool → Relation) : Prop :=
  ∃ u u' : Inputs, (∀ j, children j (u j) (u' j)) ∧ ¬R (A u) (A' u')

structure Cut (V : Type) where
  root : V
  child : V → Bool → Option V
  rank : V → ℕ
  down : ∀ v j w, child v j = some w → rank w < rank v

section Wires
variable {X V M : Type}

def childBits (T : Cut V) (a : V → X → Bool) (v : V) (x : X) : Inputs :=
  fun j => ((T.child v j).map (fun w => a w x)).getD false

def childRel (T : Cut V) (R : V → X → Relation) (v : V) (x : X) : Bool → Relation :=
  fun j => ((T.child v j).map (fun w => R w x)).getD absent

def failure (T : Cut V) (A A' : V → X → Gate) (R : V → X → Relation) (v : V) (x : X) :=
  fails (A v x) (A' v x) (R v x) (childRel T R v x)

structure Run (T : Cut V) (A : V → X → Gate) where
  out : V → X → Bool
  correct : ∀ v x, A v x (childBits T out v x) = out v x

theorem local_cover (T : Cut V) (A A' : V → X → Gate) (R : V → X → Relation)
    (a : Run T A) (b : Run T A') (x : X)
    (root : ∀ i j, R T.root x i j → i = j)
    (diff : a.out T.root x ≠ b.out T.root x) :
    ∃ v, failure T A A' R v x := by
  by_contra! good
  have all (v : V) : R v x (a.out v x) (b.out v x) := by
    induction v using (measure T.rank).wf.induction with
    | h v ih =>
      by_contra hn
      apply good v
      refine ⟨childBits T a.out v x, childBits T b.out v x, ?_, ?_⟩
      · intro j
        unfold childRel childBits
        cases hj : T.child v j with
        | none => exact ⟨rfl, rfl⟩
        | some w => exact ih w (T.down v j w hj)
      · rw [a.correct, b.correct]
        exact hn
  exact diff (root _ _ (all T.root))

/-- This decoder has no argument for the table, payloads or cut.
All such data used by one piece must be in its fixed-length codes. -/
structure Language (X : Type) (d w : ℕ) where
  relation : (Fin d → Bool) → X → Relation
  gate : (Fin w → Bool) → X → Gate

abbrev LocalCode (d w : ℕ) :=
  (Fin w → Bool) × (Fin w → Bool) × (Fin d → Bool) × (Bool → Option (Fin d → Bool))

variable {d w : ℕ} (lang : Language X d w)

def decode (c : LocalCode d w) (x : X) : Prop :=
  fails (lang.gate c.1 x) (lang.gate c.2.1 x) (lang.relation c.2.2.1 x)
    (fun j => ((c.2.2.2 j).map (fun r => lang.relation r x)).getD absent)

def Legal (A A' : V → X → Gate) (R : V → X → Relation) : Prop :=
  ∃ (a b : V → Fin w → Bool) (r : V → Fin d → Bool),
    (∀ v, A v = lang.gate (a v)) ∧ (∀ v, A' v = lang.gate (b v)) ∧
    (∀ v, R v = lang.relation (r v))

theorem code_of_legal (T : Cut V) (A A' : V → X → Gate) (R : V → X → Relation)
    (h : Legal lang A A' R) (v : V) : ∃ c, failure T A A' R v = decode lang c := by
  obtain ⟨a, b, r, ha, hb, hr⟩ := h
  refine ⟨(a v, b v, r v, fun j => (T.child v j).map r), ?_⟩
  funext x
  unfold failure decode
  rw [ha, hb, hr]
  congr 1
  funext j
  unfold childRel
  cases hc : T.child v j <;> simp [hr, hc]

variable [Fintype X] [DecidableEq M]

def fiber (name : X → M) (i : M) := univ.filter fun x => name x = i

def Transfers (h : ℕ) (name : X → M) (E : X → Prop) : Prop :=
  ∀ i, prob (fiber name i) E ^ h ≤ 32 * prob univ E ^ (h-1)

def GoodTable (h : ℕ) (name : X → M) : Prop :=
  ∀ c, Transfers h name (decode lang c)

/-- Equation (18) for every cut chosen after the table. The hypothesis on
the table is the simultaneous transfer of the fixed decoded events. -/
theorem wire_relation_bound (h : ℕ) (hh : 2 ≤ h) (name : X → M)
    (onto : Function.Surjective name) (good : GoodTable lang h name)
    [Fintype V] (T : Cut V) (A A' : V → X → Gate) (R : V → X → Relation)
    (legal : Legal lang A A' R) (a : Run T A) (b : Run T A')
    (P P' : M → Bool) (distinct : P ≠ P')
    (left : ∀ x, a.out T.root x = P (name x)) (right : ∀ x, b.out T.root x = P' (name x))
    (root : ∀ x i j, R T.root x i j → i = j) :
    floor18 (Fintype.card V) h ≤ ∑ v, prob univ (failure T A A' R v) := by
  let _ : Nonempty V := ⟨T.root⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp distinct
  obtain ⟨x, hx⟩ := onto i
  have ne : (fiber name i).Nonempty := ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  refine moment_sum h hh _ (fun v => prob (fiber name i) (failure T A A' R v))
    (fun _ => prob_nonneg _ _) (fun _ => prob_nonneg _ _) (prob_cover _ ne _ ?_) ?_
  · intro y hy
    apply local_cover T A A' R a b y (root y)
    rw [left, right, (mem_filter.mp hy).2]
    exact hi
  · intro v
    obtain ⟨c, hc⟩ := code_of_legal lang T A A' R legal v
    rw [hc]
    exact good c i

end Wires

/-- Finite table union bound. The imported replica estimate only has to
control each fixed event on the supplied set of candidate tables. -/
theorem decoder_union {X M G : Type} [Fintype X] [DecidableEq M] [DecidableEq G]
    {d w : ℕ} (lang : Language X d w) (h : ℕ) (hh : 2 ≤ h)
    (tables : Finset G) (name : G → X → M) (badPerEvent : ℕ)
    (transfer : 2 ≤ h → ∀ E : X → Prop,
      (tables.filter fun g => ¬ Transfers h (name g) E).card ≤ badPerEvent) :
    (tables.filter fun g => ¬ GoodTable lang h (name g)).card ≤
      (2^w * (2^w * (2^d * (2^d+1)^2))) * badPerEvent := by
  let bad := fun c => tables.filter fun g => ¬ Transfers h (name g) (decode lang c)
  have cover : (tables.filter fun g => ¬ GoodTable lang h (name g)) ⊆ univ.biUnion bad := by
    intro g hg
    obtain ⟨hmem, fail⟩ := mem_filter.mp hg
    obtain ⟨c, hc⟩ := not_forall.mp fail
    exact mem_biUnion.mpr ⟨c, mem_univ _, mem_filter.mpr ⟨hmem, hc⟩⟩
  refine (card_le_card cover).trans ?_
  have hc := card_biUnion_le_card_mul univ bad badPerEvent
    (fun c _ => transfer hh (decode lang c))
  simpa [LocalCode, Fintype.card_fun] using hc

def codedName {Y : Type} {k : ℕ} (g : Y → Bool) (x : Fin k → Y) : Fin k → Bool :=
  fun j => g (x j)

theorem coded_surjective {Y : Type} {k : ℕ} (g : Y → Bool) (hg : Function.Surjective g) :
    Function.Surjective (codedName (k := k) g) := by
  intro i
  choose x hx using fun j => hg (i j)
  exact ⟨x, funext hx⟩

/-- Balanced one-word probabilities give a uniform name on the full
product domain. This supplies the fiber cost in the counterexample. -/
theorem coded_uniform {Y : Type} [Fintype Y] {k : ℕ} (g : Y → Bool)
    (balanced : ∀ b, prob univ (fun y => g y = b) = 1/2) (i : Fin k → Bool) :
    prob univ (fun x => codedName g x = i) = 1 / (2:ℝ)^k := by
  have point (x : Fin k → Y) :
      bit (codedName g x = i) = ∏ j, bit (g (x j) = i j) := by
    by_cases he : codedName g x = i
    · have hj (j : Fin k) : g (x j) = i j := congrFun he j
      simp [bit, he, hj]
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp he
      have ne : g (x j) ≠ i j := hj
      rw [show bit (codedName g x = i) = 0 by simp [bit, he]]
      exact (prod_eq_zero (mem_univ j) (by simp [bit, ne])).symm
  simp only [prob, card_univ] at *
  simp_rw [point]
  rw [← Fintype.prod_sum (fun j y => bit (g y = i j)), Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow]
  have den : (Fintype.card Y : ℝ)^k = ∏ _j : Fin k, (Fintype.card Y : ℝ) := by simp
  rw [den, ← prod_div_distrib]
  simp_rw [balanced]
  simp

/-- The decoder is fixed first. Even the two executions and the relation
codes may be picked separately for each pair after the table g is given. -/
theorem coded_selector_18 {Y V : Type} [Fintype Y] [Fintype V] {k S w : ℕ}
    (lang : Language (Fin k → Y) (S*k^12) w) (h : ℕ) (hh : 2 ≤ h)
    (g : Y → Bool) (hg : Function.Surjective g) (good : GoodTable lang h (codedName g))
    (T : Cut V) (A A' : V → (Fin k → Y) → Gate) (R : V → (Fin k → Y) → Relation)
    (legal : Legal lang A A' R) (a : Run T A) (b : Run T A')
    (P P' : (Fin k → Bool) → Bool) (distinct : P ≠ P')
    (left : ∀ x, a.out T.root x = P (codedName g x))
    (right : ∀ x, b.out T.root x = P' (codedName g x))
    (root : ∀ x i j, R T.root x i j → i = j) :
    floor18 (Fintype.card V) h ≤ ∑ v, prob univ (failure T A A' R v) :=
  wire_relation_bound lang h hh _ (coded_surjective g hg) good T A A' R legal a b
    P P' distinct left right root

/-! ## Invertible changes of wire bits -/
section Masks
variable {X V : Type} (T : Cut V)

def toggle (u m : Inputs) : Inputs := fun j => u j ^^ m j

theorem toggle_twice (u m : Inputs) : toggle (toggle u m) m = u := by
  funext j
  simp [toggle]

def masked (m : V → X → Bool) (A : V → X → Gate) (v : V) (x : X) (u : Inputs) : Bool :=
  A v x (toggle u (childBits T m v x)) ^^ m v x

def shifted (m n : V → X → Bool) (R : V → X → Relation) (v : V) (x : X) : Relation :=
  fun i j => R v x (i ^^ m v x) (j ^^ n v x)

theorem shift_children (m n : V → X → Bool) (R : V → X → Relation)
    (v : V) (x : X) (j a b : Bool) :
    childRel T (shifted m n R) v x j a b ↔
      childRel T R v x j (a ^^ childBits T m v x j) (b ^^ childBits T n v x j) := by
  unfold childRel childBits
  cases T.child v j <;> simp [shifted]

/-- Both directions use all admissible fillings of the child holes.
No condition on the binary gates or on the individual masks is required. -/
theorem mask_failure (m n : V → X → Bool) (R : V → X → Relation)
    (A A' : V → X → Gate) (v : V) :
    failure T (masked T m A) (masked T n A') (shifted m n R) v =
    failure T A A' R v := by
  funext x
  apply propext
  constructor
  · rintro ⟨u, u', hc, hn⟩
    refine ⟨toggle u (childBits T m v x), toggle u' (childBits T n v x),
      fun j => (shift_children T m n R v x j _ _).mp (hc j), ?_⟩
    simpa only [shifted, masked, Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using hn
  · rintro ⟨u, u', hc, hn⟩
    refine ⟨toggle u (childBits T m v x), toggle u' (childBits T n v x), ?_, ?_⟩
    · intro j
      rw [shift_children]
      simpa [toggle, Bool.xor_assoc] using hc j
    · simpa only [shifted, masked, toggle_twice, Bool.xor_assoc, Bool.xor_self,
        Bool.xor_false] using hn

def maskedRun (m : V → X → Bool) {A : V → X → Gate} (a : Run T A) : Run T (masked T m A) where
  out v x := a.out v x ^^ m v x
  correct v x := by
    have c : toggle (childBits T (fun v x => a.out v x ^^ m v x) v x)
        (childBits T m v x) = childBits T a.out v x := by
      funext j
      unfold toggle childBits
      cases T.child v j <;> simp
    unfold masked
    rw [c, a.correct]

theorem masked_wire_bound {M : Type} [Fintype X] [Fintype V] [DecidableEq M]
    {d w : ℕ} (lang : Language X d w) (h : ℕ) (hh : 2 ≤ h) (name : X → M)
    (onto : Function.Surjective name) (good : GoodTable lang h name)
    (A A' : V → X → Gate) (m n : V → X → Bool)
    (rm : ∀ x, m T.root x = false) (rn : ∀ x, n T.root x = false)
    (legal : Legal lang (masked T m A) (masked T n A') (shifted m n (fun _ _ => Eq)))
    (a : Run T A) (b : Run T A') (P P' : M → Bool) (distinct : P ≠ P')
    (left : ∀ x, a.out T.root x = P (name x)) (right : ∀ x, b.out T.root x = P' (name x)) :
    floor18 (Fintype.card V) h ≤ ∑ v, prob univ (failure T A A' (fun _ _ => Eq) v) := by
  have H := wire_relation_bound lang h hh name onto good T _ _ _ legal
    (maskedRun T m a) (maskedRun T n b) P P' distinct
    (by intro x; simp [maskedRun, rm, left]) (by intro x; simp [maskedRun, rn, right])
    (by intro x i j; simp [shifted, rm, rn])
  simpa only [mask_failure] using H

end Masks

/-! ## Block shares

The parity share is placed at the requested within-block coordinate.
Permuting the answer leaves to put parity last gives the same count. -/
section Blocks
variable {X B J K : Type} [DecidableEq B] [DecidableEq J] [Fintype J]

def flip {M : Type} [DecidableEq M] (P : M → Bool) (i : M) (j : M) : Bool :=
  if j = i then !(P j) else P j

theorem flip_ne {M : Type} [DecidableEq M] (P : M → Bool) (i : M) : P ≠ flip P i := by
  intro h
  have hi := congrFun h i
  cases hp : P i <;> simp [flip, hp] at hi

def parity (p : J → Bool) : Bool := decide ((∑ j, (p j).toNat) % 2 = 1)

def share (P : B × J → Bool) (n : B × J) (j : J) : Bool :=
  if j = n.2 then parity (fun l => P (n.1, l)) else P (n.1, j)

theorem parity_flip (p : J → Bool) (i : J) : parity p ≠ parity (flip p i) := by
  have h : (∑ j ∈ univ.erase i, (flip p i j).toNat) = ∑ j ∈ univ.erase i, (p j).toNat :=
    sum_congr rfl fun j hj => by simp [flip, (mem_erase.mp hj).1]
  unfold parity
  rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _
    (fun j => (flip p i j).toNat) (mem_univ i), h]
  cases hp : p i <;> simp [flip, hp] <;> omega

theorem share_change (P : B × J → Bool) (i n : B × J) (j : J) :
    share P n j ≠ share (flip P i) n j ↔ n.1 = i.1 ∧ (j = n.2 ∨ j = i.2) := by
  rcases n with ⟨b, l⟩
  rcases i with ⟨a, k⟩
  by_cases he : b = a
  · subst b
    by_cases hj : j = l
    · subst j
      simp [share, flip]
      exact parity_flip (fun t => P (a, t)) k
    · by_cases h : j = k
      · subst j
        simp [share, flip, hj]
      · simp [share, flip, hj, h]
  · simp [share, flip, he]

/-- At a common gate every admissible pair of hole fillings agrees. -/
theorem common_gate {V : Type} (T : Cut V) (v : V) (x : X) (A A' : V → X → Gate)
    (h : A v x = A' v x) : ¬ failure T A A' (fun _ _ => Eq) v x := by
  rintro ⟨u, u', hh, fail⟩
  have same : u = u' := by
    funext j
    have H := hh j
    unfold childRel at H
    cases hc : T.child v j <;> simp [hc, absent] at H
    · exact H.1.trans H.2.symm
    · exact H
  exact fail (by rw [same, h])

theorem constant_gate {V : Type} (T : Cut V) (v : V) (x : X) (A A' : V → X → Gate)
    (a b : Bool) (ha : ∀ u, A v x u = a) (hb : ∀ u, A' v x u = b) :
    failure T A A' (fun _ _ => Eq) v x ↔ a ≠ b := by
  constructor
  · rintro ⟨u, u', _, hn⟩
    rwa [ha, hb] at hn
  · intro hn
    refine ⟨fun _ => false, fun _ => false, ?_, ?_⟩
    · intro j
      unfold childRel
      cases T.child v j <;> simp [absent]
    · rwa [ha, hb]

variable [Fintype B] [Fintype X] [Fintype K]

theorem sum_by_name {M : Type} [DecidableEq M] [Fintype M] (name : X → M)
    (N : ℝ) (uniform : ∀ i, prob univ (fun x => name x = i) = 1/N) (f : M → ℝ) :
    (∑ x, f (name x)) / Fintype.card X = (∑ i, f i) / N := by
  have eq (i : M) : (∑ x, bit (name x = i)) / Fintype.card X = 1/N := by
    simpa only [prob, card_univ] using uniform i
  calc
    _ = (∑ x, ∑ i, f i * bit (name x = i)) / Fintype.card X := by simp [bit]
    _ = ∑ i, f i * ((∑ x, bit (name x = i)) / Fintype.card X) := by
      rw [sum_comm, sum_div]
      simp only [← mul_sum, mul_div_assoc]
    _ = _ := by simp_rw [eq]; rw [← sum_mul]; ring

theorem block_count (i : B × J) :
    (∑ n : B × J, ∑ j : J, bit (n.1 = i.1 ∧ (j = n.2 ∨ j = i.2))) =
      2*(Fintype.card J : ℝ) - 1 := by
  rw [Fintype.sum_prod_type]
  have entry (a : B) (l j : J) :
      bit (a = i.1 ∧ (j = l ∨ j = i.2)) =
        if a = i.1 then bit (j = l) + bit (j = i.2) -
          (if l = i.2 then bit (j = l) else 0) else 0 := by
    by_cases ha : a = i.1
    · by_cases hj : j = l
      · subst j
        by_cases hl : l = i.2 <;> simp [bit, ha, hl]
      · by_cases hk : j = i.2
        · subst j
          simp [bit, ha, hj]
        · simp [bit, ha, hj, hk]
    · simp [bit, ha]
  simp only [entry, sum_ite_irrel, sum_const_zero, Fintype.sum_ite_eq', sum_sub_distrib,
    sum_add_distrib]
  have unit (l : J) : (∑ j : J, bit (j = l)) = 1 := by
    rw [sum_eq_single l]
    · simp [bit]
    · intro j _ hj
      simp [bit, hj]
    · simp
  simp [unit]
  ring

theorem shared_failure_sum (T : Cut (J ⊕ K)) (A A' : J ⊕ K → X → Gate)
    (P : B × J → Bool) (i : B × J) (name : X → B × J) (N : ℝ)
    (uniform : ∀ l, prob univ (fun x => name x = l) = 1/N)
    (leaf : ∀ j x u, A (.inl j) x u = share P (name x) j)
    (leaf' : ∀ j x u, A' (.inl j) x u = share (flip P i) (name x) j)
    (join : ∀ l x, A (.inr l) x = A' (.inr l) x) :
    (∑ v, prob univ (failure T A A' (fun _ _ => Eq) v)) =
      (2*(Fintype.card J : ℝ)-1) / N := by
  have empty (l : K) : prob univ (failure T A A' (fun _ _ => Eq) (.inr l)) = 0 := by
    simp [prob, bit, fun x => common_gate T _ x A A' (join l x)]
  have change (j : J) (x : X) :
      failure T A A' (fun _ _ => Eq) (.inl j) x ↔
        (name x).1 = i.1 ∧ (j = (name x).2 ∨ j = i.2) :=
    (constant_gate T _ x A A' _ _ (leaf j x) (leaf' j x)).trans (share_change P i _ j)
  rw [Fintype.sum_sum_type]
  simp only [empty, sum_const_zero, add_zero]
  simp only [prob, change, card_univ]
  rw [← sum_div, sum_comm]
  exact (sum_by_name name N uniform
    (fun n => ∑ j, bit (n.1 = i.1 ∧ (j = n.2 ∨ j = i.2)))).trans (by rw [block_count])

/-- A free-name block oracle, even after wire masking, cannot be a legal
cut in the parameter range where its exact exposure falls below (18). -/
theorem block_exclusion {d w : ℕ} (lang : Language X d w) (h : ℕ) (hh : 2 ≤ h)
    (name : X → B × J) (onto : Function.Surjective name) (good : GoodTable lang h name)
    (T : Cut (J ⊕ K)) (A A' : J ⊕ K → X → Gate) (P : B × J → Bool) (i : B × J)
    (N : ℝ) (uniform : ∀ l, prob univ (fun x => name x = l) = 1/N)
    (leaf : ∀ j x u, A (.inl j) x u = share P (name x) j)
    (leaf' : ∀ j x u, A' (.inl j) x u = share (flip P i) (name x) j)
    (join : ∀ l x, A (.inr l) x = A' (.inr l) x)
    (a : Run T A) (b : Run T A')
    (left : ∀ x, a.out T.root x = P (name x)) (right : ∀ x, b.out T.root x = flip P i (name x))
    (m n : J ⊕ K → X → Bool) (rm : ∀ x, m T.root x = false) (rn : ∀ x, n T.root x = false)
    (gap : (2*(Fintype.card J : ℝ)-1) / N < floor18 (Fintype.card (J ⊕ K)) h) :
    ¬ Legal lang (masked T m A) (masked T n A') (shifted m n (fun _ _ => Eq)) := by
  intro legal
  have H := masked_wire_bound T lang h hh name onto good A A' m n rm rn legal
    a b P _ (flip_ne P i) left right
  rw [shared_failure_sum T A A' P i name N uniform leaf leaf' join] at H
  exact gap.not_ge H

end Blocks

/-- Exact power test for the gap when Q = 2J - 1. This also works with
numerator one for the unrestricted-relation construction. -/
theorem floor_gap {Q h : ℕ} (hQ : 0 < Q) (hh : 2 ≤ h) {D N : ℝ} (hD : 0 ≤ D) (hN : 0 < N)
    (gap : 32*Q*D^(h-1) < N^(h-1)) : D/N < floor18 Q h := by
  have h2 : (2:ℝ) ≤ h := by exact_mod_cast hh
  have h1 : 0 < (h:ℝ) - 1 := by linarith
  unfold floor18
  rw [← Real.rpow_lt_rpow_iff (div_nonneg hD hN.le) (by positivity) h1,
    ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ h1.ne', Real.rpow_neg_one,
    ← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ h), Real.rpow_natCast,
    div_pow, ← one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact gap

/-! ## Why the fixed decoder budget matters -/
section Unrestricted
variable {X V M : Type} [DecidableEq V] (T : Cut V) {A A' : V → X → Gate}

def exactPair (a : Run T A) (b : Run T A') (v : V) (x : X) : Relation :=
  if v = T.root then Eq else fun i j => i = a.out v x ∧ j = b.out v x

theorem exact_failure (a : Run T A) (b : Run T A')
    (top : ∀ v j, T.child v j ≠ some T.root) (v : V) (x : X) :
    failure T A A' (exactPair T a b) v x ↔
      v = T.root ∧ a.out T.root x ≠ b.out T.root x := by
  have children (j u u' : Bool) :
      childRel T (exactPair T a b) v x j u u' ↔
      u = childBits T a.out v x j ∧ u' = childBits T b.out v x j := by
    unfold childRel childBits
    cases hj : T.child v j with
    | none => rfl
    | some w =>
      have ne : w ≠ T.root := fun h => top v j (h ▸ hj)
      simp [exactPair, ne]
  constructor
  · rintro ⟨u, u', hc, hn⟩
    have eu : u = childBits T a.out v x := funext fun j => ((children j _ _).mp (hc j)).1
    have eu' : u' = childBits T b.out v x := funext fun j => ((children j _ _).mp (hc j)).2
    rw [eu, eu', a.correct, b.correct] at hn
    by_cases hv : v = T.root
    · subst v
      exact ⟨rfl, by simpa [exactPair] using hn⟩
    · simp [exactPair, hv] at hn
  · rintro ⟨hv, hd⟩
    refine ⟨childBits T a.out v x, childBits T b.out v x,
      fun j => (children j _ _).mpr ⟨rfl, rfl⟩, ?_⟩
    rw [a.correct, b.correct]
    simpa [exactPair, hv] using hd

theorem unrestricted_cost [Fintype X] [DecidableEq M] (a : Run T A) (b : Run T A')
    (top : ∀ v j, T.child v j ≠ some T.root) [Fintype V]
    (name : X → M) (P : M → Bool) (i : M)
    (left : ∀ x, a.out T.root x = P (name x))
    (right : ∀ x, b.out T.root x = flip P i (name x)) :
    (∑ v, prob univ (failure T A A' (exactPair T a b) v)) =
      prob univ (fun x => name x = i) := by
  rw [sum_eq_single T.root]
  · congr 1
    funext x
    rw [exact_failure T a b top, left, right]
    by_cases h : name x = i <;> simp [h, flip]
  · intro v _ hv
    simp [prob, bit, exact_failure T a b top, hv]
  · simp

theorem unrestricted_breaks_18 [Fintype X] [DecidableEq M] [Fintype V]
    (a : Run T A) (b : Run T A') (top : ∀ v j, T.child v j ≠ some T.root)
    (name : X → M) (P : M → Bool) (i : M)
    (left : ∀ x, a.out T.root x = P (name x))
    (right : ∀ x, b.out T.root x = flip P i (name x)) (h : ℕ) (hh : 2 ≤ h)
    (N : ℝ) (hn : 0 < N) (uniform : prob univ (fun x => name x = i) = 1/N)
    (gap : 32*(Fintype.card V : ℝ) < N^(h-1)) :
    (∑ v, prob univ (failure T A A' (exactPair T a b) v)) < floor18 (Fintype.card V) h := by
  let _ : Nonempty V := ⟨T.root⟩
  rw [unrestricted_cost T a b top name P i left right, uniform]
  exact floor_gap Fintype.card_pos hh zero_le_one hn (by simpa using gap)

end Unrestricted

/-- d here is the average in (19), distinct from a code length.
For each direction the mean over payloads must meet (18). -/
theorem direction_budget {M P : Type} [Fintype M] [Fintype P] [Nonempty P]
    (Q h : ℕ) (d : ℝ) (cost : M → P → ℝ)
    (each : ∀ i y, floor18 Q h ≤ cost i y)
    (avg : (∑ i, (∑ y, cost i y) / Fintype.card P) ≤ Q*d) :
    (Fintype.card M : ℝ)*floor18 Q h ≤ Q*d := by
  calc
    _ = ∑ _i : M, floor18 Q h := by simp
    _ ≤ _ := by
      refine le_trans (sum_le_sum (fun i _ => ?_)) avg
      apply (le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card P)).mpr
      simpa [mul_comm] using (sum_le_sum (s := univ) fun y _ => each i y)

/-! ## STOP for the proposed 65N private step -/
def compareBit {M : Type} (i : M) (P : M → Bool) : Bool :=
  decide (1 ≤ (P i).toNat)

/-- One affine comparison works on every restriction of the payload cube.
Both answers are attained on the full cube, even at one fixed address. -/
theorem fixed_address_stop {Y : Type} {k : ℕ} (g : Y → Bool) (x : Fin k → Y)
    (S : Set ((Fin k → Bool) → Bool)) :
    (∀ P ∈ S, compareBit (codedName g x) P = P (codedName g x)) ∧
    Function.Surjective (compareBit (codedName g x)) := by
  have cmp (P : (Fin k → Bool) → Bool) : compareBit (codedName g x) P = P (codedName g x) := by
    unfold compareBit
    cases P (codedName g x) <;> decide
  exact ⟨fun P _ => cmp P, fun b => ⟨fun _ => b, cmp _⟩⟩

/-- Any exact finite set of outcomes must distinguish the two constant
payloads. Together with the comparison, this proves optimality on the cube. -/
theorem stop_needs_two {M O : Type} [Fintype O] (i : M)
    (out : (M → Bool) → O) (answer : O → Bool)
    (correct : ∀ P, answer (out P) = P i) : 2 ≤ Fintype.card O := by
  have surj : Function.Surjective answer :=
    fun b => ⟨out (fun _ => b), correct (fun _ => b)⟩
  simpa using Fintype.card_le_of_surjective answer surj

theorem stop_prices (Hₙ : ℕ) :
    let c := 1 + 1 / (8*(Hₙ : ℚ))
    c * (1+1) = 2*c ∧ c * (c * (1+1)) = 2*c^2 := by
  dsimp
  constructor <;> ring

end RhoFloor.Round67L.Lane66F
