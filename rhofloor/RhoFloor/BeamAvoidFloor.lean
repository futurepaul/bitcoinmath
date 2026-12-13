module

public import RhoFloor.RangeAvoidanceDeepFloor
public import RhoFloor.WilliamsAlgorithmicFloor

/-!
# Radio-FFT Crosstalk-Nulling (`BeamNull`), Recursive `SplitBranch` Refutation Trees, Worst-Case `D₂(m - s) + s` Barrier-Shaving, and Serialized Bit-Freezing Halving

This module formalizes the exact algebraic certification and worst-case barrier-shaving theory
backing `tools/rhofloor-miner/src/beam_eraser.rs`:

1. **Section 1 — Degree-2 `𝔽₂` Printer Model (`QuadPrinter m N`), Pin Substitution, Goldreich
   `NC⁰_3`/`NC⁰_4` Embeddings, and Polynomial-Size `Cslib` `BoolCircuit` Compilation:**
   * Defines `QuadPrinter m N` over `ZMod 2` with exact evaluation `QuadPrinter.eval` over
     strictly upper-triangular quadratic pairs `upperPairs m` (exact cardinality `m.choose 2`),
     range avoidance `QuadPrinter.Avoids`, single-dial substitution `QuadPrinter.subst`, and
     multi-dial substitution `QuadPrinter.substList`.
   * Proves `QuadPrinter.eval_subst`, `QuadPrinter.subst_eliminates_var`,
     `QuadPrinter.eval_substList`, `QuadPrinter.substList_eliminates_var`, and
     `QuadPrinter.substList_quad`.
   * Embeds Goldreich `NC⁰_3` (`x_a ⊕ x_b x_c`) and `NC⁰_4` (`x_a ⊕ x_b ⊕ x_c x_d`) printers
     (`goldreich3Printer`, `goldreich4Printer`) and compiles every `QuadPrinter m N` into an
     explicit polynomial-size `Cslib` `BoolCircuit m N` (`quadPrinterToBoolCircuit`) matching
     `RangeAvoidance.AvoidsRange` identically (`quadPrinter_avoids_iff_avoidsRange`).

2. **Section 2 — `BeamNull` Crosstalk-Cancellation Certifier & Linear-Algebra Existence Floor:**
   * Formalizes `BeamNullCert G y` (quadratic crosstalk cancellation, linear dial cancellation,
     and nonzero `0 = 1` parity mismatch over `ZMod 2`) and proves `beamNullCert_sound`: every
     verified `BeamNullCert G y` certifies `G.Avoids y` across all `2 ^ m` dial settings.
   * Defines `D2 k := k.choose 2 + k`, feature maps `quadMap`, `linMap`, `featureMap`, and
     dimensions `quadRank`, `linRank`, `featureRank`, proving `featureRank_le_D2`,
     `featureRank_le_quadRank_add_linRank`, `beamNull_exists_of_dim_gt`,
     `beamNull_exists_of_quadRank_add_linRank_lt`, and `quadPrinter_beamNull_always_avoids`
     (every `QuadPrinter m N` with `D2 m < N` yields a certified avoiding output).

3. **Section 3 — Recursive `SplitBranchTree` Refutation Verifier & Unit-Force Cascade Combinator:**
   * Defines the inductive refutation tree `SplitBranchTree G y` (`leaf` with `BeamNullCert`,
     `branch` splitting on a hub dial `h` against the same global output `y`), proving
     `splitBranchTree_sound` across all `2 ^ m` dials by structural induction.
   * Formalizes `UnitForceCert` and proves that unit-forcing steps compile directly into
     `SplitBranchTree.branch` (`SplitBranchTree.unitForce`).

4. **Section 4 — Serialized Conditional-Expectation Bit-Freezing Halving (`#SAT → Avoid` in
   `m + 1` Steps) & Exact Affine Preimage Counting:**
   * Defines the deterministic serialized minority bit-freezer `serializedMinorityAvoid` on ANY
     Boolean map `G : Bits m → Bits N`, proving `serializedMinorityAvoid_halves`,
     `serializedMinorityAvoid_card_le`, `serializedMinorityAvoid_stalls_at_m_add_one`,
     `serializedMinorityAvoid_avoids`, `serializedMinorityAvoid_circuit_avoidsRange`,
     `serializedMinorityAvoid_counts_match_sharpSAT`, and the `ZMod 2` bridge
     `serializedMinorityAvoid_f2`.
   * Proves `card_affine_preimage_f2`: every affine linear system over `𝔽₂` has either `0` or
     `2 ^ (k - rank)` solutions, explaining why Stage 2 of `SplitBranch_Halve` evaluates exact
     branch counts in `O(2 ^ s · poly(m))` linear algebra without `2 ^ m` enumeration.

5. **Section 5 — Exact Worst-Case Barrier-Shaving Theorem (`N > D₂(m - s) + s`), Concrete
   `m = 64` & General `Θ(m log m)` Instantiations, and Concrete `Goldreich3` Separation Example:**
   * Proves `splitBranch_halve_breaks_D2_barrier` (and `splitBranch_halve_breaks_D2_barrier_finset`,
     `splitBranch_halve_exists_of_D2_shaved`): for EVERY worst-case `QuadPrinter m N` and ANY
     `s` hub dials, whenever `D2 (m - s) + s < N`, there exists an explicit output `y` and a
     depth-`s`, `2 ^ s`-leaf `SplitBranchTree G y` certifying `G.Avoids y`.
   * Proves the exact savings identity `D2_shaving_exact`, the concrete `m = 64, s = 8` theorem
     `splitBranch_shaves_476_at_m64` (`D2 64 = 2080`, `D2 56 + 8 = 1604`, `476` pins saved),
     and the polynomial-time asymptotic theorem `splitBranch_poly_shaves_m_log_m` (`2 ^ s ≤ m`
     branches shaving at least `(m / 2) * Nat.log 2 m` pins for every `m ≥ 16`).
   * Exhibits a concrete nonlinear `Goldreich3` printer `exampleGoldreich3` (`m = 4, N = 5 = m + 1`)
     for which NO depth-0 `BeamNullCert` exists (`example_goldreich3_no_depth0_beamNull`), yet a
     kernel-verified depth-1 `SplitBranchTree` certifies avoidance (`example_goldreich3_refuted`).
-/

@[expose] public section

namespace RhoFloor.BeamAvoidFloor

open Cslib.Circuits
open RhoFloor.CircuitDefs
open RhoFloor.RangeAvoidance
open RhoFloor.RangeAvoidanceDeepFloor
open RhoFloor.WilliamsAlgorithmicFloor
open scoped BigOperators

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Elementary `𝔽₂ = ZMod 2` Helpers -/

theorem f2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

@[simp] theorem f2_add_self (z : ZMod 2) : z + z = 0 := by
  fin_cases z <;> decide

theorem f2_ne_zero_iff (z : ZMod 2) : z ≠ 0 ↔ z = 1 := by
  rcases f2_eq_zero_or_one z with rfl | rfl <;> decide

theorem f2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rcases f2_eq_zero_or_one a with rfl | rfl <;>
    rcases f2_eq_zero_or_one b with rfl | rfl <;> decide

theorem f2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> decide

theorem boolToF2_xor (a b : Bool) : boolToF2 (xor a b) = boolToF2 a + boolToF2 b := by
  cases a <;> cases b <;> rfl

theorem boolToF2_and (a b : Bool) : boolToF2 (a && b) = boolToF2 a * boolToF2 b := by
  cases a <;> cases b <;> rfl

theorem f2ToBool_add (a b : ZMod 2) : f2ToBool (a + b) = xor (f2ToBool a) (f2ToBool b) := by
  fin_cases a <;> fin_cases b <;> decide

theorem f2ToBool_mul (a b : ZMod 2) : f2ToBool (a * b) = (f2ToBool a && f2ToBool b) := by
  fin_cases a <;> fin_cases b <;> decide

/-! ## Section 1 — Degree-2 `𝔽₂` Printer Model (`QuadPrinter m N`) -/

/-- All strictly ordered quadratic dial pairs `(a, b)` with `a < b` on `Fin m`. -/
def upperPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2

@[simp] theorem mem_upperPairs {m : ℕ} (p : Fin m × Fin m) :
    p ∈ upperPairs m ↔ p.1 < p.2 := by
  simp [upperPairs]

/-- Strictly ordered quadratic dial pairs `(a, b)` with `a < b` and both `a, b ∈ S`. -/
def upperPairsOn {m : ℕ} (S : Finset (Fin m)) : Finset (Fin m × Fin m) :=
  (upperPairs m).filter fun p => p.1 ∈ S ∧ p.2 ∈ S

@[simp] theorem mem_upperPairsOn {m : ℕ} {S : Finset (Fin m)} (p : Fin m × Fin m) :
    p ∈ upperPairsOn S ↔ p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S := by
  simp [upperPairsOn, upperPairs]

/-- Exact cardinality of strictly ordered pairs inside any dial subset `S`: `|S|.choose 2`. -/
theorem card_upperPairsOn {m : ℕ} (S : Finset (Fin m)) :
    (upperPairsOn S).card = S.card.choose 2 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [upperPairsOn]
  | @insert a s ha ih =>
    let edgeImg : Finset (Fin m × Fin m) :=
      s.image fun b => if a < b then (a, b) else (b, a)
    have hunion : upperPairsOn (insert a s) = upperPairsOn s ∪ edgeImg := by
      ext ⟨u, v⟩
      simp only [mem_upperPairsOn, Finset.mem_union, Finset.mem_insert, Finset.mem_image, edgeImg]
      constructor
      · rintro ⟨huv, hu, hv⟩
        rcases hu with rfl | hus
        · rcases hv with rfl | hvs
          · exact (lt_irrefl _ huv).elim
          · right
            refine ⟨v, hvs, ?_⟩
            simp [huv]
        · rcases hv with rfl | hvs
          · right
            refine ⟨u, hus, ?_⟩
            have hnot : ¬ v < u := not_lt.mpr (le_of_lt huv)
            simp [hnot]
          · exact Or.inl ⟨huv, hus, hvs⟩
      · rintro (⟨huv, hus, hvs⟩ | ⟨b, hbs, hpair⟩)
        · exact ⟨huv, Or.inr hus, Or.inr hvs⟩
        · have hne : a ≠ b := fun h => ha (h ▸ hbs)
          by_cases hab : a < b
          · simp only [hab, ↓reduceIte, Prod.mk.injEq] at hpair
            rcases hpair with ⟨rfl, rfl⟩
            exact ⟨hab, Or.inl rfl, Or.inr hbs⟩
          · have hba : b < a := lt_of_le_of_ne (not_lt.mp hab) hne.symm
            simp only [hab, ↓reduceIte, Prod.mk.injEq] at hpair
            rcases hpair with ⟨rfl, rfl⟩
            exact ⟨hba, Or.inr hbs, Or.inl rfl⟩
    have hdisj : Disjoint (upperPairsOn s) edgeImg := by
      rw [Finset.disjoint_left]
      intro ⟨u, v⟩ h1 h2
      rw [mem_upperPairsOn] at h1
      rcases Finset.mem_image.mp h2 with ⟨b, hbs, hpair⟩
      by_cases hab : a < b
      · simp only [hab, ↓reduceIte, Prod.mk.injEq] at hpair
        rcases hpair with ⟨rfl, rfl⟩
        exact ha h1.2.1
      · simp only [hab, ↓reduceIte, Prod.mk.injEq] at hpair
        rcases hpair with ⟨rfl, rfl⟩
        exact ha h1.2.2
    have hinj : Set.InjOn (fun b : Fin m => if a < b then (a, b) else (b, a)) (s : Set (Fin m)) := by
      intro b₁ hb₁ b₂ hb₂ hEq
      have hne₁ : a ≠ b₁ := fun h => ha (h ▸ hb₁)
      have hne₂ : a ≠ b₂ := fun h => ha (h ▸ hb₂)
      by_cases h1 : a < b₁ <;> by_cases h2 : a < b₂
      · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at hEq
        exact hEq.2
      · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at hEq
        exact (hne₂ hEq.1).elim
      · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at hEq
        exact (hne₁ hEq.1.symm).elim
      · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at hEq
        exact hEq.1
    rw [hunion, Finset.card_union_of_disjoint hdisj, ih, Finset.card_image_of_injOn hinj,
      Finset.card_insert_of_notMem ha, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Exact cardinality of `upperPairs m`: `m.choose 2`. -/
theorem card_upperPairs (m : ℕ) : (upperPairs m).card = m.choose 2 := by
  have h : upperPairsOn (Finset.univ : Finset (Fin m)) = upperPairs m := by
    ext p
    simp [upperPairsOn]
  rw [← h, card_upperPairsOn, Finset.card_univ, Fintype.card_fin]

/-- Degree-2 `𝔽₂` printer mapping `m` input dials to `N` output pins:
output `i` evaluates `constBit i + ∑ a, lin i a * x a + ∑_{a < b} quad i a b * x a * x b`. -/
structure QuadPrinter (m N : ℕ) where
  constBit : Fin N → ZMod 2
  lin : Fin N → Fin m → ZMod 2
  quad : Fin N → Fin m → Fin m → ZMod 2

/-- Evaluate a `QuadPrinter m N` on input dial vector `x : Fin m → ZMod 2`. -/
def QuadPrinter.eval {m N : ℕ} (G : QuadPrinter m N) (x : Fin m → ZMod 2) : Fin N → ZMod 2 :=
  fun i =>
    G.constBit i + (∑ a : Fin m, G.lin i a * x a) +
      ∑ p ∈ upperPairs m, G.quad i p.1 p.2 * x p.1 * x p.2

/-- Range avoidance for a `QuadPrinter m N`: no dial setting `x` prints `y`. -/
def QuadPrinter.Avoids {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2) : Prop :=
  ∀ x : Fin m → ZMod 2, G.eval x ≠ y

/-- Exact single-dial substitution `x h := val` on a `QuadPrinter m N`:
every quadratic term touching dial `h` collapses into a linear term, and `lin i h * val` folds
into `constBit i`. -/
def QuadPrinter.subst {m N : ℕ} (G : QuadPrinter m N) (h : Fin m) (val : ZMod 2) :
    QuadPrinter m N where
  constBit i := G.constBit i + G.lin i h * val
  lin i a :=
    if a = h then 0
    else G.lin i a + (if h < a then G.quad i h a else G.quad i a h) * val
  quad i a b :=
    if a = h ∨ b = h then 0 else G.quad i a b

/-- Dial `h` has identically zero linear and quadratic coefficients in `G.subst h val`. -/
theorem QuadPrinter.subst_eliminates_var {m N : ℕ} (G : QuadPrinter m N)
    (h : Fin m) (val : ZMod 2) :
    (∀ i : Fin N, (G.subst h val).lin i h = 0) ∧
    (∀ (i : Fin N) (a b : Fin m), (a = h ∨ b = h) → (G.subst h val).quad i a b = 0) := by
  constructor
  · intro i; simp [QuadPrinter.subst]
  · intro i a b hab; simp [QuadPrinter.subst, hab]

/-- **Exact Evaluation Under Pin-Fixing (`QuadPrinter.eval_subst`):**
For every dial vector `x` with `x h = val`, `(G.subst h val).eval x = G.eval x`. -/
theorem QuadPrinter.eval_subst {m N : ℕ} (G : QuadPrinter m N)
    (h : Fin m) (val : ZMod 2) (x : Fin m → ZMod 2) (hx : x h = val) :
    (G.subst h val).eval x = G.eval x := by
  funext i
  unfold QuadPrinter.eval QuadPrinter.subst
  dsimp only
  -- Split the quadratic sum of `G` into pairs touching `h` and pairs disjoint from `h`.
  let Qfree : Finset (Fin m × Fin m) := (upperPairs m).filter fun p => ¬ (p.1 = h ∨ p.2 = h)
  let Qhit : Finset (Fin m × Fin m) := (upperPairs m).filter fun p => p.1 = h ∨ p.2 = h
  have hQ_sub :
      (∑ p ∈ upperPairs m, (if p.1 = h ∨ p.2 = h then (0 : ZMod 2) else G.quad i p.1 p.2) *
          x p.1 * x p.2) =
        ∑ p ∈ Qfree, G.quad i p.1 p.2 * x p.1 * x p.2 := by
    calc (∑ p ∈ upperPairs m, (if p.1 = h ∨ p.2 = h then (0 : ZMod 2) else G.quad i p.1 p.2) *
            x p.1 * x p.2)
        = ∑ p ∈ upperPairs m,
            if ¬ (p.1 = h ∨ p.2 = h) then G.quad i p.1 p.2 * x p.1 * x p.2 else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          split_ifs <;> simp
      _ = ∑ p ∈ Qfree, G.quad i p.1 p.2 * x p.1 * x p.2 := by
          rw [Finset.sum_filter]
  have hQ_split :
      (∑ p ∈ upperPairs m, G.quad i p.1 p.2 * x p.1 * x p.2) =
        (∑ p ∈ Qhit, G.quad i p.1 p.2 * x p.1 * x p.2) +
        (∑ p ∈ Qfree, G.quad i p.1 p.2 * x p.1 * x p.2) := by
    exact (Finset.sum_filter_add_sum_filter_not (upperPairs m)
      (fun p => p.1 = h ∨ p.2 = h) (fun p => G.quad i p.1 p.2 * x p.1 * x p.2)).symm
  -- Biject `Qhit` with `Finset.univ.erase h` via `a ↦ if h < a then (h, a) else (a, h)`.
  have hQhit_eq :
      (∑ p ∈ Qhit, G.quad i p.1 p.2 * x p.1 * x p.2) =
        ∑ a ∈ Finset.univ.erase h,
          (if h < a then G.quad i h a else G.quad i a h) * val * x a := by
    refine Finset.sum_nbij' (fun p => if p.1 = h then p.2 else p.1)
      (fun a => if h < a then (h, a) else (a, h)) ?_ ?_ ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [Qhit, Finset.mem_filter, mem_upperPairs] at hp
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      split_ifs with hu
      · subst hu; exact ne_of_gt hp.1
      · rcases hp.2 with h1 | rfl
        · exact (hu h1).elim
        · exact ne_of_lt hp.1
    · intro a ha
      have hne : a ≠ h := (Finset.mem_erase.mp ha).1
      simp only [Qhit, Finset.mem_filter, mem_upperPairs]
      by_cases hlt : h < a
      · simp [hlt]
      · have hgt : a < h := lt_of_le_of_ne (not_lt.mp hlt) hne
        simp [hlt, hgt]
    · intro ⟨u, v⟩ hp
      simp only [Qhit, Finset.mem_filter, mem_upperPairs] at hp
      by_cases hu : u = h
      · subst hu
        simp [hp.1]
      · rcases hp.2 with h1 | rfl
        · exact (hu h1).elim
        · have hnot : ¬ v < u := not_lt.mpr (le_of_lt hp.1)
          simp [hu, hnot]
    · intro a ha
      have hne : a ≠ h := (Finset.mem_erase.mp ha).1
      by_cases hlt : h < a
      · simp [hlt]
      · simp [hlt, hne]
    · intro ⟨u, v⟩ hp
      simp only [Qhit, Finset.mem_filter, mem_upperPairs] at hp
      by_cases hu : u = h
      · subst hu
        simp [hp.1, hx]
      · rcases hp.2 with h1 | rfl
        · exact (hu h1).elim
        · have hnot : ¬ v < u := not_lt.mpr (le_of_lt hp.1)
          simp only [hu, ↓reduceIte, hnot, hx]
          ring
  -- Expand the substituted linear sum over `Finset.univ.erase h`.
  have hLin_sub :
      (∑ a : Fin m, (if a = h then (0 : ZMod 2)
          else G.lin i a + (if h < a then G.quad i h a else G.quad i a h) * val) * x a) =
        (∑ a ∈ Finset.univ.erase h, G.lin i a * x a) +
        (∑ a ∈ Finset.univ.erase h,
          (if h < a then G.quad i h a else G.quad i a h) * val * x a) := by
    rw [← Finset.sum_add_distrib]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h)]
    simp only [↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hne : a ≠ h := (Finset.mem_erase.mp ha).1
    simp only [hne, ↓reduceIte, add_mul]
  have hLin_orig :
      (∑ a : Fin m, G.lin i a * x a) =
        G.lin i h * val + ∑ a ∈ Finset.univ.erase h, G.lin i a * x a := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h), hx]
  rw [hQ_sub, hLin_sub, hQ_split, hQhit_eq, hLin_orig]
  ring

/-- Sequential substitution of a list of `(dial, value)` assignments into a `QuadPrinter m N`. -/
def QuadPrinter.substList {m N : ℕ} :
    QuadPrinter m N → List (Fin m × ZMod 2) → QuadPrinter m N
  | G, [] => G
  | G, (h, val) :: rest => (G.subst h val).substList rest

/-- Evaluation invariance under sequential substitution `QuadPrinter.substList`. -/
theorem QuadPrinter.eval_substList {m N : ℕ} (G : QuadPrinter m N)
    (assign : List (Fin m × ZMod 2)) (x : Fin m → ZMod 2)
    (hx : ∀ p ∈ assign, x p.1 = p.2) :
    (G.substList assign).eval x = G.eval x := by
  induction assign generalizing G with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨h, val⟩
    have hx_head : x h = val := hx (h, val) (by simp)
    have hx_rest : ∀ q ∈ rest, x q.1 = q.2 := fun q hq => hx q (by simp [hq])
    calc ((G.subst h val).substList rest).eval x
        = (G.subst h val).eval x := ih (G.subst h val) hx_rest
      _ = G.eval x := G.eval_subst h val x hx_head

private theorem QuadPrinter.subst_preserves_eliminated {m N : ℕ} (G : QuadPrinter m N)
    (h h' : Fin m) (val' : ZMod 2)
    (hLin0 : ∀ i : Fin N, G.lin i h = 0)
    (hQuad0 : ∀ (i : Fin N) (a b : Fin m), (a = h ∨ b = h) → G.quad i a b = 0) :
    (∀ i : Fin N, (G.subst h' val').lin i h = 0) ∧
    (∀ (i : Fin N) (a b : Fin m), (a = h ∨ b = h) → (G.subst h' val').quad i a b = 0) := by
  constructor
  · intro i
    unfold QuadPrinter.subst
    dsimp only
    split_ifs with heq hlt
    · rfl
    · rw [hLin0 i, hQuad0 i h' h (Or.inr rfl), zero_mul, add_zero]
    · rw [hLin0 i, hQuad0 i h h' (Or.inl rfl), zero_mul, add_zero]
  · intro i a b hab
    unfold QuadPrinter.subst
    dsimp only
    split_ifs
    · rfl
    · exact hQuad0 i a b hab

/-- Every dial occurring in `assign` is permanently eliminated from both linear and quadratic
terms of `G.substList assign`. -/
theorem QuadPrinter.substList_eliminates_var {m N : ℕ} (G : QuadPrinter m N)
    (assign : List (Fin m × ZMod 2)) {h : Fin m} (hh : h ∈ assign.map Prod.fst) :
    (∀ i : Fin N, (G.substList assign).lin i h = 0) ∧
    (∀ (i : Fin N) (a b : Fin m), (a = h ∨ b = h) → (G.substList assign).quad i a b = 0) := by
  induction assign generalizing G with
  | nil => simp at hh
  | cons p rest ih =>
    rcases p with ⟨h₀, v₀⟩
    simp only [List.map_cons, List.mem_cons] at hh
    rcases hh with rfl | hrest
    · -- `h` is eliminated at the head step, and every subsequent `subst` preserves elimination.
      have hbase := G.subst_eliminates_var h v₀
      suffices ∀ (G' : QuadPrinter m N) (l : List (Fin m × ZMod 2)),
          ((∀ i, G'.lin i h = 0) ∧ (∀ i a b, (a = h ∨ b = h) → G'.quad i a b = 0)) →
          ((∀ i, (G'.substList l).lin i h = 0) ∧
            (∀ i a b, (a = h ∨ b = h) → (G'.substList l).quad i a b = 0)) by
        exact this (G.subst h v₀) rest hbase
      intro G' l
      induction l generalizing G' with
      | nil => exact id
      | cons q qs ih' =>
        intro hG'
        exact ih' (G'.subst q.1 q.2)
          (G'.subst_preserves_eliminated h q.1 q.2 hG'.1 hG'.2)
    · exact ih (G.subst h₀ v₀) hrest

/-- Exact quadratic matrix after `QuadPrinter.substList`: pairs touching any substituted dial
vanish, while all pairs on free dials are unchanged (100% independent of the assigned values!). -/
theorem QuadPrinter.substList_quad {m N : ℕ} (G : QuadPrinter m N)
    (assign : List (Fin m × ZMod 2)) (i : Fin N) (a b : Fin m) :
    (G.substList assign).quad i a b =
      if a ∈ assign.map Prod.fst ∨ b ∈ assign.map Prod.fst then 0 else G.quad i a b := by
  induction assign generalizing G with
  | nil => simp [QuadPrinter.substList]
  | cons p rest ih =>
    rcases p with ⟨h, val⟩
    rw [QuadPrinter.substList, ih, QuadPrinter.subst]
    dsimp only
    rw [List.map_cons]
    simp only [List.mem_cons]
    split_ifs <;> tauto

/-! ### Goldreich `NC⁰_3` and `NC⁰_4` Printer Embeddings -/

/-- Goldreich `NC⁰_3` printer (`c_i + x_{a_i} + x_{b_i} * x_{c_i}`) embedded into `QuadPrinter m N`. -/
def goldreich3Printer {m N : ℕ} (constBit : Fin N → ZMod 2)
    (a b c : Fin N → Fin m) : QuadPrinter m N where
  constBit := constBit
  lin i u := if u = a i then 1 else 0
  quad i u v := if (u = b i ∧ v = c i) ∨ (u = c i ∧ v = b i) then 1 else 0

/-- Exact evaluation formula for `goldreich3Printer` whenever `b i ≠ c i`. -/
theorem eval_goldreich3Printer {m N : ℕ} (constBit : Fin N → ZMod 2)
    (a b c : Fin N → Fin m) (hne : ∀ i : Fin N, b i ≠ c i)
    (x : Fin m → ZMod 2) (i : Fin N) :
    (goldreich3Printer constBit a b c).eval x i = constBit i + x (a i) + x (b i) * x (c i) := by
  unfold QuadPrinter.eval goldreich3Printer
  dsimp only
  have hlin : (∑ u : Fin m, (if u = a i then (1 : ZMod 2) else 0) * x u) = x (a i) := by
    simp
  have hquad :
      (∑ p ∈ upperPairs m,
          (if (p.1 = b i ∧ p.2 = c i) ∨ (p.1 = c i ∧ p.2 = b i) then (1 : ZMod 2) else 0) *
            x p.1 * x p.2) = x (b i) * x (c i) := by
    by_cases hbc : b i < c i
    · have hmem : (b i, c i) ∈ upperPairs m := (mem_upperPairs _).mpr hbc
      rw [← Finset.add_sum_erase _ _ hmem]
      have hzero :
          (∑ p ∈ (upperPairs m).erase (b i, c i),
            (if (p.1 = b i ∧ p.2 = c i) ∨ (p.1 = c i ∧ p.2 = b i) then (1 : ZMod 2) else 0) *
              x p.1 * x p.2) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hne' : p ≠ (b i, c i) := (Finset.mem_erase.mp hp).1
        have hlt : p.1 < p.2 := (mem_upperPairs p).mp (Finset.mem_of_mem_erase hp)
        have hcond : ¬ ((p.1 = b i ∧ p.2 = c i) ∨ (p.1 = c i ∧ p.2 = b i)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact hne' (Prod.ext h1 h2)
          · rw [h1, h2] at hlt
            exact lt_asymm hbc hlt
        simp [hcond]
      rw [hzero, add_zero]
      simp
    · have hcb : c i < b i := lt_of_le_of_ne (not_lt.mp hbc) (hne i).symm
      have hmem : (c i, b i) ∈ upperPairs m := (mem_upperPairs _).mpr hcb
      rw [← Finset.add_sum_erase _ _ hmem]
      have hzero :
          (∑ p ∈ (upperPairs m).erase (c i, b i),
            (if (p.1 = b i ∧ p.2 = c i) ∨ (p.1 = c i ∧ p.2 = b i) then (1 : ZMod 2) else 0) *
              x p.1 * x p.2) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        have hne' : p ≠ (c i, b i) := (Finset.mem_erase.mp hp).1
        have hlt : p.1 < p.2 := (mem_upperPairs p).mp (Finset.mem_of_mem_erase hp)
        have hcond : ¬ ((p.1 = b i ∧ p.2 = c i) ∨ (p.1 = c i ∧ p.2 = b i)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rw [h1, h2] at hlt
            exact lt_asymm hcb hlt
          · exact hne' (Prod.ext h1 h2)
        simp [hcond]
      rw [hzero, add_zero]
      simp [mul_comm]
  rw [hlin, hquad]

/-- Goldreich `NC⁰_4` printer (`c_i + x_{a₁_i} + x_{a₂_i} + x_{b_i} * x_{c_i}`) embedded into
`QuadPrinter m N`. -/
def goldreich4Printer {m N : ℕ} (constBit : Fin N → ZMod 2)
    (a₁ a₂ b c : Fin N → Fin m) : QuadPrinter m N where
  constBit := constBit
  lin i u := (if u = a₁ i then 1 else 0) + (if u = a₂ i then 1 else 0)
  quad i u v := if (u = b i ∧ v = c i) ∨ (u = c i ∧ v = b i) then 1 else 0

/-- Exact evaluation formula for `goldreich4Printer` whenever `b i ≠ c i`. -/
theorem eval_goldreich4Printer {m N : ℕ} (constBit : Fin N → ZMod 2)
    (a₁ a₂ b c : Fin N → Fin m) (hne : ∀ i : Fin N, b i ≠ c i)
    (x : Fin m → ZMod 2) (i : Fin N) :
    (goldreich4Printer constBit a₁ a₂ b c).eval x i =
      constBit i + x (a₁ i) + x (a₂ i) + x (b i) * x (c i) := by
  have hlin :
      (∑ u : Fin m, ((if u = a₁ i then (1 : ZMod 2) else 0) +
          (if u = a₂ i then (1 : ZMod 2) else 0)) * x u) = x (a₁ i) + x (a₂ i) := by
    simp [add_mul, Finset.sum_add_distrib]
  have h3 := eval_goldreich3Printer constBit a₁ b c hne x i
  unfold QuadPrinter.eval goldreich3Printer at h3
  dsimp only at h3
  have hlin3 : (∑ u : Fin m, (if u = a₁ i then (1 : ZMod 2) else 0) * x u) = x (a₁ i) := by
    simp
  rw [hlin3] at h3
  have hquad :
      (∑ p ∈ upperPairs m,
          (if (p.1 = b i ∧ p.2 = c i) ∨ (p.1 = c i ∧ p.2 = b i) then (1 : ZMod 2) else 0) *
            x p.1 * x p.2) = x (b i) * x (c i) := by
    have hsub : constBit i + x (a₁ i) +
        (∑ p ∈ upperPairs m,
          (if (p.1 = b i ∧ p.2 = c i) ∨ (p.1 = c i ∧ p.2 = b i) then (1 : ZMod 2) else 0) *
            x p.1 * x p.2) = constBit i + x (a₁ i) + x (b i) * x (c i) := h3
    exact add_left_cancel hsub
  unfold QuadPrinter.eval goldreich4Printer
  dsimp only
  rw [hlin, hquad]
  ring

/-! ### Explicit Polynomial-Size Compilation of `QuadPrinter m N` to `Cslib` `BoolCircuit m N` -/

/-- Zero-gate input projection circuit `BoolCircuit m 1` outputting dial `a`. -/
def inputCircuit {m : ℕ} (a : Fin m) : BoolCircuit m 1 :=
  Circuit.wiring Boolean.signature fun _ => a

@[simp] theorem size_inputCircuit {m : ℕ} (a : Fin m) :
    (inputCircuit a).size = 0 := rfl

@[simp] theorem eval_inputCircuit {m : ℕ} (a : Fin m) (x : Bits m) :
    evalBool1 (inputCircuit a) x = x a := rfl

/-- Right-folded `XOR` chain over a list of single-output `Cslib` circuits. -/
def xorListCircuit {m : ℕ} : List (BoolCircuit m 1) → BoolCircuit m 1
  | [] => constCircuit false
  | c :: cs => xorCircuit c (xorListCircuit cs)

theorem size_xorListCircuit_le {m : ℕ} (cs : List (BoolCircuit m 1))
    (hsz : ∀ c ∈ cs, c.size ≤ 1) :
    (xorListCircuit cs).size ≤ 5 * cs.length + 1 := by
  induction cs with
  | nil => simp [xorListCircuit]
  | cons c rest ih =>
    have hc : c.size ≤ 1 := hsz c (by simp)
    have hrest := ih fun r hr => hsz r (by simp [hr])
    simp only [xorListCircuit, size_xorCircuit, List.length_cons]
    omega

theorem eval_xorListCircuit {m : ℕ} (cs : List (BoolCircuit m 1)) (x : Bits m) :
    boolToF2 (evalBool1 (xorListCircuit cs) x) =
      (cs.map fun c => boolToF2 (evalBool1 c x)).sum := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [xorListCircuit, eval_xorCircuit, boolToF2_xor, ih, List.map_cons, List.sum_cons]

/-- Explicit canonical duplicate-free list enumerating `upperPairs m`. -/
def upperPairsList (m : ℕ) : List (Fin m × Fin m) :=
  (List.finRange m).flatMap fun a =>
    ((List.finRange m).filter fun b => decide (a < b)).map fun b => (a, b)

theorem mem_upperPairsList {m : ℕ} (p : Fin m × Fin m) :
    p ∈ upperPairsList m ↔ p ∈ upperPairs m := by
  rcases p with ⟨a, b⟩
  simp only [upperPairsList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq, Prod.mk.injEq, mem_upperPairs]
  constructor
  · rintro ⟨a', b', hlt, rfl, rfl⟩
    exact hlt
  · intro hlt
    exact ⟨a, b, hlt, rfl, rfl⟩

theorem nodup_upperPairsList (m : ℕ) : (upperPairsList m).Nodup := by
  unfold upperPairsList
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro a _
    refine List.Nodup.map (fun b₁ b₂ h => (Prod.mk.inj h).2) ?_
    exact (List.nodup_finRange m).filter _
  · refine (List.nodup_finRange m).pairwise_of_forall_ne fun a _ a' _ hne => ?_
    intro p hp₁ hp₂
    rcases List.mem_map.mp hp₁ with ⟨b₁, _, rfl⟩
    rcases List.mem_map.mp hp₂ with ⟨b₂, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm

theorem length_upperPairsList (m : ℕ) : (upperPairsList m).length = m.choose 2 := by
  have htoFinset : (upperPairsList m).toFinset = upperPairs m := by
    ext p
    simp [mem_upperPairsList]
  rw [← List.toFinset_card_of_nodup (nodup_upperPairsList m), htoFinset, card_upperPairs]

/-- Explicit `Cslib` `BoolCircuit m 1` computing output pin `i` of `G : QuadPrinter m N`. -/
def quadGateCircuit {m N : ℕ} (G : QuadPrinter m N) (i : Fin N) : BoolCircuit m 1 :=
  let c0 : BoolCircuit m 1 := constCircuit (f2ToBool (G.constBit i))
  let linCircs : List (BoolCircuit m 1) :=
    (List.finRange m).map fun a =>
      if G.lin i a = 1 then inputCircuit a else constCircuit false
  let quadCircs : List (BoolCircuit m 1) :=
    (upperPairsList m).map fun p =>
      if G.quad i p.1 p.2 = 1 then andCircuit (inputCircuit p.1) (inputCircuit p.2)
      else constCircuit false
  xorCircuit (xorCircuit c0 (xorListCircuit linCircs)) (xorListCircuit quadCircs)

theorem size_quadGateCircuit_le {m N : ℕ} (G : QuadPrinter m N) (i : Fin N) :
    (quadGateCircuit G i).size ≤ 5 * m.choose 2 + 5 * m + 11 := by
  unfold quadGateCircuit
  simp only [size_xorCircuit, size_constCircuit]
  have hlin : (xorListCircuit ((List.finRange m).map fun a =>
      if G.lin i a = 1 then inputCircuit a else constCircuit false)).size ≤ 5 * m + 1 := by
    have h1 := size_xorListCircuit_le ((List.finRange m).map fun a =>
      if G.lin i a = 1 then inputCircuit a else constCircuit false) (by
        intro c hc
        rcases List.mem_map.mp hc with ⟨a, _, rfl⟩
        split_ifs <;> simp)
    simpa [List.length_finRange] using h1
  have hquad : (xorListCircuit ((upperPairsList m).map fun p =>
      if G.quad i p.1 p.2 = 1 then andCircuit (inputCircuit p.1) (inputCircuit p.2)
      else constCircuit false)).size ≤ 5 * m.choose 2 + 1 := by
    have h1 := size_xorListCircuit_le ((upperPairsList m).map fun p =>
      if G.quad i p.1 p.2 = 1 then andCircuit (inputCircuit p.1) (inputCircuit p.2)
      else constCircuit false) (by
        intro c hc
        rcases List.mem_map.mp hc with ⟨p, _, rfl⟩
        split_ifs <;> simp)
    simpa [length_upperPairsList] using h1
  omega

theorem eval_quadGateCircuit {m N : ℕ} (G : QuadPrinter m N) (i : Fin N) (x : Bits m) :
    evalBool1 (quadGateCircuit G i) x =
      f2ToBool (G.eval (fun a => boolToF2 (x a)) i) := by
  have hF2 : boolToF2 (evalBool1 (quadGateCircuit G i) x) = G.eval (fun a => boolToF2 (x a)) i := by
    unfold quadGateCircuit QuadPrinter.eval
    simp only [eval_xorCircuit, boolToF2_xor, eval_constCircuit, boolToF2_f2ToBool,
      eval_xorListCircuit, List.map_map]
    have hlin :
        ((List.finRange m).map (fun a =>
          boolToF2 (evalBool1 (if G.lin i a = 1 then inputCircuit a else constCircuit false) x))).sum =
        ∑ a : Fin m, G.lin i a * boolToF2 (x a) := by
      have hterm :
          (fun a : Fin m =>
            boolToF2 (evalBool1 (if G.lin i a = 1 then inputCircuit a else constCircuit false) x)) =
          (fun a : Fin m => G.lin i a * boolToF2 (x a)) := by
        funext a
        rcases f2_eq_zero_or_one (G.lin i a) with h0 | h1
        · simp [h0, boolToF2]
        · simp [h1]
      rw [hterm, Fin.sum_univ_def]
    have hquad :
        ((upperPairsList m).map (fun p =>
          boolToF2 (evalBool1 (if G.quad i p.1 p.2 = 1 then
            andCircuit (inputCircuit p.1) (inputCircuit p.2) else constCircuit false) x))).sum =
        ∑ p ∈ upperPairs m, G.quad i p.1 p.2 * boolToF2 (x p.1) * boolToF2 (x p.2) := by
      have hterm :
          (fun p : Fin m × Fin m =>
            boolToF2 (evalBool1 (if G.quad i p.1 p.2 = 1 then
              andCircuit (inputCircuit p.1) (inputCircuit p.2) else constCircuit false) x)) =
          (fun p : Fin m × Fin m => G.quad i p.1 p.2 * boolToF2 (x p.1) * boolToF2 (x p.2)) := by
        funext p
        rcases f2_eq_zero_or_one (G.quad i p.1 p.2) with h0 | h1
        · simp [h0, boolToF2]
        · simp [h1, boolToF2_and]
      rw [hterm]
      have htoFinset : (upperPairsList m).toFinset = upperPairs m := by
        ext p
        simp [mem_upperPairsList]
      rw [← htoFinset, ← List.sum_toFinset _ (nodup_upperPairsList m)]
    simp only [Function.comp_def]
    rw [hlin, hquad]
  have := congrArg f2ToBool hF2
  simpa [f2ToBool_boolToF2] using this

/-- Stack `k` single-output `BoolCircuit m 1` circuits into a multi-output `BoolCircuit m k`. -/
def stackSingleCircuits {m : ℕ} : {k : ℕ} → (Fin k → BoolCircuit m 1) → BoolCircuit m k
  | 0, _ => Circuit.wiring Boolean.signature Fin.elim0
  | k + 1, cs =>
    (stackSingleCircuits (fun i : Fin k => cs i.castSucc)).append (cs (Fin.last k))

theorem eval_stackSingleCircuits {m : ℕ} :
    ∀ {k : ℕ} (cs : Fin k → BoolCircuit m 1) (x : Bits m) (i : Fin k),
      evalBool (stackSingleCircuits cs) x i = evalBool1 (cs i) x
  | 0, _, _, i => Fin.elim0 i
  | k + 1, cs, x, i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [stackSingleCircuits, evalBool, Circuit.eval_append, Fin.append_right_eq_snoc]
      simp [evalBool1, evalBool]
    · simp only [stackSingleCircuits, evalBool, Circuit.eval_append, Fin.append_right_eq_snoc,
        Fin.snoc_castSucc]
      exact eval_stackSingleCircuits (fun r : Fin k => cs r.castSucc) x j

theorem size_stackSingleCircuits_le {m B : ℕ} :
    ∀ {k : ℕ} (cs : Fin k → BoolCircuit m 1),
      (∀ i : Fin k, (cs i).size ≤ B) → (stackSingleCircuits cs).size ≤ k * B
  | 0, _, _ => by simp [stackSingleCircuits]
  | k + 1, cs, hsz => by
    simp only [stackSingleCircuits, Circuit.size_append, Nat.succ_mul]
    have hprev := size_stackSingleCircuits_le (fun r : Fin k => cs r.castSucc)
      fun r => hsz r.castSucc
    have hlast := hsz (Fin.last k)
    omega

/-- Exact compilation of any `QuadPrinter m N` into a `Cslib` `BoolCircuit m N`. -/
def quadPrinterToBoolCircuit {m N : ℕ} (G : QuadPrinter m N) : BoolCircuit m N :=
  stackSingleCircuits fun i => quadGateCircuit G i

/-- Explicit polynomial gate-count bound for `quadPrinterToBoolCircuit G`:
at most `N * (5 * m.choose 2 + 5 * m + 11)` De Morgan fan-in-2 gates. -/
theorem quadPrinterToBoolCircuit_size_le {m N : ℕ} (G : QuadPrinter m N) :
    (quadPrinterToBoolCircuit G).size ≤ N * (5 * m.choose 2 + 5 * m + 11) :=
  size_stackSingleCircuits_le (fun i => quadGateCircuit G i) (size_quadGateCircuit_le G)

/-- Pointwise evaluation agreement between `quadPrinterToBoolCircuit G` and `G.eval`. -/
theorem quadPrinterToBoolCircuit_eval {m N : ℕ} (G : QuadPrinter m N)
    (x : Bits m) (i : Fin N) :
    evalBool (quadPrinterToBoolCircuit G) x i =
      f2ToBool (G.eval (fun a => boolToF2 (x a)) i) := by
  unfold quadPrinterToBoolCircuit
  rw [eval_stackSingleCircuits, eval_quadGateCircuit]

/-- **Exact Compatibility with `RangeAvoidance.AvoidsRange`:**
`G.Avoids y` holds if and only if the compiled `Cslib` circuit `quadPrinterToBoolCircuit G`
avoids the Boolean vector `f2ToBool ∘ y`. -/
theorem quadPrinter_avoids_iff_avoidsRange {m N : ℕ} (G : QuadPrinter m N)
    (y : Fin N → ZMod 2) :
    G.Avoids y ↔ AvoidsRange (quadPrinterToBoolCircuit G) (fun i => f2ToBool (y i)) := by
  constructor
  · intro hAvoid x hx
    apply hAvoid (fun a => boolToF2 (x a))
    funext i
    have hi := congrFun hx i
    rw [quadPrinterToBoolCircuit_eval] at hi
    have := congrArg boolToF2 hi
    simpa [boolToF2_f2ToBool] using this
  · intro hAvoid x hx
    apply hAvoid (fun a => f2ToBool (x a))
    funext i
    rw [quadPrinterToBoolCircuit_eval]
    have hx' : (fun a => boolToF2 (f2ToBool (x a))) = x := by
      funext a; exact boolToF2_f2ToBool (x a)
    rw [hx', hx]

/-- Plugging any `QuadPrinter` avoidance witness straight into Korten's non-natural circuit
lower-bound bridge (`RangeAvoidance.avoid_truthTableGen_gives_circuit_floor`). -/
theorem quadPrinter_avoid_truthTableGen_circuit_floor {ℓ s m : ℕ}
    (G : QuadPrinter m (2 ^ ℓ)) (y : Fin (2 ^ ℓ) → ZMod 2)
    (hGen : IsTruthTableGen ℓ s m (quadPrinterToBoolCircuit G))
    (hAvoid : G.Avoids y) :
    ¬ ComputableInSize ℓ s (unpackTruthTable (fun i => f2ToBool (y i))) ∧
      ∀ C : BoolCircuit ℓ 1,
        (∀ x : Fin ℓ → Bool, evalBool C x 0 = unpackTruthTable (fun i => f2ToBool (y i)) x) →
        s < C.size :=
  avoid_truthTableGen_gives_circuit_floor (quadPrinterToBoolCircuit G)
    (fun i => f2ToBool (y i)) hGen ((quadPrinter_avoids_iff_avoidsRange G y).mp hAvoid)

/-! ## Section 2 — `BeamNull` Crosstalk-Cancellation Certifier & Linear-Algebra Existence Floor -/

/-- Purely algebraic, polynomial-time-checkable `BeamNull` crosstalk-cancellation certificate
for `(G, y)`: a beam weight vector `v : Fin N → ZMod 2` canceling every quadratic pair and every
linear dial while hitting a `0 = 1` parity contradiction against `y`. -/
structure BeamNullCert {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2) where
  v : Fin N → ZMod 2
  hQuad : ∀ a b : Fin m, a < b → ∑ i : Fin N, v i * G.quad i a b = 0
  hLin : ∀ a : Fin m, ∑ i : Fin N, v i * G.lin i a = 0
  hMismatch : ∑ i : Fin N, v i * (G.constBit i + y i) = 1

/-- Exact linear-combination expansion of `∑ i, v i * G.eval x i` into constant, linear, and
quadratic beam sums. -/
theorem beam_linear_comb_eval {m N : ℕ} (G : QuadPrinter m N)
    (v : Fin N → ZMod 2) (x : Fin m → ZMod 2) :
    (∑ i : Fin N, v i * G.eval x i) =
      (∑ i : Fin N, v i * G.constBit i) +
      (∑ a : Fin m, (∑ i : Fin N, v i * G.lin i a) * x a) +
      (∑ p ∈ upperPairs m, (∑ i : Fin N, v i * G.quad i p.1 p.2) * x p.1 * x p.2) := by
  unfold QuadPrinter.eval
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · congr 1
    calc (∑ i : Fin N, v i * ∑ a : Fin m, G.lin i a * x a)
        = ∑ i : Fin N, ∑ a : Fin m, v i * (G.lin i a * x a) := by
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ a : Fin m, ∑ i : Fin N, (v i * G.lin i a) * x a := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ a : Fin m, (∑ i : Fin N, v i * G.lin i a) * x a := by
          refine Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).symm
  · calc (∑ i : Fin N, v i * ∑ p ∈ upperPairs m, G.quad i p.1 p.2 * x p.1 * x p.2)
        = ∑ i : Fin N, ∑ p ∈ upperPairs m, v i * (G.quad i p.1 p.2 * x p.1 * x p.2) := by
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ p ∈ upperPairs m, ∑ i : Fin N, (v i * G.quad i p.1 p.2) * (x p.1 * x p.2) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ p ∈ upperPairs m, (∑ i : Fin N, v i * G.quad i p.1 p.2) * x p.1 * x p.2 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_mul, mul_assoc]

/-- **Soundness of `BeamNull` (`beamNullCert_sound` — "A Verified Radio-Beam Receipt Never Lies!"):**
Any valid `BeamNullCert G y` proves `G.Avoids y` across ALL `2 ^ m` dial settings `x`. -/
theorem beamNullCert_sound {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (cert : BeamNullCert G y) :
    G.Avoids y := by
  intro x hx
  have hL : (∑ i : Fin N, cert.v i * (G.eval x i + y i)) = 0 := by
    rw [hx]
    simp [f2_add_self]
  have hR : (∑ i : Fin N, cert.v i * (G.eval x i + y i)) = 1 := by
    calc (∑ i : Fin N, cert.v i * (G.eval x i + y i))
        = (∑ i : Fin N, cert.v i * G.eval x i) + (∑ i : Fin N, cert.v i * y i) := by
          simp only [mul_add, Finset.sum_add_distrib]
      _ = (∑ i : Fin N, cert.v i * G.constBit i) +
          (∑ a : Fin m, (∑ i : Fin N, cert.v i * G.lin i a) * x a) +
          (∑ p ∈ upperPairs m, (∑ i : Fin N, cert.v i * G.quad i p.1 p.2) * x p.1 * x p.2) +
          (∑ i : Fin N, cert.v i * y i) := by
          rw [beam_linear_comb_eval]
      _ = (∑ i : Fin N, cert.v i * G.constBit i) + 0 + 0 + (∑ i : Fin N, cert.v i * y i) := by
          have hlin0 : (∑ a : Fin m, (∑ i : Fin N, cert.v i * G.lin i a) * x a) = 0 :=
            Finset.sum_eq_zero fun a _ => by rw [cert.hLin a, zero_mul]
          have hquad0 :
              (∑ p ∈ upperPairs m, (∑ i : Fin N, cert.v i * G.quad i p.1 p.2) * x p.1 * x p.2) = 0 :=
            Finset.sum_eq_zero fun p hp => by
              rw [cert.hQuad p.1 p.2 ((mem_upperPairs p).mp hp), zero_mul, zero_mul]
          rw [hlin0, hquad0]
      _ = ∑ i : Fin N, cert.v i * (G.constBit i + y i) := by
          simp only [add_zero, mul_add, Finset.sum_add_distrib]
      _ = 1 := cert.hMismatch
  have h01 : (0 : ZMod 2) = 1 := hL.symm.trans hR
  exact absurd h01 (by decide)

/-- Naive degree-2 linearization dimension `D₂(k) = C(k, 2) + k`. -/
def D2 (k : ℕ) : ℕ := k.choose 2 + k

/-- Quadratic feature linear map `v ↦ vᵀ Q` from pin weights to quadratic monomial coefficients. -/
def QuadPrinter.quadMap {m N : ℕ} (G : QuadPrinter m N) :
    (Fin N → ZMod 2) →ₗ[ZMod 2] (upperPairs m → ZMod 2) where
  toFun v p := ∑ i : Fin N, v i * G.quad i p.1.1 p.1.2
  map_add' u v := by
    funext p
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    funext p
    simp [mul_assoc, Finset.mul_sum]

/-- Linear feature linear map `v ↦ vᵀ L` from pin weights to linear dial coefficients. -/
def QuadPrinter.linMap {m N : ℕ} (G : QuadPrinter m N) :
    (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) where
  toFun v a := ∑ i : Fin N, v i * G.lin i a
  map_add' u v := by
    funext a
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    funext a
    simp [mul_assoc, Finset.mul_sum]

/-- Combined `[Q | L]` feature linear map `v ↦ (vᵀ Q, vᵀ L)`. -/
def QuadPrinter.featureMap {m N : ℕ} (G : QuadPrinter m N) :
    (Fin N → ZMod 2) →ₗ[ZMod 2] ((upperPairs m → ZMod 2) × (Fin m → ZMod 2)) :=
  G.quadMap.prod G.linMap

/-- Quadratic feature-space rank `rank(Q)`. -/
noncomputable def QuadPrinter.quadRank {m N : ℕ} (G : QuadPrinter m N) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.range G.quadMap)

/-- Linear feature-space rank `rank(L)`. -/
noncomputable def QuadPrinter.linRank {m N : ℕ} (G : QuadPrinter m N) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.range G.linMap)

/-- Combined `[Q | L]` feature-space rank `rank([Q | L])`. -/
noncomputable def QuadPrinter.featureRank {m N : ℕ} (G : QuadPrinter m N) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.range G.featureMap)

/-- The combined feature rank never exceeds `D2 m = m.choose 2 + m`. -/
theorem QuadPrinter.featureRank_le_D2 {m N : ℕ} (G : QuadPrinter m N) :
    G.featureRank ≤ D2 m := by
  unfold QuadPrinter.featureRank D2
  calc Module.finrank (ZMod 2) (LinearMap.range G.featureMap)
      ≤ Module.finrank (ZMod 2) ((upperPairs m → ZMod 2) × (Fin m → ZMod 2)) :=
        Submodule.finrank_le _
    _ = Module.finrank (ZMod 2) (upperPairs m → ZMod 2) +
        Module.finrank (ZMod 2) (Fin m → ZMod 2) :=
        Module.finrank_prod
    _ = Fintype.card (upperPairs m) + Fintype.card (Fin m) := by
        simp
    _ = m.choose 2 + m := by
        rw [Fintype.card_coe, card_upperPairs, Fintype.card_fin]

/-- Sharper rank bound: `rank([Q | L]) ≤ rank(Q) + rank(L)`. -/
theorem QuadPrinter.featureRank_le_quadRank_add_linRank {m N : ℕ} (G : QuadPrinter m N) :
    G.featureRank ≤ G.quadRank + G.linRank := by
  unfold QuadPrinter.featureRank QuadPrinter.quadRank QuadPrinter.linRank
  have hle : LinearMap.range G.featureMap ≤
      (LinearMap.range G.quadMap).prod (LinearMap.range G.linMap) := by
    rintro ⟨q, l⟩ ⟨v, hv⟩
    have hq : G.quadMap v = q := congrArg Prod.fst hv
    have hl : G.linMap v = l := congrArg Prod.snd hv
    exact ⟨⟨v, hq⟩, ⟨v, hl⟩⟩
  let eProd :
      ↥((LinearMap.range G.quadMap).prod (LinearMap.range G.linMap)) ≃ₗ[ZMod 2]
        (LinearMap.range G.quadMap × LinearMap.range G.linMap) :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  calc Module.finrank (ZMod 2) (LinearMap.range G.featureMap)
      ≤ Module.finrank (ZMod 2) ((LinearMap.range G.quadMap).prod (LinearMap.range G.linMap)) :=
        Submodule.finrank_mono hle
    _ = Module.finrank (ZMod 2) (LinearMap.range G.quadMap × LinearMap.range G.linMap) :=
        eProd.finrank_eq
    _ = Module.finrank (ZMod 2) (LinearMap.range G.quadMap) +
        Module.finrank (ZMod 2) (LinearMap.range G.linMap) :=
        Module.finrank_prod

/-- Constructive single-pin flip: given ANY nonzero kernel vector `v ≠ 0` with `G.featureMap v = 0`,
flipping a single pin `i₀` where `v i₀ = 1` away from `G.constBit` constructs an explicit
avoiding poster `y` together with `BeamNullCert G y`. -/
def beamNull_witness_of_ker {m N : ℕ} (G : QuadPrinter m N)
    (v : Fin N → ZMod 2) (i₀ : Fin N) (hi₀ : v i₀ = 1) (hker : G.featureMap v = 0) :
    Σ y : Fin N → ZMod 2, BeamNullCert G y := by
  let y : Fin N → ZMod 2 := fun i => if i = i₀ then G.constBit i₀ + 1 else G.constBit i
  refine ⟨y, ⟨v, ?_, ?_, ?_⟩⟩
  · intro a b hab
    have hq := congrArg Prod.fst hker
    exact congrFun hq ⟨(a, b), (mem_upperPairs _).mpr hab⟩
  · intro a
    have hl := congrArg Prod.snd hker
    exact congrFun hl a
  · have hsum : (∑ i : Fin N, v i * (G.constBit i + y i)) =
        ∑ i : Fin N, if i = i₀ then (1 : ZMod 2) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = i₀
      · subst hi
        simp [y, hi₀, ← add_assoc, f2_add_self]
      · simp [y, hi, f2_add_self]
    rw [hsum]
    simp

/-- **Exact Linear-Algebra Existence Guarantee (`beamNull_exists_of_dim_gt`):**
Whenever `G.featureRank < N`, there exists a nonzero crosstalk-canceling beam vector and an
output poster `y` certified by `BeamNullCert G y` (hence `G.Avoids y`). -/
theorem beamNull_exists_of_dim_gt {m N : ℕ} (G : QuadPrinter m N)
    (hdim : G.featureRank < N) :
    ∃ y : Fin N → ZMod 2, Nonempty (BeamNullCert G y) ∧ G.Avoids y := by
  have hrn := LinearMap.finrank_range_add_finrank_ker G.featureMap
  have hdom : Module.finrank (ZMod 2) (Fin N → ZMod 2) = N := by
    simp
  rw [hdom] at hrn
  have hkerPos : 0 < Module.finrank (ZMod 2) (LinearMap.ker G.featureMap) := by
    unfold QuadPrinter.featureRank at hdim
    omega
  have hneBot : LinearMap.ker G.featureMap ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hkerPos
    omega
  obtain ⟨v, hvMem, hvNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hneBot
  have hex : ∃ i₀ : Fin N, v i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hvNe (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hi₀1 : v i₀ = 1 := (f2_ne_zero_iff (v i₀)).mp hi₀
  let wit := beamNull_witness_of_ker G v i₀ hi₀1 (LinearMap.mem_ker.mp hvMem)
  exact ⟨wit.1, ⟨wit.2⟩, beamNullCert_sound wit.2⟩

/-- Sharper existence corollary: `quadRank G + linRank G < N` guarantees a `BeamNullCert`. -/
theorem beamNull_exists_of_quadRank_add_linRank_lt {m N : ℕ} (G : QuadPrinter m N)
    (hdim : G.quadRank + G.linRank < N) :
    ∃ y : Fin N → ZMod 2, Nonempty (BeamNullCert G y) ∧ G.Avoids y :=
  beamNull_exists_of_dim_gt G (lt_of_le_of_lt G.featureRank_le_quadRank_add_linRank hdim)

/-- **Naive Linearization Ceiling (`quadPrinter_beamNull_always_avoids`):**
Every worst-case `QuadPrinter m N` with `D2 m < N` (`m.choose 2 + m < N`) has an output poster
certified by `BeamNullCert`. -/
theorem quadPrinter_beamNull_always_avoids {m N : ℕ} (G : QuadPrinter m N)
    (hN : D2 m < N) :
    ∃ y : Fin N → ZMod 2, Nonempty (BeamNullCert G y) ∧ G.Avoids y :=
  beamNull_exists_of_dim_gt G (lt_of_le_of_lt G.featureRank_le_D2 hN)

/-! ## Section 3 — Recursive `SplitBranchTree` Refutation Verifier -/

/-- Self-verifying recursive `SplitBranch` refutation tree for `(G, y)`:
* `leaf cert`: direct `BeamNullCert G y` contradiction (`0 = 1`);
* `branch h left right`: splits on hub dial `x h ∈ {0, 1}` against the SAME global output `y`. -/
inductive SplitBranchTree {m N : ℕ} : QuadPrinter m N → (Fin N → ZMod 2) → Type where
  | leaf {G : QuadPrinter m N} {y : Fin N → ZMod 2} (cert : BeamNullCert G y) :
      SplitBranchTree G y
  | branch {G : QuadPrinter m N} {y : Fin N → ZMod 2} (h : Fin m)
      (left : SplitBranchTree (G.subst h 0) y)
      (right : SplitBranchTree (G.subst h 1) y) :
      SplitBranchTree G y

/-- Maximum split depth of a `SplitBranchTree`. -/
def SplitBranchTree.depth {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2} :
    SplitBranchTree G y → ℕ
  | .leaf _ => 0
  | .branch _ l r => 1 + max l.depth r.depth

/-- Total number of certified leaves in a `SplitBranchTree`. -/
def SplitBranchTree.leaves {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2} :
    SplitBranchTree G y → ℕ
  | .leaf _ => 1
  | .branch _ l r => l.leaves + r.leaves

/-- **Soundness of `SplitBranchTree` (`splitBranchTree_sound` — "A Verified Split-Branch Receipt
Tree Never Lies Across All `2 ^ m` Dials!"):**
Any `SplitBranchTree G y` proves `G.Avoids y`. -/
theorem splitBranchTree_sound {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    (tree : SplitBranchTree G y) :
    G.Avoids y := by
  induction tree with
  | leaf cert =>
    exact beamNullCert_sound cert
  | branch h left right ihL ihR =>
    intro x hx
    rcases f2_eq_zero_or_one (x h) with h0 | h1
    · apply ihL x
      rw [QuadPrinter.eval_subst _ h 0 x h0]
      exact hx
    · apply ihR x
      rw [QuadPrinter.eval_subst _ h 1 x h1]
      exact hx

/-- Single-pin unit-forcing certificate (`LeafStep::UnitForce` in `beam_eraser.rs`):
pin `pin` has zero quadratic terms and single linear variable `h`, uniquely forcing `x h = val`
when matching `y pin`. -/
structure UnitForceCert {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2)
    (h : Fin m) (val : ZMod 2) where
  pin : Fin N
  hQuad : ∀ a b : Fin m, a < b → G.quad pin a b = 0
  hLin : ∀ a : Fin m, G.lin pin a = if a = h then 1 else 0
  hForce : G.constBit pin + val = y pin

/-- Every `UnitForceCert` compiles directly into a `SplitBranchTree.branch h` whose forbidden
side is immediately refuted by a 1-pin `BeamNullCert`! -/
def SplitBranchTree.unitForce {m N : ℕ} {G : QuadPrinter m N} {y : Fin N → ZMod 2}
    {h : Fin m} {val : ZMod 2}
    (u : UnitForceCert G y h val)
    (cont : SplitBranchTree (G.subst h val) y) :
    SplitBranchTree G y := by
  have hRefuteOpp : BeamNullCert (G.subst h (val + 1)) y := by
    refine ⟨fun i => if i = u.pin then 1 else 0, ?_, ?_, ?_⟩
    · intro a b hab
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      unfold QuadPrinter.subst
      dsimp only
      split_ifs
      · rfl
      · exact u.hQuad a b hab
    · intro a
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      unfold QuadPrinter.subst
      dsimp only
      split_ifs with heq hlt
      · rfl
      · rw [u.hLin a, u.hQuad h a hlt]
        simp [heq]
      · have hgt : a < h := lt_of_le_of_ne (not_lt.mp hlt) heq
        rw [u.hLin a, u.hQuad a h hgt]
        simp [heq]
    · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      unfold QuadPrinter.subst
      dsimp only
      calc G.constBit u.pin + G.lin u.pin h * (val + 1) + y u.pin
          = G.constBit u.pin + 1 * (val + 1) + (G.constBit u.pin + val) := by
            rw [u.hLin h, ← u.hForce]
            simp
        _ = (G.constBit u.pin + G.constBit u.pin) + (val + val) + 1 := by ring
        _ = 1 := by simp [f2_add_self]
  match hval : val.val with
  | 0 =>
    have hv0 : val = 0 := ZMod.val_injective 2 hval
    subst hv0
    exact .branch h cont (.leaf (by simpa using hRefuteOpp))
  | 1 =>
    have hv1 : val = 1 := ZMod.val_injective 2 hval
    subst hv1
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    exact .branch h (.leaf (by simpa [h11] using hRefuteOpp)) cont
  | _ + 2 => exact False.elim (by have := val.val_lt; omega)

/-! ## Section 4 — Serialized Bit-Freezing Halving (`#SAT → Avoid` in `m + 1` Steps) & Affine Counting -/

/-- State at step `t` of the deterministic serialized minority bit-freezing algorithm:
returns `(aliveSet, chosenPrefix)` where at each coordinate `t < N`, `b` is chosen to minimize
`|{x ∈ S | G x t = b}|`. -/
def serializedMinorityState {m N : ℕ} (G : Bits m → Bits N) :
    (t : ℕ) → Finset (Bits m) × (Fin t → Bool)
  | 0 => (Finset.univ, Fin.elim0)
  | t + 1 =>
    let prev := serializedMinorityState G t
    let S := prev.1
    let yPrev := prev.2
    if ht : t < N then
      let S0 := S.filter fun x => G x ⟨t, ht⟩ = false
      let S1 := S.filter fun x => G x ⟨t, ht⟩ = true
      let b : Bool := decide (S1.card < S0.card)
      let Snext := if b then S1 else S0
      (Snext, Fin.snoc yPrev b)
    else
      (S, Fin.snoc yPrev false)

/-- Surviving dial set after `t` serialized minority bit-freezing steps. -/
def serializedAliveSet {m N : ℕ} (G : Bits m → Bits N) (t : ℕ) : Finset (Bits m) :=
  (serializedMinorityState G t).1

/-- Full `N`-bit avoiding output constructed by serialized minority bit-freezing. -/
def serializedMinorityAvoid {m N : ℕ} (G : Bits m → Bits N) : Bits N :=
  fun i => (serializedMinorityState G N).2 i

/-- **Step-by-Step Exact Halving (`serializedMinorityAvoid_halves`):**
For every step `t < N`, the surviving dial set shrinks by at least a factor of `2`:
`|S_{t+1}| ≤ |S_t| / 2`. -/
theorem serializedMinorityAvoid_halves {m N : ℕ} (G : Bits m → Bits N) {t : ℕ} (ht : t < N) :
    (serializedAliveSet G (t + 1)).card ≤ (serializedAliveSet G t).card / 2 := by
  unfold serializedAliveSet
  conv_lhs => unfold serializedMinorityState
  dsimp only
  simp only [ht, ↓reduceDIte]
  set S := (serializedMinorityState G t).1
  set S0 := S.filter fun x => G x ⟨t, ht⟩ = false
  set S1 := S.filter fun x => G x ⟨t, ht⟩ = true
  have hpart : S0.card + S1.card = S.card := by
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro x h0 h1
      simp only [S0, S1, Finset.mem_filter] at h0 h1
      rw [h0.2] at h1
      exact Bool.noConfusion h1.2
    have hunion : S0 ∪ S1 = S := by
      ext x
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        cases hb : G x ⟨t, ht⟩
        · exact Or.inl ⟨hx, rfl⟩
        · exact Or.inr ⟨hx, rfl⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  by_cases hlt : S1.card < S0.card
  · simp only [hlt, decide_true, ↓reduceIte]
    omega
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    omega

/-- **Inductive Exponential Decay (`serializedMinorityAvoid_card_le`):**
After `t ≤ N` steps, at most `2 ^ m / 2 ^ t` dials survive. -/
theorem serializedMinorityAvoid_card_le {m N : ℕ} (G : Bits m → Bits N) :
    ∀ t : ℕ, t ≤ N → (serializedAliveSet G t).card ≤ 2 ^ m / 2 ^ t
  | 0, _ => by
    simp [serializedAliveSet, serializedMinorityState, Fintype.card_bool, Fintype.card_fin]
  | t + 1, ht => by
    have hprev := serializedMinorityAvoid_card_le G t (by omega)
    have hstep := serializedMinorityAvoid_halves G (by omega : t < N)
    calc (serializedAliveSet G (t + 1)).card
        ≤ (serializedAliveSet G t).card / 2 := hstep
      _ ≤ (2 ^ m / 2 ^ t) / 2 := Nat.div_le_div_right hprev
      _ = 2 ^ m / (2 ^ t * 2) := Nat.div_div_eq_div_mul _ _ _
      _ = 2 ^ m / 2 ^ (t + 1) := by rw [pow_succ]

private theorem serializedMinorityState_prefix {m N : ℕ} (G : Bits m → Bits N) :
    ∀ {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (j : Fin t₁),
      (serializedMinorityState G t₂).2 (Fin.castLE h j) = (serializedMinorityState G t₁).2 j
  | t₁, 0, h, j => by
    have ht1 : t₁ = 0 := by omega
    subst ht1
    exact Fin.elim0 j
  | t₁, t₂ + 1, h, j => by
    by_cases heq : t₁ = t₂ + 1
    · subst heq
      rfl
    · have hle : t₁ ≤ t₂ := by omega
      have hcast : Fin.castLE h j = (Fin.castLE hle j).castSucc := by
        ext; rfl
      rw [hcast]
      conv_lhs => unfold serializedMinorityState
      dsimp only
      by_cases ht2 : t₂ < N
      · simp only [ht2, ↓reduceDIte]
        rw [Fin.snoc_castSucc]
        exact serializedMinorityState_prefix G hle j
      · simp only [ht2, ↓reduceDIte]
        rw [Fin.snoc_castSucc]
        exact serializedMinorityState_prefix G hle j

/-- Exact characterization of surviving dials at step `t ≤ N`. -/
theorem mem_serializedAliveSet {m N : ℕ} (G : Bits m → Bits N) :
    ∀ (t : ℕ) (ht : t ≤ N) (x : Bits m),
      x ∈ serializedAliveSet G t ↔
        ∀ j : Fin t, G x ⟨j.val, by omega⟩ = serializedMinorityAvoid G ⟨j.val, by omega⟩
  | 0, _, x => by
    simp [serializedAliveSet, serializedMinorityState]
  | t + 1, ht, x => by
    have htlt : t < N := by omega
    have hprev := mem_serializedAliveSet G t (by omega) x
    unfold serializedAliveSet
    conv_lhs => unfold serializedMinorityState
    dsimp only
    simp only [htlt, ↓reduceDIte]
    set S := (serializedMinorityState G t).1
    set S0 := S.filter fun z => G z ⟨t, htlt⟩ = false
    set S1 := S.filter fun z => G z ⟨t, htlt⟩ = true
    set b : Bool := decide (S1.card < S0.card)
    have hbit : serializedMinorityAvoid G ⟨t, htlt⟩ = b := by
      unfold serializedMinorityAvoid
      have hpref := serializedMinorityState_prefix G ht (Fin.last t)
      have hidx : Fin.castLE ht (Fin.last t) = ⟨t, htlt⟩ := by ext; rfl
      rw [← hidx, hpref]
      conv_lhs => unfold serializedMinorityState
      dsimp only
      simp only [htlt, ↓reduceDIte]
      rw [Fin.snoc_last]
    have hmemStep : x ∈ (if b then S1 else S0) ↔ x ∈ S ∧ G x ⟨t, htlt⟩ = b := by
      cases hb : b
      · simp [S0]
      · simp [S1]
    rw [hmemStep, show (x ∈ S) ↔ x ∈ serializedAliveSet G t from Iff.rfl, hprev, ← hbit]
    constructor
    · rintro ⟨hall, hlast⟩ j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · exact hlast
      · exact hall k
    · intro hall
      exact ⟨fun k => hall k.castSucc, hall (Fin.last t)⟩

/-- **Guaranteed Stall at Step `m + 1` (`serializedMinorityAvoid_stalls_at_m_add_one`):**
Whenever `m < N`, the surviving dial set is completely empty by step `t = m + 1`! -/
theorem serializedMinorityAvoid_stalls_at_m_add_one {m N : ℕ} (G : Bits m → Bits N) (h : m < N) :
    (serializedAliveSet G (m + 1)).card = 0 ∧ serializedAliveSet G (m + 1) = ∅ := by
  have hle := serializedMinorityAvoid_card_le G (m + 1) h
  have hlt : 2 ^ m < 2 ^ (m + 1) := by
    rw [pow_succ']
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    omega
  have hdiv : 2 ^ m / 2 ^ (m + 1) = 0 := Nat.div_eq_of_lt hlt
  rw [hdiv] at hle
  have hcard0 : (serializedAliveSet G (m + 1)).card = 0 := Nat.le_zero.mp hle
  exact ⟨hcard0, Finset.card_eq_zero.mp hcard0⟩

/-- **Deterministic Range Avoidance in `m + 1` Steps (`serializedMinorityAvoid_avoids`):**
For ANY stretching function `G : Bits m → Bits N` (`m < N`), `serializedMinorityAvoid G` avoids
every single one of the `2 ^ m` inputs. -/
theorem serializedMinorityAvoid_avoids {m N : ℕ} (G : Bits m → Bits N) (h : m < N) :
    ∀ x : Bits m, G x ≠ serializedMinorityAvoid G := by
  intro x hx
  have hempty := (serializedMinorityAvoid_stalls_at_m_add_one G h).2
  have hmem : x ∈ serializedAliveSet G (m + 1) := by
    rw [mem_serializedAliveSet G (m + 1) h x]
    intro j
    exact congrFun hx ⟨j.val, by omega⟩
  rw [hempty] at hmem
  exact Finset.notMem_empty x hmem

/-- Direct `Cslib` `BoolCircuit` corollary: for any `C : BoolCircuit m N` with `m < N`,
`serializedMinorityAvoid (evalBool C)` satisfies `AvoidsRange C`. -/
theorem serializedMinorityAvoid_circuit_avoidsRange {m N : ℕ} (C : BoolCircuit m N) (h : m < N) :
    AvoidsRange C (serializedMinorityAvoid (evalBool C)) :=
  serializedMinorityAvoid_avoids (evalBool C) h

/-- Exact `𝔽₂ = ZMod 2` lifting of `serializedMinorityAvoid`: any stretching map
`Φ : (Fin m → ZMod 2) → (Fin N → ZMod 2)` with `m < N` avoids an explicit vector `z*`. -/
def serializedMinorityAvoidF2 {m N : ℕ} (Φ : (Fin m → ZMod 2) → (Fin N → ZMod 2)) :
    Fin N → ZMod 2 :=
  fun i => boolToF2 (serializedMinorityAvoid
    (fun x : Bits m => fun j : Fin N => f2ToBool (Φ (fun a => boolToF2 (x a)) j)) i)

theorem serializedMinorityAvoid_f2 {m N : ℕ}
    (Φ : (Fin m → ZMod 2) → (Fin N → ZMod 2)) (h : m < N) :
    ∀ x : Fin m → ZMod 2, Φ x ≠ serializedMinorityAvoidF2 Φ := by
  intro x hx
  let G : Bits m → Bits N := fun xb j => f2ToBool (Φ (fun a => boolToF2 (xb a)) j)
  apply serializedMinorityAvoid_avoids G h (fun a => f2ToBool (x a))
  funext j
  have hrec : (fun a => boolToF2 (f2ToBool (x a))) = x := by
    funext a; exact boolToF2_f2ToBool (x a)
  dsimp only [G]
  rw [hrec, hx]
  unfold serializedMinorityAvoidF2
  exact f2ToBool_boolToF2 _

/-- Single-bit equality gadget `evalBool C x i = b` as a `Cslib` `BoolCircuit m 1`. -/
def bitEqCircuit {m N : ℕ} (C : BoolCircuit m N) (i : Fin N) (b : Bool) : BoolCircuit m 1 :=
  let proj : BoolCircuit m 1 := C.comapOutputs fun _ => i
  if b then proj else notCircuit proj

@[simp] theorem eval_bitEqCircuit {m N : ℕ} (C : BoolCircuit m N) (i : Fin N) (b : Bool)
    (x : Bits m) :
    evalBool1 (bitEqCircuit C i b) x = decide (evalBool C x i = b) := by
  unfold bitEqCircuit
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, eval_notCircuit]
    change (!(evalBool C x i)) = decide (evalBool C x i = false)
    cases evalBool C x i <;> rfl
  · simp only [↓reduceIte]
    change evalBool C x i = decide (evalBool C x i = true)
    cases evalBool C x i <;> rfl

/-- Prefix-agreement circuit `BoolCircuit m 1` accepting iff `evalBool C x j = y j` for all
`j < t` (`t ≤ N`). -/
def prefixMatchCircuit {m N : ℕ} (C : BoolCircuit m N) (y : Bits N) :
    (t : ℕ) → t ≤ N → BoolCircuit m 1
  | 0, _ => constCircuit true
  | t + 1, ht =>
    andCircuit (prefixMatchCircuit C y t (by omega))
      (bitEqCircuit C ⟨t, by omega⟩ (y ⟨t, by omega⟩))

theorem eval_prefixMatchCircuit {m N : ℕ} (C : BoolCircuit m N) (y : Bits N) :
    ∀ (t : ℕ) (ht : t ≤ N) (x : Bits m),
      evalBool1 (prefixMatchCircuit C y t ht) x = true ↔
        ∀ j : Fin t, evalBool C x ⟨j.val, by omega⟩ = y ⟨j.val, by omega⟩
  | 0, _, x => by
    simp [prefixMatchCircuit]
  | t + 1, ht, x => by
    simp only [prefixMatchCircuit, eval_andCircuit, Bool.and_eq_true,
      eval_prefixMatchCircuit C y t (by omega) x, eval_bitEqCircuit, decide_eq_true_eq]
    constructor
    · rintro ⟨hprev, hlast⟩ j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · exact hlast
      · exact hprev k
    · intro hall
      exact ⟨fun k => hall k.castSucc, hall (Fin.last t)⟩

/-- **Exact `#SAT` Bridge (`serializedMinorityAvoid_counts_match_sharpSAT`):**
At every step `t < N`, the surviving counts for `b ∈ {false, true}` in `serializedMinorityAvoid`
equal `WilliamsAlgorithmicFloor.sharpSAT` of the prefix-conjunction circuit! -/
theorem serializedMinorityAvoid_counts_match_sharpSAT {m N : ℕ} (C : BoolCircuit m N)
    {t : ℕ} (ht : t < N) (b : Bool) :
    ((serializedAliveSet (evalBool C) t).filter fun x => evalBool C x ⟨t, ht⟩ = b).card =
      sharpSAT (andCircuit
        (prefixMatchCircuit C (serializedMinorityAvoid (evalBool C)) t (le_of_lt ht))
        (bitEqCircuit C ⟨t, ht⟩ b)) := by
  unfold sharpSAT
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_serializedAliveSet (evalBool C) t
    (le_of_lt ht) x, eval_andCircuit, Bool.and_eq_true, eval_prefixMatchCircuit, eval_bitEqCircuit,
    decide_eq_true_eq]

/-- **Exact Affine Preimage Cardinality over `𝔽₂` (`card_affine_preimage_f2`):**
For ANY linear map `L : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)` and target `b`, the number
of solutions to `L x = b` is `0` when `b ∉ range L`, and `2 ^ (k - finrank (range L))` when
`b ∈ range L`. This proves why Stage 2 of `SplitBranch_Halve` tracks exact conditional-expectation
counts across `2 ^ s` branches in polynomial time without enumerating `2 ^ m` dials. -/
theorem card_affine_preimage_f2 {k r : ℕ}
    (L : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)) (b : Fin r → ZMod 2) :
    (b ∉ LinearMap.range L → (Finset.univ.filter fun x => L x = b).card = 0) ∧
    (b ∈ LinearMap.range L →
      (Finset.univ.filter fun x => L x = b).card =
        2 ^ (k - Module.finrank (ZMod 2) (LinearMap.range L))) := by
  classical
  constructor
  · intro hnot
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hnot ⟨x, hx⟩
  · rintro ⟨x₀, hx₀⟩
    have hbij : (Finset.univ.filter fun x => L x = b).card =
        Fintype.card (LinearMap.ker L) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun x _ => ⟨x - x₀, ?_⟩) ?_ ?_ ?_
      · rw [LinearMap.mem_ker, map_sub, hx₀]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
        rename_i hx
        rw [hx, sub_self]
      · intro x _
        exact Finset.mem_univ _
      · intro x₁ _ x₂ _ hEq
        have hsub : x₁ - x₀ = x₂ - x₀ := congrArg Subtype.val hEq
        exact sub_left_inj.mp hsub
      · intro u _
        refine ⟨u.1 + x₀, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_add,
            LinearMap.mem_ker.mp u.2, zero_add, hx₀]
        · ext; simp
    have hcardKer : Fintype.card (LinearMap.ker L) =
        2 ^ Module.finrank (ZMod 2) (LinearMap.ker L) := by
      have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L)
      simpa [ZMod.card, Nat.card_eq_fintype_card] using h
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank (ZMod 2) (Fin k → ZMod 2) = k := by
      simp
    rw [hdom] at hrn
    have hkerEq : Module.finrank (ZMod 2) (LinearMap.ker L) =
        k - Module.finrank (ZMod 2) (LinearMap.range L) := by omega
    rw [hbij, hcardKer, hkerEq]

/-! ## Section 5 — Worst-Case Barrier-Shaving Theorem (`N > D₂(m - s) + s`) & Concrete Witnesses -/

/-- Extract a maximal linearly independent subset `P ⊆ S` whose image spans `f '' S`. -/
private theorem exists_max_linIndep_subset {ι V : Type*} [DecidableEq ι]
    [AddCommGroup V] [Module (ZMod 2) V] (f : ι → V) (S : Finset ι) :
    ∃ P : Finset ι, P ⊆ S ∧
      LinearIndependent (ZMod 2) (fun p : P => f p.1) ∧
      ∀ i ∈ S, f i ∈ Submodule.span (ZMod 2) (f '' (P : Set ι)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∅, Finset.Subset.refl _, ?_, by simp⟩
    exact linearIndependent_empty_type
  | @insert a s ha ih =>
    obtain ⟨P, hPs, hInd, hSpan⟩ := ih
    by_cases hmem : f a ∈ Submodule.span (ZMod 2) (f '' (P : Set ι))
    · refine ⟨P, hPs.trans (Finset.subset_insert a s), hInd, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hmem
      · exact hSpan i his
    · refine ⟨insert a P, Finset.insert_subset_insert a hPs, ?_, ?_⟩
      · rw [linearIndependent_iff']
        intro t c hsum p hp
        let u : Finset ι := t.map ⟨Subtype.val, Subtype.val_injective⟩
        let c' : ι → ZMod 2 := fun i => if hi : i ∈ insert a P then c ⟨i, hi⟩ else 0
        have huSub : u ⊆ insert a P := by
          intro i hi
          rcases Finset.mem_map.mp hi with ⟨q, _, rfl⟩
          exact q.2
        have hsum_u : ∑ i ∈ u, c' i • f i = 0 := by
          rw [← hsum]
          unfold u
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun q _ => ?_
          simp only [Function.Embedding.coeFn_mk, c', q.2, ↓reduceDIte]
        have hca0 : a ∈ u → c' a = 0 := by
          intro hau
          by_contra hcaNe
          have hca1 : c' a = 1 := (f2_ne_zero_iff (c' a)).mp hcaNe
          have hsplit := Finset.add_sum_erase u (fun i => c' i • f i) hau
          rw [hsum_u, hca1, one_smul] at hsplit
          have h2 : ∀ z : V, z + z = 0 := fun z => by
            have h1 := add_smul (1 : ZMod 2) 1 z
            rw [one_smul, show (1 : ZMod 2) + 1 = 0 by decide, zero_smul] at h1
            exact h1.symm
          have hfa : f a = ∑ i ∈ u.erase a, c' i • f i := by
            have hadd := congrArg (fun z => z + ∑ i ∈ u.erase a, c' i • f i) hsplit
            rw [add_assoc, h2, add_zero, zero_add] at hadd
            exact hadd
          apply hmem
          rw [hfa]
          refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
          have hiNe : i ≠ a := (Finset.mem_erase.mp hi).1
          have hiP : i ∈ P := by
            rcases Finset.mem_insert.mp (huSub (Finset.mem_of_mem_erase hi)) with rfl | hiP
            · exact (hiNe rfl).elim
            · exact hiP
          exact Submodule.subset_span ⟨i, hiP, rfl⟩
        have hpu : p.1 ∈ u := Finset.mem_map.mpr ⟨p, hp, rfl⟩
        have hcpEq : c p = c' p.1 := by simp only [c', p.2, ↓reduceDIte]
        rw [hcpEq]
        by_cases hpa : p.1 = a
        · rw [hpa]
          exact hca0 (hpa ▸ hpu)
        · have hpP : p.1 ∈ P := by
            rcases Finset.mem_insert.mp p.2 with h1 | h2
            · exact (hpa h1).elim
            · exact h2
          have hsum_erase : ∑ i ∈ u.erase a, c' i • f i = 0 := by
            by_cases hau : a ∈ u
            · have hsplit := Finset.add_sum_erase u (fun i => c' i • f i) hau
              rw [hca0 hau, zero_smul, zero_add] at hsplit
              exact hsplit.trans hsum_u
            · rw [Finset.erase_eq_of_notMem hau]
              exact hsum_u
          let tP : Finset P := (u.erase a).subtype (· ∈ P)
          have hsumP : ∑ q ∈ tP, c' q.1 • f q.1 = 0 := by
            rw [← hsum_erase]
            refine Finset.sum_bij (fun (q : P) _ => q.1) ?_ ?_ ?_ ?_
            · intro q hq
              exact (Finset.mem_subtype.mp hq)
            · intro q₁ _ q₂ _ hEq
              exact Subtype.ext hEq
            · intro i hi
              have hiNe : i ≠ a := (Finset.mem_erase.mp hi).1
              have hiP : i ∈ P := by
                rcases Finset.mem_insert.mp (huSub (Finset.mem_of_mem_erase hi)) with rfl | hiP
                · exact (hiNe rfl).elim
                · exact hiP
              exact ⟨⟨i, hiP⟩, Finset.mem_subtype.mpr hi, rfl⟩
            · intro _ _; rfl
          have hpMem : (⟨p.1, hpP⟩ : P) ∈ tP := by
            simp only [tP, Finset.mem_subtype, Finset.mem_erase]
            exact ⟨hpa, hpu⟩
          exact (linearIndependent_iff'.mp hInd) tP (fun q => c' q.1) hsumP ⟨p.1, hpP⟩ hpMem
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact Submodule.subset_span ⟨i, Finset.mem_insert_self i P, rfl⟩
        · exact Submodule.span_mono
            (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert a P))) (hSpan i his)

/-- Dual separating functional over `𝔽₂`: if `b ∉ LinearMap.range L`, there exists
`w : Fin k → ZMod 2` annihilating `range L` with `⟨w, b⟩ = 1`. -/
private theorem exists_dual_separating_of_not_mem_range {m k : ℕ}
    (L : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2))
    (b : Fin k → ZMod 2) (hb : b ∉ LinearMap.range L) :
    ∃ w : Fin k → ZMod 2,
      (∀ x : Fin m → ZMod 2, ∑ j : Fin k, w j * L x j = 0) ∧
      (∑ j : Fin k, w j * b j = 1) := by
  let U := LinearMap.range L
  let q : (Fin k → ZMod 2) →ₗ[ZMod 2] ((Fin k → ZMod 2) ⧸ U) := U.mkQ
  have hqb : q b ≠ 0 := by
    intro h0
    exact hb ((Submodule.Quotient.mk_eq_zero U).mp h0)
  let ι : ZMod 2 →ₗ[ZMod 2] ((Fin k → ZMod 2) ⧸ U) :=
    LinearMap.toSpanSingleton (ZMod 2) _ (q b)
  have hkerι : LinearMap.ker ι = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    have hsmul : c • q b = 0 := LinearMap.mem_ker.mp hc
    exact (smul_eq_zero.mp hsmul).resolve_right hqb
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective ι hkerι
  let φ : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2 := π.comp q
  let w : Fin k → ZMod 2 := fun j => φ (Pi.single j 1)
  have hφ_eq : ∀ z : Fin k → ZMod 2, φ z = ∑ j : Fin k, w j * z j := by
    intro z
    have hz : z = ∑ j : Fin k, z j • Pi.single j (1 : ZMod 2) := by
      funext r
      simp [Pi.single_apply]
    conv_lhs => rw [hz]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨w, ?_, ?_⟩
  · intro x
    rw [← hφ_eq (L x)]
    change π (q (L x)) = 0
    have hq0 : q (L x) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr ⟨x, rfl⟩
    rw [hq0, map_zero]
  · rw [← hφ_eq b]
    have hcomp := LinearMap.congr_fun hπ 1
    simpa [φ, ι] using hcomp

/-- Assemble a complete binary `SplitBranchTree G y` of exact depth `hubs.length` and
`2 ^ hubs.length` leaves from a family of leaf `BeamNullCert`s over all hub assignments. -/
def buildSplitBranchTree {m N : ℕ} (G : QuadPrinter m N) (y : Fin N → ZMod 2) :
    (hubs : List (Fin m)) → hubs.Nodup →
    (∀ α : Fin m → ZMod 2, BeamNullCert (G.substList (hubs.map fun h => (h, α h))) y) →
    SplitBranchTree G y
  | [], _, hLeaf => .leaf (hLeaf fun _ => 0)
  | h :: rest, hNodup, hLeaf =>
    let hNotMem : h ∉ rest := (List.nodup_cons.mp hNodup).1
    let hRestNodup : rest.Nodup := (List.nodup_cons.mp hNodup).2
    let stepCert : ∀ (b : ZMod 2) (α : Fin m → ZMod 2),
        BeamNullCert ((G.subst h b).substList (rest.map fun u => (u, α u))) y := fun b α =>
      have hList : (h :: rest).map (fun u => (u, Function.update α h b u)) =
          (h, b) :: rest.map (fun u => (u, α u)) := by
        simp only [List.map_cons, Function.update_self, List.cons.injEq, true_and]
        refine List.map_congr_left fun u hu => ?_
        have hne : u ≠ h := fun heq => hNotMem (heq ▸ hu)
        simp [Function.update_of_ne hne]
      have hG : G.substList ((h :: rest).map fun u => (u, Function.update α h b u)) =
          (G.subst h b).substList (rest.map fun u => (u, α u)) := by
        rw [hList]
        rfl
      hG ▸ hLeaf (Function.update α h b)
    .branch h
      (buildSplitBranchTree (G.subst h 0) y rest hRestNodup (stepCert 0))
      (buildSplitBranchTree (G.subst h 1) y rest hRestNodup (stepCert 1))

theorem buildSplitBranchTree_depth {m N : ℕ} (y : Fin N → ZMod 2) :
    ∀ (hubs : List (Fin m)) (G : QuadPrinter m N) (hNodup : hubs.Nodup)
      (hLeaf : ∀ α : Fin m → ZMod 2, BeamNullCert (G.substList (hubs.map fun h => (h, α h))) y),
      (buildSplitBranchTree G y hubs hNodup hLeaf).depth = hubs.length
  | [], _, _, _ => rfl
  | h :: rest, G, hNodup, hLeaf => by
    unfold buildSplitBranchTree
    simp only [SplitBranchTree.depth, List.length_cons]
    rw [buildSplitBranchTree_depth y rest (G.subst h 0),
      buildSplitBranchTree_depth y rest (G.subst h 1)]
    omega

theorem buildSplitBranchTree_leaves {m N : ℕ} (y : Fin N → ZMod 2) :
    ∀ (hubs : List (Fin m)) (G : QuadPrinter m N) (hNodup : hubs.Nodup)
      (hLeaf : ∀ α : Fin m → ZMod 2, BeamNullCert (G.substList (hubs.map fun h => (h, α h))) y),
      (buildSplitBranchTree G y hubs hNodup hLeaf).leaves = 2 ^ hubs.length
  | [], _, _, _ => rfl
  | h :: rest, G, hNodup, hLeaf => by
    unfold buildSplitBranchTree
    simp only [SplitBranchTree.leaves, List.length_cons, pow_succ']
    rw [buildSplitBranchTree_leaves y rest (G.subst h 0),
      buildSplitBranchTree_leaves y rest (G.subst h 1)]
    omega

/-- **Exact Worst-Case Barrier-Shaving Theorem (`splitBranch_halve_breaks_D2_barrier`):**
For **EVERY** worst-case `QuadPrinter m N` and **ANY** duplicate-free list of `s` hub dials
`hubs`, whenever **`D2 (m - s) + s < N`** (strictly beating `D2 m = C(m, 2) + m` by
`s * (m - s) + C(s, 2)` pins!), the two-stage universal `Q_F`-nulling + serialized halving
construction produces a single global output poster `y` and a complete depth-`s`, `2 ^ s`-leaf
`SplitBranchTree G y` certifying `G.Avoids y` across all `2 ^ m` dials! -/
theorem splitBranch_halve_breaks_D2_barrier {m N s : ℕ}
    (G : QuadPrinter m N) (hubs : List (Fin m))
    (hLen : hubs.length = s) (hNodup : hubs.Nodup)
    (hN : D2 (m - s) + s < N) :
    ∃ (y : Fin N → ZMod 2),
      ∃ tree : SplitBranchTree G y,
        tree.depth = s ∧ tree.leaves = 2 ^ s ∧ G.Avoids y := by
  classical
  let H : Finset (Fin m) := hubs.toFinset
  let F : Finset (Fin m) := Hᶜ
  have hHcard : H.card = s := by
    rw [List.toFinset_card_of_nodup hNodup, hLen]
  have hs_le_m : s ≤ m := by
    rw [← hHcard]
    calc H.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ H
      _ = m := by simp
  have hFcard : F.card = m - s := by
    rw [Finset.card_compl, Fintype.card_fin, hHcard]
  -- Stage 1: Maximal linearly independent free-quadratic pivot set `P` of size `≤ C(m - s, 2)`.
  let qRow : Fin N → (upperPairsOn F → ZMod 2) := fun i p => G.quad i p.1.1 p.1.2
  obtain ⟨P, _, hPInd, hPSpan⟩ := exists_max_linIndep_subset qRow Finset.univ
  have hPcard : P.card ≤ (m - s).choose 2 := by
    have hle := hPInd.fintype_card_le_finrank
    have hfin : Module.finrank (ZMod 2) (upperPairsOn F → ZMod 2) = (m - s).choose 2 := by
      rw [Module.finrank_pi, Fintype.card_coe, card_upperPairsOn, hFcard]
    simpa [Fintype.card_coe, hfin] using hle
  let R : Finset (Fin N) := Pᶜ
  have hRcard_gt : m < R.card := by
    have hPR : P.card + R.card = N := by
      simp [R]
    unfold D2 at hN
    omega
  -- Construct universal `Q_F`-cancelled beam `v r` for every non-pivot pin `r ∈ R`.
  have hBeamEx : ∀ r : R, ∃ v : Fin N → ZMod 2,
      v r.1 = 1 ∧
      (∀ i : Fin N, i ≠ r.1 → i ∉ P → v i = 0) ∧
      (∀ a b : Fin m, a ∈ F → b ∈ F → a < b → ∑ i : Fin N, v i * G.quad i a b = 0) := by
    intro r
    have hrSpan : qRow r.1 ∈ Submodule.span (ZMod 2) (qRow '' (P : Set (Fin N))) :=
      hPSpan r.1 (Finset.mem_univ _)
    rw [Finsupp.mem_span_image_iff_linearCombination] at hrSpan
    obtain ⟨coeff, hcoeffSupp, hcoeffSum⟩ := hrSpan
    let v : Fin N → ZMod 2 := fun i =>
      if i = r.1 then 1 else if i ∈ P then coeff i else 0
    have hrNotP : r.1 ∉ P := Finset.mem_compl.mp r.2
    refine ⟨v, by simp [v], ?_, ?_⟩
    · intro i hir hiP
      simp [v, hir, hiP]
    · intro a b haF hbF hab
      let p : upperPairsOn F := ⟨(a, b), (mem_upperPairsOn _).mpr ⟨hab, haF, hbF⟩⟩
      have hcomb := congrFun hcoeffSum p
      rw [Finsupp.linearCombination_apply] at hcomb
      have hsumP : (∑ i ∈ P, coeff i * G.quad i a b) = G.quad r.1 a b := by
        have hsupp : coeff.support ⊆ P := fun i hi => hcoeffSupp hi
        rw [← Finset.sum_subset hsupp (fun i _ hi => by
          have : coeff i = 0 := Finsupp.notMem_support_iff.mp hi
          simp [this])]
        simpa [Finsupp.sum, qRow, p] using hcomb
      have hvSum : (∑ i : Fin N, v i * G.quad i a b) =
          G.quad r.1 a b + ∑ i ∈ P, coeff i * G.quad i a b := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r.1)]
        have hhead : v r.1 * G.quad r.1 a b = G.quad r.1 a b := by simp [v]
        rw [hhead]
        congr 1
        have hPsub : P ⊆ Finset.univ.erase r.1 := fun i hi =>
          Finset.mem_erase.mpr ⟨fun heq => hrNotP (heq ▸ hi), Finset.mem_univ i⟩
        rw [← Finset.sum_subset hPsub]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ r.1 := fun heq => hrNotP (heq ▸ hi)
          simp [v, hne, hi]
        · intro i hi hiP
          have hne : i ≠ r.1 := (Finset.mem_erase.mp hi).1
          simp [v, hne, hiP]
      rw [hvSum, hsumP, f2_add_self]
  choose v hv_self hv_supp hv_quad using hBeamEx
  -- Stage 2: Apply Serialized Minority Halving to the `|R| > m` universal `Q_F`-cancelled beams!
  have hRcardEq : Fintype.card R = R.card := Fintype.card_coe R
  let eFin : Fin R.card ≃ R := (Fintype.equivFinOfCardEq hRcardEq).symm
  let Φ : (Fin m → ZMod 2) → (Fin R.card → ZMod 2) :=
    fun x j => ∑ i : Fin N, v (eFin j) i * G.eval x i
  let zStar : Fin R.card → ZMod 2 := serializedMinorityAvoidF2 Φ
  have hzAvoid : ∀ x : Fin m → ZMod 2, Φ x ≠ zStar :=
    serializedMinorityAvoid_f2 Φ hRcard_gt
  let yStar : Fin N → ZMod 2 := fun i =>
    if hi : i ∈ R then zStar (eFin.symm ⟨i, hi⟩) else 0
  have hv_yStar : ∀ j : Fin R.card, ∑ i : Fin N, v (eFin j) i * yStar i = zStar j := by
    intro j
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (eFin j).1)]
    have hrest : ∑ i ∈ Finset.univ.erase (eFin j).1, v (eFin j) i * yStar i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : i ≠ (eFin j).1 := (Finset.mem_erase.mp hi).1
      by_cases hiP : i ∈ P
      · have hiR : i ∉ R := fun h => (Finset.mem_compl.mp h) hiP
        simp [yStar, hiR]
      · rw [hv_supp (eFin j) i hne hiP, zero_mul]
    rw [hrest, add_zero, hv_self (eFin j), one_mul]
    have hmem : (eFin j).1 ∈ R := (eFin j).2
    simp only [yStar, hmem, ↓reduceDIte]
    have hEq : (⟨(eFin j).1, hmem⟩ : R) = eFin j := by ext; rfl
    rw [hEq, Equiv.symm_apply_apply]
  -- For EVERY hub assignment `α`, prove existence of a `BeamNullCert` on `G_α` against `yStar`.
  have hLeafCertEx : ∀ α : Fin m → ZMod 2,
      Nonempty (BeamNullCert (G.substList (hubs.map fun h => (h, α h))) yStar) := by
    intro α
    let assign := hubs.map fun h => (h, α h)
    let Gα := G.substList assign
    have hmapFst : assign.map Prod.fst = hubs := by
      simp [assign, Function.comp_def]
    -- Every universal beam cancels ALL quadratic terms of `Gα`.
    have hQuadα : ∀ (j : Fin R.card) (a b : Fin m), a < b →
        ∑ i : Fin N, v (eFin j) i * Gα.quad i a b = 0 := by
      intro j a b hab
      by_cases hH : a ∈ H ∨ b ∈ H
      · refine Finset.sum_eq_zero fun i _ => ?_
        have hmem : a ∈ assign.map Prod.fst ∨ b ∈ assign.map Prod.fst := by
          rw [hmapFst]
          simpa [H] using hH
        rw [G.substList_quad assign i a b]
        simp only [hmem, ↓reduceIte, mul_zero]
      · have haF : a ∈ F := Finset.mem_compl.mpr fun ha => hH (Or.inl ha)
        have hbF : b ∈ F := Finset.mem_compl.mpr fun hb => hH (Or.inr hb)
        have hnot : ¬ (a ∈ assign.map Prod.fst ∨ b ∈ assign.map Prod.fst) := by
          rw [hmapFst]
          simpa [H] using hH
        calc (∑ i : Fin N, v (eFin j) i * Gα.quad i a b)
            = ∑ i : Fin N, v (eFin j) i * G.quad i a b := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [G.substList_quad assign i a b]
              simp only [hnot, ↓reduceIte]
          _ = 0 := hv_quad (eFin j) a b haF hbF hab
    -- Define branch affine part `(cα, Lα)`.
    let cα : Fin R.card → ZMod 2 := fun j => ∑ i : Fin N, v (eFin j) i * Gα.constBit i
    let Lα : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin R.card → ZMod 2) :=
      { toFun := fun x j => ∑ a : Fin m, (∑ i : Fin N, v (eFin j) i * Gα.lin i a) * x a
        map_add' := fun x₁ x₂ => by
          funext j
          simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          funext j
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring }
    have hNotRange : (zStar + cα) ∉ LinearMap.range Lα := by
      rintro ⟨x, hx⟩
      let x' : Fin m → ZMod 2 := fun a => if a ∈ H then α a else x a
      have hLαEq : Lα x' = Lα x := by
        funext j
        change (∑ a : Fin m, (∑ i : Fin N, v (eFin j) i * Gα.lin i a) * x' a) =
          ∑ a : Fin m, (∑ i : Fin N, v (eFin j) i * Gα.lin i a) * x a
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases haH : a ∈ H
        · have hmem : a ∈ assign.map Prod.fst := by
            rw [hmapFst]; exact List.mem_toFinset.mp haH
          have hlin0 : ∀ i : Fin N, Gα.lin i a = 0 := (G.substList_eliminates_var assign hmem).1
          simp [hlin0]
        · simp [x', haH]
      have hEvalEq : Gα.eval x' = G.eval x' := by
        refine G.eval_substList assign x' fun p hp => ?_
        rcases List.mem_map.mp hp with ⟨h, hh, rfl⟩
        have hhH : h ∈ H := List.mem_toFinset.mpr hh
        simp [x', hhH]
      apply hzAvoid x'
      funext j
      calc Φ x' j = ∑ i : Fin N, v (eFin j) i * G.eval x' i := rfl
        _ = ∑ i : Fin N, v (eFin j) i * Gα.eval x' i := by rw [hEvalEq]
        _ = cα j + Lα x' j +
            ∑ p ∈ upperPairs m, (∑ i : Fin N, v (eFin j) i * Gα.quad i p.1 p.2) * x' p.1 * x' p.2 :=
            beam_linear_comb_eval Gα (v (eFin j)) x'
        _ = cα j + Lα x' j + 0 := by
            congr 1
            exact Finset.sum_eq_zero fun p hp => by
              rw [hQuadα j p.1 p.2 ((mem_upperPairs p).mp hp), zero_mul, zero_mul]
        _ = cα j + (zStar j + cα j) := by
            rw [add_zero, hLαEq, hx]
            rfl
        _ = zStar j := by
            rw [add_comm (zStar j) (cα j), ← add_assoc, f2_add_self, zero_add]
    obtain ⟨w, hwAnn, hwOne⟩ := exists_dual_separating_of_not_mem_range Lα (zStar + cα) hNotRange
    let u : Fin N → ZMod 2 := fun i => ∑ j : Fin R.card, w j * v (eFin j) i
    refine ⟨⟨u, ?_, ?_, ?_⟩⟩
    · intro a b hab
      calc (∑ i : Fin N, u i * Gα.quad i a b)
          = ∑ i : Fin N, ∑ j : Fin R.card, w j * (v (eFin j) i * Gα.quad i a b) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [u, Finset.sum_mul, mul_assoc]
        _ = ∑ j : Fin R.card, w j * (∑ i : Fin N, v (eFin j) i * Gα.quad i a b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
        _ = 0 := Finset.sum_eq_zero fun j _ => by rw [hQuadα j a b hab, mul_zero]
    · intro a
      have hsingle := hwAnn (Pi.single a 1)
      have hLsingle : ∀ j : Fin R.card, Lα (Pi.single a 1) j = ∑ i : Fin N, v (eFin j) i * Gα.lin i a := by
        intro j
        change (∑ b : Fin m, (∑ i : Fin N, v (eFin j) i * Gα.lin i b) *
          (Pi.single a (1 : ZMod 2) : Fin m → ZMod 2) b) = _
        simp [Pi.single_apply]
      calc (∑ i : Fin N, u i * Gα.lin i a)
          = ∑ i : Fin N, ∑ j : Fin R.card, w j * (v (eFin j) i * Gα.lin i a) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [u, Finset.sum_mul, mul_assoc]
        _ = ∑ j : Fin R.card, w j * (∑ i : Fin N, v (eFin j) i * Gα.lin i a) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ j : Fin R.card, w j * Lα (Pi.single a 1) j := by
            refine Finset.sum_congr rfl fun j _ => by rw [hLsingle j]
        _ = 0 := hsingle
    · calc (∑ i : Fin N, u i * (Gα.constBit i + yStar i))
          = ∑ j : Fin R.card, w j *
              ((∑ i : Fin N, v (eFin j) i * Gα.constBit i) +
                (∑ i : Fin N, v (eFin j) i * yStar i)) := by
            have h1 : (∑ i : Fin N, u i * (Gα.constBit i + yStar i)) =
                ∑ i : Fin N, ∑ j : Fin R.card, w j * (v (eFin j) i * (Gα.constBit i + yStar i)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [u, Finset.sum_mul, mul_assoc]
            rw [h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            simp only [mul_add, Finset.sum_add_distrib]
        _ = ∑ j : Fin R.card, w j * (zStar j + cα j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hv_yStar j, add_comm]
        _ = 1 := hwOne
  let hLeafCert : ∀ α : Fin m → ZMod 2,
      BeamNullCert (G.substList (hubs.map fun h => (h, α h))) yStar :=
    fun α => Classical.choice (hLeafCertEx α)
  let tree := buildSplitBranchTree G yStar hubs hNodup hLeafCert
  refine ⟨yStar, tree, ?_, ?_, splitBranchTree_sound tree⟩
  · rw [buildSplitBranchTree_depth yStar hubs G, hLen]
  · rw [buildSplitBranchTree_leaves yStar hubs G, hLen]

/-- Finset-hub version of `splitBranch_halve_breaks_D2_barrier`: works for ANY hub set
`H : Finset (Fin m)` of cardinality `s` whenever `D2 (m - s) + s < N`. -/
theorem splitBranch_halve_breaks_D2_barrier_finset {m N s : ℕ}
    (G : QuadPrinter m N) (H : Finset (Fin m)) (hH : H.card = s)
    (hN : D2 (m - s) + s < N) :
    ∃ (y : Fin N → ZMod 2),
      ∃ tree : SplitBranchTree G y,
        tree.depth = s ∧ tree.leaves = 2 ^ s ∧ G.Avoids y :=
  splitBranch_halve_breaks_D2_barrier G H.toList
    (by rw [Finset.length_toList, hH]) (Finset.nodup_toList H) hN

/-- Existential hub-free form: for EVERY worst-case `QuadPrinter m N` and ANY `s ≤ m` with
`D2 (m - s) + s < N`, there exists a depth-`s`, `2 ^ s`-leaf `SplitBranchTree` certifying
`G.Avoids y`. -/
theorem splitBranch_halve_exists_of_D2_shaved {m N s : ℕ}
    (G : QuadPrinter m N) (hs : s ≤ m) (hN : D2 (m - s) + s < N) :
    ∃ (y : Fin N → ZMod 2),
      ∃ tree : SplitBranchTree G y,
        tree.depth = s ∧ tree.leaves = 2 ^ s ∧ G.Avoids y := by
  let H : Finset (Fin m) := Finset.univ.filter fun i : Fin m => i.val < s
  have hHcard : H.card = s := by
    have hbij : H.card = (Finset.univ : Finset (Fin s)).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ hEq
        exact Fin.ext (congrArg (Fin.val : Fin s → ℕ) hEq)
      · intro j _
        exact ⟨⟨j.val, by omega⟩, by simp [H, j.isLt], rfl⟩
    simpa using hbij
  exact splitBranch_halve_breaks_D2_barrier_finset G H hHcard hN

/-! ### Exact Pin-Saving Algebra, Concrete `m = 64` Instantiation & Asymptotic `Θ(m log m)` Shaving -/

/-- **Exact Barrier-Shaving Pin Identity (`D2_shaving_exact`):**
For every `s ≤ m`, splitting `s` hubs shaves off EXACTLY `s * (m - s) + s.choose 2` pins from
the naive quadratic linearization threshold `D2 m`. -/
theorem D2_shaving_exact {m s : ℕ} (hs : s ≤ m) :
    D2 m = (D2 (m - s) + s) + (s * (m - s) + s.choose 2) := by
  have hm : m = (m - s) + s := (Nat.sub_add_cancel hs).symm
  unfold D2
  have hchoose : ∀ a b : ℕ, (a + b).choose 2 = a.choose 2 + a * b + b.choose 2 := by
    intro a b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [← Nat.add_assoc, Nat.choose_succ_succ, Nat.choose_one_right, ih,
        Nat.choose_succ_succ b 1, Nat.choose_one_right]
      ring
  conv_lhs => rw [hm, hchoose (m - s) s]
  ring

/-- **Concrete `m = 64, s = 8` Instantiation (`splitBranch_shaves_476_at_m64`):**
At `m = 64, s = 8`, `D2 64 = 2080`, `D2 (64 - 8) + 8 = 1604` (`476` fewer pins strictly below
naive quadratic linearization `2081`), and EVERY worst-case `QuadPrinter 64 1605` has an
explicit depth-`8`, `256`-leaf `SplitBranchTree` certifying avoidance across all `2 ^ 64` dials! -/
theorem splitBranch_shaves_476_at_m64 :
    D2 64 = 2080 ∧
    D2 (64 - 8) + 8 = 1604 ∧
    D2 64 - (D2 (64 - 8) + 8) = 476 ∧
    ∀ G : QuadPrinter 64 1605,
      ∃ (y : Fin 1605 → ZMod 2) (tree : SplitBranchTree G y),
        tree.depth = 8 ∧ tree.leaves = 256 ∧ G.Avoids y := by
  have h1 : D2 64 = 2080 := by decide
  have h2 : D2 (64 - 8) + 8 = 1604 := by decide
  have h3 : D2 64 - (D2 (64 - 8) + 8) = 476 := by decide
  refine ⟨h1, h2, h3, fun G => ?_⟩
  have hN : D2 (64 - 8) + 8 < 1605 := by rw [h2]; decide
  exact splitBranch_halve_exists_of_D2_shaved G (by decide : 8 ≤ 64) hN

private theorem two_mul_le_two_pow : ∀ k : ℕ, 2 ≤ k → 2 * k ≤ 2 ^ k
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, _ => by decide
  | k + 3, _ => by
    have ih := two_mul_le_two_pow (k + 2) (by omega)
    rw [pow_succ']
    omega

/-- **Polynomial-Time `Θ(m log m)` Barrier-Shaving Theorem (`splitBranch_poly_shaves_m_log_m`):**
For EVERY `m ≥ 16`, setting `s := Nat.log 2 m` yields:
1. Strictly polynomial branch count `2 ^ s ≤ m`;
2. Exact pin saving `D2 m - (D2 (m - s) + s) ≥ (m / 2) * Nat.log 2 m`;
3. For EVERY worst-case `QuadPrinter m N` with `D2 (m - s) + s < N`, an explicit `SplitBranchTree`
   with `2 ^ s ≤ m` leaves certifying `G.Avoids y`! -/
theorem splitBranch_poly_shaves_m_log_m {m N : ℕ} (hm : 16 ≤ m)
    (G : QuadPrinter m N) (hN : D2 (m - Nat.log 2 m) + Nat.log 2 m < N) :
    let s := Nat.log 2 m
    2 ^ s ≤ m ∧
    (m / 2) * s ≤ D2 m - (D2 (m - s) + s) ∧
    ∃ (y : Fin N → ZMod 2) (tree : SplitBranchTree G y),
      tree.depth = s ∧ tree.leaves = 2 ^ s ∧ tree.leaves ≤ m ∧ G.Avoids y := by
  intro s
  have hmPos : m ≠ 0 := by omega
  have hpowLe : 2 ^ s ≤ m := Nat.pow_log_le_self 2 hmPos
  have hsGe4 : 4 ≤ s := by
    have hlog4 : Nat.log 2 16 ≤ Nat.log 2 m := Nat.log_mono_right hm
    have h16 : Nat.log 2 16 = 4 := by decide
    omega
  have h2sLe : 2 * s ≤ m := le_trans (two_mul_le_two_pow s (by omega)) hpowLe
  have hsLe : s ≤ m := by omega
  have hhalf : m / 2 ≤ m - s := by omega
  have hdiff : D2 m - (D2 (m - s) + s) = s * (m - s) + s.choose 2 := by
    have hEq := D2_shaving_exact hsLe
    omega
  have hsave : (m / 2) * s ≤ D2 m - (D2 (m - s) + s) := by
    rw [hdiff]
    calc (m / 2) * s = s * (m / 2) := Nat.mul_comm _ _
      _ ≤ s * (m - s) := Nat.mul_le_mul_left s hhalf
      _ ≤ s * (m - s) + s.choose 2 := Nat.le_add_right _ _
  obtain ⟨y, tree, hdep, hlvs, hav⟩ := splitBranch_halve_exists_of_D2_shaved G hsLe hN
  exact ⟨hpowLe, hsave, y, tree, hdep, hlvs, hlvs.symm ▸ hpowLe, hav⟩

/-! ### Concrete End-to-End Kernel-Verified `Goldreich3` Separation Example (`m = 4, N = 5`) -/

/-- Concrete nonlinear Goldreich `NC⁰_3` printer on `m = 4` dials and `N = m + 1 = 5` output pins
(strictly below `D2 4 + 1 = 11`):
* Pin 0: `x₁ + x₀ x₂`
* Pin 1: `x₁ + x₀ x₃`
* Pin 2: `x₂ + x₀ x₁`
* Pin 3: `x₃ + x₀ x₂`
* Pin 4: `x₂ + x₀ x₃` -/
def exampleGoldreich3 : QuadPrinter 4 5 :=
  goldreich3Printer (fun _ => 0)
    ![1, 1, 2, 3, 2]
    ![0, 0, 0, 0, 0]
    ![2, 3, 1, 2, 3]

/-- Concrete target output poster `y* = (1, 0, 0, 0, 0)` avoided by `exampleGoldreich3`. -/
def exampleTarget : Fin 5 → ZMod 2 := ![1, 0, 0, 0, 0]

/-- **Strict Depth-0 vs. Depth-1 Separation (`example_goldreich3_no_depth0_beamNull`):**
NO depth-0 `BeamNullCert` exists for `exampleGoldreich3` against ANY output poster `y`! -/
theorem example_goldreich3_no_depth0_beamNull (y : Fin 5 → ZMod 2) :
    IsEmpty (BeamNullCert exampleGoldreich3 y) := by
  refine ⟨fun cert => ?_⟩
  have hq01 : cert.v 2 = 0 := by
    have h := cert.hQuad 0 1 (by decide)
    simpa [exampleGoldreich3, goldreich3Printer, Fin.sum_univ_five] using h
  have hq02 : cert.v 0 + cert.v 3 = 0 := by
    have h := cert.hQuad 0 2 (by decide)
    simpa [exampleGoldreich3, goldreich3Printer, Fin.sum_univ_five] using h
  have hq03 : cert.v 1 + cert.v 4 = 0 := by
    have h := cert.hQuad 0 3 (by decide)
    simpa [exampleGoldreich3, goldreich3Printer, Fin.sum_univ_five] using h
  have hl3 : cert.v 3 = 0 := by
    have h := cert.hLin 3
    simpa [exampleGoldreich3, goldreich3Printer, Fin.sum_univ_five] using h
  have hl2 : cert.v 2 + cert.v 4 = 0 := by
    have h := cert.hLin 2
    simpa [exampleGoldreich3, goldreich3Printer, Fin.sum_univ_five] using h
  have hv0 : cert.v 0 = 0 := by
    rw [hl3, add_zero] at hq02
    exact hq02
  have hv4 : cert.v 4 = 0 := by
    rw [hq01, zero_add] at hl2
    exact hl2
  have hv1 : cert.v 1 = 0 := by
    rw [hv4, add_zero] at hq03
    exact hq03
  have hm := cert.hMismatch
  rw [Fin.sum_univ_five, hv0, hv1, hq01, hl3, hv4] at hm
  simp at hm

/-- Concrete depth-1 `SplitBranchTree` refuting `exampleGoldreich3` on `exampleTarget` by
splitting hub dial `x₀ ∈ {0, 1}` (left beam `{0, 1}`, right beam `{0, 2}`). -/
def example_goldreich3_tree : SplitBranchTree exampleGoldreich3 exampleTarget :=
  .branch 0
    (.leaf ⟨![1, 1, 0, 0, 0], by decide, by decide, by decide⟩)
    (.leaf ⟨![1, 0, 1, 0, 0], by decide, by decide, by decide⟩)

/-- **Concrete End-to-End Kernel-Verified Receipt (`example_goldreich3_refuted`):**
`example_goldreich3_tree` has depth `1`, `2` leaves, certifies `exampleGoldreich3.Avoids exampleTarget`
via `splitBranchTree_sound`, and lifts directly to `RangeAvoidance.AvoidsRange` on the compiled
`Cslib` `BoolCircuit 4 5`! -/
theorem example_goldreich3_refuted :
    example_goldreich3_tree.depth = 1 ∧
    example_goldreich3_tree.leaves = 2 ∧
    exampleGoldreich3.Avoids exampleTarget ∧
    AvoidsRange (quadPrinterToBoolCircuit exampleGoldreich3) (fun i => f2ToBool (exampleTarget i)) := by
  have hav : exampleGoldreich3.Avoids exampleTarget := splitBranchTree_sound example_goldreich3_tree
  exact ⟨rfl, rfl, hav, (quadPrinter_avoids_iff_avoidsRange exampleGoldreich3 exampleTarget).mp hav⟩

end RhoFloor.BeamAvoidFloor
