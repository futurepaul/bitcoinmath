module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Shannon Compression, Rate-Distortion, and Advice-Amplification Laws

This module builds a reusable, zero-placeholder, purely elementary **information-theoretic compression
engine** for `secp384k1-ecpp-semaev-fortresses`. Its theorems formalize Shannon's fundamental incompressibility principles
in finite exact arithmetic (no measure-theory overhead):

1. **Lossless Incompressibility (Shannon / Pigeonhole):**
   No injective encoder–decoder pair `(enc, dec)` can map a finite space `α` into a smaller code
   space `β` (`lossless_incompressibility`, `lossless_bit_floor`).

2. **Lossy / Partial-Recovery Compression & Shared-Randomness Extraction:**
   If `(enc, dec)` recovers at least a `pNum / pDen` fraction of `α`, then
   `pNum * |α| ≤ pDen * |β|` (`lossy_incompressibility`). Even with a shared random seed `r : R`,
   averaging extracts a deterministic seed achieving at least the average recovery count
   (`exists_good_seed`, `randomized_lossy_incompressibility`).

3. **Shannon Finite-Blocklength Rate-Distortion Bound (Hamming Distortion):**
   Over strings `Fin m → Γ` of length `m` over a `q`-ary alphabet `Γ`, the exact cardinality of a
   Hamming ball of radius `D` is `∑ k ∈ range (D + 1), m.choose k * (q - 1) ^ k`
   (`card_hammingBall`). Any lossy compressor reconstructing at least an `ε`-fraction of strings
   within Hamming distortion `≤ D` must satisfy the rate-distortion volume floor
   `pNum * q ^ m ≤ pDen * |β| * hammingBallVolume q m D` (`rate_distortion_lower_bound`).

4. **Kraft's Inequality for Prefix-Free Binary Codes (`kraft_inequality_nat`):**
   For any prefix-free binary code `C : α → List Bool` with maximum codeword length `L`,
   `∑ x : α, 2 ^ (L - (C x).length) ≤ 2 ^ L` (the exact integer form of `∑ 2^(-|C x|) ≤ 1`).

5. **Power-Mean / Advice-Amplification Inequality (`pow_sum_le_card_pow_mul_sum_pow`,
   `advice_amplification_bound`):**
   Pure-`ℕ` discrete Jensen inequality `(∑ i ∈ s, f i) ^ u ≤ s.card ^ (u - 1) * ∑ i ∈ s, (f i) ^ u`,
   plus the elementary factorial bound `u ^ u ≤ 3 ^ u * u!` (`pow_self_le_three_pow_mul_factorial`).
   Together these drive the AI-GGM `S * T^2 = Ω(ε * n)` preprocessing floor in
   `Secp384k1Fortress.AIGenericFloor`.
-/

@[expose] public section

namespace Secp384k1Fortress.Compression

/-! ## 1. Lossless & Lossy Incompressibility (Shannon / Pigeonhole) -/

/-- **Lossless Incompressibility:** If `dec (enc x) = x` for every `x : α`, then the code space `β`
is at least as large as the source space `α`. -/
theorem lossless_incompressibility {α β : Type*} [Fintype α] [Fintype β]
    (enc : α → β) (dec : β → α) (h : ∀ x, dec (enc x) = x) :
    Fintype.card α ≤ Fintype.card β :=
  Fintype.card_le_of_injective enc fun x y hxy => by
    have := congrArg dec hxy
    rwa [h x, h y] at this

/-- **Bit-Budget Lossless Floor:** No lossless `k`-bit encoder–decoder can compress a source space
of cardinality strictly greater than `2 ^ k`. -/
theorem lossless_bit_floor {α : Type*} [Fintype α] (k : ℕ)
    (hcard : 2 ^ k < Fintype.card α) :
    ¬ ∃ (enc : α → Fin k → Bool) (dec : (Fin k → Bool) → α), ∀ x, dec (enc x) = x := by
  rintro ⟨enc, dec, h⟩
  have hle := lossless_incompressibility enc dec h
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
  omega

/-- **Partial-Recovery (Lossy) Incompressibility:** The number of source elements `x : α`
exactly recovered by `(enc, dec)` is at most `Fintype.card β`. -/
theorem card_recovered_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (enc : α → β) (dec : β → α) :
    (Finset.univ.filter fun x : α => dec (enc x) = x).card ≤ Fintype.card β := by
  classical
  have hinj : Set.InjOn enc (Finset.univ.filter fun x : α => dec (enc x) = x) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have := congrArg dec hxy
    rwa [hx, hy] at this
  calc (Finset.univ.filter fun x : α => dec (enc x) = x).card
      = ((Finset.univ.filter fun x : α => dec (enc x) = x).image enc).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = Fintype.card β := Finset.card_univ

/-- **Fractional Lossy Incompressibility:** If `(enc, dec)` recovers at least a `pNum / pDen`
fraction of `α`, then `pNum * |α| ≤ pDen * |β|`. -/
theorem lossy_incompressibility {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (enc : α → β) (dec : β → α) (pNum pDen : ℕ)
    (hfrac : pNum * Fintype.card α ≤
      pDen * (Finset.univ.filter fun x : α => dec (enc x) = x).card) :
    pNum * Fintype.card α ≤ pDen * Fintype.card β :=
  le_trans hfrac (Nat.mul_le_mul_left pDen (card_recovered_le enc dec))

/-- **Shared-Randomness Averaging (Pigeonhole Seed Extraction):** For any nonempty finite seed
space `R` and nonnegative score `score : R → ℕ`, there exists a fixed seed `r : R` whose score
meets or exceeds the average across all seeds. -/
theorem exists_good_seed {R : Type*} [Fintype R] [Nonempty R] (score : R → ℕ) :
    ∃ r : R, ∑ r' : R, score r' ≤ Fintype.card R * score r := by
  obtain ⟨r, _, hmax⟩ := Finset.exists_max_image Finset.univ score Finset.univ_nonempty
  refine ⟨r, ?_⟩
  calc ∑ r' : R, score r'
      ≤ ∑ _r' : R, score r := Finset.sum_le_sum fun r' _ => hmax r' (Finset.mem_univ r')
    _ = Fintype.card R * score r := by simp [Finset.sum_const, Finset.card_univ]

/-- **Randomized Lossy Incompressibility (Shared-Randomness Shannon Bound):**
Even when encoder and decoder share a uniform random seed `r : R`, if they recover `x` with
overall probability at least `pNum / pDen` over `(r, x) ∈ R × α`, then
`pNum * |α| ≤ pDen * |β|`. -/
theorem randomized_lossy_incompressibility {R α β : Type*} [Fintype R] [Nonempty R]
    [Fintype α] [Fintype β] [DecidableEq α]
    (enc : R → α → β) (dec : R → β → α) (pNum pDen : ℕ)
    (hfrac : pNum * (Fintype.card R * Fintype.card α) ≤
      pDen * ∑ r : R, (Finset.univ.filter fun x : α => dec r (enc r x) = x).card) :
    pNum * Fintype.card α ≤ pDen * Fintype.card β := by
  obtain ⟨r, hr⟩ := exists_good_seed (fun r : R =>
    (Finset.univ.filter fun x : α => dec r (enc r x) = x).card)
  have h1 : pNum * (Fintype.card R * Fintype.card α) ≤
      pDen * (Fintype.card R * (Finset.univ.filter fun x : α => dec r (enc r x) = x).card) :=
    le_trans hfrac (Nat.mul_le_mul_left pDen hr)
  have h2 : Fintype.card R * (pNum * Fintype.card α) ≤
      Fintype.card R * (pDen * (Finset.univ.filter fun x : α => dec r (enc r x) = x).card) := by
    simpa only [Nat.mul_left_comm] using h1
  have hR_pos : 0 < Fintype.card R := Fintype.card_pos
  have h3 : pNum * Fintype.card α ≤
      pDen * (Finset.univ.filter fun x : α => dec r (enc r x) = x).card :=
    Nat.le_of_mul_le_mul_left h2 hR_pos
  exact lossy_incompressibility (enc r) (dec r) pNum pDen h3

/-! ## 2. Shannon Finite-Blocklength Rate-Distortion (Hamming Distortion) -/

/-- Hamming distance between two length-`m` strings over an alphabet `Γ`. -/
def hammingDist {Γ : Type*} [DecidableEq Γ] {m : ℕ} (x y : Fin m → Γ) : ℕ :=
  (Finset.univ.filter fun i : Fin m => x i ≠ y i).card

theorem hammingDist_comm {Γ : Type*} [DecidableEq Γ] {m : ℕ} (x y : Fin m → Γ) :
    hammingDist x y = hammingDist y x := by
  unfold hammingDist
  congr 1
  ext i
  simp [ne_comm]

/-- Closed Hamming ball of radius `D` centered at `c : Fin m → Γ`. -/
def hammingBall {Γ : Type*} [DecidableEq Γ] [Fintype Γ] {m : ℕ}
    (c : Fin m → Γ) (D : ℕ) : Finset (Fin m → Γ) :=
  Finset.univ.filter fun x => hammingDist x c ≤ D

/-- Exact volume of a Hamming ball of radius `D` in `Γ^m` where `q = |Γ|`. -/
def hammingBallVolume (q m D : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (D + 1), m.choose k * (q - 1) ^ k

/-- Number of strings in `Γ^m` differing from `c` on an exact coordinate subset `S : Finset (Fin m)`. -/
private theorem card_exact_diff_set {Γ : Type*} [DecidableEq Γ] [Fintype Γ] {m : ℕ}
    (c : Fin m → Γ) (S : Finset (Fin m)) :
    (Finset.univ.filter fun x : Fin m → Γ =>
      (Finset.univ.filter fun i : Fin m => x i ≠ c i) = S).card =
      (Fintype.card Γ - 1) ^ S.card := by
  let F : Fin m → Finset Γ := fun i =>
    if i ∈ S then Finset.univ.erase (c i) else {c i}
  have hset : (Finset.univ.filter fun x : Fin m → Γ =>
      (Finset.univ.filter fun i : Fin m => x i ≠ c i) = S) =
      Fintype.piFinset F := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, F]
    constructor
    · intro h i
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true]
        have : i ∈ Finset.univ.filter fun j : Fin m => x j ≠ c j := h.symm ▸ hi
        simpa using this
      · simp only [hi, ↓reduceIte, Finset.mem_singleton]
        by_contra hne
        have : i ∈ Finset.univ.filter fun j : Fin m => x j ≠ c j := by simp [hne]
        rw [h] at this
        exact hi this
    · intro h
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hi := h i
      by_cases hS : i ∈ S
      · simp only [hS, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true] at hi
        exact ⟨fun _ => hS, fun _ => hi⟩
      · simp only [hS, ↓reduceIte, Finset.mem_singleton] at hi
        exact ⟨fun hne => absurd hi hne, fun hmem => absurd hmem hS⟩
  rw [hset, Fintype.card_piFinset]
  have hprod : ∀ i : Fin m, (F i).card = if i ∈ S then Fintype.card Γ - 1 else 1 := by
    intro i
    dsimp only [F]
    split_ifs
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    · simp
  simp_rw [hprod]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  simp

/-- Exact size of a Hamming sphere of radius `k` around `c` in `Γ^m`. -/
theorem card_hammingSphere {Γ : Type*} [DecidableEq Γ] [Fintype Γ] {m : ℕ}
    (c : Fin m → Γ) (k : ℕ) :
    (Finset.univ.filter fun x : Fin m → Γ => hammingDist x c = k).card =
      m.choose k * (Fintype.card Γ - 1) ^ k := by
  let diffSet : (Fin m → Γ) → Finset (Fin m) := fun x =>
    Finset.univ.filter fun i : Fin m => x i ≠ c i
  have hfiber :
      (Finset.univ.filter fun x : Fin m → Γ => hammingDist x c = k).card =
        ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
          (Finset.univ.filter fun x : Fin m → Γ => diffSet x = S).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · intro hx; exact ⟨diffSet x, hx, rfl⟩
      · rintro ⟨S, hS, hEq⟩
        change (diffSet x).card = k
        rw [hEq]; exact hS
    · intro S₁ _ S₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      exact hne (hx₁.symm.trans hx₂)
  rw [hfiber]
  have hterm : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
      (Finset.univ.filter fun x : Fin m → Γ => diffSet x = S).card =
        (Fintype.card Γ - 1) ^ k := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [card_exact_diff_set c S, hS.2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

/-- **Exact Hamming Ball Volume Theorem:** Every closed Hamming ball of radius `D` in `Γ^m` has
cardinality `hammingBallVolume (Fintype.card Γ) m D`. -/
theorem card_hammingBall {Γ : Type*} [DecidableEq Γ] [Fintype Γ] {m : ℕ}
    (c : Fin m → Γ) (D : ℕ) :
    (hammingBall c D).card = hammingBallVolume (Fintype.card Γ) m D := by
  unfold hammingBall hammingBallVolume
  have hpart : (Finset.univ.filter fun x : Fin m → Γ => hammingDist x c ≤ D) =
      (Finset.range (D + 1)).biUnion fun k =>
        Finset.univ.filter fun x : Fin m → Γ => hammingDist x c = k := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨hammingDist x c, h, rfl⟩, fun ⟨k, hk, hEq⟩ => hEq ▸ hk⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ => card_hammingSphere c k
  · intro k₁ _ k₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)

/-- **Shannon Finite-Blocklength Rate-Distortion Lower Bound (Hamming Distortion):**
Suppose a lossy compressor `(enc, dec)` maps length-`m` strings over `Γ` into a code space `β`
such that at least a `pNum / pDen` fraction of all `|Γ|^m` strings are reconstructed within
Hamming distortion `≤ D`. Then the code space must satisfy
`pNum * |Γ|^m ≤ pDen * |β| * hammingBallVolume |Γ| m D`. -/
theorem rate_distortion_lower_bound {Γ β : Type*} [DecidableEq Γ] [Fintype Γ] [Fintype β]
    {m D : ℕ} (enc : (Fin m → Γ) → β) (dec : β → (Fin m → Γ)) (pNum pDen : ℕ)
    (hfrac : pNum * Fintype.card Γ ^ m ≤
      pDen * (Finset.univ.filter fun x : Fin m → Γ => hammingDist x (dec (enc x)) ≤ D).card) :
    pNum * Fintype.card Γ ^ m ≤
      pDen * (Fintype.card β * hammingBallVolume (Fintype.card Γ) m D) := by
  have hsub : (Finset.univ.filter fun x : Fin m → Γ => hammingDist x (dec (enc x)) ≤ D) ⊆
      Finset.univ.biUnion fun b : β => hammingBall (dec b) D := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hammingBall, Finset.mem_filter]
    exact ⟨enc x, hx⟩
  have hcard : (Finset.univ.filter fun x : Fin m → Γ => hammingDist x (dec (enc x)) ≤ D).card ≤
      Fintype.card β * hammingBallVolume (Fintype.card Γ) m D := by
    calc (Finset.univ.filter fun x : Fin m → Γ => hammingDist x (dec (enc x)) ≤ D).card
        ≤ (Finset.univ.biUnion fun b : β => hammingBall (dec b) D).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ b : β, (hammingBall (dec b) D).card := Finset.card_biUnion_le
      _ = ∑ _b : β, hammingBallVolume (Fintype.card Γ) m D := by
          refine Finset.sum_congr rfl fun b _ => card_hammingBall (dec b) D
      _ = Fintype.card β * hammingBallVolume (Fintype.card Γ) m D := by
          simp [Finset.sum_const, Finset.card_univ]
  exact le_trans hfrac (Nat.mul_le_mul_left pDen hcard)

/-! ## 3. Kraft's Inequality for Prefix-Free Binary Codes -/

/-- A binary code `C : α → List Bool` is **prefix-free** if no codeword of a distinct symbol is a
prefix of another codeword. -/
def IsPrefixFree {α : Type*} (C : α → List Bool) : Prop :=
  ∀ x y, x ≠ y → ¬ (C x <+: C y)

/-- All binary strings of exact length `L` extending a prefix `w : List Bool` (for `w.length ≤ L`). -/
private def extensionsOf (L : ℕ) (w : List Bool) : Finset (Fin L → Bool) :=
  Finset.univ.filter fun s => ∀ (i : Fin L), (hi : i.val < w.length) → s i = w[i.val]

private theorem card_extensionsOf (L : ℕ) (w : List Bool) (hw : w.length ≤ L) :
    (extensionsOf L w).card = 2 ^ (L - w.length) := by
  let F : Fin L → Finset Bool := fun i =>
    if h : i.val < w.length then {w[i.val]} else Finset.univ
  have hset : extensionsOf L w = Fintype.piFinset F := by
    ext s
    simp only [extensionsOf, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, F]
    constructor
    · intro hs i
      split_ifs with h
      · simp [hs i h]
      · exact Finset.mem_univ _
    · intro hs i hi
      have hsi := hs i
      simp only [hi, ↓reduceDIte, Finset.mem_singleton] at hsi
      exact hsi
  rw [hset, Fintype.card_piFinset]
  have hcard : ∀ i : Fin L, (F i).card = if i.val < w.length then 1 else 2 := by
    intro i
    dsimp only [F]
    split_ifs <;> simp
  simp_rw [hcard]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have hcompl : (Finset.univ.filter fun i : Fin L => ¬ i.val < w.length).card +
      (Finset.univ.filter fun i : Fin L => i.val < w.length).card = L := by
    have hunion :
        (Finset.univ.filter fun i : Fin L => ¬ i.val < w.length) ∪
          (Finset.univ.filter fun i : Fin L => i.val < w.length) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin L => ¬ i.val < w.length)
        (Finset.univ.filter fun i : Fin L => i.val < w.length) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1 h2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hlt : (Finset.univ.filter fun i : Fin L => i.val < w.length).card = w.length := by
    let f : Fin w.length → Fin L := fun j => ⟨j.val, lt_of_lt_of_le j.isLt hw⟩
    have hbij : (Finset.univ.filter fun i : Fin L => i.val < w.length) =
        Finset.univ.image f := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
      constructor
      · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
      · rintro ⟨j, rfl⟩; exact j.isLt
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Fin.ext (congrArg (Fin.val : Fin L → ℕ) hab)
  omega

/-- **Kraft's Inequality (exact integer form):**
For any prefix-free binary code `C : α → List Bool` whose codewords all have length `≤ L`,
`∑ x : α, 2 ^ (L - (C x).length) ≤ 2 ^ L` (equivalently `∑ x, 2 ^ (-(C x).length) ≤ 1`). -/
theorem kraft_inequality_nat {α : Type*} [Fintype α] [DecidableEq α]
    (C : α → List Bool) (hpf : IsPrefixFree C) (L : ℕ) (hL : ∀ x, (C x).length ≤ L) :
    ∑ x : α, 2 ^ (L - (C x).length) ≤ 2 ^ L := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset α)) (fun x => extensionsOf L (C x)) := by
    intro x _ y _ hxy
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hx hy
    simp only [extensionsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rcases le_total (C x).length (C y).length with hlen | hlen
    · apply hpf x y hxy
      rw [List.prefix_iff_getElem?]
      intro i hi
      have hiy : i < (C y).length := lt_of_lt_of_le hi hlen
      have hiL : i < L := lt_of_lt_of_le hi (hL x)
      rw [List.getElem?_eq_getElem hiy]
      congr 1
      have h1 := hx ⟨i, hiL⟩ hi
      have h2 := hy ⟨i, hiL⟩ hiy
      exact h2.symm.trans h1
    · apply hpf y x hxy.symm
      rw [List.prefix_iff_getElem?]
      intro i hi
      have hix : i < (C x).length := lt_of_lt_of_le hi hlen
      have hiL : i < L := lt_of_lt_of_le hi (hL y)
      rw [List.getElem?_eq_getElem hix]
      congr 1
      have h1 := hy ⟨i, hiL⟩ hi
      have h2 := hx ⟨i, hiL⟩ hix
      exact h2.symm.trans h1
  calc ∑ x : α, 2 ^ (L - (C x).length)
      = ∑ x : α, (extensionsOf L (C x)).card :=
        Finset.sum_congr rfl fun x _ => (card_extensionsOf L (C x) (hL x)).symm
    _ = (Finset.univ.biUnion fun x : α => extensionsOf L (C x)).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ : Finset (Fin L → Bool)).card := Finset.card_le_univ _
    _ = 2 ^ L := by simp [Finset.card_univ]

/-! ## 4. Discrete Power-Mean / Advice Amplification & Factorial Bounds (Pure `ℕ`) -/

/-- Elementary pairwise Chebyshev inequality in `ℕ`:
`a * b^k + b * a^k ≤ a^(k+1) + b^(k+1)`. -/
private theorem chebyshev_pair_nat (a b k : ℕ) :
    a * b ^ k + b * a ^ k ≤ a ^ (k + 1) + b ^ (k + 1) := by
  rcases le_total a b with hab | hba
  · have hpow : a ^ k ≤ b ^ k := Nat.pow_le_pow_left hab k
    zify [hab, hpow]
    nlinarith [pow_succ' a k, pow_succ' b k]
  · have hpow : b ^ k ≤ a ^ k := Nat.pow_le_pow_left hba k
    zify [hba, hpow]
    nlinarith [pow_succ' a k, pow_succ' b k]

/-- Chebyshev's sum inequality in `ℕ` for `f` and `f^k`. -/
theorem sum_mul_sum_pow_le {α : Type*} (s : Finset α) (f : α → ℕ) (k : ℕ) :
    (∑ i ∈ s, f i) * (∑ i ∈ s, f i ^ k) ≤ s.card * ∑ i ∈ s, f i ^ (k + 1) := by
  have h2 : 2 * ((∑ i ∈ s, f i) * (∑ i ∈ s, f i ^ k)) ≤
      2 * (s.card * ∑ i ∈ s, f i ^ (k + 1)) := by
    have h1 : ∑ i ∈ s, ∑ j ∈ s, f i * f j ^ k = (∑ i ∈ s, f i) * (∑ j ∈ s, f j ^ k) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h1' : ∑ i ∈ s, ∑ j ∈ s, f j * f i ^ k = (∑ i ∈ s, f i) * (∑ j ∈ s, f j ^ k) := by
      rw [Finset.sum_comm]
      exact h1
    have hlhs : 2 * ((∑ i ∈ s, f i) * (∑ i ∈ s, f i ^ k)) =
        ∑ i ∈ s, ∑ j ∈ s, (f i * f j ^ k + f j * f i ^ k) := by
      simp_rw [Finset.sum_add_distrib]
      rw [h1, h1']
      ring
    have hr1 : ∑ i ∈ s, ∑ _j ∈ s, f i ^ (k + 1) = s.card * ∑ i ∈ s, f i ^ (k + 1) := by
      simp_rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, ← Finset.mul_sum]
    have hr2 : ∑ _i ∈ s, ∑ j ∈ s, f j ^ (k + 1) = s.card * ∑ j ∈ s, f j ^ (k + 1) := by
      simp_rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    have hrhs : 2 * (s.card * ∑ i ∈ s, f i ^ (k + 1)) =
        ∑ i ∈ s, ∑ j ∈ s, (f i ^ (k + 1) + f j ^ (k + 1)) := by
      simp_rw [Finset.sum_add_distrib]
      rw [hr1, hr2]
      ring
    rw [hlhs, hrhs]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact chebyshev_pair_nat (f i) (f j) k
  omega

/-- **Pure-`ℕ` Discrete Jensen / Power-Mean Inequality:**
For any `f : α → ℕ`, finite set `s`, and exponent `u ≥ 1`,
`(∑ i ∈ s, f i) ^ u ≤ s.card ^ (u - 1) * ∑ i ∈ s, f i ^ u`. -/
theorem pow_sum_le_card_pow_mul_sum_pow {α : Type*} (s : Finset α) (f : α → ℕ) :
    ∀ u : ℕ, 1 ≤ u →
      (∑ i ∈ s, f i) ^ u ≤ s.card ^ (u - 1) * ∑ i ∈ s, f i ^ u := by
  intro u hu
  induction u with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have hih := ih hm
      have hcheb := sum_mul_sum_pow_le s f (m + 1)
      calc (∑ i ∈ s, f i) ^ (m + 2)
          = (∑ i ∈ s, f i) * (∑ i ∈ s, f i) ^ (m + 1) := by rw [pow_succ']
        _ ≤ (∑ i ∈ s, f i) * (s.card ^ m * ∑ i ∈ s, f i ^ (m + 1)) :=
            Nat.mul_le_mul_left _ hih
        _ = s.card ^ m * ((∑ i ∈ s, f i) * (∑ i ∈ s, f i ^ (m + 1))) := by ring
        _ ≤ s.card ^ m * (s.card * ∑ i ∈ s, f i ^ (m + 2)) :=
            Nat.mul_le_mul_left _ hcheb
        _ = s.card ^ (m + 1) * ∑ i ∈ s, f i ^ (m + 2) := by rw [pow_succ']; ring

/-- **Advice Amplification (Shannon / Multi-Instance Compression Bridge):**
Suppose over an instance space `Ω`, an adversary with advice `adv : Ω → A` achieves per-instance
win count `score (adv σ) σ`. Then for any `u ≥ 1`, there exists a **fixed advice string `aStar : A`**
(independent of `σ`!) whose `u`-fold parallel win count satisfies
`(∑ σ, score (adv σ) σ) ^ u ≤ |Ω| ^ (u - 1) * |A| * ∑ σ, (score aStar σ) ^ u`.

This is the exact information-theoretic bridge converting any `S`-bit preprocessing adversary
into a no-advice `u`-instance adversary (paying only a `|A| ≤ 2 ^ S` advice factor). -/
theorem advice_amplification_bound {Ω A : Type*} [Fintype Ω] [Fintype A] [Nonempty A]
    (adv : Ω → A) (score : A → Ω → ℕ) (u : ℕ) (hu : 1 ≤ u) :
    ∃ aStar : A,
      (∑ σ : Ω, score (adv σ) σ) ^ u ≤
        Fintype.card Ω ^ (u - 1) * Fintype.card A * ∑ σ : Ω, (score aStar σ) ^ u := by
  have hjensen := pow_sum_le_card_pow_mul_sum_pow (Finset.univ : Finset Ω)
    (fun σ => score (adv σ) σ) u hu
  rw [Finset.card_univ] at hjensen
  have hpointwise : ∀ σ : Ω, (score (adv σ) σ) ^ u ≤ ∑ a : A, (score a σ) ^ u := fun σ =>
    Finset.single_le_sum (f := fun a : A => (score a σ) ^ u) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (adv σ))
  have hsum : ∑ σ : Ω, (score (adv σ) σ) ^ u ≤ ∑ a : A, ∑ σ : Ω, (score a σ) ^ u := by
    calc ∑ σ : Ω, (score (adv σ) σ) ^ u
        ≤ ∑ σ : Ω, ∑ a : A, (score a σ) ^ u := Finset.sum_le_sum fun σ _ => hpointwise σ
      _ = ∑ a : A, ∑ σ : Ω, (score a σ) ^ u := Finset.sum_comm
  obtain ⟨aStar, haStar⟩ := exists_good_seed (fun a : A => ∑ σ : Ω, (score a σ) ^ u)
  refine ⟨aStar, ?_⟩
  calc (∑ σ : Ω, score (adv σ) σ) ^ u
      ≤ Fintype.card Ω ^ (u - 1) * ∑ σ : Ω, (score (adv σ) σ) ^ u := hjensen
    _ ≤ Fintype.card Ω ^ (u - 1) * ∑ a : A, ∑ σ : Ω, (score a σ) ^ u :=
        Nat.mul_le_mul_left _ hsum
    _ ≤ Fintype.card Ω ^ (u - 1) * (Fintype.card A * ∑ σ : Ω, (score aStar σ) ^ u) :=
        Nat.mul_le_mul_left _ haStar
    _ = Fintype.card Ω ^ (u - 1) * Fintype.card A * ∑ σ : Ω, (score aStar σ) ^ u := by ring

/-- Helper: `2 ^ (k - 1) ≤ k!` for all `k ≥ 1`. -/
private theorem two_pow_pred_le_factorial : ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ k.factorial := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ r =>
      have hr : 1 ≤ r + 1 := by omega
      have hih := ih hr
      calc 2 ^ (r + 1)
          = 2 * 2 ^ r := by rw [pow_succ']
        _ ≤ (r + 2) * (r + 1).factorial := Nat.mul_le_mul (by omega) hih
        _ = (r + 2).factorial := (Nat.factorial_succ (r + 1)).symm

/-- Helper: `k! * u.choose k ≤ u ^ k`. -/
private theorem factorial_mul_choose_le_pow (u k : ℕ) :
    k.factorial * u.choose k ≤ u ^ k := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow u k

/-- Geometric sum helper: `∑ k ∈ range n, 2 ^ (n - k) ≤ 2 * 2 ^ n`. -/
private theorem sum_two_pow_sub_le : ∀ n : ℕ, ∑ k ∈ Finset.range n, 2 ^ (n - k) ≤ 2 * 2 ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
    omega

/-- Helper: `(u + 1) ^ u ≤ 3 * u ^ u` for all `u : ℕ` (pure-`ℕ` bound for `(1 + 1/u)^u ≤ 3`). -/
private theorem succ_pow_le_three_mul_pow (u : ℕ) :
    (u + 1) ^ u ≤ 3 * u ^ u := by
  have h2pow_pos : 0 < 2 ^ u := Nat.pow_pos (by decide)
  suffices h : 2 ^ u * (u + 1) ^ u ≤ 2 ^ u * (3 * u ^ u) from
    Nat.le_of_mul_le_mul_left h h2pow_pos
  have hbinom : (u + 1) ^ u = ∑ k ∈ Finset.range (u + 1), u.choose k * u ^ (u - k) := by
    conv_lhs => rw [add_comm u 1, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  rw [hbinom, Finset.mul_sum, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.sub_zero, one_mul]
  have htail : ∑ k ∈ Finset.range u, 2 ^ u * (u.choose (k + 1) * u ^ (u - (k + 1))) ≤
      ∑ k ∈ Finset.range u, 2 ^ (u - k) * u ^ u := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hsplit : 2 ^ u = 2 ^ (u - k) * 2 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hk)]
    have hpow_u : u ^ (k + 1) * u ^ (u - (k + 1)) = u ^ u := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    have hfact : 2 ^ k * u.choose (k + 1) ≤ u ^ (k + 1) := by
      calc 2 ^ k * u.choose (k + 1)
          ≤ (k + 1).factorial * u.choose (k + 1) :=
            Nat.mul_le_mul_right _ (two_pow_pred_le_factorial (k + 1) (by omega))
        _ ≤ u ^ (k + 1) := factorial_mul_choose_le_pow u (k + 1)
    calc 2 ^ u * (u.choose (k + 1) * u ^ (u - (k + 1)))
        = 2 ^ (u - k) * ((2 ^ k * u.choose (k + 1)) * u ^ (u - (k + 1))) := by
          rw [hsplit]; ring
      _ ≤ 2 ^ (u - k) * (u ^ (k + 1) * u ^ (u - (k + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hfact)
      _ = 2 ^ (u - k) * u ^ u := by rw [hpow_u]
  have htail2 : ∑ k ∈ Finset.range u, 2 ^ (u - k) * u ^ u ≤ 2 * 2 ^ u * u ^ u := by
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right _ (sum_two_pow_sub_le u)
  have htot := le_trans htail htail2
  linarith

/-- **Pure-`ℕ` Stirling Lower Bound:** `u ^ u ≤ 3 ^ u * u!` for all `u : ℕ`. -/
theorem pow_self_le_three_pow_mul_factorial : ∀ u : ℕ, u ^ u ≤ 3 ^ u * u.factorial := by
  intro u
  induction u with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have hstep := succ_pow_le_three_mul_pow (m + 1)
      calc (m + 2) ^ (m + 2)
          = (m + 2) * (m + 2) ^ (m + 1) := by rw [pow_succ']
        _ ≤ (m + 2) * (3 * (m + 1) ^ (m + 1)) := Nat.mul_le_mul_left _ hstep
        _ ≤ (m + 2) * (3 * (3 ^ (m + 1) * (m + 1).factorial)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
        _ = (3 * 3 ^ (m + 1)) * ((m + 2) * (m + 1).factorial) := by ring
        _ = 3 ^ (m + 2) * (m + 2).factorial := by
            rw [← pow_succ' 3 (m + 1), ← Nat.factorial_succ (m + 1)]

/-- Elementary exponential-vs-linear helper: `2 ^ S * (S + 2) ≤ 4 ^ (S + 1)` for all `S : ℕ`. -/
theorem two_pow_mul_add_two_le_four_pow_succ : ∀ S : ℕ, 2 ^ S * (S + 2) ≤ 4 ^ (S + 1) := by
  intro S
  induction S with
  | zero => decide
  | succ k ih =>
    have hstep : k + 3 ≤ 2 * (k + 2) := by omega
    calc 2 ^ (k + 1) * (k + 3)
        = 2 * (2 ^ k * (k + 3)) := by rw [pow_succ' 2 k]; ring
      _ ≤ 2 * (2 ^ k * (2 * (k + 2))) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (2 ^ k) hstep)
      _ = 4 * (2 ^ k * (k + 2)) := by ring
      _ ≤ 4 * 4 ^ (k + 1) := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ (k + 2) := (pow_succ' 4 (k + 1)).symm

end Secp384k1Fortress.Compression
