module

public import RhoFloor.Secp256k1
public import RhoFloor.CircuitDefs
public import RhoFloor.GoldreichLevin
public import Cslib.Computability.Circuit.Composition
public import Cslib.Computability.Circuit.Boolean.Synthesis
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Algebraic Coding Theory, Hadamard 2-Query LDC, Impagliazzo Hardcore Sets & Yao's XOR Lemma

This module formalizes four tightly integrated layers of coding theory and hardness amplification,
instantiated directly on `Cslib` De Morgan fan-in-2 Boolean circuits (`BoolCircuit`) and
Bitcoin's `secp256k1`:

1. **Classical Coding-Theory Bounds:**
   * Exact Hamming distance (`hammingDist`), minimum distance (`HasMinDist`), and Hamming ball
     volume (`hammingBallVol`, `card_hammingBall`).
   * **Singleton bound** (`singleton_bound`): `|C| ≤ q^(n - d + 1)`.
   * **Hamming sphere-packing bound** (`hamming_sphere_packing_bound`):
     `|C| · Vol_q(n, t) ≤ q^n` whenever `2t + 1 ≤ d`.
   * **Plotkin bound** (`plotkin_bound`): for binary codes with `n < 2d`,
     `|C| · (2d - n) ≤ 2d`.
   * **Johnson list-decoding bound** (`johnson_list_decoding_ineq`, `johnson_list_decoding_bound`):
     for binary codes with `2r ≤ n` and `(n - 2r)² > n(n - 2d)`,
     `|B(y, r) ∩ C| ≤ 2dn / ((n - 2r)² - n(n - 2d))`.

2. **Reed–Solomon MDS Codes, Berlekamp–Welch Unique Decoding & Hadamard 2-Query LDC:**
   * Reed–Solomon encoding (`rsEncode`), exact MDS minimum distance (`reedSolomon_minDist`),
     and exact Singleton-matching cardinality (`reedSolomon_mds`).
   * **Berlekamp–Welch key equation existence** (`berlekamp_welch_key_equation_exists`) and
     **unique decoding** (`berlekamp_welch_unique_decoding`) up to `e` errors whenever `k + 2e ≤ n`,
     recovering `Q' = P * E'` and `Q' / E' = P`.
   * **Hadamard 2-Query Locally Decodable Code** (`hadamardEncode`, `hadamardDecode2`,
     `hadamard_minDist`, `hadamard_ldc_two_query_recovery`, `hadamard_ldc_majority_recovery`):
     recovers every coordinate `x_i` in 2 queries on at least `2^m - 2E` random queries.

3. **Impagliazzo (1995) Hardcore-Set Lemma & Yao's XOR Lemma on `Cslib` `BoolCircuit`:**
   * **Impagliazzo's Hardcore-Measure Lemma** (`impagliazzo_hardcore_measure`): proved via
     Impagliazzo's constructive clipped-weight quadratic potential in `O(1 / (δ² ε²))` rounds
     with zero topological or non-elementary dependencies.
   * **Measure-to-Set Rounding** (`hardcore_measure_to_hardcore_set`): exact product-Bernoulli
     first and second moments convert a `δ`-density `ε`-hardcore measure into an explicit hardcore
     subset `H : Finset Ω` of size `≥ (δ/2) |Ω|`.
   * **Yao's XOR Lemma** (`yao_xor_of_hardcore_measure`, `yao_xor_lemma_cslib`,
     `weak_hardness_to_yao_xor_cslib`): decomposes the uniform `k`-tuple distribution via
     `1/|Ω| = μ(x)/|Ω| + (1 - μ(x))/|Ω|`, paired with an explicit `≤ C.size + 1` constant-propagating
     circuit restriction + orientation combinator (`restrictAndOrient`) and a polynomial-size
     `O(T²)` dynamic-programming majority circuit (`exists_majCircuit`), proving end-to-end
     `weak hardness → exponential XOR hardness` with advantage `≤ (1 - δ)^k + ε` on `Cslib`.

4. **Concrete Bitcoin `secp256k1` Payoffs:**
   * `secp256k1_rs_mds_and_bw`: Reed–Solomon MDS & Berlekamp–Welch unique decoding over `ZMod Secp256k1.p`.
   * `secp256k1_key_hadamard_ldc`: 2-query Hadamard local decoding & exact private-key recovery
     on `encodeNat 256 k.val` for every `k : ZMod Secp256k1.n`.
   * `secp256k1_yao_xor_amplification` and `secp256k1_gl_yao_xor_amplification`: exponential
     `(1 - δ)^k + ε` XOR hardness amplification on `k`-tuple `secp256k1` secret-key LSB and
     Goldreich–Levin hard-core predicates on `Cslib` `BoolCircuit`.
-/

@[expose] public section

namespace RhoFloor.CodingYaoXORFloor

open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.GoldreichLevin
open Cslib.Circuits
open Polynomial
open scoped BigOperators

private theorem card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ x ∈ s, (if p x then 1 else 0) + (if ¬ p x then 1 else 0) = 1 := by
    intro x _; by_cases h : p x <;> simp [h]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

/-! ## Part 1: Classical Coding-Theory Bounds (`Singleton`, `Hamming`, `Plotkin`, `Johnson`) -/

/-- Hamming distance between two length-`n` words over an alphabet `α`. -/
def hammingDist {n : ℕ} {α : Type*} [DecidableEq α] (u v : Fin n → α) : ℕ :=
  (Finset.univ.filter fun i : Fin n => u i ≠ v i).card

theorem hammingDist_self {n : ℕ} {α : Type*} [DecidableEq α] (u : Fin n → α) :
    hammingDist u u = 0 := by
  simp [hammingDist]

theorem hammingDist_comm {n : ℕ} {α : Type*} [DecidableEq α] (u v : Fin n → α) :
    hammingDist u v = hammingDist v u := by
  unfold hammingDist
  congr 1
  ext i
  simp [ne_comm]

theorem hammingDist_eq_zero {n : ℕ} {α : Type*} [DecidableEq α] (u v : Fin n → α) :
    hammingDist u v = 0 ↔ u = v := by
  unfold hammingDist
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext i
    by_contra hne
    exact h (Finset.mem_univ i) hne
  · rintro rfl i _
    simp

theorem hammingDist_le {n : ℕ} {α : Type*} [DecidableEq α] (u v : Fin n → α) :
    hammingDist u v ≤ n := by
  unfold hammingDist
  calc (Finset.univ.filter fun i : Fin n => u i ≠ v i).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

theorem hammingDist_triangle {n : ℕ} {α : Type*} [DecidableEq α] (u v w : Fin n → α) :
    hammingDist u w ≤ hammingDist u v + hammingDist v w := by
  unfold hammingDist
  have hsub : (Finset.univ.filter fun i : Fin n => u i ≠ w i) ⊆
      (Finset.univ.filter fun i : Fin n => u i ≠ v i) ∪
      (Finset.univ.filter fun i : Fin n => v i ≠ w i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
    by_cases huv : u i = v i
    · right
      rwa [← huv]
    · left
      exact huv
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- A code `C` has minimum distance at least `d` if every pair of distinct codewords differs in
at least `d` coordinates. -/
def HasMinDist {n : ℕ} {α : Type*} [DecidableEq α]
    (C : Finset (Fin n → α)) (d : ℕ) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ hammingDist u v

/-- **Singleton Bound:** any `q`-ary code of length `n` and minimum distance `d` (`1 ≤ d ≤ n`)
has at most `q ^ (n - d + 1)` codewords. -/
theorem singleton_bound {n d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (C : Finset (Fin n → α)) (hd1 : 1 ≤ d) (hdn : d ≤ n) (hmin : HasMinDist C d) :
    C.card ≤ (Fintype.card α) ^ (n - d + 1) := by
  let m := n - d + 1
  have hm : m ≤ n := by omega
  let proj : (Fin n → α) → (Fin m → α) := fun u i => u ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
  have hinj : Set.InjOn proj C := by
    intro u hu v hv heq
    by_contra hne
    have hdist : d ≤ hammingDist u v := hmin u hu v hv hne
    have hsub : (Finset.univ.filter fun i : Fin n => u i ≠ v i) ⊆
        Finset.univ.filter fun i : Fin n => m ≤ i.val := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hlt
      push Not at hlt
      have hcoord := congrFun heq ⟨i.val, hlt⟩
      exact hi hcoord
    have hcard_lt : (Finset.univ.filter fun i : Fin n => i.val < m).card = m := by
      let emb : Fin m ↪ Fin n := ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt hm⟩,
        fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)⟩
      have himg : (Finset.univ.filter fun i : Fin n => i.val < m) = Finset.univ.map emb := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        constructor
        · intro hi
          exact ⟨⟨i.val, hi⟩, rfl⟩
        · rintro ⟨j, rfl⟩
          exact j.isLt
      rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hpart : (Finset.univ.filter fun i : Fin n => i.val < m).card +
        (Finset.univ.filter fun i : Fin n => m ≤ i.val).card = n := by
      have hcompl : (Finset.univ.filter fun i : Fin n => m ≤ i.val) =
          Finset.univ.filter fun i : Fin n => ¬ (i.val < m) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      rw [hcompl, card_filter_add_not, Finset.card_univ, Fintype.card_fin]
    have hcard_ge : (Finset.univ.filter fun i : Fin n => m ≤ i.val).card = n - m := by omega
    have hle : hammingDist u v ≤ n - m := by
      unfold hammingDist
      exact (Finset.card_le_card hsub).trans (le_of_eq hcard_ge)
    omega
  calc C.card = (C.image proj).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin m → α) := Finset.card_le_univ _
    _ = (Fintype.card α) ^ m := by simp

/-- Closed Hamming ball of radius `t` centered at `c : Fin n → α`. -/
def hammingBall {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (c : Fin n → α) (t : ℕ) : Finset (Fin n → α) :=
  Finset.univ.filter fun v : Fin n → α => hammingDist c v ≤ t

/-- Volume of a `q`-ary Hamming ball of radius `t` in dimension `n`. -/
def hammingBallVol (n q t : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (t + 1), n.choose k * (q - 1) ^ k

/-- Exact cardinality of a Hamming ball of radius `t` around any word `c : Fin n → α`. -/
theorem card_hammingBall {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (c : Fin n → α) (t : ℕ) :
    (hammingBall c t).card = hammingBallVol n (Fintype.card α) t := by
  unfold hammingBall hammingBallVol
  have hunion : (Finset.univ.filter fun v : Fin n → α => hammingDist c v ≤ t) =
      (Finset.range (t + 1)).biUnion
        (fun k => Finset.univ.filter fun v : Fin n → α => hammingDist c v = k) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro h
      exact ⟨hammingDist c v, Nat.lt_succ_of_le h, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact Nat.le_of_lt_succ hk
  rw [hunion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    let supp : (Fin n → α) → Finset (Fin n) := fun v =>
      Finset.univ.filter fun i : Fin n => c i ≠ v i
    have hsplit : (Finset.univ.filter fun v : Fin n → α => hammingDist c v = k) =
        ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion
          (fun S => Finset.univ.filter fun v : Fin n → α => supp v = S) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · intro hv
        exact ⟨supp v, hv, rfl⟩
      · rintro ⟨S, hS, rfl⟩
        exact hS
    rw [hsplit, Finset.card_biUnion]
    · have hfiber : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (Finset.univ.filter fun v : Fin n → α => supp v = S).card =
            (Fintype.card α - 1) ^ k := by
        intro S hS
        rw [Finset.mem_powersetCard] at hS
        let e : {v : Fin n → α // supp v = S} ≃ ((i : S) → {a : α // a ≠ c i.val}) :=
          { toFun := fun v i =>
              ⟨v.1 i.val, by
                have hi : i.val ∈ supp v.1 := v.2.symm ▸ i.2
                simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                exact hi.symm⟩
            invFun := fun g =>
              ⟨fun i => if hi : i ∈ S then (g ⟨i, hi⟩).1 else c i, by
                ext i
                simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases hi : i ∈ S
                · simp only [hi, ↓reduceDIte, iff_true]
                  exact (g ⟨i, hi⟩).2.symm
                · simp [hi]⟩
            left_inv := fun v => by
              apply Subtype.ext
              funext i
              by_cases hi : i ∈ S
              · simp [hi]
              · have hni : i ∉ supp v.1 := by rwa [v.2]
                simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hni
                simp [hi, hni]
            right_inv := fun g => by
              funext i
              apply Subtype.ext
              simp [i.2] }
        have hcard_eq : (Finset.univ.filter fun v : Fin n → α => supp v = S).card =
            Fintype.card {v : Fin n → α // supp v = S} := by
          rw [Fintype.card_subtype]
        rw [hcard_eq, Fintype.card_congr e, Fintype.card_pi]
        have hne_card : ∀ i : S, Fintype.card {a : α // a ≠ c i.val} = Fintype.card α - 1 := by
          intro i
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        simp_rw [hne_card]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hS.2]
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · intro S₁ _ S₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      exact hne (hv₁.symm.trans hv₂)
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    exact hne (hv₁.symm.trans hv₂)

/-- **Hamming Sphere-Packing Bound:** if `C` has minimum distance `d ≥ 2t + 1`, then the radius-`t`
Hamming balls around codewords in `C` are pairwise disjoint, so `|C| · Vol_q(n, t) ≤ q^n`. -/
theorem hamming_sphere_packing_bound {n d t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (C : Finset (Fin n → α)) (ht : 2 * t + 1 ≤ d) (hmin : HasMinDist C d) :
    C.card * hammingBallVol n (Fintype.card α) t ≤ (Fintype.card α) ^ n := by
  have hdisj : Set.PairwiseDisjoint (C : Set (Fin n → α)) (fun c => hammingBall c t) := by
    intro u hu v hv hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hwu hwv
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and] at hwu hwv
    have hd : d ≤ hammingDist u v := hmin u hu v hv hne
    have htri : hammingDist u v ≤ hammingDist u w + hammingDist w v := hammingDist_triangle u w v
    rw [hammingDist_comm w v] at htri
    omega
  have hcard : (C.biUnion fun c => hammingBall c t).card =
      C.card * hammingBallVol n (Fintype.card α) t := by
    rw [Finset.card_biUnion hdisj]
    have hcongr : ∑ c ∈ C, (hammingBall c t).card =
        ∑ _c ∈ C, hammingBallVol n (Fintype.card α) t :=
      Finset.sum_congr rfl fun c _ => card_hammingBall c t
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  calc C.card * hammingBallVol n (Fintype.card α) t
      = (C.biUnion fun c => hammingBall c t).card := hcard.symm
    _ ≤ Fintype.card (Fin n → α) := Finset.card_le_univ _
    _ = (Fintype.card α) ^ n := by simp

/-- **Plotkin Bound:** any binary code `C ⊆ {0, 1}^n` with minimum distance `d` satisfying
`n < 2d` obeys `|C| · (2d - n) ≤ 2d`. -/
theorem plotkin_bound {n d : ℕ} (C : Finset (Fin n → Bool))
    (hmin : HasMinDist C d) (hnd : n < 2 * d) :
    C.card * (2 * d - n) ≤ 2 * d := by
  let M := C.card
  let S : ℕ := ∑ u ∈ C, ∑ v ∈ C, hammingDist u v
  have hlower : M * (M - 1) * d ≤ S := by
    have hrow : ∀ u ∈ C, (M - 1) * d ≤ ∑ v ∈ C, hammingDist u v := by
      intro u hu
      have hsplit : ∑ v ∈ C, hammingDist u v =
          hammingDist u u + ∑ v ∈ C.erase u, hammingDist u v :=
        (Finset.add_sum_erase C (fun v => hammingDist u v) hu).symm
      rw [hsplit, hammingDist_self, zero_add]
      calc (M - 1) * d = (C.erase u).card * d := by rw [Finset.card_erase_of_mem hu]
        _ = ∑ _v ∈ C.erase u, d := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ C.erase u, hammingDist u v := Finset.sum_le_sum fun v hv =>
            hmin u hu v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv).symm
    calc M * (M - 1) * d = ∑ _u ∈ C, (M - 1) * d := by
            rw [Finset.sum_const, smul_eq_mul, mul_assoc]
      _ ≤ ∑ u ∈ C, ∑ v ∈ C, hammingDist u v := Finset.sum_le_sum hrow
  have hupper : 2 * S ≤ n * M ^ 2 := by
    have hswap : S = ∑ i : Fin n, ∑ u ∈ C, ∑ v ∈ C, if u i ≠ v i then 1 else 0 := by
      unfold S hammingDist
      calc ∑ u ∈ C, ∑ v ∈ C, (Finset.univ.filter fun i : Fin n => u i ≠ v i).card
          = ∑ u ∈ C, ∑ v ∈ C, ∑ i : Fin n, if u i ≠ v i then 1 else 0 := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.card_filter]
        _ = ∑ u ∈ C, ∑ i : Fin n, ∑ v ∈ C, if u i ≠ v i then 1 else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : Fin n, ∑ u ∈ C, ∑ v ∈ C, if u i ≠ v i then 1 else 0 := Finset.sum_comm
    have hcoord : ∀ i : Fin n,
        2 * (∑ u ∈ C, ∑ v ∈ C, if u i ≠ v i then 1 else 0) ≤ M ^ 2 := by
      intro i
      let k := (C.filter fun u => u i = true).card
      have hk_le : k ≤ M := Finset.card_filter_le C _
      have hfalse_eq : (C.filter fun u => u i = false) = C.filter fun u => ¬ (u i = true) := by
        ext u; simp only [Finset.mem_filter]; cases u i <;> simp
      have hfalse : (C.filter fun u => u i = false).card = M - k := by
        have hsum : (C.filter fun u => u i = true).card +
            (C.filter fun u => u i = false).card = C.card := by
          rw [hfalse_eq, card_filter_add_not]
        omega
      have hpair : (∑ u ∈ C, ∑ v ∈ C, if u i ≠ v i then 1 else 0) = 2 * k * (M - k) := by
        have hinner : ∀ u ∈ C, (∑ v ∈ C, if u i ≠ v i then 1 else 0) =
            if u i = true then M - k else k := by
          intro u _
          rw [← Finset.card_filter]
          cases hui : u i
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hfeq : (C.filter fun v => false ≠ v i) = C.filter fun v => v i = true := by
              ext v; simp only [Finset.mem_filter]; cases v i <;> simp
            rw [hfeq]
          · simp only [↓reduceIte]
            have hfeq : (C.filter fun v => true ≠ v i) = C.filter fun v => v i = false := by
              ext v; simp only [Finset.mem_filter]; cases v i <;> simp
            rw [hfeq, hfalse]
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
          smul_eq_mul, smul_eq_mul, ← hfalse_eq, hfalse]
        ring
      rw [hpair]
      have hquad : ((2 * (2 * k * (M - k)) : ℕ) : ℤ) ≤ ((M ^ 2 : ℕ) : ℤ) := by
        have hkm : ((M - k : ℕ) : ℤ) = (M : ℤ) - (k : ℤ) := Nat.cast_sub hk_le
        push_cast
        rw [hkm]
        nlinarith [sq_nonneg ((M : ℤ) - 2 * (k : ℤ))]
      exact Int.ofNat_le.mp hquad
    rw [hswap, Finset.mul_sum]
    calc ∑ i : Fin n, 2 * (∑ u ∈ C, ∑ v ∈ C, if u i ≠ v i then 1 else 0)
        ≤ ∑ _i : Fin n, M ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
      _ = n * M ^ 2 := by simp
  by_cases hM : M = 0
  · simp [M] at hM
    simp [hM]
  · have hM_pos : 1 ≤ M := Nat.pos_of_ne_zero hM
    have hcomb : 2 * M * (M - 1) * d ≤ n * M ^ 2 := by
      calc 2 * M * (M - 1) * d = 2 * (M * (M - 1) * d) := by ring
        _ ≤ 2 * S := Nat.mul_le_mul_left 2 hlower
        _ ≤ n * M ^ 2 := hupper
    have hcomb_z : ((M * (2 * d - n) : ℕ) : ℤ) ≤ ((2 * d : ℕ) : ℤ) := by
      have h1 : (2 * (M : ℤ) * ((M - 1 : ℕ) : ℤ) * (d : ℤ)) ≤ (n : ℤ) * (M : ℤ) ^ 2 := by
        exact_mod_cast hcomb
      have hMsub : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := Nat.cast_sub hM_pos
      have hdsub : ((2 * d - n : ℕ) : ℤ) = 2 * (d : ℤ) - (n : ℤ) :=
        Nat.cast_sub (le_of_lt hnd)
      have hM_gt : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
      push_cast
      rw [hdsub]
      rw [hMsub] at h1
      nlinarith
    exact Int.ofNat_le.mp hcomb_z

private theorem sum_sign_eq_sub_two_hammingDist {n : ℕ} (u v : Fin n → Bool) :
    (∑ i : Fin n, (if u i = v i then (1 : ℝ) else -1)) =
      (n : ℝ) - 2 * (hammingDist u v : ℝ) := by
  have hterm : ∀ i : Fin n, (if u i = v i then (1 : ℝ) else -1) =
      1 - (if u i ≠ v i then (2 : ℝ) else 0) := by
    intro i
    by_cases h : u i = v i
    · simp [h]
    · simp [h]; ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  unfold hammingDist
  ring

/-- **Johnson List-Decoding Quadratic Inequality:** for any binary code `C` of minimum distance
`d`, received word `y`, radius `r` with `2r ≤ n`, and list `L = {c ∈ C | d(c, y) ≤ r}`:
`(n - 2r)² · |L|² ≤ n · |L|² · (n - 2d) + 2dn · |L|`. -/
theorem johnson_list_decoding_ineq {n d r : ℕ} (C : Finset (Fin n → Bool))
    (hmin : HasMinDist C d) (y : Fin n → Bool) (hr : 2 * r ≤ n) :
    let L := C.filter fun c => hammingDist c y ≤ r
    ((n : ℝ) - 2 * (r : ℝ)) ^ 2 * (L.card : ℝ) ^ 2 ≤
      (n : ℝ) * (L.card : ℝ) ^ 2 * ((n : ℝ) - 2 * (d : ℝ)) +
        2 * (d : ℝ) * (n : ℝ) * (L.card : ℝ) := by
  intro L
  let s : (Fin n → Bool) → Fin n → ℝ := fun c i => if c i = y i then 1 else -1
  have hsum_lower : (L.card : ℝ) * ((n : ℝ) - 2 * (r : ℝ)) ≤
      ∑ i : Fin n, ∑ c ∈ L, s c i := by
    rw [Finset.sum_comm]
    calc (L.card : ℝ) * ((n : ℝ) - 2 * (r : ℝ))
        = ∑ _c ∈ L, ((n : ℝ) - 2 * (r : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ L, ∑ i : Fin n, s c i := by
          refine Finset.sum_le_sum fun c hc => ?_
          rw [sum_sign_eq_sub_two_hammingDist]
          simp only [L, Finset.mem_filter] at hc
          have hcr : (hammingDist c y : ℝ) ≤ (r : ℝ) := by exact_mod_cast hc.2
          linarith
  have hcs : ((n : ℝ) - 2 * (r : ℝ)) ^ 2 * (L.card : ℝ) ^ 2 ≤
      (n : ℝ) * ∑ i : Fin n, (∑ c ∈ L, s c i) ^ 2 := by
    have hnonneg : (0 : ℝ) ≤ (L.card : ℝ) * ((n : ℝ) - 2 * (r : ℝ)) := by
      have hnr : (0 : ℝ) ≤ (n : ℝ) - 2 * (r : ℝ) := by
        have : (2 * r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr
        linarith
      positivity
    have hsq : ((L.card : ℝ) * ((n : ℝ) - 2 * (r : ℝ))) ^ 2 ≤
        (∑ i : Fin n, ∑ c ∈ L, s c i) ^ 2 :=
      pow_le_pow_left₀ hnonneg hsum_lower 2
    have hcs' : (∑ i : Fin n, ∑ c ∈ L, s c i) ^ 2 ≤
        ((Finset.univ : Finset (Fin n)).card : ℝ) * ∑ i : Fin n, (∑ c ∈ L, s c i) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    simp only [Finset.card_univ, Fintype.card_fin] at hcs'
    nlinarith
  have hexpand : ∑ i : Fin n, (∑ c ∈ L, s c i) ^ 2 =
      ∑ c ∈ L, ∑ c' ∈ L, ((n : ℝ) - 2 * (hammingDist c c' : ℝ)) := by
    calc ∑ i : Fin n, (∑ c ∈ L, s c i) ^ 2
        = ∑ i : Fin n, ∑ c ∈ L, ∑ c' ∈ L, s c i * s c' i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => Finset.mul_sum _ _ _
      _ = ∑ c ∈ L, ∑ i : Fin n, ∑ c' ∈ L, s c i * s c' i := Finset.sum_comm
      _ = ∑ c ∈ L, ∑ c' ∈ L, ∑ i : Fin n, s c i * s c' i :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c ∈ L, ∑ c' ∈ L, ((n : ℝ) - 2 * (hammingDist c c' : ℝ)) := by
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
            have hprod : ∀ i : Fin n, s c i * s c' i = if c i = c' i then (1 : ℝ) else -1 := by
              intro i
              dsimp only [s]
              cases c i <;> cases c' i <;> cases y i <;> norm_num
            rw [Finset.sum_congr rfl fun i _ => hprod i, sum_sign_eq_sub_two_hammingDist]
  have hupper : ∑ i : Fin n, (∑ c ∈ L, s c i) ^ 2 ≤
      (L.card : ℝ) ^ 2 * ((n : ℝ) - 2 * (d : ℝ)) + 2 * (d : ℝ) * (L.card : ℝ) := by
    rw [hexpand]
    have hrow : ∀ c ∈ L,
        (∑ c' ∈ L, ((n : ℝ) - 2 * (hammingDist c c' : ℝ))) ≤
          (L.card : ℝ) * ((n : ℝ) - 2 * (d : ℝ)) + 2 * (d : ℝ) := by
      intro c hc
      have hsplit : (∑ c' ∈ L, ((n : ℝ) - 2 * (hammingDist c c' : ℝ))) =
          ((n : ℝ) - 2 * (hammingDist c c : ℝ)) +
            ∑ c' ∈ L.erase c, ((n : ℝ) - 2 * (hammingDist c c' : ℝ)) :=
        (Finset.add_sum_erase L _ hc).symm
      rw [hsplit, hammingDist_self]
      have hoff : ∑ c' ∈ L.erase c, ((n : ℝ) - 2 * (hammingDist c c' : ℝ)) ≤
          ((L.erase c).card : ℝ) * ((n : ℝ) - 2 * (d : ℝ)) := by
        calc ∑ c' ∈ L.erase c, ((n : ℝ) - 2 * (hammingDist c c' : ℝ))
            ≤ ∑ _c' ∈ L.erase c, ((n : ℝ) - 2 * (d : ℝ)) := by
                refine Finset.sum_le_sum fun c' hc' => ?_
                have hcC : c ∈ C := (Finset.mem_filter.mp hc).1
                have hc'C : c' ∈ C := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc')).1
                have hne : c ≠ c' := (Finset.ne_of_mem_erase hc').symm
                have hd : (d : ℝ) ≤ (hammingDist c c' : ℝ) := by
                  exact_mod_cast hmin c hcC c' hc'C hne
                linarith
          _ = ((L.erase c).card : ℝ) * ((n : ℝ) - 2 * (d : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_erase : ((L.erase c).card : ℝ) = (L.card : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hc, Nat.cast_sub (Finset.card_pos.mpr ⟨c, hc⟩), Nat.cast_one]
      rw [hcard_erase] at hoff
      simp only [Nat.cast_zero, mul_zero, sub_zero]
      linarith
    calc ∑ c ∈ L, ∑ c' ∈ L, ((n : ℝ) - 2 * (hammingDist c c' : ℝ))
        ≤ ∑ _c ∈ L, ((L.card : ℝ) * ((n : ℝ) - 2 * (d : ℝ)) + 2 * (d : ℝ)) :=
            Finset.sum_le_sum hrow
      _ = (L.card : ℝ) ^ 2 * ((n : ℝ) - 2 * (d : ℝ)) + 2 * (d : ℝ) * (L.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmul := mul_le_mul_of_nonneg_left hupper hn_nonneg
  linarith

/-- **Johnson List-Decoding Bound:** whenever `2r ≤ n` and `(n - 2r)² > n(n - 2d)`
(equivalently relative radius `ρ < 1/2 - √(1/4 - δ/2)`), every Hamming ball of radius `r`
contains at most `2dn / ((n - 2r)² - n(n - 2d))` codewords. -/
theorem johnson_list_decoding_bound {n d r : ℕ} (C : Finset (Fin n → Bool))
    (hmin : HasMinDist C d) (y : Fin n → Bool) (hr : 2 * r ≤ n)
    (hden : (n : ℝ) * ((n : ℝ) - 2 * (d : ℝ)) < ((n : ℝ) - 2 * (r : ℝ)) ^ 2) :
    let L := C.filter fun c => hammingDist c y ≤ r
    (L.card : ℝ) ≤
      2 * (d : ℝ) * (n : ℝ) / (((n : ℝ) - 2 * (r : ℝ)) ^ 2 - (n : ℝ) * ((n : ℝ) - 2 * (d : ℝ))) := by
  intro L
  have hden_pos : (0 : ℝ) < ((n : ℝ) - 2 * (r : ℝ)) ^ 2 - (n : ℝ) * ((n : ℝ) - 2 * (d : ℝ)) := by
    linarith
  rw [le_div_iff₀ hden_pos]
  by_cases hL : L.card = 0
  · simp only [hL, Nat.cast_zero, zero_mul]
    positivity
  · have hL_pos : (0 : ℝ) < (L.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL
    have hineq := johnson_list_decoding_ineq C hmin y hr
    dsimp only at hineq
    nlinarith

/-! ## Part 2: Reed–Solomon MDS Codes, Berlekamp–Welch Unique Decoding & Hadamard 2-Query LDC -/

/-- Reed–Solomon evaluation encoding of a polynomial `P` at evaluation points `pts : Fin n → F`. -/
def rsEncode {n : ℕ} {F : Type*} [Semiring F] (pts : Fin n → F) (P : Polynomial F) : Fin n → F :=
  fun i => P.eval (pts i)

/-- Build the degree-`< k` polynomial `∑_{j < k} coeffs j · X^j`. -/
noncomputable def rsPoly {k : ℕ} {F : Type*} [Semiring F] (coeffs : Fin k → F) : Polynomial F :=
  ∑ j : Fin k, Polynomial.C (coeffs j) * Polynomial.X ^ j.val

theorem rsPoly_natDegree_lt {k : ℕ} {F : Type*} [Semiring F] (hk : 1 ≤ k) (coeffs : Fin k → F) :
    (rsPoly coeffs).natDegree < k := by
  unfold rsPoly
  have hle : (∑ j : Fin k, Polynomial.C (coeffs j) * Polynomial.X ^ j.val).natDegree ≤ k - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    calc (Polynomial.C (coeffs j) * Polynomial.X ^ j.val).natDegree
        ≤ (Polynomial.C (coeffs j)).natDegree + (Polynomial.X ^ j.val).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + j.val := by
          rw [Polynomial.natDegree_C]
          exact Nat.add_le_add_left (Polynomial.natDegree_X_pow_le j.val) 0
      _ ≤ k - 1 := by omega
  omega

private theorem coeff_finset_sum {ι : Type*} {F : Type*} [Semiring F]
    (s : Finset ι) (f : ι → Polynomial F) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

theorem rsPoly_coeff {k : ℕ} {F : Type*} [Semiring F] (coeffs : Fin k → F) (j : Fin k) :
    (rsPoly coeffs).coeff j.val = coeffs j := by
  unfold rsPoly
  rw [coeff_finset_sum]
  have hsingle : ∑ i : Fin k, (Polynomial.C (coeffs i) * Polynomial.X ^ i.val).coeff j.val =
      (Polynomial.C (coeffs j) * Polynomial.X ^ j.val).coeff j.val := by
    refine Finset.sum_eq_single j ?_ (fun hj => absurd (Finset.mem_univ j) hj)
    intro i _ hij
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff]
    intro heq
    exact absurd (Fin.ext heq.symm) hij
  rw [hsingle, Polynomial.coeff_C_mul_X_pow]
  simp

theorem rsPoly_injective {k : ℕ} {F : Type*} [Semiring F] :
    Function.Injective (rsPoly (k := k) (F := F)) := by
  intro a b hab
  funext j
  rw [← rsPoly_coeff a j, ← rsPoly_coeff b j, hab]

/-- **Reed–Solomon Minimum Distance (MDS):** distinct polynomials of degree `< k` evaluated at `n`
distinct points (`1 ≤ k ≤ n`) differ in at least `n - k + 1` coordinates. -/
theorem reedSolomon_minDist {n k : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (pts : Fin n → F) (hpts : Function.Injective pts)
    (P Q : Polynomial F) (hP : P.natDegree < k) (hQ : Q.natDegree < k) (hne : P ≠ Q)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    n - k + 1 ≤ hammingDist (rsEncode pts P) (rsEncode pts Q) := by
  classical
  have _ := hk
  let eqSet := Finset.univ.filter fun i : Fin n => P.eval (pts i) = Q.eval (pts i)
  have hsub : eqSet.image pts ⊆ (P - Q).roots.toFinset := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    simp only [eqSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (sub_ne_zero.mpr hne)).mpr
        (by simp [Polynomial.IsRoot, hi]))
  have hcard_eq : eqSet.card < k := by
    calc eqSet.card = (eqSet.image pts).card := (Finset.card_image_of_injective _ hpts).symm
      _ ≤ (P - Q).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (P - Q).roots.card := Multiset.toFinset_card_le _
      _ ≤ (P - Q).natDegree := Polynomial.card_roots' _
      _ ≤ max P.natDegree Q.natDegree := Polynomial.natDegree_sub_le _ _
      _ < k := max_lt hP hQ
  have hpart : hammingDist (rsEncode pts P) (rsEncode pts Q) + eqSet.card = n := by
    unfold hammingDist rsEncode
    have hcompl : eqSet = Finset.univ.filter fun i : Fin n => ¬ (P.eval (pts i) ≠ Q.eval (pts i)) := by
      ext i; simp [eqSet]
    rw [hcompl, card_filter_add_not, Finset.card_univ, Fintype.card_fin]
  omega

/-- Finite Reed–Solomon code of dimension `k` and length `n` over a finite field `F`. -/
noncomputable def rsCode {n : ℕ} (k : ℕ) {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (pts : Fin n → F) : Finset (Fin n → F) :=
  Finset.univ.image fun coeffs : Fin k → F => rsEncode pts (rsPoly coeffs)

/-- **Reed–Solomon MDS Optimality:** `rsCode k pts` has minimum distance `n - k + 1` and achieves
the Singleton bound `|F|^k = |F|^(n - (n - k + 1) + 1)` with exact equality. -/
theorem reedSolomon_mds {n k : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (pts : Fin n → F) (hpts : Function.Injective pts) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (rsCode k pts).card = (Fintype.card F) ^ k ∧
      HasMinDist (rsCode k pts) (n - k + 1) := by
  have hinj_enc : Function.Injective (fun coeffs : Fin k → F => rsEncode pts (rsPoly coeffs)) := by
    intro a b hab
    change rsEncode pts (rsPoly a) = rsEncode pts (rsPoly b) at hab
    by_contra hne
    have hPne : rsPoly a ≠ rsPoly b := fun h => hne (rsPoly_injective h)
    have hdist := reedSolomon_minDist pts hpts (rsPoly a) (rsPoly b)
      (rsPoly_natDegree_lt hk a) (rsPoly_natDegree_lt hk b) hPne hk hkn
    rw [hab, hammingDist_self] at hdist
    omega
  constructor
  · unfold rsCode
    rw [Finset.card_image_of_injective _ hinj_enc, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  · intro u hu v hv huv
    unfold rsCode at hu hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
    have hPne : rsPoly a ≠ rsPoly b := fun h => huv (by rw [h])
    exact reedSolomon_minDist pts hpts (rsPoly a) (rsPoly b)
      (rsPoly_natDegree_lt hk a) (rsPoly_natDegree_lt hk b) hPne hk hkn

/-- **Berlekamp–Welch Key Equation Existence:** given a received word `y` within Hamming distance
`e` of `rsEncode pts P` (`P.natDegree < k`), there exist a nonzero (in fact monic) error-locator
polynomial `E` of degree `≤ e` and a polynomial `Q = P * E` of degree `< k + e` satisfying
`Q(pts i) = y i · E(pts i)` for every `i : Fin n`. -/
theorem berlekamp_welch_key_equation_exists {n k e : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (pts : Fin n → F) (P : Polynomial F) (y : Fin n → F)
    (hP : P.natDegree < k) (herr : hammingDist y (rsEncode pts P) ≤ e) :
    ∃ E Q : Polynomial F,
      E ≠ 0 ∧ E.natDegree ≤ e ∧ Q.natDegree < k + e ∧
      (∀ i : Fin n, Q.eval (pts i) = y i * E.eval (pts i)) ∧
      Q = P * E := by
  let errSet := Finset.univ.filter fun i : Fin n => y i ≠ P.eval (pts i)
  let E : Polynomial F := ∏ i ∈ errSet, (Polynomial.X - Polynomial.C (pts i))
  let Q : Polynomial F := P * E
  have hmonic : E.Monic :=
    Polynomial.monic_prod_of_monic errSet _ fun i _ => Polynomial.monic_X_sub_C (pts i)
  have hE_ne : E ≠ 0 := hmonic.ne_zero
  have hE_deg : E.natDegree ≤ e := by
    have hdeg_eq : E.natDegree = ∑ i ∈ errSet, (Polynomial.X - Polynomial.C (pts i)).natDegree :=
      Polynomial.natDegree_prod_of_monic errSet _ fun i _ => Polynomial.monic_X_sub_C (pts i)
    rw [hdeg_eq]
    have hones : ∑ i ∈ errSet, (Polynomial.X - Polynomial.C (pts i)).natDegree = errSet.card := by
      trans ∑ _i ∈ errSet, (1 : ℕ)
      · exact Finset.sum_congr rfl fun i _ => Polynomial.natDegree_X_sub_C (pts i)
      · simp
    rw [hones]
    exact herr
  have hQ_deg : Q.natDegree < k + e := by
    calc (P * E).natDegree ≤ P.natDegree + E.natDegree := Polynomial.natDegree_mul_le
      _ < k + e := by omega
  refine ⟨E, Q, hE_ne, hE_deg, hQ_deg, ?_, rfl⟩
  intro i
  by_cases hi : y i = P.eval (pts i)
  · simp [Q, Polynomial.eval_mul, hi]
  · have hmem : i ∈ errSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hE0 : E.eval (pts i) = 0 := by
      dsimp only [E]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hmem (by simp)
    simp [Q, Polynomial.eval_mul, hE0]

/-- **Berlekamp–Welch Unique Decoding:** whenever `k + 2e ≤ n` and `hammingDist y (rsEncode pts P) ≤ e`,
ANY nonzero solution `(E', Q')` of the Berlekamp–Welch key equation with `deg(E') ≤ e` and
`deg(Q') < k + e` satisfies `Q' = P * E'` and hence uniquely recovers `Q' / E' = P`. -/
theorem berlekamp_welch_unique_decoding {n k e : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (pts : Fin n → F) (hpts : Function.Injective pts)
    (P : Polynomial F) (y : Fin n → F)
    (hP : P.natDegree < k) (hkn : k + 2 * e ≤ n)
    (herr : hammingDist y (rsEncode pts P) ≤ e)
    (E' Q' : Polynomial F) (hE'_ne : E' ≠ 0) (hE'_deg : E'.natDegree ≤ e)
    (hQ'_deg : Q'.natDegree < k + e)
    (hkey : ∀ i : Fin n, Q'.eval (pts i) = y i * E'.eval (pts i)) :
    Q' = P * E' ∧ Q' / E' = P := by
  classical
  let R : Polynomial F := Q' - P * E'
  have hR0 : R = 0 := by
    by_contra hR_ne
    have hR_deg : R.natDegree < k + e := by
      have hPE_deg : (P * E').natDegree < k + e := by
        calc (P * E').natDegree ≤ P.natDegree + E'.natDegree := Polynomial.natDegree_mul_le
          _ < k + e := by omega
      exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hQ'_deg hPE_deg)
    let goodSet := Finset.univ.filter fun i : Fin n => y i = P.eval (pts i)
    have hpart : hammingDist y (rsEncode pts P) + goodSet.card = n := by
      unfold hammingDist rsEncode
      have hcompl : goodSet = Finset.univ.filter fun i : Fin n => ¬ (y i ≠ P.eval (pts i)) := by
        ext i; simp [goodSet]
      rw [hcompl, card_filter_add_not, Finset.card_univ, Fintype.card_fin]
    have hgood_ge : k + e ≤ goodSet.card := by omega
    have hsub : goodSet.image pts ⊆ R.roots.toFinset := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR_ne).mpr ?_)
      simp [Polynomial.IsRoot, R, hkey i, hi]
    have hgood_lt : goodSet.card < k + e := by
      calc goodSet.card = (goodSet.image pts).card :=
            (Finset.card_image_of_injective _ hpts).symm
        _ ≤ R.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ R.roots.card := Multiset.toFinset_card_le _
        _ ≤ R.natDegree := Polynomial.card_roots' _
        _ < k + e := hR_deg
    omega
  have hQ'_eq : Q' = P * E' := sub_eq_zero.mp hR0
  refine ⟨hQ'_eq, ?_⟩
  have hmul : E' * (Q' / E') = E' * P := by
    rw [EuclideanDomain.mul_div_cancel' hE'_ne ⟨P, by rw [hQ'_eq, mul_comm]⟩, hQ'_eq, mul_comm]
  exact mul_left_cancel₀ hE'_ne hmul

/-- Hadamard encoding of an `m`-bit message `x`: the linear function `r ↦ ⟨x, r⟩ mod 2`. -/
def hadamardEncode {m : ℕ} (x : Fin m → Bool) : (Fin m → Bool) → Bool :=
  GoldreichLevin.innerProdMod2 x

/-- 2-query local decoder for the Hadamard code: queries oracle `w` at `r` and `r ⊕ e_i`. -/
def hadamardDecode2 {m : ℕ} (w : (Fin m → Bool) → Bool) (i : Fin m) (r : Fin m → Bool) : Bool :=
  xor (w r) (w (GoldreichLevin.vecXor r (GoldreichLevin.basisVec i)))

/-- Distinct Hadamard codewords disagree on exactly half (`2^(m-1)`) of all `2^m` positions. -/
theorem hadamard_minDist {m : ℕ} {x y : Fin m → Bool} (hne : x ≠ y) :
    2 * (Finset.univ.filter fun r : Fin m → Bool =>
      hadamardEncode x r ≠ hadamardEncode y r).card = 2 ^ m := by
  have horth := GoldreichLevin.walshChar_orthogonality x y
  rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at horth
  have hterm : ∀ r : Fin m → Bool,
      GoldreichLevin.walshChar x r * GoldreichLevin.walshChar y r =
        1 - (if hadamardEncode x r ≠ hadamardEncode y r then (2 : ℤ) else 0) := by
    intro r
    rw [GoldreichLevin.walshChar_eq_boolSign, GoldreichLevin.walshChar_eq_boolSign,
      GoldreichLevin.boolSign_mul_eq_ite]
    unfold hadamardEncode
    by_cases h : innerProdMod2 x r = innerProdMod2 y r <;> simp [h]
  rw [Finset.sum_congr rfl fun r _ => hterm r, Finset.sum_sub_distrib] at horth
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite, mul_zero, add_zero,
    Nat.cast_pow, Nat.cast_ofNat] at horth
  have hzeq : (2 : ℤ) * ((Finset.univ.filter fun r : Fin m → Bool =>
      hadamardEncode x r ≠ hadamardEncode y r).card : ℤ) = (2 : ℤ) ^ m := by
    linarith
  exact_mod_cast hzeq

/-- **Hadamard 2-Query Locally Decodable Code (`HadamardLDC`):** if oracle `w` disagrees with
`hadamardEncode x` on at most `E` of the `2^m` inputs, then for EVERY coordinate `i : Fin m`,
the 2-query decoder `hadamardDecode2 w i r` outputs `x i` on at least `2^m - 2E` random queries. -/
theorem hadamard_ldc_two_query_recovery {m : ℕ} (x : Fin m → Bool)
    (w : (Fin m → Bool) → Bool) (E : ℕ)
    (hE : (Finset.univ.filter fun r : Fin m → Bool => w r ≠ hadamardEncode x r).card ≤ E)
    (i : Fin m) :
    2 ^ m - 2 * E ≤
      (Finset.univ.filter fun r : Fin m → Bool => hadamardDecode2 w i r = x i).card := by
  let bad := Finset.univ.filter fun r : Fin m → Bool => w r ≠ hadamardEncode x r
  let shift : (Fin m → Bool) → (Fin m → Bool) := fun r =>
    GoldreichLevin.vecXor r (GoldreichLevin.basisVec i)
  have hshift_inv : Function.Involutive shift :=
    GoldreichLevin.vecXor_involutive_right (GoldreichLevin.basisVec i)
  let badShift := bad.image shift
  have hbad_union : (bad ∪ badShift).card ≤ 2 * E := by
    calc (bad ∪ badShift).card ≤ bad.card + badShift.card := Finset.card_union_le _ _
      _ = bad.card + bad.card := by
          rw [Finset.card_image_of_injective _ hshift_inv.injective]
      _ ≤ E + E := Nat.add_le_add hE hE
      _ = 2 * E := by ring
  have hgood_sub : (bad ∪ badShift)ᶜ ⊆
      Finset.univ.filter fun r : Fin m → Bool => hadamardDecode2 w i r = x i := by
    intro r hr
    simp only [Finset.mem_compl, Finset.mem_union, not_or] at hr
    rcases hr with ⟨hr_not_bad, hr_not_shift⟩
    have hw1 : w r = hadamardEncode x r := by
      by_contra hne
      exact hr_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
    have hw2 : w (shift r) = hadamardEncode x (shift r) := by
      by_contra hne
      have hmem : shift r ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have hmem' : r ∈ badShift := by
        refine Finset.mem_image.mpr ⟨shift r, hmem, hshift_inv r⟩
      exact hr_not_shift hmem'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold hadamardDecode2
    change xor (w r) (w (shift r)) = x i
    rw [hw1, hw2]
    unfold hadamardEncode shift GoldreichLevin.vecXor
    rw [GoldreichLevin.innerProdMod2_xor_right, ← Bool.xor_assoc, Bool.xor_self,
      Bool.false_xor, GoldreichLevin.innerProdMod2_basisVec]
  have hcard_total : (bad ∪ badShift).card + (bad ∪ badShift)ᶜ.card = 2 ^ m := by
    rw [Finset.card_add_card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hcard_le := Finset.card_le_card hgood_sub
  omega

/-- Majority vote of the 2-query Hadamard decoder over all random queries `r : Fin m → Bool`. -/
def hadamardMajorityBit {m : ℕ} (w : (Fin m → Bool) → Bool) (i : Fin m) : Bool :=
  decide (2 ^ m < 2 * (Finset.univ.filter fun r : Fin m → Bool => hadamardDecode2 w i r = true).card)

/-- Whenever corruption satisfies `4E < 2^m` (rate `< 1/4`), taking majority over the 2-query
Hadamard decoder recovers EVERY bit `x i` exactly. -/
theorem hadamard_ldc_majority_recovery {m : ℕ} (x : Fin m → Bool)
    (w : (Fin m → Bool) → Bool) (E : ℕ)
    (hE : (Finset.univ.filter fun r : Fin m → Bool => w r ≠ hadamardEncode x r).card ≤ E)
    (hlow : 4 * E < 2 ^ m) :
    (fun i => hadamardMajorityBit w i) = x := by
  funext i
  have hrec := hadamard_ldc_two_query_recovery x w E hE i
  unfold hadamardMajorityBit
  cases hxi : x i
  · simp only [hxi] at hrec
    have hpart : (Finset.univ.filter fun r : Fin m → Bool => hadamardDecode2 w i r = true).card +
        (Finset.univ.filter fun r : Fin m → Bool => hadamardDecode2 w i r = false).card = 2 ^ m := by
      have hneg : (Finset.univ.filter fun r : Fin m → Bool => hadamardDecode2 w i r = false) =
          Finset.univ.filter fun r : Fin m → Bool => ¬ (hadamardDecode2 w i r = true) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases hadamardDecode2 w i r <;> simp
      rw [hneg, card_filter_add_not, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hnot : ¬ (2 ^ m < 2 * (Finset.univ.filter fun r : Fin m → Bool =>
        hadamardDecode2 w i r = true).card) := by omega
    simp [hnot]
  · simp only [hxi] at hrec
    have hlt : 2 ^ m < 2 * (Finset.univ.filter fun r : Fin m → Bool =>
        hadamardDecode2 w i r = true).card := by omega
    simp [hlt]

/-! ## Part 3: Impagliazzo Hardcore-Set Lemma & Yao's XOR Lemma on `Cslib` `BoolCircuit` -/

/-! ### 3.1 Density Measures, Hardcore Measures & Impagliazzo's Constructive Boosting Proof -/

/-- Signed agreement bit `∈ {-1, +1}` between predictor `h` and target `f` at `x`. -/
def corrBit {Ω : Type*} (f h : Ω → Bool) (x : Ω) : ℝ :=
  if h x = f x then 1 else -1

/-- A `δ`-density measure on a finite type `Ω`: pointwise in `[0, 1]` with total weight `≥ δ |Ω|`. -/
def IsDensityMeasure {Ω : Type*} [Fintype Ω] (δ : ℝ) (μ : Ω → ℝ) : Prop :=
  (∀ x : Ω, 0 ≤ μ x ∧ μ x ≤ 1) ∧ δ * (Fintype.card Ω : ℝ) ≤ ∑ x : Ω, μ x

/-- A `δ`-density `ε`-hardcore measure for `f` against a predictor class `𝒞`:
every `h ∈ 𝒞` has `μ`-weighted correlation at most `ε`. -/
def IsHardcoreMeasure {Ω : Type*} [Fintype Ω] (f : Ω → Bool) (𝒞 : Set (Ω → Bool))
    (δ ε : ℝ) (μ : Ω → ℝ) : Prop :=
  IsDensityMeasure δ μ ∧ ∀ h ∈ 𝒞, ∑ x : Ω, μ x * corrBit f h x ≤ ε * ∑ x : Ω, μ x

/-- Strict-majority vote of `t` Boolean predictors `hs : Fin t → Ω → Bool`. -/
def majVote {Ω : Type*} {t : ℕ} (hs : Fin t → Ω → Bool) (x : Ω) : Bool :=
  decide (t < 2 * (Finset.univ.filter fun j : Fin t => hs j x = true).card)

/-- Impagliazzo clipping threshold `k = ⌈1 / (ε · δ)⌉`. -/
noncomputable def impagliazzoThreshold (δ ε : ℝ) : ℕ :=
  Nat.ceil (1 / (ε * δ))

/-- Impagliazzo boosting round bound `T = ⌊k / (ε · δ)⌋ + 1 = O(1 / (δ² ε²))`. -/
noncomputable def impagliazzoRounds (δ ε : ℝ) : ℕ :=
  Nat.floor ((impagliazzoThreshold δ ε : ℝ) / (ε * δ)) + 1

/-- Clipped weight `clamp_{[0,1]}(1 - u / k)` used in Impagliazzo (1995). -/
private noncomputable def clipWeight (k : ℕ) (u : ℝ) : ℝ :=
  if u ≤ 0 then 1 else if u ≤ (k : ℝ) then 1 - u / (k : ℝ) else 0

/-- Piecewise-quadratic antiderivative `φ_k(u) = ∫_0^u clipWeight_k(s) ds`. -/
private noncomputable def impPotential (k : ℕ) (u : ℝ) : ℝ :=
  if u ≤ 0 then u else if u ≤ (k : ℝ) then u - u ^ 2 / (2 * (k : ℝ)) else (k : ℝ) / 2

private theorem clipWeight_bounds (k : ℕ) (hk : 1 ≤ k) (u : ℝ) :
    0 ≤ clipWeight k u ∧ clipWeight k u ≤ 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  unfold clipWeight
  split_ifs with h1 h2
  · exact ⟨by norm_num, le_rfl⟩
  · have hdiv1 : u / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr h2
    have hdiv0 : 0 ≤ u / (k : ℝ) := div_nonneg (le_of_not_ge h1) (le_of_lt hk_pos)
    exact ⟨by linarith, by linarith⟩
  · exact ⟨le_rfl, by norm_num⟩

private theorem impPotential_zero (k : ℕ) : impPotential k 0 = 0 := by
  simp [impPotential]

private theorem impPotential_le (k : ℕ) (hk : 1 ≤ k) (u : ℝ) :
    impPotential k u ≤ (k : ℝ) / 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  unfold impPotential
  split_ifs with h1 h2
  · linarith
  · have hsq : 0 ≤ ((k : ℝ) - u) ^ 2 / (2 * (k : ℝ)) := by positivity
    have hdiff : (k : ℝ) / 2 - (u - u ^ 2 / (2 * (k : ℝ))) = ((k : ℝ) - u) ^ 2 / (2 * (k : ℝ)) := by
      field_simp; ring
    linarith
  · exact le_rfl

private theorem impPotential_step (k : ℕ) (hk : 1 ≤ k) (u a : ℝ) (ha : a = 1 ∨ a = -1) :
    impPotential k u + clipWeight k u * a - 1 / (2 * (k : ℝ)) ≤ impPotential k (u + a) := by
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have h2k_ne : (2 * (k : ℝ)) ≠ 0 := by positivity
  rcases ha with rfl | rfl
  · unfold impPotential clipWeight
    split_ifs with h1 h2 h3 h4 h5 h6
    · have : 0 ≤ 1 / (2 * (k : ℝ)) := by positivity
      linarith
    · have hu1 : 0 ≤ u + 1 := le_of_not_ge h2
      have hu2 : u + 1 ≤ 1 := by linarith
      have hsq : (u + 1) ^ 2 ≤ 1 := by nlinarith
      have hdiv : (u + 1) ^ 2 / (2 * (k : ℝ)) ≤ 1 / (2 * (k : ℝ)) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      linarith
    · linarith
    · linarith
    · have hEq : u - u ^ 2 / (2 * (k : ℝ)) + (1 - u / (k : ℝ)) * 1 - 1 / (2 * (k : ℝ)) =
          (u + 1) - (u + 1) ^ 2 / (2 * (k : ℝ)) := by
        field_simp; ring
      linarith
    · have hdiff : (k : ℝ) / 2 - (u - u ^ 2 / (2 * (k : ℝ)) + (1 - u / (k : ℝ)) * 1 - 1 / (2 * (k : ℝ))) =
          ((k : ℝ) - u - 1) ^ 2 / (2 * (k : ℝ)) := by
        field_simp; ring
      have hnn : 0 ≤ ((k : ℝ) - u - 1) ^ 2 / (2 * (k : ℝ)) := by positivity
      linarith
    · linarith
    · linarith
    · have : 0 ≤ 1 / (2 * (k : ℝ)) := by positivity
      linarith
  · unfold impPotential clipWeight
    split_ifs with h1 h2 h3 h4 h5 h6
    · have : 0 ≤ 1 / (2 * (k : ℝ)) := by positivity
      linarith
    · linarith
    · linarith
    · have hdiff : (u + -1) - (u - u ^ 2 / (2 * (k : ℝ)) + (1 - u / (k : ℝ)) * (-1) - 1 / (2 * (k : ℝ))) =
          (u - 1) ^ 2 / (2 * (k : ℝ)) := by
        field_simp; ring
      have hnn : 0 ≤ (u - 1) ^ 2 / (2 * (k : ℝ)) := by positivity
      linarith
    · have hEq : u - u ^ 2 / (2 * (k : ℝ)) + (1 - u / (k : ℝ)) * (-1) - 1 / (2 * (k : ℝ)) =
          (u + -1) - (u + -1) ^ 2 / (2 * (k : ℝ)) := by
        field_simp; ring
      linarith
    · linarith
    · linarith
    · have hku : 0 ≤ (k : ℝ) - (u + -1) := by linarith
      have hku1 : (k : ℝ) - (u + -1) ≤ 1 := by linarith
      have hsq : ((k : ℝ) - (u + -1)) ^ 2 ≤ 1 := by nlinarith
      have hdiv : ((k : ℝ) - (u + -1)) ^ 2 / (2 * (k : ℝ)) ≤ 1 / (2 * (k : ℝ)) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      have hEq : (u + -1) - (u + -1) ^ 2 / (2 * (k : ℝ)) - ((k : ℝ) / 2) =
          -(((k : ℝ) - (u + -1)) ^ 2 / (2 * (k : ℝ))) := by
        field_simp; ring
      linarith
    · have : 0 ≤ 1 / (2 * (k : ℝ)) := by positivity
      linarith

private def corrScore {Ω : Type*} {t : ℕ} (f : Ω → Bool) (hs : Fin t → Ω → Bool) (x : Ω) : ℝ :=
  ∑ j : Fin t, corrBit f (hs j) x

private theorem majVote_eq_of_corrScore_pos {Ω : Type*} {t : ℕ} (f : Ω → Bool)
    (hs : Fin t → Ω → Bool) (x : Ω) (hpos : 0 < corrScore f hs x) :
    majVote hs x = f x := by
  let cTrue := (Finset.univ.filter fun j : Fin t => hs j x = true).card
  have hscore : corrScore f hs x =
      if f x = true then 2 * (cTrue : ℝ) - (t : ℝ) else (t : ℝ) - 2 * (cTrue : ℝ) := by
    unfold corrScore corrBit
    cases hfx : f x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hterm : ∀ j : Fin t, (if hs j x = false then (1 : ℝ) else -1) =
          1 - (if hs j x = true then (2 : ℝ) else 0) := by
        intro j; cases hs j x <;> norm_num
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite,
        Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      dsimp only [cTrue]; ring
    · simp only [↓reduceIte]
      have hterm : ∀ j : Fin t, (if hs j x = true then (1 : ℝ) else -1) =
          (if hs j x = true then (2 : ℝ) else 0) - 1 := by
        intro j; cases hs j x <;> norm_num
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite,
        Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      dsimp only [cTrue]; ring
  rw [hscore] at hpos
  unfold majVote
  cases hfx : f x
  · simp only [hfx, Bool.false_eq_true, ↓reduceIte] at hpos
    have hlt : 2 * cTrue < t := by
      have : (2 * cTrue : ℝ) < (t : ℝ) := by linarith
      exact_mod_cast this
    have hnot : ¬ (t < 2 * cTrue) := by omega
    simp [cTrue, hnot]
  · simp only [hfx, ↓reduceIte] at hpos
    have hgt : t < 2 * cTrue := by
      have : (t : ℝ) < (2 * cTrue : ℝ) := by linarith
      exact_mod_cast this
    simp [cTrue, hgt]

/-- **Impagliazzo's (1995) Hardcore-Set Lemma (Measure Form):**
If NO majority of `t ≤ impagliazzoRounds δ ε` predictors from `𝒞` computes `f` on strictly more
than `(1 - δ) |Ω|` inputs, then there exists a `δ`-density measure `μ` on `Ω` such that EVERY
predictor `h ∈ 𝒞` has `μ`-weighted correlation at most `ε`. -/
theorem impagliazzo_hardcore_measure {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → Bool) (𝒞 : Set (Ω → Bool)) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hhard : ∀ (t : ℕ), t ≤ impagliazzoRounds δ ε →
      ∀ (hs : Fin t → Ω → Bool), (∀ j : Fin t, hs j ∈ 𝒞) →
        ((Finset.univ.filter fun x : Ω => majVote hs x = f x).card : ℝ) ≤
          (1 - δ) * (Fintype.card Ω : ℝ)) :
    ∃ μ : Ω → ℝ, IsHardcoreMeasure f 𝒞 δ ε μ := by
  by_contra hno
  have hbeat : ∀ μ : Ω → ℝ, IsDensityMeasure δ μ →
      ∃ h ∈ 𝒞, ε * ∑ x : Ω, μ x < ∑ x : Ω, μ x * corrBit f h x := by
    intro μ hμ
    by_contra hall
    push Not at hall
    exact hno ⟨μ, hμ, hall⟩
  let k := impagliazzoThreshold δ ε
  let T := impagliazzoRounds δ ε
  have hεδ_pos : 0 < ε * δ := mul_pos hε hδ
  have hk_ge_inv : 1 / (ε * δ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_pos_real : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk_ge_inv
  have hk1 : 1 ≤ k := by
    have : 0 < k := by exact_mod_cast hk_pos_real
    omega
  have hgap : ε * δ / 2 ≤ ε * δ - 1 / (2 * (k : ℝ)) := by
    have h1 : 1 / (2 * (k : ℝ)) ≤ ε * δ / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 1 ≤ (k : ℝ) * (ε * δ) := by
        have := (div_le_iff₀ hεδ_pos).mp hk_ge_inv
        linarith
      linarith
    linarith
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hbuild : ∀ t : ℕ, t ≤ T →
      ∃ hs : Fin t → Ω → Bool, (∀ j : Fin t, hs j ∈ 𝒞) ∧
        (t : ℝ) * (Fintype.card Ω : ℝ) * (ε * δ - 1 / (2 * (k : ℝ))) ≤
          ∑ x : Ω, impPotential k (corrScore f hs x) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
      simp [corrScore, impPotential_zero]
    | succ t ih =>
      intro ht
      obtain ⟨hs, hhs_mem, hhs_pot⟩ := ih (Nat.le_of_succ_le ht)
      let μ : Ω → ℝ := fun x => clipWeight k (corrScore f hs x)
      have hμ_dense : IsDensityMeasure δ μ := by
        refine ⟨fun x => clipWeight_bounds k hk1 _, ?_⟩
        by_contra hlt
        push Not at hlt
        have hbad_le : ((Finset.univ.filter fun x : Ω => corrScore f hs x ≤ 0).card : ℝ) ≤
            ∑ x : Ω, μ x := by
          calc ((Finset.univ.filter fun x : Ω => corrScore f hs x ≤ 0).card : ℝ)
              = ∑ _x ∈ Finset.univ.filter fun x : Ω => corrScore f hs x ≤ 0, (1 : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            _ = ∑ x ∈ Finset.univ.filter fun x : Ω => corrScore f hs x ≤ 0, μ x := by
                  refine Finset.sum_congr rfl fun x hx => ?_
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                  simp [μ, clipWeight, hx]
            _ ≤ ∑ x : Ω, μ x := Finset.sum_le_univ_sum_of_nonneg fun x =>
                  (clipWeight_bounds k hk1 _).1
        have hgood_sub : (Finset.univ.filter fun x : Ω => ¬ (corrScore f hs x ≤ 0)) ⊆
            Finset.univ.filter fun x : Ω => majVote hs x = f x := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx ⊢
          exact majVote_eq_of_corrScore_pos f hs x hx
        have hpart : ((Finset.univ.filter fun x : Ω => corrScore f hs x ≤ 0).card : ℝ) +
            ((Finset.univ.filter fun x : Ω => ¬ (corrScore f hs x ≤ 0)).card : ℝ) =
              (Fintype.card Ω : ℝ) := by
          exact_mod_cast (card_filter_add_not (Finset.univ : Finset Ω)
            (fun x => corrScore f hs x ≤ 0)).trans (Finset.card_univ)
        have hgood_ge : ((Finset.univ.filter fun x : Ω => ¬ (corrScore f hs x ≤ 0)).card : ℝ) ≤
            ((Finset.univ.filter fun x : Ω => majVote hs x = f x).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hgood_sub
        have hfail := hhard t (Nat.le_of_succ_le ht) hs hhs_mem
        linarith
      obtain ⟨h, hh_mem, hh_corr⟩ := hbeat μ hμ_dense
      let hs' : Fin (t + 1) → Ω → Bool := Fin.snoc hs h
      refine ⟨hs', ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simpa [hs'] using hh_mem
        · simpa [hs'] using hhs_mem j'
      · have hstep_x : ∀ x : Ω,
            impPotential k (corrScore f hs x) + μ x * corrBit f h x - 1 / (2 * (k : ℝ)) ≤
              impPotential k (corrScore f hs' x) := by
          intro x
          have hsc : corrScore f hs' x = corrScore f hs x + corrBit f h x := by
            unfold corrScore
            rw [Fin.sum_univ_castSucc]
            have h1 : ∀ j : Fin t, hs' j.castSucc = hs j := fun j => by
              simp [hs', Fin.snoc_castSucc]
            have h2 : hs' (Fin.last t) = h := by simp [hs', Fin.snoc_last]
            simp_rw [h1, h2]
          rw [hsc]
          apply impPotential_step k hk1
          unfold corrBit
          by_cases heq : h x = f x <;> simp [heq]
        have hsum_step := Finset.sum_le_sum (s := Finset.univ) fun x _ => hstep_x x
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul] at hsum_step
        have hcorr_lower : ε * δ * (Fintype.card Ω : ℝ) ≤ ∑ x : Ω, μ x * corrBit f h x := by
          have : ε * (δ * (Fintype.card Ω : ℝ)) ≤ ε * ∑ x : Ω, μ x :=
            mul_le_mul_of_nonneg_left hμ_dense.2 (le_of_lt hε)
          linarith
        push_cast
        linarith
  obtain ⟨hsT, _, hpotT⟩ := hbuild T le_rfl
  have hpot_upper : ∑ x : Ω, impPotential k (corrScore f hsT x) ≤
      (Fintype.card Ω : ℝ) * ((k : ℝ) / 2) := by
    calc ∑ x : Ω, impPotential k (corrScore f hsT x)
        ≤ ∑ _x : Ω, ((k : ℝ) / 2) := Finset.sum_le_sum fun x _ => impPotential_le k hk1 _
      _ = (Fintype.card Ω : ℝ) * ((k : ℝ) / 2) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hT_gt : (k : ℝ) / (ε * δ) < (T : ℝ) := by
    dsimp only [T, impagliazzoRounds]
    exact_mod_cast Nat.lt_floor_add_one ((k : ℝ) / (ε * δ))
  have hT_mul : (k : ℝ) / 2 < (T : ℝ) * (ε * δ / 2) := by
    have h1 := (div_lt_iff₀ hεδ_pos).mp hT_gt
    linarith
  have hcontra : (Fintype.card Ω : ℝ) * ((k : ℝ) / 2) <
      (T : ℝ) * (Fintype.card Ω : ℝ) * (ε * δ - 1 / (2 * (k : ℝ))) := by
    have h1 : (Fintype.card Ω : ℝ) * ((k : ℝ) / 2) < (Fintype.card Ω : ℝ) * ((T : ℝ) * (ε * δ / 2)) :=
      mul_lt_mul_of_pos_left hT_mul hcard_pos
    have h2 : (T : ℝ) * (Fintype.card Ω : ℝ) * (ε * δ / 2) ≤
        (T : ℝ) * (Fintype.card Ω : ℝ) * (ε * δ - 1 / (2 * (k : ℝ))) :=
      mul_le_mul_of_nonneg_left hgap (by positivity)
    linarith
  linarith

/-! ### 3.2 Product-Bernoulli Rounding: Hardcore Measure to Explicit Hardcore Subset -/

private def bernWeight {Ω : Type*} [DecidableEq Ω] (μ : Ω → ℝ) (S H : Finset Ω) : ℝ :=
  (∏ x ∈ H, μ x) * (∏ x ∈ S \ H, (1 - μ x))

private theorem bernWeight_nonneg {Ω : Type*} [DecidableEq Ω] {μ : Ω → ℝ}
    (hμ : ∀ x, 0 ≤ μ x ∧ μ x ≤ 1) (S H : Finset Ω) :
    0 ≤ bernWeight μ S H := by
  unfold bernWeight
  exact mul_nonneg (Finset.prod_nonneg fun x _ => (hμ x).1)
    (Finset.prod_nonneg fun x _ => by linarith [(hμ x).2])

private theorem sum_bernWeight {Ω : Type*} [DecidableEq Ω] (μ : Ω → ℝ) (S : Finset Ω) :
    ∑ H ∈ S.powerset, bernWeight μ S H = 1 := by
  unfold bernWeight
  rw [← Finset.prod_add]
  have h1 : ∀ x ∈ S, μ x + (1 - μ x) = 1 := fun x _ => by ring
  rw [Finset.prod_congr rfl h1, Finset.prod_const_one]

private theorem insert_sdiff_insert_of_notMem {Ω : Type*} [DecidableEq Ω]
    {y : Ω} {S H : Finset Ω} (hy : y ∉ S) :
    insert y S \ insert y H = S \ H := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨rfl | hxS, hxy, hxH⟩
    · exact absurd rfl hxy
    · exact ⟨hxS, hxH⟩
  · rintro ⟨hxS, hxH⟩
    refine ⟨Or.inr hxS, ?_, hxH⟩
    rintro rfl
    exact hy hxS

private theorem sum_bernWeight_linear {Ω : Type*} [DecidableEq Ω]
    (μ a : Ω → ℝ) (S : Finset Ω) :
    ∑ H ∈ S.powerset, bernWeight μ S H * (∑ x ∈ H, a x) = ∑ x ∈ S, μ x * a x := by
  induction S using Finset.induction_on with
  | empty => simp [bernWeight]
  | @insert y S hy ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hpart1 : ∑ H ∈ S.powerset, bernWeight μ (insert y S) H * (∑ x ∈ H, a x) =
            (1 - μ y) * ∑ H ∈ S.powerset, bernWeight μ S H * (∑ x ∈ H, a x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun H hH => ?_
          have hyH : y ∉ H := fun h => hy (Finset.mem_powerset.mp hH h)
          have hsdiff : insert y S \ H = insert y (S \ H) := Finset.insert_sdiff_of_notMem S hyH
          have hySdiff : y ∉ S \ H := fun h => hy (Finset.mem_sdiff.mp h).1
          unfold bernWeight
          rw [hsdiff, Finset.prod_insert hySdiff]
          ring
        have hpart2 : ∑ H ∈ S.powerset,
            bernWeight μ (insert y S) (insert y H) * (∑ x ∈ insert y H, a x) =
            μ y * (a y * ∑ H ∈ S.powerset, bernWeight μ S H +
              ∑ H ∈ S.powerset, bernWeight μ S H * (∑ x ∈ H, a x)) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun H hH => ?_
          have hyH : y ∉ H := fun h => hy (Finset.mem_powerset.mp hH h)
          have hsdiff : insert y S \ insert y H = S \ H := insert_sdiff_insert_of_notMem hy
          unfold bernWeight
          rw [Finset.prod_insert hyH, hsdiff, Finset.sum_insert hyH]
          ring
        rw [hpart1, hpart2, ih, sum_bernWeight, Finset.sum_insert hy]
        ring
      · intro A hA B hB hEq
        have hyA : y ∉ A := fun h => hy (Finset.mem_powerset.mp hA h)
        have hyB : y ∉ B := fun h => hy (Finset.mem_powerset.mp hB h)
        have := congrArg (fun T => T.erase y) hEq
        rwa [Finset.erase_insert hyA, Finset.erase_insert hyB] at this
    · rw [Finset.disjoint_left]
      intro T hT hTim
      obtain ⟨H, _, rfl⟩ := Finset.mem_image.mp hTim
      exact hy (Finset.mem_powerset.mp hT (Finset.mem_insert_self y H))

private theorem sum_bernWeight_var {Ω : Type*} [DecidableEq Ω]
    (μ a : Ω → ℝ) (S : Finset Ω) :
    ∑ H ∈ S.powerset, bernWeight μ S H * (∑ x ∈ H, a x - ∑ x ∈ S, μ x * a x) ^ 2 =
      ∑ x ∈ S, μ x * (1 - μ x) * (a x) ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp [bernWeight]
  | @insert y S hy ih =>
    let m := ∑ x ∈ S, μ x * a x
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hpart1 : ∑ H ∈ S.powerset,
            bernWeight μ (insert y S) H * (∑ x ∈ H, a x - ∑ x ∈ insert y S, μ x * a x) ^ 2 =
            (1 - μ y) * (∑ H ∈ S.powerset, bernWeight μ S H * (∑ x ∈ H, a x - m) ^ 2 +
              (-2 * μ y * a y) * (∑ H ∈ S.powerset, bernWeight μ S H * (∑ x ∈ H, a x - m)) +
              (μ y * a y) ^ 2 * ∑ H ∈ S.powerset, bernWeight μ S H) := by
          rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun H hH => ?_
          have hyH : y ∉ H := fun h => hy (Finset.mem_powerset.mp hH h)
          have hsdiff : insert y S \ H = insert y (S \ H) := Finset.insert_sdiff_of_notMem S hyH
          have hySdiff : y ∉ S \ H := fun h => hy (Finset.mem_sdiff.mp h).1
          unfold bernWeight
          rw [hsdiff, Finset.prod_insert hySdiff, Finset.sum_insert hy]
          dsimp only [m]
          ring
        have hpart2 : ∑ H ∈ S.powerset,
            bernWeight μ (insert y S) (insert y H) *
              (∑ x ∈ insert y H, a x - ∑ x ∈ insert y S, μ x * a x) ^ 2 =
            μ y * (∑ H ∈ S.powerset, bernWeight μ S H * (∑ x ∈ H, a x - m) ^ 2 +
              (2 * (1 - μ y) * a y) * (∑ H ∈ S.powerset, bernWeight μ S H * (∑ x ∈ H, a x - m)) +
              ((1 - μ y) * a y) ^ 2 * ∑ H ∈ S.powerset, bernWeight μ S H) := by
          rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun H hH => ?_
          have hyH : y ∉ H := fun h => hy (Finset.mem_powerset.mp hH h)
          have hsdiff : insert y S \ insert y H = S \ H := insert_sdiff_insert_of_notMem hy
          unfold bernWeight
          rw [Finset.prod_insert hyH, hsdiff, Finset.sum_insert hyH, Finset.sum_insert hy]
          dsimp only [m]
          ring
        have hcent : ∑ H ∈ S.powerset, bernWeight μ S H * (∑ x ∈ H, a x - m) = 0 := by
          calc ∑ H ∈ S.powerset, bernWeight μ S H * (∑ x ∈ H, a x - m)
              = ∑ H ∈ S.powerset, (bernWeight μ S H * (∑ x ∈ H, a x) - bernWeight μ S H * m) :=
                  Finset.sum_congr rfl fun _ _ => mul_sub _ _ _
            _ = (∑ H ∈ S.powerset, bernWeight μ S H * (∑ x ∈ H, a x)) -
                  (∑ H ∈ S.powerset, bernWeight μ S H) * m := by
                  rw [Finset.sum_sub_distrib, Finset.sum_mul]
            _ = m - 1 * m := by rw [sum_bernWeight_linear, sum_bernWeight]
            _ = 0 := by ring
        rw [hpart1, hpart2, ih, hcent, sum_bernWeight, Finset.sum_insert hy]
        ring
      · intro A hA B hB hEq
        have hyA : y ∉ A := fun h => hy (Finset.mem_powerset.mp hA h)
        have hyB : y ∉ B := fun h => hy (Finset.mem_powerset.mp hB h)
        have := congrArg (fun T => T.erase y) hEq
        rwa [Finset.erase_insert hyA, Finset.erase_insert hyB] at this
    · rw [Finset.disjoint_left]
      intro T hT hTim
      obtain ⟨H, _, rfl⟩ := Finset.mem_image.mp hTim
      exact hy (Finset.mem_powerset.mp hT (Finset.mem_insert_self y H))

private theorem bern_chebyshev {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {μ : Ω → ℝ} (hμ : ∀ x, 0 ≤ μ x ∧ μ x ≤ 1) (a : Ω → ℝ) {B t : ℝ}
    (ht : 0 < t) (ha : ∀ x : Ω, (a x) ^ 2 ≤ B) :
    ∑ H ∈ (Finset.univ.powerset.filter fun H : Finset Ω =>
        t < |∑ x ∈ H, a x - ∑ x : Ω, μ x * a x|), bernWeight μ Finset.univ H ≤
      (Fintype.card Ω : ℝ) * B / (4 * t ^ 2) := by
  let bad := Finset.univ.powerset.filter fun H : Finset Ω =>
    t < |∑ x ∈ H, a x - ∑ x : Ω, μ x * a x|
  have h1 : t ^ 2 * ∑ H ∈ bad, bernWeight μ Finset.univ H ≤
      ∑ H ∈ Finset.univ.powerset,
        bernWeight μ Finset.univ H * (∑ x ∈ H, a x - ∑ x : Ω, μ x * a x) ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ H ∈ bad, t ^ 2 * bernWeight μ Finset.univ H
        ≤ ∑ H ∈ bad, bernWeight μ Finset.univ H * (∑ x ∈ H, a x - ∑ x : Ω, μ x * a x) ^ 2 := by
            refine Finset.sum_le_sum fun H hH => ?_
            have hgt : t < |∑ x ∈ H, a x - ∑ x : Ω, μ x * a x| := (Finset.mem_filter.mp hH).2
            have hsq : t ^ 2 ≤ (∑ x ∈ H, a x - ∑ x : Ω, μ x * a x) ^ 2 := by
              rw [← sq_abs (∑ x ∈ H, a x - ∑ x : Ω, μ x * a x)]
              exact pow_le_pow_left₀ (le_of_lt ht) (le_of_lt hgt) 2
            have hw := bernWeight_nonneg hμ Finset.univ H
            nlinarith
      _ ≤ ∑ H ∈ Finset.univ.powerset,
            bernWeight μ Finset.univ H * (∑ x ∈ H, a x - ∑ x : Ω, μ x * a x) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun H _ _ =>
              mul_nonneg (bernWeight_nonneg hμ Finset.univ H) (sq_nonneg _)
  have hvar : ∑ H ∈ Finset.univ.powerset,
      bernWeight μ Finset.univ H * (∑ x ∈ H, a x - ∑ x : Ω, μ x * a x) ^ 2 ≤
      (Fintype.card Ω : ℝ) * B / 4 := by
    rw [sum_bernWeight_var]
    calc ∑ x : Ω, μ x * (1 - μ x) * (a x) ^ 2
        ≤ ∑ _x : Ω, B / 4 := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hq : μ x * (1 - μ x) ≤ 1 / 4 := by nlinarith [sq_nonneg (μ x - 1 / 2)]
            have hq0 : 0 ≤ μ x * (1 - μ x) := mul_nonneg (hμ x).1 (by linarith [(hμ x).2])
            have ha0 : 0 ≤ (a x) ^ 2 := sq_nonneg _
            nlinarith [ha x]
      _ = (Fintype.card Ω : ℝ) * B / 4 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * t ^ 2)]
  linarith

private theorem sum_union_le_of_nonneg {α : Type*} [DecidableEq α]
    (s t : Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private theorem sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg _ _ f hf).trans (add_le_add le_rfl ih)

/-- **Measure-to-Set Hardcore Rounding:** any `δ`-density `ε`-hardcore measure `μ` for `f`
against a finite family `ℱ` rounds via independent Bernoulli(`μ x`) sampling to an explicit
hardcore subset `H : Finset Ω` of size `≥ (δ/2) |Ω|` on which every `h ∈ ℱ` has correlation
at most `ε + η`, provided `|Ω|` exceeds `(|ℱ|·(1+ε)²/η² + 1) / δ²`. -/
theorem hardcore_measure_to_hardcore_set {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    (f : Ω → Bool) (ℱ : Finset (Ω → Bool)) {δ ε η : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε) (hη : 0 < η)
    {μ : Ω → ℝ} (hμ : IsHardcoreMeasure f (ℱ : Set (Ω → Bool)) δ ε μ)
    (hsize : 1 / (δ ^ 2 * (Fintype.card Ω : ℝ)) +
      (ℱ.card : ℝ) * (1 + ε) ^ 2 / (η ^ 2 * δ ^ 2 * (Fintype.card Ω : ℝ)) < 1) :
    ∃ H : Finset Ω,
      (δ / 2) * (Fintype.card Ω : ℝ) ≤ (H.card : ℝ) ∧
      ∀ h ∈ ℱ, ∑ x ∈ H, corrBit f h x ≤ (ε + η) * (H.card : ℝ) := by
  let N : ℝ := (Fintype.card Ω : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos (α := Ω))
  let badSize := Finset.univ.powerset.filter fun H : Finset Ω =>
    (H.card : ℝ) < (δ / 2) * N
  let badPred (h : Ω → Bool) := Finset.univ.powerset.filter fun H : Finset Ω =>
    η * (δ / 2) * N < ∑ x ∈ H, (corrBit f h x - ε)
  have hbadSize_sub : badSize ⊆ Finset.univ.powerset.filter fun H : Finset Ω =>
      (δ / 2) * N < |∑ x ∈ H, (1 : ℝ) - ∑ x : Ω, μ x * 1| := by
    intro H hH
    simp only [badSize, Finset.mem_filter] at hH ⊢
    refine ⟨hH.1, ?_⟩
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hμ_sum : δ * N ≤ ∑ x : Ω, μ x := hμ.1.2
    rw [abs_of_neg (by linarith)]
    linarith
  have hbadSize_prob : ∑ H ∈ badSize, bernWeight μ Finset.univ H ≤ 1 / (δ ^ 2 * N) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hbadSize_sub fun H _ _ =>
      bernWeight_nonneg hμ.1.1 Finset.univ H
    have h2 := bern_chebyshev hμ.1.1 (fun _ : Ω => (1 : ℝ)) (B := 1) (t := (δ / 2) * N)
      (by positivity) (fun _ => by norm_num)
    have hEq : N * 1 / (4 * ((δ / 2) * N) ^ 2) = 1 / (δ ^ 2 * N) := by
      field_simp; ring
    linarith
  have hbadPred_prob : ∀ h ∈ ℱ,
      ∑ H ∈ badPred h, bernWeight μ Finset.univ H ≤ (1 + ε) ^ 2 / (η ^ 2 * δ ^ 2 * N) := by
    intro h hh
    let a : Ω → ℝ := fun x => corrBit f h x - ε
    have hmean_le : ∑ x : Ω, μ x * a x ≤ 0 := by
      have hcorr := hμ.2 h hh
      have hrew : ∑ x : Ω, μ x * a x = (∑ x : Ω, μ x * corrBit f h x) - ε * ∑ x : Ω, μ x := by
        dsimp only [a]
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun x _ => by ring
      linarith
    have hsub : badPred h ⊆ Finset.univ.powerset.filter fun H : Finset Ω =>
        η * (δ / 2) * N < |∑ x ∈ H, a x - ∑ x : Ω, μ x * a x| := by
      intro H hH
      simp only [badPred, Finset.mem_filter] at hH ⊢
      refine ⟨hH.1, ?_⟩
      have hpos : 0 < ∑ x ∈ H, a x - ∑ x : Ω, μ x * a x := by
        have : 0 < η * (δ / 2) * N := by positivity
        linarith
      rw [abs_of_pos hpos]
      linarith
    have ha_sq : ∀ x : Ω, (a x) ^ 2 ≤ (1 + ε) ^ 2 := by
      intro x
      dsimp only [a, corrBit]
      split_ifs <;> nlinarith
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun H _ _ =>
      bernWeight_nonneg hμ.1.1 Finset.univ H
    have h2 := bern_chebyshev hμ.1.1 a (B := (1 + ε) ^ 2) (t := η * (δ / 2) * N)
      (by positivity) ha_sq
    have hEq : N * (1 + ε) ^ 2 / (4 * (η * (δ / 2) * N) ^ 2) = (1 + ε) ^ 2 / (η ^ 2 * δ ^ 2 * N) := by
      field_simp; ring
    linarith
  let allBad := badSize ∪ ℱ.biUnion badPred
  have hallBad_lt : ∑ H ∈ allBad, bernWeight μ Finset.univ H < 1 := by
    have hU1 : ∑ H ∈ allBad, bernWeight μ Finset.univ H ≤
        (∑ H ∈ badSize, bernWeight μ Finset.univ H) +
          ∑ H ∈ ℱ.biUnion badPred, bernWeight μ Finset.univ H :=
      sum_union_le_of_nonneg _ _ _ fun H => bernWeight_nonneg hμ.1.1 Finset.univ H
    have hU2 : ∑ H ∈ ℱ.biUnion badPred, bernWeight μ Finset.univ H ≤
        ∑ h ∈ ℱ, ∑ H ∈ badPred h, bernWeight μ Finset.univ H :=
      sum_biUnion_le_of_nonneg _ _ _ fun H => bernWeight_nonneg hμ.1.1 Finset.univ H
    have hU3 : ∑ h ∈ ℱ, ∑ H ∈ badPred h, bernWeight μ Finset.univ H ≤
        (ℱ.card : ℝ) * ((1 + ε) ^ 2 / (η ^ 2 * δ ^ 2 * N)) := by
      calc ∑ h ∈ ℱ, ∑ H ∈ badPred h, bernWeight μ Finset.univ H
          ≤ ∑ _h ∈ ℱ, ((1 + ε) ^ 2 / (η ^ 2 * δ ^ 2 * N)) :=
            Finset.sum_le_sum hbadPred_prob
        _ = (ℱ.card : ℝ) * ((1 + ε) ^ 2 / (η ^ 2 * δ ^ 2 * N)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hmul : (ℱ.card : ℝ) * ((1 + ε) ^ 2 / (η ^ 2 * δ ^ 2 * N)) =
        (ℱ.card : ℝ) * (1 + ε) ^ 2 / (η ^ 2 * δ ^ 2 * N) := by ring
    linarith
  have hallBad_sub : allBad ⊆ Finset.univ.powerset := by
    refine Finset.union_subset (Finset.filter_subset _ _) ?_
    exact Finset.biUnion_subset.mpr fun h _ => Finset.filter_subset _ _
  have hex : ∃ H ∈ Finset.univ.powerset, H ∉ allBad := by
    by_contra hnone
    push Not at hnone
    have heq : allBad = Finset.univ.powerset :=
      Finset.Subset.antisymm hallBad_sub fun H hH => hnone H hH
    rw [heq, sum_bernWeight] at hallBad_lt
    exact lt_irrefl 1 hallBad_lt
  obtain ⟨H, _, hH_good⟩ := hex
  simp only [allBad, Finset.mem_union, Finset.mem_biUnion, not_or, not_exists, not_and] at hH_good
  rcases hH_good with ⟨hH_size, hH_preds⟩
  have hcard : (δ / 2) * N ≤ (H.card : ℝ) := by
    by_contra hlt
    push Not at hlt
    exact hH_size (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ H), hlt⟩)
  refine ⟨H, hcard, fun h hh => ?_⟩
  have hnot_bad := hH_preds h hh
  have hle : ∑ x ∈ H, (corrBit f h x - ε) ≤ η * (δ / 2) * N := by
    by_contra hgt
    push Not at hgt
    exact hnot_bad (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ H), hgt⟩)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hle
  have hη_mul : η * ((δ / 2) * N) ≤ η * (H.card : ℝ) :=
    mul_le_mul_of_nonneg_left hcard (le_of_lt hη)
  linarith

/-! ### 3.3 Yao's XOR Lemma from a Hardcore Measure -/

/-- `k`-fold XOR of a Boolean predicate `f : Ω → Bool` on a `k`-tuple `xs : Fin k → Ω`. -/
def xorFoldGen {Ω : Type*} (f : Ω → Bool) (k : ℕ) (xs : Fin k → Ω) : Bool :=
  (List.finRange k).foldl (fun acc i => xor acc (f (xs i))) false

/-- `k`-fold XOR on the Boolean cube `Fin n → Bool`. -/
def xorFold {n : ℕ} (f : (Fin n → Bool) → Bool) (k : ℕ) (xs : Fin k → Fin n → Bool) : Bool :=
  xorFoldGen f k xs

/-- Insert `x : Ω` at coordinate `i₀ : Fin k` while keeping all other coordinates from `rest`. -/
def insertTuple {Ω : Type*} {k : ℕ} (i₀ : Fin k) (rest : {j : Fin k // j ≠ i₀} → Ω)
    (x : Ω) : Fin k → Ω :=
  fun i => if h : i = i₀ then x else rest ⟨i, h⟩

private theorem list_foldl_xor_init {α : Type*} (g : α → Bool) (L : List α) (init : Bool) :
    L.foldl (fun acc a => xor acc (g a)) init =
      xor init (L.foldl (fun acc a => xor acc (g a)) false) := by
  induction L generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (xor init (g a)), ih (g a), Bool.xor_assoc]

private def finsetXor {α : Type*} (s : Finset α) (g : α → Bool) : Bool :=
  haveI : Std.Commutative xor := ⟨Bool.xor_comm⟩
  haveI : Std.Associative xor := ⟨Bool.xor_assoc⟩
  s.fold xor false g

private theorem list_foldl_xor_eq_finsetXor {α : Type*} [DecidableEq α]
    (g : α → Bool) (L : List α) (hnd : L.Nodup) :
    L.foldl (fun acc a => xor acc (g a)) false = finsetXor L.toFinset g := by
  have : Std.Commutative xor := ⟨Bool.xor_comm⟩
  have : Std.Associative xor := ⟨Bool.xor_assoc⟩
  induction L with
  | nil => simp [finsetXor]
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons, Bool.false_xor]
    rw [list_foldl_xor_init, ih hnd.2]
    unfold finsetXor
    rw [List.toFinset_cons, Finset.fold_insert (by simpa using hnd.1)]

private theorem xorFoldGen_split {Ω : Type*} {k : ℕ} (f : Ω → Bool)
    (i₀ : Fin k) (rest : {j : Fin k // j ≠ i₀} → Ω) (x : Ω) :
    xorFoldGen f k (insertTuple i₀ rest x) =
      xor (finsetXor (Finset.univ.erase i₀) fun j =>
            if h : j = i₀ then false else f (rest ⟨j, h⟩))
        (f x) := by
  have : Std.Commutative xor := ⟨Bool.xor_comm⟩
  have : Std.Associative xor := ⟨Bool.xor_assoc⟩
  unfold xorFoldGen
  rw [list_foldl_xor_eq_finsetXor _ (List.finRange k) (List.nodup_finRange k)]
  have hto : (List.finRange k).toFinset = (Finset.univ : Finset (Fin k)) := by
    ext j; simp
  rw [hto]
  unfold finsetXor
  have hins : (Finset.univ : Finset (Fin k)) = insert i₀ (Finset.univ.erase i₀) :=
    (Finset.insert_erase (Finset.mem_univ i₀)).symm
  rw [hins, Finset.fold_insert (Finset.notMem_erase i₀ _)]
  have hcongr : (Finset.univ.erase i₀).fold xor false (fun j => f (insertTuple i₀ rest x j)) =
      (Finset.univ.erase i₀).fold xor false (fun j => if h : j = i₀ then false else f (rest ⟨j, h⟩)) := by
    refine Finset.fold_congr fun j hj => ?_
    have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
    simp [insertTuple, hne]
  rw [hcongr]
  simp [insertTuple, Bool.xor_comm]

private theorem corrBit_xor_iff {Ω : Type*} (f : Ω → Bool) (P : Ω → Bool) (c : Bool) (x : Ω) :
    corrBit (fun y => xor c (f y)) P x = corrBit f (fun y => xor c (P y)) x := by
  unfold corrBit
  have hiff : (P x = xor c (f x)) ↔ (xor c (P x) = f x) := by
    cases c <;> cases f x <;> cases P x <;> decide
  simp [hiff]

/-- **Yao's XOR Lemma from a Hardcore Measure:**
If `μ` is a `δ`-density `ε`-hardcore measure for `f : Ω → Bool` against a predictor class `𝒞₁`,
and `P : (Fin k → Ω) → Bool` lands in `𝒞₁` under fixing any `k - 1` inputs and optionally negating
its output, then `P` predicts `xorFoldGen f k` with correlation at most `(1 - δ)^k + ε`
(agreement probability at most `1/2 + ((1 - δ)^k + ε)/2`). -/
theorem yao_xor_of_hardcore_measure {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → Bool) (𝒞₁ : Set (Ω → Bool)) {δ ε : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε0 : 0 ≤ ε)
    {μ : Ω → ℝ} (hμ : IsHardcoreMeasure f 𝒞₁ δ ε μ)
    (k : ℕ) (P : (Fin k → Ω) → Bool)
    (hclosed : ∀ (i₀ : Fin k) (rest : {j : Fin k // j ≠ i₀} → Ω) (neg : Bool),
      (fun x : Ω => xor neg (P (insertTuple i₀ rest x))) ∈ 𝒞₁) :
    (∑ xs : Fin k → Ω, corrBit (xorFoldGen f k) P xs) / (Fintype.card Ω : ℝ) ^ k ≤
        (1 - δ) ^ k + ε ∧
      ((Finset.univ.filter fun xs : Fin k → Ω => P xs = xorFoldGen f k xs).card : ℝ) /
          (Fintype.card Ω : ℝ) ^ k ≤
        1 / 2 + ((1 - δ) ^ k + ε) / 2 := by
  have _ := hδ0
  have _ := hδ1
  let N : ℝ := (Fintype.card Ω : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos (α := Ω))
  let pH : Ω → ℝ := fun x => μ x / N
  let pE : Ω → ℝ := fun x => (1 - μ x) / N
  have hpH_nn : ∀ x : Ω, 0 ≤ pH x := fun x => div_nonneg (hμ.1.1 x).1 (le_of_lt hN)
  have hpE_nn : ∀ x : Ω, 0 ≤ pE x := fun x => div_nonneg (by linarith [(hμ.1.1 x).2]) (le_of_lt hN)
  let δ' : ℝ := ∑ x : Ω, pH x
  have hδ'_sum : δ' + ∑ x : Ω, pE x = 1 := by
    dsimp only [δ', pH, pE]
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ x : Ω, μ x / N + (1 - μ x) / N = 1 / N := fun x => by field_simp; ring
    rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change N * (1 / N) = 1
    field_simp
  have hδ'_ge : δ ≤ δ' := by
    dsimp only [δ', pH]
    rw [← Finset.sum_div, le_div_iff₀ hN]
    exact hμ.1.2
  have hδ'_le : δ' ≤ 1 := by
    have hnn : 0 ≤ ∑ x : Ω, pE x := Finset.sum_nonneg fun x _ => hpE_nn x
    linarith
  have hpE_sum : ∑ x : Ω, pE x = 1 - δ' := by linarith
  have hcorr_bound : (∑ xs : Fin k → Ω, corrBit (xorFoldGen f k) P xs) / N ^ k ≤
      (1 - δ) ^ k + ε := by
    let W (S : Finset (Fin k)) : ℝ :=
      ∑ xs : Fin k → Ω,
        ((∏ i ∈ S, pH (xs i)) * (∏ i ∈ Finset.univ \ S, pE (xs i))) *
          corrBit (xorFoldGen f k) P xs
    have hdecomp : (∑ xs : Fin k → Ω, corrBit (xorFoldGen f k) P xs) / N ^ k =
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, W S := by
      have hterm : ∀ xs : Fin k → Ω,
          corrBit (xorFoldGen f k) P xs / N ^ k =
            ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
              ((∏ i ∈ S, pH (xs i)) * (∏ i ∈ Finset.univ \ S, pE (xs i))) *
                corrBit (xorFoldGen f k) P xs := by
        intro xs
        have hprod : ∏ i : Fin k, (pH (xs i) + pE (xs i)) = (1 / N) ^ k := by
          have h1 : ∀ i : Fin k, pH (xs i) + pE (xs i) = 1 / N := fun i => by
            dsimp only [pH, pE]; field_simp; ring
          rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
        rw [Finset.prod_add] at hprod
        rw [← Finset.sum_mul, hprod, one_div, inv_pow, div_eq_inv_mul, mul_comm]
      rw [Finset.sum_div, Finset.sum_congr rfl fun xs _ => hterm xs, Finset.sum_comm]
    rw [hdecomp]
    have hW_empty : W ∅ ≤ (1 - δ') ^ k := by
      dsimp only [W]
      calc ∑ xs : Fin k → Ω,
            ((∏ i ∈ (∅ : Finset (Fin k)), pH (xs i)) *
              (∏ i ∈ Finset.univ \ ∅, pE (xs i))) * corrBit (xorFoldGen f k) P xs
          ≤ ∑ xs : Fin k → Ω, ∏ i : Fin k, pE (xs i) := by
              refine Finset.sum_le_sum fun xs _ => ?_
              simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty]
              have hprod_nn : 0 ≤ ∏ i : Fin k, pE (xs i) :=
                Finset.prod_nonneg fun i _ => hpE_nn (xs i)
              have hcb_le : corrBit (xorFoldGen f k) P xs ≤ 1 := by
                unfold corrBit; split_ifs <;> norm_num
              nlinarith
        _ = ∏ _i : Fin k, ∑ x : Ω, pE x := (Fintype.prod_sum (fun (_ : Fin k) (x : Ω) => pE x)).symm
        _ = (1 - δ') ^ k := by rw [hpE_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hW_nonempty : ∀ S ∈ (Finset.univ : Finset (Fin k)).powerset, S ≠ ∅ →
        W S ≤ ε * ((∏ _i ∈ S, δ') * (∏ _i ∈ Finset.univ \ S, (1 - δ'))) := by
      intro S _ hSne
      obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
      let e : (Fin k → Ω) ≃ Ω × ({j : Fin k // j ≠ i₀} → Ω) := Equiv.funSplitAt i₀ Ω
      have he_symm : ∀ (x : Ω) (rest : {j : Fin k // j ≠ i₀} → Ω),
          e.symm (x, rest) = insertTuple i₀ rest x := by
        intro x rest
        funext j
        by_cases hj : j = i₀
        · subst hj; simp [e, insertTuple]
        · simp [e, insertTuple, hj]
      let gS : Fin k → Ω → ℝ := fun i x => if i ∈ S then pH x else pE x
      have hprod_eq : ∀ xs : Fin k → Ω,
          (∏ i ∈ S, pH (xs i)) * (∏ i ∈ Finset.univ \ S, pE (xs i)) =
            ∏ i : Fin k, gS i (xs i) := by
        intro xs
        symm
        dsimp only [gS]
        rw [Finset.prod_ite]
        congr 1
        · congr 1; ext i; simp
        · congr 1; ext i; simp
      have hW_rew : W S = ∑ rest : {j : Fin k // j ≠ i₀} → Ω,
          (∏ j : {j : Fin k // j ≠ i₀}, gS j.1 (rest j)) *
            ∑ x : Ω, pH x * corrBit (xorFoldGen f k) P (insertTuple i₀ rest x) := by
        dsimp only [W]
        simp_rw [hprod_eq]
        rw [← Equiv.sum_comp e.symm]
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun rest _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [he_symm]
        have hsplit_prod : ∏ i : Fin k, gS i (insertTuple i₀ rest x i) =
            pH x * ∏ j : {j : Fin k // j ≠ i₀}, gS j.1 (rest j) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
          congr 1
          · simp [gS, hi₀, insertTuple]
          · rw [Finset.prod_subtype (Finset.univ.erase i₀) (p := fun j => j ≠ i₀)
              (fun j => by simp)]
            refine Finset.prod_congr rfl fun j _ => ?_
            simp [insertTuple, j.2]
        rw [hsplit_prod]
        ring
      rw [hW_rew]
      have hinner : ∀ rest : {j : Fin k // j ≠ i₀} → Ω,
          ∑ x : Ω, pH x * corrBit (xorFoldGen f k) P (insertTuple i₀ rest x) ≤ ε * δ' := by
        intro rest
        let c : Bool := finsetXor (Finset.univ.erase i₀) fun j =>
          if h : j = i₀ then false else f (rest ⟨j, h⟩)
        let hPred : Ω → Bool := fun x => xor c (P (insertTuple i₀ rest x))
        have hmem : hPred ∈ 𝒞₁ := hclosed i₀ rest c
        have hcorr_eq : ∀ x : Ω,
            corrBit (xorFoldGen f k) P (insertTuple i₀ rest x) = corrBit f hPred x := by
          intro x
          change corrBit (fun y => xorFoldGen f k (insertTuple i₀ rest y))
            (fun y => P (insertTuple i₀ rest y)) x = _
          have hfun : (fun y => xorFoldGen f k (insertTuple i₀ rest y)) = (fun y => xor c (f y)) :=
            funext fun y => xorFoldGen_split f i₀ rest y
          rw [hfun]
          exact corrBit_xor_iff f (fun y => P (insertTuple i₀ rest y)) c x
        rw [Finset.sum_congr rfl fun x _ => by rw [hcorr_eq x]]
        have hhc := hμ.2 hPred hmem
        dsimp only [pH, δ']
        have hlhs : ∑ x : Ω, μ x / N * corrBit f hPred x =
            (∑ x : Ω, μ x * corrBit f hPred x) / N := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun x _ => by ring
        have hrhs : ε * ∑ x : Ω, μ x / N = (ε * ∑ x : Ω, μ x) / N := by
          rw [← Finset.sum_div]; ring
        rw [hlhs, hrhs]
        exact div_le_div_of_nonneg_right hhc (le_of_lt hN)
      calc ∑ rest : {j : Fin k // j ≠ i₀} → Ω,
            (∏ j : {j : Fin k // j ≠ i₀}, gS j.1 (rest j)) *
              ∑ x : Ω, pH x * corrBit (xorFoldGen f k) P (insertTuple i₀ rest x)
          ≤ ∑ rest : {j : Fin k // j ≠ i₀} → Ω,
              (∏ j : {j : Fin k // j ≠ i₀}, gS j.1 (rest j)) * (ε * δ') := by
              refine Finset.sum_le_sum fun rest _ => ?_
              have hnn : 0 ≤ ∏ j : {j : Fin k // j ≠ i₀}, gS j.1 (rest j) :=
                Finset.prod_nonneg fun j _ => by
                  dsimp only [gS]; split_ifs
                  · exact hpH_nn _
                  · exact hpE_nn _
              exact mul_le_mul_of_nonneg_left (hinner rest) hnn
        _ = ε * (δ' * ∑ rest : {j : Fin k // j ≠ i₀} → Ω,
              ∏ j : {j : Fin k // j ≠ i₀}, gS j.1 (rest j)) := by
              rw [← Finset.sum_mul]; ring
        _ = ε * (δ' * ∏ j : {j : Fin k // j ≠ i₀}, ∑ x : Ω, gS j.1 x) := by
              rw [← Fintype.prod_sum (fun (j : {j : Fin k // j ≠ i₀}) (x : Ω) => gS j.1 x)]
        _ = ε * ((∏ _i ∈ S, δ') * (∏ _i ∈ Finset.univ \ S, (1 - δ'))) := by
              congr 1
              have hprod_all : δ' * ∏ j : {j : Fin k // j ≠ i₀}, ∑ x : Ω, gS j.1 x =
                  ∏ i : Fin k, ∑ x : Ω, gS i x := by
                rw [← Finset.mul_prod_erase Finset.univ (fun i => ∑ x : Ω, gS i x) (Finset.mem_univ i₀)]
                congr 1
                · simp [gS, hi₀, δ']
                · rw [Finset.prod_subtype (Finset.univ.erase i₀) (p := fun j => j ≠ i₀)
                    (fun j => by simp)]
              rw [hprod_all]
              have hval : ∀ i : Fin k, (∑ x : Ω, gS i x) = if i ∈ S then δ' else 1 - δ' := by
                intro i
                dsimp only [gS]
                split_ifs
                · rfl
                · exact hpE_sum
              rw [Finset.prod_congr rfl fun i _ => hval i, Finset.prod_ite]
              congr 1
              · congr 1; ext i; simp
              · congr 1; ext i; simp
    have hsplit_empty : ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, W S =
        W ∅ + ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, W S :=
      (Finset.add_sum_erase _ W (Finset.empty_mem_powerset _)).symm
    rw [hsplit_empty]
    have hsum_nonempty : ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, W S ≤
        ε * (1 - (1 - δ') ^ k) := by
      calc ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅, W S
          ≤ ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
              ε * ((∏ _i ∈ S, δ') * (∏ _i ∈ Finset.univ \ S, (1 - δ'))) :=
            Finset.sum_le_sum fun S hS =>
              hW_nonempty S (Finset.mem_of_mem_erase hS) (Finset.ne_of_mem_erase hS)
        _ = ε * ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
              ((∏ _i ∈ S, δ') * (∏ _i ∈ Finset.univ \ S, (1 - δ'))) :=
            (Finset.mul_sum _ _ _).symm
        _ = ε * (1 - (1 - δ') ^ k) := by
            congr 1
            have htot : ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
                ((∏ _i ∈ S, δ') * (∏ _i ∈ Finset.univ \ S, (1 - δ'))) = 1 := by
              rw [← Finset.prod_add]
              simp
            have hsplit2 := Finset.add_sum_erase (Finset.univ : Finset (Fin k)).powerset
              (fun S => (∏ _i ∈ S, δ') * (∏ _i ∈ Finset.univ \ S, (1 - δ')))
              (Finset.empty_mem_powerset _)
            rw [htot] at hsplit2
            have hempty_term : (∏ _i ∈ (∅ : Finset (Fin k)), δ') *
                (∏ _i ∈ Finset.univ \ (∅ : Finset (Fin k)), (1 - δ')) = (1 - δ') ^ k := by
              simp [Finset.prod_const]
            rw [hempty_term] at hsplit2
            linarith
    have hpow_le : (1 - δ') ^ k ≤ (1 - δ) ^ k :=
      pow_le_pow_left₀ (by linarith) (by linarith) k
    have hpow_nn : 0 ≤ (1 - δ') ^ k := pow_nonneg (by linarith) k
    nlinarith
  refine ⟨hcorr_bound, ?_⟩
  have hrel : (∑ xs : Fin k → Ω, corrBit (xorFoldGen f k) P xs) =
      2 * ((Finset.univ.filter fun xs : Fin k → Ω => P xs = xorFoldGen f k xs).card : ℝ) -
        N ^ k := by
    have hterm : ∀ xs : Fin k → Ω,
        corrBit (xorFoldGen f k) P xs =
          (if P xs = xorFoldGen f k xs then (2 : ℝ) else 0) - 1 := by
      intro xs; unfold corrBit; split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun xs _ => hterm xs, Finset.sum_sub_distrib, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one, Nat.cast_pow]
    ring
  rw [hrel, sub_div, div_self (by positivity : N ^ k ≠ 0)] at hcorr_bound
  have h2 : 2 * ((Finset.univ.filter fun xs : Fin k → Ω => P xs = xorFoldGen f k xs).card : ℝ) / N ^ k =
      2 * (((Finset.univ.filter fun xs : Fin k → Ω => P xs = xorFoldGen f k xs).card : ℝ) / N ^ k) := by
    ring
  linarith

/-! ### 3.4 `Cslib` `BoolCircuit` Combinators: Constant-Propagating Restriction (`+1` Gate) & Polynomial Majority (`O(T²)`) -/

/-- Pack a `k`-tuple of `n`-bit vectors into a single `(k * n)`-bit vector. -/
def packTuple {k n : ℕ} (xs : Fin k → Fin n → Bool) : Fin (k * n) → Bool :=
  fun idx => xs (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Evaluate an input substitution map `inMap : Fin N → Bool ⊕ Fin m` at `y : Fin m → Bool`. -/
def evalInMap {N m : ℕ} (inMap : Fin N → Bool ⊕ Fin m) (y : Fin m → Bool) : Fin N → Bool :=
  fun i => match inMap i with
    | .inl b => b
    | .inr j => y j

/-- State of constant-propagating circuit restriction for a `g`-gate De Morgan program. -/
structure RestrictedProg (N m g : ℕ) where
  size : ℕ
  size_le : size ≤ g
  prog : Program Boolean.signature m size
  env : Wire N g → Bool ⊕ Wire m size

/-- Evaluate a symbolic wire (`Bool ⊕ Wire m g'`) under a residual program `p'`. -/
def evalSymWire {m g' : ℕ} (p' : Program Boolean.signature m g') (y : Fin m → Bool) :
    Bool ⊕ Wire m g' → Bool
  | .inl b => b
  | .inr w => p'.trace Boolean.interpretation y w

def keepVal {N m g : ℕ} (rp : RestrictedProg N m g)
    (v : Bool ⊕ Wire m rp.size) : RestrictedProg N m (g + 1) where
  size := rp.size
  size_le := Nat.le_succ_of_le rp.size_le
  prog := rp.prog
  env := Wire.lastCases v rp.env

def emitGate {N m g : ℕ} (rp : RestrictedProg N m g)
    (line : Line Boolean.signature m rp.size) : RestrictedProg N m (g + 1) where
  size := rp.size + 1
  size_le := Nat.succ_le_succ rp.size_le
  prog := rp.prog.gate line
  env := Wire.lastCases (.inr (.gate (Fin.last rp.size)))
    (fun w => (rp.env w).map id Wire.castSucc)

def restrictStep {N m g : ℕ} (rp : RestrictedProg N m g)
    (line : Line Boolean.signature N g) : RestrictedProg N m (g + 1) :=
  match line with
  | ⟨.const b, _⟩ => keepVal rp (.inl b)
  | ⟨.not, ws⟩ =>
      match rp.env (ws 0) with
      | .inl b => keepVal rp (.inl !b)
      | .inr w => emitGate rp ⟨.not, fun _ => w⟩
  | ⟨.and, ws⟩ =>
      match rp.env (ws 0), rp.env (ws 1) with
      | .inl false, _ => keepVal rp (.inl false)
      | _, .inl false => keepVal rp (.inl false)
      | .inl true, v => keepVal rp v
      | v, .inl true => keepVal rp v
      | .inr w0, .inr w1 => emitGate rp ⟨.and, fun j => if j.val = 0 then w0 else w1⟩
  | ⟨.or, ws⟩ =>
      match rp.env (ws 0), rp.env (ws 1) with
      | .inl true, _ => keepVal rp (.inl true)
      | _, .inl true => keepVal rp (.inl true)
      | .inl false, v => keepVal rp v
      | v, .inl false => keepVal rp v
      | .inr w0, .inr w1 => emitGate rp ⟨.or, fun j => if j.val = 0 then w0 else w1⟩

def restrictProg {N m : ℕ} (inMap : Fin N → Bool ⊕ Fin m) :
    ∀ {g : ℕ}, Program Boolean.signature N g → RestrictedProg N m g
  | 0, .empty =>
      { size := 0
        size_le := le_rfl
        prog := .empty
        env := fun w => match w with
          | .input i => match inMap i with
              | .inl b => .inl b
              | .inr j => .inr (.input j)
          | .gate j => j.elim0 }
  | _ + 1, .gate p line => restrictStep (restrictProg inMap p) line

private theorem wire_lastCases_last {N g : ℕ} {α : Sort*}
    (last : α) (f : Wire N g → α) :
    Wire.lastCases last f (.gate (Fin.last g)) = last := by
  simp [Wire.lastCases]

private theorem wire_lastCases_castSucc {N g : ℕ} {α : Sort*}
    (last : α) (f : Wire N g → α) (w : Wire N g) :
    Wire.lastCases last f w.castSucc = f w := by
  cases w <;> simp [Wire.lastCases]

private theorem evalSymWire_keepVal {N m g : ℕ} (rp : RestrictedProg N m g)
    (v : Bool ⊕ Wire m rp.size) (y : Fin m → Bool) (w : Wire N g) :
    evalSymWire (keepVal rp v).prog y ((keepVal rp v).env w.castSucc) =
      evalSymWire rp.prog y (rp.env w) := by
  simp only [keepVal, wire_lastCases_castSucc]

private theorem evalSymWire_keepVal_last {N m g : ℕ} (rp : RestrictedProg N m g)
    (v : Bool ⊕ Wire m rp.size) (y : Fin m → Bool) :
    evalSymWire (keepVal rp v).prog y ((keepVal rp v).env (.gate (Fin.last g))) =
      evalSymWire rp.prog y v := by
  simp only [keepVal, wire_lastCases_last]

private theorem evalSymWire_emitGate_castSucc {N m g : ℕ} (rp : RestrictedProg N m g)
    (line : Line Boolean.signature m rp.size) (y : Fin m → Bool) (w : Wire N g) :
    evalSymWire (emitGate rp line).prog y ((emitGate rp line).env w.castSucc) =
      evalSymWire rp.prog y (rp.env w) := by
  simp only [emitGate, wire_lastCases_castSucc]
  cases hv : rp.env w with
  | inl b => rfl
  | inr w' =>
    simp only [Sum.map_inr, evalSymWire]
    exact Program.trace_gate_castSucc rp.prog line Boolean.interpretation y w'

private theorem evalSymWire_emitGate_last {N m g : ℕ} (rp : RestrictedProg N m g)
    (line : Line Boolean.signature m rp.size) (y : Fin m → Bool) :
    evalSymWire (emitGate rp line).prog y ((emitGate rp line).env (.gate (Fin.last g))) =
      line.eval Boolean.interpretation y (rp.prog.eval Boolean.interpretation y) := by
  simp only [emitGate, wire_lastCases_last, evalSymWire, Program.trace, Wire.elim_gate,
    Program.eval_gate_last]

private theorem evalSymWire_keepVal_eq {N m g : ℕ} (rp : RestrictedProg N m g)
    (v : Bool ⊕ Wire m rp.size) (p : Program Boolean.signature N g) (line : Line Boolean.signature N g)
    (inMap : Fin N → Bool ⊕ Fin m) (y : Fin m → Bool)
    (ih : ∀ w : Wire N g, evalSymWire rp.prog y (rp.env w) =
      p.trace Boolean.interpretation (evalInMap inMap y) w)
    (hlast : evalSymWire rp.prog y v =
      (p.gate line).trace Boolean.interpretation (evalInMap inMap y) (.gate (Fin.last g)))
    (w : Wire N (g + 1)) :
    evalSymWire (keepVal rp v).prog y ((keepVal rp v).env w) =
      (p.gate line).trace Boolean.interpretation (evalInMap inMap y) w := by
  refine Wire.lastCases ?_ (fun w' => ?_) w
  · exact (evalSymWire_keepVal_last rp v y).trans hlast
  · rw [Program.trace_gate_castSucc]; exact (evalSymWire_keepVal rp v y w').trans (ih w')

private theorem evalSymWire_emitGate_eq {N m g : ℕ} (rp : RestrictedProg N m g)
    (newLine : Line Boolean.signature m rp.size) (p : Program Boolean.signature N g)
    (line : Line Boolean.signature N g) (inMap : Fin N → Bool ⊕ Fin m) (y : Fin m → Bool)
    (ih : ∀ w : Wire N g, evalSymWire rp.prog y (rp.env w) =
      p.trace Boolean.interpretation (evalInMap inMap y) w)
    (hlast : newLine.eval Boolean.interpretation y (rp.prog.eval Boolean.interpretation y) =
      (p.gate line).trace Boolean.interpretation (evalInMap inMap y) (.gate (Fin.last g)))
    (w : Wire N (g + 1)) :
    evalSymWire (emitGate rp newLine).prog y ((emitGate rp newLine).env w) =
      (p.gate line).trace Boolean.interpretation (evalInMap inMap y) w := by
  refine Wire.lastCases ?_ (fun w' => ?_) w
  · exact (evalSymWire_emitGate_last rp newLine y).trans hlast
  · rw [Program.trace_gate_castSucc]; exact (evalSymWire_emitGate_castSucc rp newLine y w').trans (ih w')

private theorem evalSymWire_restrictStep {N m g : ℕ} (rp : RestrictedProg N m g)
    (p : Program Boolean.signature N g) (line : Line Boolean.signature N g)
    (inMap : Fin N → Bool ⊕ Fin m) (y : Fin m → Bool)
    (ih : ∀ w : Wire N g, evalSymWire rp.prog y (rp.env w) =
      p.trace Boolean.interpretation (evalInMap inMap y) w)
    (w : Wire N (g + 1)) :
    evalSymWire (restrictStep rp line).prog y ((restrictStep rp line).env w) =
      (p.gate line).trace Boolean.interpretation (evalInMap inMap y) w := by
  rcases line with ⟨op, ws⟩
  have htrace_last :
      (p.gate ⟨op, ws⟩).trace Boolean.interpretation (evalInMap inMap y) (.gate (Fin.last g)) =
        Boolean.interpretation op (fun j => p.trace Boolean.interpretation (evalInMap inMap y) (ws j)) := by
    simp only [Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval]
    rfl
  cases op with
  | const b =>
    dsimp only [restrictStep]
    refine evalSymWire_keepVal_eq rp (.inl b) p ⟨.const b, ws⟩ inMap y ih ?_ w
    rw [htrace_last]; rfl
  | not =>
    dsimp only [restrictStep]
    have hv0 := ih (ws 0)
    cases h0 : rp.env (ws 0) with
    | inl b =>
      dsimp only
      refine evalSymWire_keepVal_eq rp (.inl !b) p ⟨.not, ws⟩ inMap y ih ?_ w
      rw [htrace_last, Boolean.interpretation, ← hv0, h0]; rfl
    | inr w0 =>
      dsimp only
      refine evalSymWire_emitGate_eq rp ⟨.not, fun _ => w0⟩ p ⟨.not, ws⟩ inMap y ih ?_ w
      rw [htrace_last, Line.eval, Boolean.interpretation, Boolean.interpretation, ← hv0, h0]; rfl
  | and =>
    dsimp only [restrictStep]
    have hv0 := ih (ws 0)
    have hv1 := ih (ws 1)
    cases h0 : rp.env (ws 0) with
    | inl b0 =>
      cases b0 with
      | false =>
        dsimp only
        refine evalSymWire_keepVal_eq rp (.inl false) p ⟨.and, ws⟩ inMap y ih ?_ w
        rw [htrace_last, Boolean.interpretation, ← hv0, h0]; rfl
      | true =>
        cases h1 : rp.env (ws 1) with
        | inl b1 =>
          cases b1 with
          | false =>
            dsimp only
            refine evalSymWire_keepVal_eq rp (.inl false) p ⟨.and, ws⟩ inMap y ih ?_ w
            rw [htrace_last, Boolean.interpretation, ← hv0, ← hv1, h0, h1]; rfl
          | true =>
            dsimp only
            refine evalSymWire_keepVal_eq rp (.inl true) p ⟨.and, ws⟩ inMap y ih ?_ w
            rw [htrace_last, Boolean.interpretation, ← hv0, ← hv1, h0, h1]; rfl
        | inr w1 =>
          dsimp only
          refine evalSymWire_keepVal_eq rp (.inr w1) p ⟨.and, ws⟩ inMap y ih ?_ w
          rw [htrace_last, Boolean.interpretation, ← hv0, ← hv1, h0, h1]; simp [evalSymWire]
    | inr w0 =>
      cases h1 : rp.env (ws 1) with
      | inl b1 =>
        cases b1 with
        | false =>
          dsimp only
          refine evalSymWire_keepVal_eq rp (.inl false) p ⟨.and, ws⟩ inMap y ih ?_ w
          rw [htrace_last, Boolean.interpretation, ← hv1, h1]; simp [evalSymWire]
        | true =>
          dsimp only
          refine evalSymWire_keepVal_eq rp (.inr w0) p ⟨.and, ws⟩ inMap y ih ?_ w
          rw [htrace_last, Boolean.interpretation, ← hv0, ← hv1, h0, h1]; simp [evalSymWire]
      | inr w1 =>
        dsimp only
        refine evalSymWire_emitGate_eq rp ⟨.and, fun j => if j.val = 0 then w0 else w1⟩
          p ⟨.and, ws⟩ inMap y ih ?_ w
        rw [htrace_last, Line.eval, Boolean.interpretation, Boolean.interpretation, ← hv0, ← hv1, h0, h1]
        rfl
  | or =>
    dsimp only [restrictStep]
    have hv0 := ih (ws 0)
    have hv1 := ih (ws 1)
    cases h0 : rp.env (ws 0) with
    | inl b0 =>
      cases b0 with
      | true =>
        dsimp only
        refine evalSymWire_keepVal_eq rp (.inl true) p ⟨.or, ws⟩ inMap y ih ?_ w
        rw [htrace_last, Boolean.interpretation, ← hv0, h0]; rfl
      | false =>
        cases h1 : rp.env (ws 1) with
        | inl b1 =>
          cases b1 with
          | true =>
            dsimp only
            refine evalSymWire_keepVal_eq rp (.inl true) p ⟨.or, ws⟩ inMap y ih ?_ w
            rw [htrace_last, Boolean.interpretation, ← hv0, ← hv1, h0, h1]; rfl
          | false =>
            dsimp only
            refine evalSymWire_keepVal_eq rp (.inl false) p ⟨.or, ws⟩ inMap y ih ?_ w
            rw [htrace_last, Boolean.interpretation, ← hv0, ← hv1, h0, h1]; rfl
        | inr w1 =>
          dsimp only
          refine evalSymWire_keepVal_eq rp (.inr w1) p ⟨.or, ws⟩ inMap y ih ?_ w
          rw [htrace_last, Boolean.interpretation, ← hv0, ← hv1, h0, h1]; simp [evalSymWire]
    | inr w0 =>
      cases h1 : rp.env (ws 1) with
      | inl b1 =>
        cases b1 with
        | true =>
          dsimp only
          refine evalSymWire_keepVal_eq rp (.inl true) p ⟨.or, ws⟩ inMap y ih ?_ w
          rw [htrace_last, Boolean.interpretation, ← hv1, h1]; simp [evalSymWire]
        | false =>
          dsimp only
          refine evalSymWire_keepVal_eq rp (.inr w0) p ⟨.or, ws⟩ inMap y ih ?_ w
          rw [htrace_last, Boolean.interpretation, ← hv0, ← hv1, h0, h1]; simp [evalSymWire]
      | inr w1 =>
        dsimp only
        refine evalSymWire_emitGate_eq rp ⟨.or, fun j => if j.val = 0 then w0 else w1⟩
          p ⟨.or, ws⟩ inMap y ih ?_ w
        rw [htrace_last, Line.eval, Boolean.interpretation, Boolean.interpretation, ← hv0, ← hv1, h0, h1]
        rfl

private theorem evalSymWire_restrictProg {N m : ℕ} (inMap : Fin N → Bool ⊕ Fin m) :
    ∀ {g : ℕ} (p : Program Boolean.signature N g) (y : Fin m → Bool) (w : Wire N g),
      evalSymWire (restrictProg inMap p).prog y ((restrictProg inMap p).env w) =
        p.trace Boolean.interpretation (evalInMap inMap y) w
  | 0, .empty, y, w => by
    cases w with
    | input i =>
      simp only [restrictProg, Program.trace_input, evalInMap]
      cases h : inMap i <;> rfl
    | gate j => exact j.elim0
  | _ + 1, .gate p line, y, w =>
    evalSymWire_restrictStep (restrictProg inMap p) p line inMap y
      (evalSymWire_restrictProg inMap p y) w

/-- Constant-propagating restriction + optional output negation on a `Cslib` `BoolCircuit N 1`,
adding **at most 1 gate** in all cases (`size ≤ C.size + 1`). -/
def restrictAndOrient {N m : ℕ} (C : BoolCircuit N 1)
    (inMap : Fin N → Bool ⊕ Fin m) (neg : Bool) : BoolCircuit m 1 :=
  let rp := restrictProg inMap C.program
  match rp.env (C.outputs 0) with
  | .inl b => ⟨.gate .empty ⟨.const (xor neg b), Fin.elim0⟩, fun _ => .gate 0⟩
  | .inr w =>
      match neg with
      | true => ⟨rp.prog.gate ⟨.not, fun _ => w⟩, fun _ => .gate (Fin.last rp.size)⟩
      | false => ⟨rp.prog, fun _ => w⟩

theorem size_restrictAndOrient_le {N m : ℕ} (C : BoolCircuit N 1)
    (inMap : Fin N → Bool ⊕ Fin m) (neg : Bool) :
    (restrictAndOrient C inMap neg).size ≤ C.size + 1 := by
  unfold restrictAndOrient
  dsimp only
  set rp := restrictProg inMap C.program
  cases h : rp.env (C.outputs 0) with
  | inl b => exact Nat.succ_le_succ (Nat.zero_le C.size)
  | inr w =>
    cases neg
    · exact Nat.le_succ_of_le rp.size_le
    · exact Nat.succ_le_succ rp.size_le

theorem eval_restrictAndOrient {N m : ℕ} (C : BoolCircuit N 1)
    (inMap : Fin N → Bool ⊕ Fin m) (neg : Bool) (y : Fin m → Bool) :
    evalBool (restrictAndOrient C inMap neg) y 0 =
      xor neg (evalBool C (evalInMap inMap y) 0) := by
  have hev := evalSymWire_restrictProg inMap C.program y (C.outputs 0)
  unfold restrictAndOrient
  dsimp only
  set rp := restrictProg inMap C.program
  cases h : rp.env (C.outputs 0) with
  | inl b =>
    rw [h] at hev
    simp only [evalSymWire] at hev
    change xor neg b = xor neg (C.program.trace Boolean.interpretation (evalInMap inMap y) (C.outputs 0))
    rw [hev]
  | inr w =>
    rw [h] at hev
    simp only [evalSymWire] at hev
    cases neg
    · change rp.prog.trace Boolean.interpretation y w =
        xor false (C.program.trace Boolean.interpretation (evalInMap inMap y) (C.outputs 0))
      rw [Bool.false_xor, hev]
    · simp only [evalBool, Circuit.eval, Function.comp_apply, Program.trace,
        Wire.elim_gate, Program.eval_gate_last, Line.eval, Boolean.interpretation, Bool.true_xor]
      exact congrArg (!·) hev

private def prefixThresh (t m k : ℕ) (v : Fin t → Bool) : Bool :=
  decide (k ≤ (Finset.univ.filter fun i : Fin t => i.val < m ∧ v i = true).card)

private theorem prefixThresh_step {t m k : ℕ} (hm : m < t) (v : Fin t → Bool) :
    prefixThresh t (m + 1) (k + 1) v =
      (prefixThresh t m (k + 1) v || (v ⟨m, hm⟩ && prefixThresh t m k v)) := by
  unfold prefixThresh
  let S := Finset.univ.filter fun i : Fin t => i.val < m ∧ v i = true
  let S' := Finset.univ.filter fun i : Fin t => i.val < m + 1 ∧ v i = true
  have hnotmem : (⟨m, hm⟩ : Fin t) ∉ S := by simp [S]
  change decide (k + 1 ≤ S'.card) = (decide (k + 1 ≤ S.card) || (v ⟨m, hm⟩ && decide (k ≤ S.card)))
  cases hvm : v ⟨m, hm⟩ with
  | false =>
    have heq : S' = S := by
      ext i
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hv⟩
        refine ⟨?_, hv⟩
        by_contra hge
        have hi : i.val = m := by omega
        have him : i = ⟨m, hm⟩ := Fin.ext hi
        subst him
        rw [hvm] at hv
        cases hv
      · rintro ⟨hlt, hv⟩
        exact ⟨by omega, hv⟩
    rw [heq]
    simp
  | true =>
    have heq : S' = insert ⟨m, hm⟩ S := by
      ext i
      simp only [S', S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hv⟩
        by_cases him : i.val = m
        · left; exact Fin.ext him
        · right; exact ⟨by omega, hv⟩
      · rintro (rfl | ⟨hlt, hv⟩)
        · exact ⟨Nat.lt_succ_self m, hvm⟩
        · exact ⟨by omega, hv⟩
    have hcard : S'.card = S.card + 1 := by
      rw [heq, Finset.card_insert_of_notMem hnotmem]
    rw [hcard]
    by_cases hk1 : k + 1 ≤ S.card
    · have hk : k ≤ S.card := by omega
      simp [hk1, hk]
    · by_cases hk : k ≤ S.card
      · have hle : k + 1 ≤ S.card + 1 := by omega
        simp [hk1, hk, hle]
      · have hnot : ¬ (k + 1 ≤ S.card + 1) := by omega
        simp [hk1, hk, hnot]

private theorem synthesis_prefixThresh (t : ℕ) :
    ∀ m : ℕ, m ≤ t →
      Synthesis Boolean.interpretation (inputs t)
        (Set.range fun k : Fin (t + 1) => prefixThresh t m k.val)
        (2 + 2 * m * t) := by
  intro m
  induction m with
  | zero =>
    intro _
    have hconst : Synthesis Boolean.interpretation (inputs t)
        ({fun _ => true} ∪ {fun _ => false}) 2 :=
      (Synthesis.const (s := inputs t) true).union (Synthesis.const (s := inputs t) false)
    refine hconst.mono Set.Subset.rfl ?_ (by omega)
    rintro _ ⟨k, rfl⟩
    by_cases hk0 : k.val = 0
    · left
      change (fun v : Fin t → Bool => prefixThresh t 0 k.val v) = (fun _ => true)
      funext v; simp [prefixThresh, hk0]
    · right
      change (fun v : Fin t → Bool => prefixThresh t 0 k.val v) = (fun _ => false)
      funext v
      have hpos : 0 < k.val := Nat.pos_of_ne_zero hk0
      simp [prefixThresh, Nat.not_le_of_lt hpos]
  | succ m ih =>
    intro hm
    have hprev := ih (Nat.le_of_succ_le hm)
    have hlt : m < t := by omega
    let prevSet : Set ((Fin t → Bool) → Bool) :=
      Set.range fun k : Fin (t + 1) => prefixThresh t m k.val
    let costK : Fin (t + 1) → ℕ := fun k => if k.val = 0 then 0 else 2
    have hstep : Synthesis Boolean.interpretation (inputs t ∪ prevSet)
        (Set.range fun k : Fin (t + 1) => prefixThresh t (m + 1) k.val)
        (∑ k : Fin (t + 1), costK k) := by
      refine Synthesis.family (fun k : Fin (t + 1) => prefixThresh t (m + 1) k.val) costK fun k => ?_
      by_cases hk0 : k.val = 0
      · have hEq : prefixThresh t (m + 1) k.val = prefixThresh t m k.val := by
          funext v; simp [prefixThresh, hk0]
        rw [hEq]
        simp only [costK, hk0, ↓reduceIte]
        exact Synthesis.of_mem (Set.mem_union_right _ ⟨k, by simp [hk0]⟩)
      · simp only [costK, hk0, ↓reduceIte]
        have hk_pos : 1 ≤ k.val := Nat.pos_of_ne_zero hk0
        let kPred : Fin (t + 1) := ⟨k.val - 1, by omega⟩
        have hk_eq : k.val = kPred.val + 1 := by dsimp [kPred]; omega
        have hEq : prefixThresh t (m + 1) k.val =
            fun v => (prefixThresh t m (kPred.val + 1) v ||
              (v ⟨m, hlt⟩ && prefixThresh t m kPred.val v)) := by
          funext v
          rw [hk_eq, prefixThresh_step hlt v]
        rw [hEq]
        have h1 : Synthesis Boolean.interpretation (inputs t ∪ prevSet)
            {prefixThresh t m (kPred.val + 1)} 0 := by
          rw [← hk_eq]
          exact Synthesis.of_mem (Set.mem_union_right _ ⟨k, rfl⟩)
        have h2 : Synthesis Boolean.interpretation (inputs t ∪ prevSet)
            {fun v : Fin t → Bool => v ⟨m, hlt⟩} 0 :=
          Synthesis.of_mem (Set.mem_union_left _ ⟨⟨m, hlt⟩, rfl⟩)
        have h3 : Synthesis Boolean.interpretation (inputs t ∪ prevSet)
            {prefixThresh t m kPred.val} 0 :=
          Synthesis.of_mem (Set.mem_union_right _ ⟨kPred, rfl⟩)
        exact h1.or (h2.and h3)
    have hsum_cost : ∑ k : Fin (t + 1), costK k = 2 * t := by
      rw [Fin.sum_univ_succ]
      simp [costK, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hcomp := hprev.trans hstep
    rw [hsum_cost] at hcomp
    exact hcomp.mono Set.Subset.rfl Set.Subset.rfl (by ring_nf; omega)

/-- **Polynomial-Size `Cslib` Majority Circuit:** for every `t : ℕ`, there exists a De Morgan
fan-in-2 Boolean circuit `M : BoolCircuit t 1` of size `≤ 2 + 2t²` computing strict majority. -/
theorem exists_majCircuit (t : ℕ) :
    ∃ M : BoolCircuit t 1, M.size ≤ 2 + 2 * t ^ 2 ∧
      ∀ v : Fin t → Bool, evalBool M v 0 =
        decide (t < 2 * (Finset.univ.filter fun i : Fin t => v i = true).card) := by
  by_cases ht : t = 0
  · subst ht
    refine ⟨⟨.gate .empty ⟨.const false, Fin.elim0⟩, fun _ => .gate 0⟩, by decide, fun v => ?_⟩
    rfl
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht
    have hsyn := synthesis_prefixThresh t t le_rfl
    let thr : Fin (t + 1) := ⟨t / 2 + 1, by omega⟩
    have hsingle : Synthesis Boolean.interpretation (inputs t) {prefixThresh t t thr.val}
        (2 + 2 * t * t) :=
      hsyn.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ⟨thr, rfl⟩) le_rfl
    obtain ⟨M, hM_comp, hM_size⟩ := hsingle.exists_circuit
    refine ⟨M, by rw [sq, ← mul_assoc]; exact hM_size, fun v => ?_⟩
    have hev := congrFun (hM_comp v) 0
    change evalBool M v 0 = prefixThresh t t (t / 2 + 1) v at hev
    rw [hev]
    unfold prefixThresh
    have hfilt : (Finset.univ.filter fun i : Fin t => i.val < t ∧ v i = true) =
        (Finset.univ.filter fun i : Fin t => v i = true) := by
      ext i; simp
    rw [hfilt]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

private theorem gatherBoolCircuits {m : ℕ} (t cost : ℕ) (f : Fin t → (Fin m → Bool) → Bool)
    (hf : ∀ j : Fin t, ∃ C : BoolCircuit m 1, C.size ≤ cost ∧ ∀ x, evalBool C x 0 = f j x) :
    ∃ G : BoolCircuit m t, G.size ≤ t * cost ∧ ∀ x j, evalBool G x j = f j x := by
  induction t with
  | zero => exact ⟨Circuit.wiring _ Fin.elim0, by simp, fun _ j => j.elim0⟩
  | succ t ih =>
    obtain ⟨G, hG_size, hG_eval⟩ := ih (fun j => f j.castSucc) (fun j => hf j.castSucc)
    obtain ⟨C, hC_size, hC_eval⟩ := hf (Fin.last t)
    refine ⟨G.append C, by simp only [Circuit.size_append, Nat.succ_mul]; omega, ?_⟩
    intro x j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simpa [evalBool, Circuit.eval_append, Fin.append_right_eq_snoc] using hC_eval x
    · simpa [evalBool, Circuit.eval_append, Fin.append_right_eq_snoc] using hG_eval x j'

/-- **Majority Composition Circuit:** combining `t` circuits of size `≤ S` via strict majority
yields a single `Cslib` `BoolCircuit m 1` of size `≤ t * S + 2 * t^2 + 2`. -/
theorem exists_majVote_circuit {Ω : Type*} {m t S : ℕ} (enc : Ω → Fin m → Bool)
    (hs : Fin t → Ω → Bool)
    (hhs : ∀ j : Fin t, ∃ C : BoolCircuit m 1, C.size ≤ S ∧ ∀ x : Ω, evalBool C (enc x) 0 = hs j x) :
    ∃ C : BoolCircuit m 1, C.size ≤ t * S + 2 * t ^ 2 + 2 ∧
      ∀ x : Ω, evalBool C (enc x) 0 = majVote hs x := by
  classical
  choose cs hcs_size hcs_eval using hhs
  obtain ⟨G, hG_size, hG_eval⟩ := gatherBoolCircuits t S (fun j v => evalBool (cs j) v 0)
    (fun j => ⟨cs j, hcs_size j, fun _ => rfl⟩)
  obtain ⟨M, hM_size, hM_eval⟩ := exists_majCircuit t
  refine ⟨M.comp G, by simp only [Circuit.size_comp]; omega, fun x => ?_⟩
  have hcomp : evalBool (M.comp G) (enc x) 0 = evalBool M (evalBool G (enc x)) 0 := by
    unfold evalBool
    rw [Circuit.eval_comp]
  rw [hcomp, hM_eval]
  unfold majVote
  have hfilt : (Finset.univ.filter fun j : Fin t => evalBool G (enc x) j = true) =
      (Finset.univ.filter fun j : Fin t => hs j x = true) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hG_eval, hcs_eval]
  rw [hfilt]

/-! ### 3.5 Yao's XOR Lemma & Impagliazzo–Yao Amplification on `Cslib` `BoolCircuit` -/

/-- The class of predicates `Ω → Bool` computable on encoded inputs `enc : Ω → Fin m → Bool`
by a `Cslib` `BoolCircuit m 1` of size at most `S`. -/
def encCircuitClass {Ω : Type*} {m : ℕ} (enc : Ω → Fin m → Bool) (S : ℕ) : Set (Ω → Bool) :=
  {g : Ω → Bool | ∃ C : BoolCircuit m 1, C.size ≤ S ∧ ∀ x : Ω, evalBool C (enc x) 0 = g x}

/-- The class of Boolean functions `(Fin n → Bool) → Bool` computable by a `Cslib`
`BoolCircuit n 1` of size at most `S`. -/
abbrev boolCircuitClass (n S : ℕ) : Set ((Fin n → Bool) → Bool) :=
  encCircuitClass id S

/-- **Yao's XOR Lemma on `Cslib` `BoolCircuit` (General Encoded Domain):**
If `f : Ω → Bool` admits a `δ`-density `ε`-hardcore measure against size-`(S + 1)` `Cslib`
circuits on encoded inputs `enc : Ω → Fin m → Bool`, then NO `BoolCircuit (k * m) 1` of size
`≤ S` predicts `xorFoldGen f k` with correlation `> (1 - δ)^k + ε` (agreement probability
`> 1/2 + ((1 - δ)^k + ε)/2`). -/
theorem yao_xor_lemma_cslib_encoded {Ω : Type*} [Fintype Ω] [Nonempty Ω] {m S : ℕ}
    (enc : Ω → Fin m → Bool) (f : Ω → Bool) {δ ε : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε0 : 0 ≤ ε)
    {μ : Ω → ℝ} (hμ : IsHardcoreMeasure f (encCircuitClass enc (S + 1)) δ ε μ)
    (k : ℕ) (C : BoolCircuit (k * m) 1) (hC : C.size ≤ S) :
    let P : (Fin k → Ω) → Bool := fun xs => evalBool C (packTuple fun i => enc (xs i)) 0
    (∑ xs : Fin k → Ω, corrBit (xorFoldGen f k) P xs) / (Fintype.card Ω : ℝ) ^ k ≤
        (1 - δ) ^ k + ε ∧
      ((Finset.univ.filter fun xs : Fin k → Ω => P xs = xorFoldGen f k xs).card : ℝ) /
          (Fintype.card Ω : ℝ) ^ k ≤
        1 / 2 + ((1 - δ) ^ k + ε) / 2 := by
  intro P
  refine yao_xor_of_hardcore_measure f (encCircuitClass enc (S + 1)) hδ0 hδ1 hε0 hμ k P ?_
  intro i₀ rest neg
  let inMap : Fin (k * m) → Bool ⊕ Fin m := fun idx =>
    let p := finProdFinEquiv.symm idx
    if h : p.1 = i₀ then .inr p.2 else .inl (enc (rest ⟨p.1, h⟩) p.2)
  refine ⟨restrictAndOrient C inMap neg,
    (size_restrictAndOrient_le C inMap neg).trans (Nat.add_le_add_right hC 1), fun x => ?_⟩
  rw [eval_restrictAndOrient]
  dsimp only [P]
  congr 2
  funext idx
  unfold evalInMap packTuple insertTuple inMap
  dsimp only
  split_ifs <;> simp

/-- **Yao's XOR Lemma on `Cslib` `BoolCircuit` (`Fin n → Bool`):**
If `f : (Fin n → Bool) → Bool` has a `δ`-density `ε`-hardcore measure against size-`(S + 1)`
`BoolCircuit n 1` circuits, then NO `BoolCircuit (k * n) 1` of size `≤ S` predicts `xorFold f k`
with correlation `> (1 - δ)^k + ε` (agreement probability `> 1/2 + ((1 - δ)^k + ε)/2`). -/
theorem yao_xor_lemma_cslib {n S : ℕ} (f : (Fin n → Bool) → Bool) {δ ε : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε0 : 0 ≤ ε)
    {μ : (Fin n → Bool) → ℝ} (hμ : IsHardcoreMeasure f (boolCircuitClass n (S + 1)) δ ε μ)
    (k : ℕ) (C : BoolCircuit (k * n) 1) (hC : C.size ≤ S) :
    let P : (Fin k → Fin n → Bool) → Bool := fun xs => evalBool C (packTuple xs) 0
    (∑ xs : Fin k → Fin n → Bool, corrBit (xorFold f k) P xs) / (2 : ℝ) ^ (k * n) ≤
        (1 - δ) ^ k + ε ∧
      ((Finset.univ.filter fun xs : Fin k → Fin n → Bool => P xs = xorFold f k xs).card : ℝ) /
          (2 : ℝ) ^ (k * n) ≤
        1 / 2 + ((1 - δ) ^ k + ε) / 2 := by
  have h := yao_xor_lemma_cslib_encoded (Ω := Fin n → Bool) id f hδ0 hδ1 hε0 hμ k C hC
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) ^ k = (2 : ℝ) ^ (k * n) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, mul_comm]
  rw [hcard] at h
  exact h

/-- **End-to-End Impagliazzo–Yao Weak-to-Exponential XOR Hardness Amplification (`Cslib`, Encoded Domain):**
Let `T = impagliazzoRounds δ ε`. If NO `BoolCircuit m 1` of size `≤ T * (S + 1) + 2 * T^2 + 2`
agrees with `f : Ω → Bool` on strictly more than `(1 - δ) |Ω|` inputs, then for EVERY `k : ℕ`,
NO `BoolCircuit (k * m) 1` of size `≤ S` predicts `xorFoldGen f k` with correlation
`> (1 - δ)^k + ε` (agreement probability `> 1/2 + ((1 - δ)^k + ε)/2`). -/
theorem weak_hardness_to_yao_xor_cslib_encoded {Ω : Type*} [Fintype Ω] [Nonempty Ω] {m S : ℕ}
    (enc : Ω → Fin m → Bool) (f : Ω → Bool) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hweak : ∀ C : BoolCircuit m 1,
      C.size ≤ impagliazzoRounds δ ε * (S + 1) + 2 * (impagliazzoRounds δ ε) ^ 2 + 2 →
        ((Finset.univ.filter fun x : Ω => evalBool C (enc x) 0 = f x).card : ℝ) ≤
          (1 - δ) * (Fintype.card Ω : ℝ))
    (k : ℕ) (C : BoolCircuit (k * m) 1) (hC : C.size ≤ S) :
    let P : (Fin k → Ω) → Bool := fun xs => evalBool C (packTuple fun i => enc (xs i)) 0
    (∑ xs : Fin k → Ω, corrBit (xorFoldGen f k) P xs) / (Fintype.card Ω : ℝ) ^ k ≤
        (1 - δ) ^ k + ε ∧
      ((Finset.univ.filter fun xs : Fin k → Ω => P xs = xorFoldGen f k xs).card : ℝ) /
          (Fintype.card Ω : ℝ) ^ k ≤
        1 / 2 + ((1 - δ) ^ k + ε) / 2 := by
  obtain ⟨μ, hμ⟩ := impagliazzo_hardcore_measure f (encCircuitClass enc (S + 1)) hδ0 hε0 (by
    intro t ht hs hhs
    obtain ⟨M, hM_size, hM_eval⟩ := exists_majVote_circuit enc hs hhs
    have hM_bound : M.size ≤
        impagliazzoRounds δ ε * (S + 1) + 2 * (impagliazzoRounds δ ε) ^ 2 + 2 := by
      have h1 : t * (S + 1) ≤ impagliazzoRounds δ ε * (S + 1) := Nat.mul_le_mul_right _ ht
      have h2 : t ^ 2 ≤ (impagliazzoRounds δ ε) ^ 2 := Nat.pow_le_pow_left ht 2
      omega
    have hfilt : (Finset.univ.filter fun x : Ω => majVote hs x = f x) =
        (Finset.univ.filter fun x : Ω => evalBool M (enc x) 0 = f x) := by
      ext x; simp [hM_eval]
    rw [hfilt]
    exact hweak M hM_bound)
  exact yao_xor_lemma_cslib_encoded enc f (le_of_lt hδ0) hδ1 (le_of_lt hε0) hμ k C hC

/-- **End-to-End Impagliazzo–Yao Weak-to-Exponential XOR Hardness Amplification (`Cslib`, Boolean Cube):**
If NO `BoolCircuit n 1` of size `≤ T * (S + 1) + 2 * T^2 + 2` (with `T = impagliazzoRounds δ ε`)
computes `f : (Fin n → Bool) → Bool` on `> (1 - δ) · 2^n` inputs, then for EVERY `k : ℕ`,
NO `BoolCircuit (k * n) 1` of size `≤ S` predicts `xorFold f k` with advantage `> (1 - δ)^k + ε`. -/
theorem weak_hardness_to_yao_xor_cslib {n S : ℕ} (f : (Fin n → Bool) → Bool) {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hweak : ∀ C : BoolCircuit n 1,
      C.size ≤ impagliazzoRounds δ ε * (S + 1) + 2 * (impagliazzoRounds δ ε) ^ 2 + 2 →
        ((Finset.univ.filter fun x : Fin n → Bool => evalBool C x 0 = f x).card : ℝ) ≤
          (1 - δ) * (2 : ℝ) ^ n)
    (k : ℕ) (C : BoolCircuit (k * n) 1) (hC : C.size ≤ S) :
    let P : (Fin k → Fin n → Bool) → Bool := fun xs => evalBool C (packTuple xs) 0
    (∑ xs : Fin k → Fin n → Bool, corrBit (xorFold f k) P xs) / (2 : ℝ) ^ (k * n) ≤
        (1 - δ) ^ k + ε ∧
      ((Finset.univ.filter fun xs : Fin k → Fin n → Bool => P xs = xorFold f k xs).card : ℝ) /
          (2 : ℝ) ^ (k * n) ≤
        1 / 2 + ((1 - δ) ^ k + ε) / 2 := by
  have hcard1 : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hcardk : (Fintype.card (Fin n → Bool) : ℝ) ^ k = (2 : ℝ) ^ (k * n) := by
    rw [hcard1, ← pow_mul, mul_comm]
  have h := weak_hardness_to_yao_xor_cslib_encoded (Ω := Fin n → Bool) id f hδ0 hδ1 hε0
    (by simpa only [id_eq, hcard1] using hweak) k C hC
  rw [hcardk] at h
  exact h

/-! ## Part 4: Concrete Bitcoin `secp256k1` Coding & Yao-XOR Amplification Payoffs -/

/-- Canonical evaluation points `0, 1, ..., m - 1` inside Bitcoin's 256-bit field `ZMod Secp256k1.p`. -/
def secpRSPoints (m : ℕ) : Fin m → ZMod Secp256k1.p :=
  fun i => (i.val : ZMod Secp256k1.p)

theorem secpRSPoints_injective {m : ℕ} (hm : m ≤ Secp256k1.p) :
    Function.Injective (secpRSPoints m) := by
  intro i j hij
  have hv := congrArg ZMod.val hij
  unfold secpRSPoints at hv
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hm),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hm)] at hv
  exact Fin.ext hv

/-- **Bitcoin `secp256k1` Reed–Solomon MDS & Berlekamp–Welch Unique Decoding:**
Instantiated directly over Bitcoin's 256-bit prime field `ZMod Secp256k1.p`:
for any `1 ≤ k`, `k + 2e ≤ m`, injective evaluation points `pts : Fin m → ZMod Secp256k1.p`,
message polynomial `P` of degree `< k`, and received word `y` within Hamming distance `e` of
`rsEncode pts P`:
1. **(MDS Minimum Distance)** Every distinct degree-`< k` polynomial `Q` differs from `P` in
   at least `m - k + 1` coordinates (matching the Singleton bound).
2. **(Berlekamp–Welch Existence)** There exists a nonzero key-equation solution `(E, Q)` with
   `deg(E) ≤ e`, `deg(Q) < k + e`, and `Q(pts i) = y i · E(pts i)`.
3. **(Berlekamp–Welch Uniqueness)** Every such nonzero `(E', Q')` satisfies `Q' = P * E'` and
   `Q' / E' = P`, uniquely recovering the exact message polynomial over `ZMod Secp256k1.p`. -/
theorem secp256k1_rs_mds_and_bw {m k e : ℕ}
    (pts : Fin m → ZMod Secp256k1.p) (hpts : Function.Injective pts)
    (P : Polynomial (ZMod Secp256k1.p)) (y : Fin m → ZMod Secp256k1.p)
    (hk : 1 ≤ k) (hP : P.natDegree < k) (hkm : k + 2 * e ≤ m)
    (herr : hammingDist y (rsEncode pts P) ≤ e) :
    (∀ Q : Polynomial (ZMod Secp256k1.p), Q.natDegree < k → P ≠ Q →
        m - k + 1 ≤ hammingDist (rsEncode pts P) (rsEncode pts Q)) ∧
      (∃ E Q : Polynomial (ZMod Secp256k1.p),
        E ≠ 0 ∧ E.natDegree ≤ e ∧ Q.natDegree < k + e ∧
        (∀ i : Fin m, Q.eval (pts i) = y i * E.eval (pts i)) ∧ Q = P * E) ∧
      (∀ E' Q' : Polynomial (ZMod Secp256k1.p),
        E' ≠ 0 → E'.natDegree ≤ e → Q'.natDegree < k + e →
        (∀ i : Fin m, Q'.eval (pts i) = y i * E'.eval (pts i)) →
        Q' = P * E' ∧ Q' / E' = P) := by
  refine ⟨fun Q hQ hne => reedSolomon_minDist pts hpts P Q hP hQ hne hk (by omega),
    berlekamp_welch_key_equation_exists pts P y hP herr,
    fun E' Q' hE'_ne hE'_deg hQ'_deg hkey =>
      berlekamp_welch_unique_decoding pts hpts P y hP hkm herr E' Q' hE'_ne hE'_deg hQ'_deg hkey⟩

/-- **Bitcoin `secp256k1` Secret-Key 2-Query Hadamard Local Decoding:**
For every `secp256k1` private key `k : ZMod Secp256k1.n` encoded as `encodeNat 256 k.val` and any
corrupted Hadamard oracle `w : (Fin 256 → Bool) → Bool` with at most `E` errors out of `2^256`:
1. For EVERY bit `i : Fin 256`, the 2-query decoder `hadamardDecode2 w i r` outputs the `i`-th bit
   of `k` on at least `2^256 - 2E` random queries `r`.
2. Whenever `4E < 2^256` (corruption rate `< 1/4`), taking majority over `r` for each coordinate
   and decoding back to `ZMod Secp256k1.n` recovers the EXACT `secp256k1` private key `k`. -/
theorem secp256k1_key_hadamard_ldc (k : ZMod Secp256k1.n)
    (w : (Fin 256 → Bool) → Bool) (E : ℕ)
    (hE : (Finset.univ.filter fun r : Fin 256 → Bool =>
      w r ≠ hadamardEncode (encodeNat 256 k.val) r).card ≤ E) :
    (∀ i : Fin 256,
      2 ^ 256 - 2 * E ≤
        (Finset.univ.filter fun r : Fin 256 → Bool =>
          hadamardDecode2 w i r = encodeNat 256 k.val i).card) ∧
      (4 * E < 2 ^ 256 →
        (decodeNat (fun i : Fin 256 => hadamardMajorityBit w i) : ZMod Secp256k1.n) = k) := by
  refine ⟨fun i => hadamard_ldc_two_query_recovery (encodeNat 256 k.val) w E hE i, ?_⟩
  intro hlow
  have hbits := hadamard_ldc_majority_recovery (encodeNat 256 k.val) w E hE hlow
  rw [hbits, decodeNat_encodeNat 256 k.val (lt_trans (ZMod.val_lt k) Secp256k1.n_bit_bounds.2),
    ZMod.natCast_zmod_val]

/-- Least-significant bit of a `secp256k1` private scalar `x : ZMod Secp256k1.n`. -/
def secpSecretLSB (x : ZMod Secp256k1.n) : Bool :=
  encodeNat 256 x.val 0

/-- Public-key encoding map `x ↦ encodeSecpPoint (x • G) : Fin 513 → Bool` for `secp256k1`. -/
def secpPubKeyEnc (x : ZMod Secp256k1.n) : Fin 513 → Bool :=
  encodeSecpPoint (x • Secp256k1.gen)

/-- **Bitcoin `secp256k1` Yao-XOR Hardness Amplification (Secret-Key LSB on `k` Public Keys):**
Let `T = impagliazzoRounds δ ε`. If NO `Cslib` De Morgan circuit `BoolCircuit 513 1` of size
`≤ T * (S + 1) + 2 * T^2 + 2` predicts `secpSecretLSB x` from the 513-bit public key `x • G`
on strictly more than `(1 - δ) · n` scalars, then for EVERY `k : ℕ`, NO `BoolCircuit (k * 513) 1`
of size `≤ S` taking `k` independent `secp256k1` public keys predicts the `k`-fold XOR
`⊕_{i=1}^k lsb(x_i)` with correlation `> (1 - δ)^k + ε` (or agreement probability
`> 1/2 + ((1 - δ)^k + ε)/2`). -/
theorem secp256k1_yao_xor_amplification {S : ℕ} {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hweak : ∀ C : BoolCircuit 513 1,
      C.size ≤ impagliazzoRounds δ ε * (S + 1) + 2 * (impagliazzoRounds δ ε) ^ 2 + 2 →
        ((Finset.univ.filter fun x : ZMod Secp256k1.n =>
          evalBool C (secpPubKeyEnc x) 0 = secpSecretLSB x).card : ℝ) ≤
          (1 - δ) * (Secp256k1.n : ℝ))
    (k : ℕ) (C : BoolCircuit (k * 513) 1) (hC : C.size ≤ S) :
    let P : (Fin k → ZMod Secp256k1.n) → Bool :=
      fun xs => evalBool C (packTuple fun i => secpPubKeyEnc (xs i)) 0
    (∑ xs : Fin k → ZMod Secp256k1.n, corrBit (xorFoldGen secpSecretLSB k) P xs) /
        (Secp256k1.n : ℝ) ^ k ≤ (1 - δ) ^ k + ε ∧
      ((Finset.univ.filter fun xs : Fin k → ZMod Secp256k1.n =>
          P xs = xorFoldGen secpSecretLSB k xs).card : ℝ) / (Secp256k1.n : ℝ) ^ k ≤
        1 / 2 + ((1 - δ) ^ k + ε) / 2 := by
  have hcard : (Fintype.card (ZMod Secp256k1.n) : ℝ) = (Secp256k1.n : ℝ) := by
    rw [ZMod.card]
  have h := weak_hardness_to_yao_xor_cslib_encoded secpPubKeyEnc secpSecretLSB hδ0 hδ1 hε0
    (by simpa only [hcard] using hweak) k C hC
  simpa only [hcard] using h

/-- Encoding of a `secp256k1` Goldreich–Levin instance `(x, r)` as a 769-bit vector
`(encodeSecpPoint (x • G), r)`. -/
def secpGLInstanceEnc (xr : ZMod Secp256k1.n × (Fin 256 → Bool)) : Fin (513 + 256) → Bool :=
  Fin.append (encodeSecpPoint (xr.1 • Secp256k1.gen)) xr.2

/-- The Goldreich–Levin hard-core inner-product predicate `⟨encodeNat 256 x.val, r⟩ mod 2`. -/
def secpGLHardCoreBit (xr : ZMod Secp256k1.n × (Fin 256 → Bool)) : Bool :=
  GoldreichLevin.innerProdMod2 (encodeNat 256 xr.1.val) xr.2

/-- **Bitcoin `secp256k1` Yao-XOR Amplification on `k`-Tuple Goldreich–Levin Hard-Core Bits:**
Weak hardness of the single-instance `secp256k1` Goldreich–Levin predicate against size-
`T * (S + 1) + 2 * T^2 + 2` circuits amplifies to exponential `(1 - δ)^k + ε` hardness of the
`k`-fold XOR `⊕_{i=1}^k ⟨x_i, r_i⟩` against size-`S` `Cslib` `BoolCircuit (k * (513 + 256)) 1`. -/
theorem secp256k1_gl_yao_xor_amplification {S : ℕ} {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hweak : ∀ C : BoolCircuit (513 + 256) 1,
      C.size ≤ impagliazzoRounds δ ε * (S + 1) + 2 * (impagliazzoRounds δ ε) ^ 2 + 2 →
        ((Finset.univ.filter fun xr : ZMod Secp256k1.n × (Fin 256 → Bool) =>
          evalBool C (secpGLInstanceEnc xr) 0 = secpGLHardCoreBit xr).card : ℝ) ≤
          (1 - δ) * ((Secp256k1.n : ℝ) * (2 : ℝ) ^ 256))
    (k : ℕ) (C : BoolCircuit (k * (513 + 256)) 1) (hC : C.size ≤ S) :
    let P : (Fin k → ZMod Secp256k1.n × (Fin 256 → Bool)) → Bool :=
      fun xs => evalBool C (packTuple fun i => secpGLInstanceEnc (xs i)) 0
    (∑ xs : Fin k → ZMod Secp256k1.n × (Fin 256 → Bool),
        corrBit (xorFoldGen secpGLHardCoreBit k) P xs) /
        ((Secp256k1.n : ℝ) * (2 : ℝ) ^ 256) ^ k ≤ (1 - δ) ^ k + ε ∧
      ((Finset.univ.filter fun xs : Fin k → ZMod Secp256k1.n × (Fin 256 → Bool) =>
          P xs = xorFoldGen secpGLHardCoreBit k xs).card : ℝ) /
          ((Secp256k1.n : ℝ) * (2 : ℝ) ^ 256) ^ k ≤
        1 / 2 + ((1 - δ) ^ k + ε) / 2 := by
  have hcard : (Fintype.card (ZMod Secp256k1.n × (Fin 256 → Bool)) : ℝ) =
      (Secp256k1.n : ℝ) * (2 : ℝ) ^ 256 := by
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h := weak_hardness_to_yao_xor_cslib_encoded secpGLInstanceEnc secpGLHardCoreBit
    hδ0 hδ1 hε0 (by simpa only [hcard] using hweak) k C hC
  simpa only [hcard] using h

end RhoFloor.CodingYaoXORFloor
