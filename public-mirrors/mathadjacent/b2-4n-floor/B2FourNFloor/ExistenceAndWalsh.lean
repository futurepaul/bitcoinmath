module

public import B2FourNFloor.FourNMinus8d

/-!
# Probabilistic `4n - O(log n)` Existence, Walsh–Hadamard Parseval Barrier, and Explicit `IP_k` (`B2FourNFloor.ExistenceAndWalsh`)
-/

@[expose] public section

set_option maxRecDepth 32768

namespace B2FourNFloor

open scoped BigOperators

/-! ### Probabilistic Existence of `O(log n)`-Dimensional Affine Dispersers -/

theorem logDisperserDim_budget (n : ℕ) (hn : 1 ≤ n) :
    n * (logDisperserDim n + 1) + 1 < 2 ^ (logDisperserDim n) := by
  set k := Nat.log 2 n
  set m := Nat.log 2 (k + 2)
  have h1 : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : k + 2 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (k + 2)
  have hm_lt : m < k + 2 := Nat.log_lt_self 2 (by omega)
  have hle_n : n + 1 ≤ 2 ^ (k + 1) := h1
  have hle_d : logDisperserDim n + 2 ≤ 2 ^ (m + 2) := by
    have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
    change k + m + 3 + 2 ≤ 2 ^ (m + 2)
    omega
  have hp1 : 2 ≤ 2 ^ (k + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp2 : 4 ≤ 2 ^ (m + 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmul : (n + 1) * (logDisperserDim n + 2) ≤ 2 ^ (k + 1) * 2 ^ (m + 2) :=
    Nat.mul_le_mul hle_n hle_d
  have hpow_eq : 2 ^ (k + 1) * 2 ^ (m + 2) = 2 ^ (logDisperserDim n) := by
    rw [← pow_add]; congr 1
    change k + 1 + (m + 2) = k + m + 3
    omega
  have hexp : (n + 1) * (logDisperserDim n + 2) =
      n * (logDisperserDim n + 1) + n + (logDisperserDim n + 2) := by ring
  omega

/-- **Probabilistic Counting Theorem (`exists_affineDisperser_of_budget`):**
Whenever `n * (d + 1) + 1 < 2 ^ d`, there exists a `d`-dimensional affine disperser
`f : (Fin n → Bool) → Bool` (exact finite counting proof). -/
theorem exists_affineDisperser_of_budget {n d : ℕ} (hbud : n * (d + 1) + 1 < 2 ^ d) :
    ∃ f : (Fin n → Bool) → Bool, IsAffineDisperser f d := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hdn : d ≤ n
  · -- Count functions constant on at least one d-dim affine subspace spanned by (x₀, v₁..v_d)
    let Cfg := (Fin n → ZMod 2) × (Fin d → (Fin n → ZMod 2))
    let affImg : Cfg → Finset (Fin n → Bool) := fun cfg =>
      Finset.univ.image (fun t : Fin d → ZMod 2 =>
        z2VecToBool (cfg.1 + ∑ i : Fin d, t i • cfg.2 i))
    let constOn : Finset (Fin n → Bool) → Finset ((Fin n → Bool) → Bool) := fun S =>
      Finset.univ.filter (fun f => ∃ b : Bool, ∀ x ∈ S, f x = b)
    have hcard_img : ∀ cfg : Cfg, LinearIndependent (ZMod 2) cfg.2 → (affImg cfg).card = 2 ^ d := by
      intro cfg hli
      have hinj : Function.Injective (fun t : Fin d → ZMod 2 =>
          z2VecToBool (cfg.1 + ∑ i : Fin d, t i • cfg.2 i)) := by
        intro t₁ t₂ heq
        have h1 : cfg.1 + ∑ i : Fin d, t₁ i • cfg.2 i = cfg.1 + ∑ i : Fin d, t₂ i • cfg.2 i := by
          have := congrArg boolVecToZ2 heq
          simpa [boolVecToZ2_z2VecToBool] using this
        have h2 : (∑ i : Fin d, t₁ i • cfg.2 i) = ∑ i : Fin d, t₂ i • cfg.2 i := add_left_cancel h1
        have h3 : (∑ i : Fin d, (t₁ i - t₂ i) • cfg.2 i) = 0 := by
          simp only [sub_smul, Finset.sum_sub_distrib, h2, sub_self]
        have h4 := (Fintype.linearIndependent_iff.mp hli) (fun i => t₁ i - t₂ i) h3
        funext i; exact sub_eq_zero.mp (h4 i)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
        ZMod.card, Fintype.card_fin]
    have hcard_const : ∀ S : Finset (Fin n → Bool),
        (constOn S).card ≤ 2 * 2 ^ (2 ^ n - S.card) := by
      intro S
      let enc : ((Fin n → Bool) → Bool) → Bool × ({x : Fin n → Bool // x ∉ S} → Bool) :=
        fun f => (if h : S.Nonempty then f h.choose else false, fun y => f y.val)
      have hinj : Set.InjOn enc (constOn S : Set ((Fin n → Bool) → Bool)) := by
        intro f₁ hf₁ f₂ hf₂ heq
        have h1 := (Finset.mem_filter.mp hf₁).2
        have h2 := (Finset.mem_filter.mp hf₂).2
        rcases h1 with ⟨b₁, hb₁⟩
        rcases h2 with ⟨b₂, hb₂⟩
        funext x
        by_cases hx : x ∈ S
        · have hne : S.Nonempty := ⟨x, hx⟩
          have hfirst : (enc f₁).1 = (enc f₂).1 := congrArg Prod.fst heq
          simp only [enc, hne, dite_true] at hfirst
          rw [hb₁ x hx, hb₂ x hx, ← hb₁ hne.choose hne.choose_spec, ← hb₂ hne.choose hne.choose_spec, hfirst]
        · have hsec : (enc f₁).2 ⟨x, hx⟩ = (enc f₂).2 ⟨x, hx⟩ :=
            congrFun (congrArg Prod.snd heq) ⟨x, hx⟩
          exact hsec
      have hcard_le : (constOn S).card ≤ Fintype.card (Bool × ({x : Fin n → Bool // x ∉ S} → Bool)) := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_univ _
      have hsub_card : Fintype.card {x : Fin n → Bool // x ∉ S} = 2 ^ n - S.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe]
      rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_bool, hsub_card] at hcard_le
      exact hcard_le
    let validCfgs : Finset Cfg := Finset.univ.filter (fun cfg => LinearIndependent (ZMod 2) cfg.2)
    let badFns : Finset ((Fin n → Bool) → Bool) := validCfgs.biUnion (fun cfg => constOn (affImg cfg))
    have hpow_le : 2 ^ d ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hdn
    have hbad_card : badFns.card < Fintype.card ((Fin n → Bool) → Bool) := by
      have h1 : badFns.card ≤ ∑ cfg ∈ validCfgs, (constOn (affImg cfg)).card := Finset.card_biUnion_le
      have h2 : (∑ cfg ∈ validCfgs, (constOn (affImg cfg)).card) ≤
          ∑ _cfg ∈ validCfgs, (2 * 2 ^ (2 ^ n - 2 ^ d)) := by
        refine Finset.sum_le_sum fun cfg hcfg => ?_
        rw [← hcard_img cfg (Finset.mem_filter.mp hcfg).2]
        exact hcard_const (affImg cfg)
      have h3 : validCfgs.card ≤ Fintype.card Cfg := Finset.card_le_univ _
      have hcfg_card : Fintype.card Cfg = 2 ^ (n * (d + 1)) := by
        dsimp only [Cfg]
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
          ZMod.card, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_add]
        congr 1; ring
      have htot : Fintype.card ((Fin n → Bool) → Bool) = 2 ^ (2 ^ n) := by
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have h4 : badFns.card ≤ 2 ^ (n * (d + 1) + 1 + (2 ^ n - 2 ^ d)) := by
        calc badFns.card
            ≤ validCfgs.card * (2 * 2 ^ (2 ^ n - 2 ^ d)) := by simpa using h1.trans h2
          _ ≤ 2 ^ (n * (d + 1)) * (2 * 2 ^ (2 ^ n - 2 ^ d)) := by
              rw [← hcfg_card]; exact Nat.mul_le_mul_right _ h3
          _ = 2 ^ (n * (d + 1) + 1 + (2 ^ n - 2 ^ d)) := by
              rw [pow_add, pow_add, pow_one, mul_assoc]
      have hlt_exp : n * (d + 1) + 1 + (2 ^ n - 2 ^ d) < 2 ^ n := by omega
      rw [htot]
      exact lt_of_le_of_lt h4 (Nat.pow_lt_pow_right (by norm_num) hlt_exp)
    have hne_univ : badFns ≠ Finset.univ := by
      intro h; rw [h, Finset.card_univ] at hbad_card; exact lt_irrefl _ hbad_card
    have hex_f : ∃ f : (Fin n → Bool) → Bool, f ∉ badFns := by
      by_contra hall; push Not at hall
      exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
    rcases hex_f with ⟨f, hf_not_bad⟩
    refine ⟨f, ?_⟩
    intro x₀ V hV
    by_contra hconst
    push Not at hconst
    -- Every x, y in x₀ + V have f x = f y!
    have hconst_val : ∃ b : Bool, ∀ x : Fin n → Bool, boolVecToZ2 x - x₀ ∈ V → f x = b := by
      refine ⟨f (z2VecToBool x₀), fun x hx => ?_⟩
      exact hconst x (z2VecToBool x₀) hx (by
        change boolVecToZ2 (z2VecToBool x₀) - x₀ ∈ V
        rw [boolVecToZ2_z2VecToBool, sub_self]; exact V.zero_mem)
    -- Extract d linearly independent vectors in V via Module.finBasis!
    let bV := Module.finBasis (ZMod 2) V
    let v : Fin d → (Fin n → ZMod 2) := fun i => (bV (Fin.castLE hV i)).val
    have hv_li : LinearIndependent (ZMod 2) v := by
      have h1 : LinearIndependent (ZMod 2) (fun i : Fin d => bV (Fin.castLE hV i)) :=
        bV.linearIndependent.comp (Fin.castLE hV) (Fin.castLE_injective hV)
      exact h1.map' V.subtype V.ker_subtype
    have hf_in_const : f ∈ constOn (affImg (x₀, v)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hconst_val with ⟨b, hb⟩
      refine ⟨b, fun x hx => ?_⟩
      rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
      apply hb
      rw [boolVecToZ2_z2VecToBool, add_sub_cancel_left]
      exact V.sum_mem fun i _ => V.smul_mem (t i) (bV (Fin.castLE hV i)).property
    have hf_bad : f ∈ badFns :=
      Finset.mem_biUnion.mpr ⟨(x₀, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_li⟩, hf_in_const⟩
    exact hf_not_bad hf_bad
  · -- d > n: vacuously every function is a d-disperser!
    refine ⟨fun _ => false, fun x₀ V hV => ?_⟩
    have hle : Module.finrank (ZMod 2) V ≤ n := by
      calc Module.finrank (ZMod 2) V
          ≤ Module.finrank (ZMod 2) (Fin n → ZMod 2) := Submodule.finrank_le V
        _ = n := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega

/-- Unconditional existence of an `O(log n)`-dimensional affine disperser for every `n ≥ 1`. -/
theorem exists_sublinear_affineDisperser (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : (Fin n → Bool) → Bool, IsAffineDisperser f (logDisperserDim n) :=
  exists_affineDisperser_of_budget (logDisperserDim_budget n hn)

/-- **Unconditional `4n - O(log n)` Full-`B_2` Circuit Lower Bound:**
For every `n ≥ 1`, there exists `f : (Fin n → Bool) → Bool` such that EVERY unrestricted 16-gate `B_2`
circuit computing `f` has size `C.size ≥ 4 * n - 8 * logDisperserDim n` (`= 4n - O(log n)`)! -/
theorem exists_func_b2_size_ge_4n_sub_log (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : (Fin n → Bool) → Bool,
      ∀ (C : B2Circuit n 1), (∀ x : Fin n → Bool, C.eval x 0 = f x) →
        4 * n ≤ C.size + 8 * logDisperserDim n := by
  obtain ⟨f, hf⟩ := exists_sublinear_affineDisperser n hn
  exact ⟨f, fun C hcomp => affineDisperser_b2_size_ge_4n_minus_8d hf C hcomp⟩


/-! ### Walsh–Hadamard Criterion and Parseval Barrier -/

theorem z2Sign_add (a b : ZMod 2) : z2Sign (a + b) = z2Sign a * z2Sign b := by
  fin_cases a <;> fin_cases b <;> decide

theorem z2Sign_sq (a : ZMod 2) : z2Sign a * z2Sign a = 1 := by
  fin_cases a <;> decide

theorem boolSign_sq (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> decide

theorem z2Dot_add_left {n : ℕ} (a b c : Fin n → ZMod 2) :
    z2Dot (a + b) c = z2Dot a c + z2Dot b c := by
  simp only [z2Dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem z2Dot_add_right {n : ℕ} (a b c : Fin n → ZMod 2) :
    z2Dot a (b + c) = z2Dot a b + z2Dot a c := by
  simp only [z2Dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem z2Dot_sub_right {n : ℕ} (a b c : Fin n → ZMod 2) :
    z2Dot a (b - c) = z2Dot a b + z2Dot a c := by
  have h : b - c = b + c := by funext i; exact z2_sub_eq_add (b i) (c i)
  rw [h, z2Dot_add_right]

theorem sum_z2Sign_dot {n : ℕ} (v : Fin n → ZMod 2) :
    (∑ α : Fin n → ZMod 2, z2Sign (z2Dot α v)) = if v = 0 then (2 ^ n : ℤ) else 0 := by
  by_cases hv : v = 0
  · subst hv
    have h0 : ∀ α : Fin n → ZMod 2, z2Sign (z2Dot α 0) = 1 := fun α => by
      simp [z2Dot, z2Sign]
    simp [h0, ZMod.card, Fintype.card_fin]
  · simp only [hv, ite_false]
    have hex : ∃ i : Fin n, v i = 1 := by
      by_contra hall; push Not at hall
      apply hv; funext i
      rcases z2_eq_zero_or_one (v i) with h0 | h1
      · exact h0
      · exact absurd h1 (hall i)
    rcases hex with ⟨i₀, hi₀⟩
    let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) :=
      { toFun := fun α => α + Pi.single i₀ 1
        invFun := fun α => α + Pi.single i₀ 1
        left_inv := fun α => by funext i; simp [add_assoc, z2_add_self]
        right_inv := fun α => by funext i; simp [add_assoc, z2_add_self] }
    have hflip : ∀ α, z2Sign (z2Dot (e α) v) = - z2Sign (z2Dot α v) := by
      intro α
      have hdot : z2Dot (Pi.single i₀ (1 : ZMod 2)) v = 1 := by
        unfold z2Dot
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀]
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      have h1 : z2Dot (e α) v = z2Dot α v + 1 := by
        change z2Dot (α + Pi.single i₀ 1) v = _; rw [z2Dot_add_left, hdot]
      rw [h1, z2Sign_add]
      have hneg : z2Sign 1 = -1 := by decide
      rw [hneg]; ring
    have hsum : (∑ α : Fin n → ZMod 2, z2Sign (z2Dot α v)) =
        ∑ α : Fin n → ZMod 2, z2Sign (z2Dot (e α) v) :=
      (Equiv.sum_comp e (fun α => z2Sign (z2Dot α v))).symm
    have hneg_sum : (∑ α : Fin n → ZMod 2, z2Sign (z2Dot (e α) v)) =
        - ∑ α : Fin n → ZMod 2, z2Sign (z2Dot α v) := by
      simp only [hflip, Finset.sum_neg_distrib]
    linarith

/-- **Exact Walsh–Hadamard Parseval Identity:** `∑_α W_f(α)^2 = 4^n`. -/
theorem walsh_parseval {n : ℕ} (f : (Fin n → Bool) → Bool) :
    (∑ α : Fin n → ZMod 2, (walshCoeff f α) ^ 2) = (2 ^ n : ℤ) * (2 ^ n : ℤ) := by
  have hexp : ∀ α : Fin n → ZMod 2, (walshCoeff f α) ^ 2 =
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        boolSign (f x) * boolSign (f y) * z2Sign (z2Dot α (boolVecToZ2 x + boolVecToZ2 y)) := by
    intro α
    rw [sq, walshCoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [z2Dot_add_right, z2Sign_add]; ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ x : Fin n → Bool,
      (∑ α : Fin n → ZMod 2, ∑ y : Fin n → Bool,
        boolSign (f x) * boolSign (f y) * z2Sign (z2Dot α (boolVecToZ2 x + boolVecToZ2 y))) = (2 ^ n : ℤ) := by
    intro x
    rw [Finset.sum_comm]
    have hterm : ∀ y : Fin n → Bool,
        (∑ α : Fin n → ZMod 2,
          boolSign (f x) * boolSign (f y) * z2Sign (z2Dot α (boolVecToZ2 x + boolVecToZ2 y))) =
        if y = x then (2 ^ n : ℤ) else 0 := by
      intro y
      rw [← Finset.mul_sum, sum_z2Sign_dot]
      by_cases hyx : y = x
      · subst hyx
        have h0 : boolVecToZ2 y + boolVecToZ2 y = 0 := by funext i; exact z2_add_self _
        simp [h0, boolSign_sq]
      · have hnz : boolVecToZ2 x + boolVecToZ2 y ≠ 0 := by
          intro h0; apply hyx; funext i
          have hi : boolToZ2 (x i) + boolToZ2 (y i) = 0 := congrFun h0 i
          cases hx : x i <;> cases hy : y i <;> simp [hx, hy, boolToZ2] at hi ⊢
        simp [hyx, hnz]
    simp [hterm]
  simp [hinner, Fintype.card_bool, Fintype.card_fin]

/-- **Parseval Barrier (`walsh_parseval_barrier`):**
Every Boolean function `f : (Fin n → Bool) → Bool` has some `α` with `W_f(α)^2 ≥ 2^n`,
so `max_α |W_f(α)| ≥ 2^{n/2}`. Consequently, for the strict certificate `max_α |W_f(α)| < 2^d`,
Parseval forces integer `d ≥ ⌊n / 2⌋ + 1` (ruling out `d < ⌊n / 2⌋ + 1` and preventing nontrivial
`4n - 8d` lower bounds from Walsh/Fourier bias alone). -/
theorem walsh_parseval_barrier {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∃ α : Fin n → ZMod 2, (2 ^ n : ℤ) ≤ (walshCoeff f α) ^ 2 := by
  by_contra hall
  push Not at hall
  have hlt : (∑ α : Fin n → ZMod 2, (walshCoeff f α) ^ 2) <
      ∑ _α : Fin n → ZMod 2, (2 ^ n : ℤ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun α _ => hall α
  rw [walsh_parseval] at hlt
  have hcard : (∑ _α : Fin n → ZMod 2, (2 ^ n : ℤ)) = (2 ^ n : ℤ) * (2 ^ n : ℤ) := by
    simp [ZMod.card, Fintype.card_fin]
  omega

/-- Helper: every linear functional `ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2` equals `z2Dot α`. -/
theorem exists_z2Dot_of_linearMap {n : ℕ} (ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ∃ α : Fin n → ZMod 2, ∀ v, ℓ v = z2Dot α v := by
  refine ⟨fun i => ℓ (Pi.single i 1), fun v => ?_⟩
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ZMod 2) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  unfold z2Dot
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Helper: for any subspace `V` and vector `u ∉ V`, there exists `α` orthogonal to `V` with `z2Dot α u = 1`. -/
theorem exists_orth_vec_ne_zero {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    {u : Fin n → ZMod 2} (hu : u ∉ V) :
    ∃ α : Fin n → ZMod 2, (∀ v ∈ V, z2Dot α v = 0) ∧ z2Dot α u = 1 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl V
  -- Decompose u = v₀ + w₀ with v₀ ∈ V, w₀ ∈ W, w₀ ≠ 0!
  have hmem_sup : u ∈ V ⊔ W := by rw [hcompl.sup_eq_top]; exact Submodule.mem_top
  rcases Submodule.mem_sup.mp hmem_sup with ⟨v₀, hv₀, w₀, hw₀, huvw⟩
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0; rw [h0, add_zero] at huvw; exact hu (huvw ▸ hv₀)
  -- Build a linear functional on W mapping w₀ ↦ 1 (using complement of span {w₀} in W)
  let L : Submodule (ZMod 2) W := Submodule.span (ZMod 2) {⟨w₀, hw₀⟩}
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl L
  -- Define functional on V ⊕ W via (v, w) ↦ coord of w in L
  let projW : (Fin n → ZMod 2) →ₗ[ZMod 2] W :=
    (Submodule.projectionOnto W V hcompl.symm)
  let projL : W →ₗ[ZMod 2] L :=
    (Submodule.projectionOnto L W' hW')
  -- On L = span {w₀}, every element is c • w₀ uniquely (since w₀ ≠ 0 in ZMod 2: either 0 or w₀!)
  let toZ2 : L →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => if x.val.val = 0 then 0 else 1
      map_add' := by
        intro x y
        have hmem : ∀ z : L, z.val.val = 0 ∨ z.val.val = w₀ := by
          intro z
          rcases Submodule.mem_span_singleton.mp z.property with ⟨c, hc⟩
          have hc' : c • w₀ = z.val.val := congrArg Subtype.val hc
          rcases z2_eq_zero_or_one c with rfl | rfl
          · left; rw [← hc', zero_smul]
          · right; rw [← hc', one_smul]
        rcases hmem x with hx | hx <;> rcases hmem y with hy | hy
        · simp [hx, hy]
        · simp [hx, hy, hw₀_ne]
        · simp [hx, hy, hw₀_ne]
        · have hw00 : w₀ + w₀ = 0 := by funext i; exact z2_add_self _
          simp [hx, hy, hw₀_ne, hw00, z2_add_self]
      map_smul' := by
        intro c x
        rcases z2_eq_zero_or_one c with rfl | rfl
        · simp
        · simp }
  let ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := toZ2.comp (projL.comp projW)
  obtain ⟨α, hα⟩ := exists_z2Dot_of_linearMap ℓ
  refine ⟨α, fun v hv => ?_, ?_⟩
  · rw [← hα]
    have hpw : projW v = 0 := Submodule.projectionOnto_apply_right hcompl.symm ⟨v, hv⟩
    simp [ℓ, hpw]
  · rw [← hα, ← huvw, map_add]
    have hpw_v : projW v₀ = 0 := Submodule.projectionOnto_apply_right hcompl.symm ⟨v₀, hv₀⟩
    have hpw_w : projW w₀ = ⟨w₀, hw₀⟩ := Submodule.projectionOnto_apply_left hcompl.symm ⟨w₀, hw₀⟩
    have hpl_w : projL ⟨w₀, hw₀⟩ = ⟨⟨w₀, hw₀⟩, Submodule.subset_span (Set.mem_singleton _)⟩ :=
      Submodule.projectionOnto_apply_left hW' ⟨⟨w₀, hw₀⟩, Submodule.subset_span (Set.mem_singleton _)⟩
    simp [ℓ, hpw_v, hpw_w, hpl_w, toZ2, hw₀_ne]

/-- **Fourier / Walsh Affine-Disperser Criterion (`isAffineDisperser_of_walshBound`):**
If `|W_f(α)| < 2^d` for EVERY `α ∈ 𝔽₂ⁿ`, then `f` is a `d`-dimensional affine disperser! -/
theorem isAffineDisperser_of_walshBound {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hW : ∀ α : Fin n → ZMod 2, |walshCoeff f α| < (2 ^ d : ℤ)) :
    IsAffineDisperser f d := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro x₀ V hV
  by_contra hconst
  push Not at hconst
  obtain ⟨b, hb⟩ : ∃ b : Bool, ∀ x : Fin n → Bool, boolVecToZ2 x - x₀ ∈ V → f x = b :=
    ⟨f (z2VecToBool x₀), fun x hx =>
      hconst x (z2VecToBool x₀) hx (by
        change boolVecToZ2 (z2VecToBool x₀) - x₀ ∈ V
        rw [boolVecToZ2_z2VecToBool, sub_self]; exact V.zero_mem)⟩
  let Vorth : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun α => ∀ v ∈ V, z2Dot α v = 0)
  have h0_mem : (0 : Fin n → ZMod 2) ∈ Vorth :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v _ => by simp [z2Dot]⟩
  have hVorth_ne : Vorth.Nonempty := ⟨0, h0_mem⟩
  -- Orthogonality sum over V⊥
  have horth_sum : ∀ u : Fin n → ZMod 2,
      (∑ α ∈ Vorth, z2Sign (z2Dot α u)) = if u ∈ V then (Vorth.card : ℤ) else 0 := by
    intro u
    by_cases hu : u ∈ V
    · simp only [hu, ite_true]
      have hall1 : ∀ α ∈ Vorth, z2Sign (z2Dot α u) = 1 := fun α hα => by
        rw [(Finset.mem_filter.mp hα).2 u hu]; rfl
      rw [Finset.sum_congr rfl hall1, Finset.sum_const, nsmul_eq_mul, mul_one]
    · simp only [hu, ite_false]
      obtain ⟨β, hβV, hβu⟩ := exists_orth_vec_ne_zero V hu
      have hshift : ∀ α, α ∈ Vorth ↔ α + β ∈ Vorth := by
        intro α; simp only [Vorth, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h v hv; rw [z2Dot_add_left, h v hv, hβV v hv, add_zero]
        · intro h v hv
          have := h v hv; rw [z2Dot_add_left, hβV v hv, add_zero] at this; exact this
      have hsum_eq : (∑ α ∈ Vorth, z2Sign (z2Dot (α + β) u)) = ∑ α ∈ Vorth, z2Sign (z2Dot α u) := by
        refine Finset.sum_bij (fun α _ => α + β) (fun α hα => (hshift α).mp hα) ?_ ?_ (fun _ _ => rfl)
        · intro a₁ _ a₂ _ heq; exact add_right_cancel heq
        · intro a ha
          refine ⟨a + β, (hshift (a + β)).mpr ?_, ?_⟩
          · have hcancel : a + β + β = a := by funext i; simp [add_assoc, z2_add_self]
            rwa [hcancel]
          · funext i; simp [add_assoc, z2_add_self]
      have hflip : ∀ α, z2Sign (z2Dot (α + β) u) = - z2Sign (z2Dot α u) := by
        intro α; rw [z2Dot_add_left, hβu, z2Sign_add]
        have h1 : z2Sign 1 = -1 := rfl
        rw [h1]; ring
      rw [Finset.sum_congr rfl (fun α _ => hflip α), Finset.sum_neg_distrib] at hsum_eq
      linarith
  -- Compute S_tot = ∑_{α ∈ V⊥} z2Sign(α·x₀) * walshCoeff f α
  let Stot : ℤ := ∑ α ∈ Vorth, z2Sign (z2Dot α x₀) * walshCoeff f α
  have hStot_eq : Stot = (Vorth.card : ℤ) * (boolSign b * (Fintype.card V : ℤ)) := by
    dsimp only [Stot, walshCoeff]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ x : Fin n → Bool,
        (∑ α ∈ Vorth, z2Sign (z2Dot α x₀) * (boolSign (f x) * z2Sign (z2Dot α (boolVecToZ2 x)))) =
        if boolVecToZ2 x - x₀ ∈ V then (Vorth.card : ℤ) * boolSign b else 0 := by
      intro x
      have hfact : ∀ α ∈ Vorth,
          z2Sign (z2Dot α x₀) * (boolSign (f x) * z2Sign (z2Dot α (boolVecToZ2 x))) =
          boolSign (f x) * z2Sign (z2Dot α (boolVecToZ2 x - x₀)) := by
        intro α _
        rw [z2Dot_sub_right, z2Sign_add]; ring
      rw [Finset.sum_congr rfl hfact, ← Finset.mul_sum, horth_sum]
      by_cases hx : boolVecToZ2 x - x₀ ∈ V
      · simp [hx, hb x hx, mul_comm]
      · simp [hx]
    simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard_coset : (Finset.univ.filter (fun x : Fin n → Bool => boolVecToZ2 x - x₀ ∈ V)).card = Fintype.card V := by
      refine Finset.card_bij (fun x hx => ⟨boolVecToZ2 x - x₀, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ |>.trans (Finset.card_univ)
      · intro x₁ _ x₂ _ heq
        have h1 : boolVecToZ2 x₁ - x₀ = boolVecToZ2 x₂ - x₀ := congrArg Subtype.val heq
        have h2 : boolVecToZ2 x₁ = boolVecToZ2 x₂ := sub_left_inj.mp h1
        have h3 := congrArg z2VecToBool h2
        simpa [z2VecToBool_boolVecToZ2] using h3
      · intro v _
        refine ⟨z2VecToBool (x₀ + v.val), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [boolVecToZ2_z2VecToBool, add_sub_cancel_left]; exact v.property
        · apply Subtype.ext
          change boolVecToZ2 (z2VecToBool (x₀ + v.val)) - x₀ = v.val
          rw [boolVecToZ2_z2VecToBool, add_sub_cancel_left]
    rw [hcard_coset]; ring
  -- Lower bound |Stot| ≥ |V⊥| * 2^d
  have hcardV : Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
    have he := Module.finBasis (ZMod 2) V |>.equivFun
    rw [Fintype.card_congr he.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hge_pow : (2 ^ d : ℤ) ≤ (Fintype.card V : ℤ) := by
    rw [hcardV]; exact_mod_cast Nat.pow_le_pow_right (by norm_num) hV
  have habs_Stot : (Vorth.card : ℤ) * (2 ^ d : ℤ) ≤ |Stot| := by
    have hb1 : |boolSign b| = 1 := by cases b <;> decide
    rw [hStot_eq, abs_mul, abs_mul, hb1, one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hge_pow (Nat.cast_nonneg _)
  -- Upper bound |Stot| < |V⊥| * 2^d
  have hlt_Stot : |Stot| < (Vorth.card : ℤ) * (2 ^ d : ℤ) := by
    calc |Stot|
        ≤ ∑ α ∈ Vorth, |z2Sign (z2Dot α x₀) * walshCoeff f α| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ α ∈ Vorth, |walshCoeff f α| := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [abs_mul]
          have h1 : |z2Sign (z2Dot α x₀)| = 1 := by
            unfold z2Sign; split_ifs <;> decide
          rw [h1, one_mul]
      _ < ∑ _α ∈ Vorth, (2 ^ d : ℤ) := Finset.sum_lt_sum_of_nonempty hVorth_ne fun α _ => hW α
      _ = (Vorth.card : ℤ) * (2 ^ d : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
  omega

/-! ### 5.3 Explicit Inner Product `IP_k` (`d = k + 1`, `2 * k ≤ C.size + 4`) -/

/-- Explicit Inner Product function `IP_k(x₁..x_k, y₁..y_k) = ∑_{i=1}^k x_i y_i (mod 2)`. -/
def innerProdFn (k : ℕ) (x : Fin (2 * k) → Bool) : Bool :=
  z2ToBool (∑ i : Fin k, boolToZ2 (x ⟨i.val, by omega⟩) * boolToZ2 (x ⟨k + i.val, by omega⟩))

/-- **Explicit Disperser Proof (`innerProd_isAffineDisperser`):**
`IP_k` is a `(k + 1)`-dimensional affine disperser on `2k` bits! (Totally-isotropic symplectic proof.) -/
theorem innerProd_isAffineDisperser (k : ℕ) : IsAffineDisperser (innerProdFn k) (k + 1) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro x₀ V hV
  by_contra hconst
  push Not at hconst
  have hip : ∀ u : Fin (2 * k) → ZMod 2,
      boolToZ2 (innerProdFn k (z2VecToBool u)) =
        ∑ i : Fin k, u ⟨i.val, by omega⟩ * u ⟨k + i.val, by omega⟩ := by
    intro u
    unfold innerProdFn
    rw [boolToZ2_z2ToBool]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [z2VecToBool, boolToZ2_z2ToBool]
  -- Define the symplectic swap involution J : i ↔ k + i
  let J : (Fin (2 * k) → ZMod 2) →ₗ[ZMod 2] (Fin (2 * k) → ZMod 2) :=
    { toFun := fun v j => if h : j.val < k then v ⟨k + j.val, by omega⟩ else v ⟨j.val - k, by omega⟩
      map_add' := fun u v => by funext j; simp only [Pi.add_apply]; split_ifs <;> rfl
      map_smul' := fun c v => by funext j; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl }
  have hJ_dot : ∀ u v : Fin (2 * k) → ZMod 2,
      z2Dot (J u) v = ∑ i : Fin k, (u ⟨k + i.val, by omega⟩ * v ⟨i.val, by omega⟩ +
        u ⟨i.val, by omega⟩ * v ⟨k + i.val, by omega⟩) := by
    intro u v
    unfold z2Dot
    have hsplit : (∑ j : Fin (2 * k), J u j * v j) =
        (∑ i : Fin k, J u ⟨i.val, by omega⟩ * v ⟨i.val, by omega⟩) +
        (∑ i : Fin k, J u ⟨k + i.val, by omega⟩ * v ⟨k + i.val, by omega⟩) := by
      have hcast : ∀ (m : ℕ) (f : Fin (m + m) → ZMod 2),
          (∑ j : Fin (m + m), f j) =
          (∑ i : Fin m, f (Fin.castAdd m i)) + (∑ i : Fin m, f (Fin.natAdd m i)) :=
        fun m f => Fin.sum_univ_add f
      have h2k : 2 * k = k + k := by omega
      let f' : Fin (k + k) → ZMod 2 := fun j => J u ⟨j.val, by omega⟩ * v ⟨j.val, by omega⟩
      have hsum_eq : (∑ j : Fin (2 * k), J u j * v j) = ∑ j : Fin (k + k), f' j := by
        refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (@congrArg (Fin (k + k)) ℕ _ _ Fin.val h))
          (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      rw [hsum_eq, hcast k f']
      rfl
    rw [hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : J u ⟨i.val, by omega⟩ = u ⟨k + i.val, by omega⟩ := by simp [J, i.isLt]
    have h2 : J u ⟨k + i.val, by omega⟩ = u ⟨i.val, by omega⟩ := by
      have hnot : ¬ (k + i.val < k) := by omega
      have hsub : k + i.val - k = i.val := by omega
      simp only [J, LinearMap.coe_mk, AddHom.coe_mk, hnot, dite_false, hsub]
    rw [h1, h2]
  -- Since IP_k is constant on x₀ + V, for all u, v ∈ V, z2Dot (J u) v = 0!
  have hiso : ∀ u ∈ V, ∀ v ∈ V, z2Dot (J u) v = 0 := by
    intro u hu v hv
    have hval_eq : ∀ w ∈ V,
        boolToZ2 (innerProdFn k (z2VecToBool (x₀ + w))) = boolToZ2 (innerProdFn k (z2VecToBool x₀)) := by
      intro w hw
      congr 1
      exact hconst (z2VecToBool (x₀ + w)) (z2VecToBool x₀)
        (by change boolVecToZ2 (z2VecToBool (x₀ + w)) - x₀ ∈ V; rw [boolVecToZ2_z2VecToBool, add_sub_cancel_left]; exact hw)
        (by change boolVecToZ2 (z2VecToBool x₀) - x₀ ∈ V; rw [boolVecToZ2_z2VecToBool, sub_self]; exact V.zero_mem)
    have h1 := hval_eq (u + v) (V.add_mem hu hv)
    have h2 := hval_eq u hu
    have h3 := hval_eq v hv
    rw [hip, hip] at h1 h2 h3
    have h4 : (∑ i : Fin k, ((x₀ + (u + v)) ⟨i.val, by omega⟩ * (x₀ + (u + v)) ⟨k + i.val, by omega⟩ +
        (x₀ + u) ⟨i.val, by omega⟩ * (x₀ + u) ⟨k + i.val, by omega⟩ +
        (x₀ + v) ⟨i.val, by omega⟩ * (x₀ + v) ⟨k + i.val, by omega⟩ +
        x₀ ⟨i.val, by omega⟩ * x₀ ⟨k + i.val, by omega⟩)) = 0 := by
      simp only [Finset.sum_add_distrib]
      rw [h1, h2, h3]
      calc _ = ((∑ i : Fin k, x₀ ⟨i.val, by omega⟩ * x₀ ⟨k + i.val, by omega⟩) +
                (∑ i : Fin k, x₀ ⟨i.val, by omega⟩ * x₀ ⟨k + i.val, by omega⟩)) +
               ((∑ i : Fin k, x₀ ⟨i.val, by omega⟩ * x₀ ⟨k + i.val, by omega⟩) +
                (∑ i : Fin k, x₀ ⟨i.val, by omega⟩ * x₀ ⟨k + i.val, by omega⟩)) := by abel
        _ = 0 := by simp [z2_add_self]
    rw [hJ_dot, ← h4]
    have hpol : ∀ a b c d e g : ZMod 2,
        d * e + c * g =
          (a + (c + e)) * (b + (d + g)) + (a + c) * (b + d) + (a + e) * (b + g) + a * b := by
      intro a b c d e g
      have h2 : (2 : ZMod 2) = 0 := rfl
      have h4 : (4 : ZMod 2) = 0 := rfl
      calc d * e + c * g
          = d * e + c * g + 4 * (a * b) + 2 * (a * d + a * g + b * c + b * e + c * d + e * g) := by
              rw [h2, h4]; ring
        _ = _ := by ring
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]
    exact hpol _ _ _ _ _ _
  -- Show finrank V ≤ 2k - finrank V via V ⊆ ker (evV ∘ J) where evV is surjective onto V → ZMod 2!
  let bV := Module.finBasis (ZMod 2) V
  let evV : (Fin (2 * k) → ZMod 2) →ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) V) → ZMod 2) :=
    { toFun := fun α r => z2Dot α (bV r).val
      map_add' := fun a b => by funext r; exact z2Dot_add_left a b _
      map_smul' := fun c a => by
        funext r; simp only [z2Dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  let Φ := evV.comp J
  have hsub_ker : V ≤ LinearMap.ker Φ := by
    intro u hu
    rw [LinearMap.mem_ker]
    funext r
    exact hiso u hu (bV r).val (bV r).property
  have hJ_surj : Function.Surjective J := by
    intro y
    refine ⟨J y, ?_⟩
    funext j
    by_cases hj : j.val < k
    · have hnot : ¬ (k + j.val < k) := by omega
      have hsub : k + j.val - k = j.val := by omega
      simp [J, hj, hnot, hsub]
    · have hlt : j.val - k < k := by omega
      have hadd : k + (j.val - k) = j.val := by omega
      simp [J, hj, hlt, hadd]
  have hevV_surj : Function.Surjective evV := by
    intro t
    -- Build functional on V sending bV r ↦ t r, extend to Fin (2k) → ZMod 2 via complement!
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl V
    let projV : (Fin (2 * k) → ZMod 2) →ₗ[ZMod 2] V := Submodule.projectionOnto V W hW
    let gV : V →ₗ[ZMod 2] ZMod 2 := bV.constr (ZMod 2) t
    obtain ⟨α, hα⟩ := exists_z2Dot_of_linearMap (gV.comp projV)
    refine ⟨α, ?_⟩
    funext r
    change z2Dot α (bV r).val = t r
    rw [← hα]
    have hp : projV (bV r).val = bV r := Submodule.projectionOnto_apply_left hW (bV r)
    simp [gV, hp]
  have hΦ_surj : Function.Surjective Φ := hevV_surj.comp hJ_surj
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  have hrng : Module.finrank (ZMod 2) (LinearMap.range Φ) = Module.finrank (ZMod 2) V := by
    rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hdom : Module.finrank (ZMod 2) (Fin (2 * k) → ZMod 2) = 2 * k := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hle_ker : Module.finrank (ZMod 2) V ≤ Module.finrank (ZMod 2) (LinearMap.ker Φ) :=
    Submodule.finrank_mono hsub_ker
  omega

/-- Immediate explicit full-`B_2` lower bound on `IP_k` from Demenkov–Kulikov `3n - 4d`:
`2 * k ≤ C.size + 4` for every unrestricted `B_2` circuit computing `IP_k`! -/
theorem innerProd_b2_size_ge (k : ℕ) (C : B2Circuit (2 * k) 1)
    (hcomp : ∀ x : Fin (2 * k) → Bool, C.eval x 0 = innerProdFn k x) :
    2 * k ≤ C.size + 4 := by
  have h := affineDisperser_b2_size_ge_3n (innerProd_isAffineDisperser k) C hcomp
  omega

end B2FourNFloor
