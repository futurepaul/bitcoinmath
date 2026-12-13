module

public import AlgebraicRigidityIPS.LocalMaps
public import AlgebraicRigidityIPS.Statements.Expansion

@[expose] public section

namespace AlgebraicRigidityIPS.Expansion

open AlgebraicRigidityIPS.LocalMaps

open scoped BigOperators

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem Goldreich4Spec.card_vars {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (i : Fin N) :
    (spec.vars i).card = 4 := by
  have hd := spec.hDistinct i
  unfold Goldreich4Spec.vars
  rw [Finset.card_insert_of_notMem (by simp [hd.1, hd.2.1, hd.2.2.1]),
      Finset.card_insert_of_notMem (by simp [hd.2.2.2.1, hd.2.2.2.2.1]),
      Finset.card_pair hd.2.2.2.2.2]

theorem Goldreich4Spec.eval_eq {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (x : Fin m → ZMod 2) (i : Fin N) :
    spec.toPrinter.eval x i =
      spec.constBit i + x (spec.a₁ i) + x (spec.a₂ i) + x (spec.b i) * x (spec.c i) :=
  eval_goldreich4Printer spec.constBit spec.a₁ spec.a₂ spec.b spec.c
    (fun j => (spec.hDistinct j).2.2.2.2.2) x i

/-- Unique-neighbor boundary `∂₁^S(U)` in the 4-variable constraint graph. -/
def Goldreich4Spec.uniqueVars {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (U : Finset (Fin N)) :
    Finset (Fin m) :=
  (spec.nbrs U).filter fun v => (U.filter fun i => v ∈ spec.vars i).card = 1

/-- Elementary factorial lower bound: `2 ^ (j - 1) ≤ j!` for all `j ≥ 1`. -/
private theorem two_pow_pred_le_factorial (j : ℕ) (hj : 1 ≤ j) : 2 ^ (j - 1) ≤ j.factorial := by
  induction j with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hprev := ih (by omega)
      simp only [Nat.add_sub_cancel] at hprev ⊢
      rw [pow_succ, Nat.factorial_succ]
      have h2 : 2 ≤ m + 1 + 1 := by omega
      calc 2 ^ m * 2 ≤ (m + 1).factorial * 2 := Nat.mul_le_mul_right 2 hprev
        _ = 2 * (m + 1).factorial := mul_comm _ _
        _ ≤ (m + 1 + 1) * (m + 1).factorial := Nat.mul_le_mul_right _ h2

/-- Geometric sum upper bound: `∑ i ∈ range r, (1 / 2 : ℝ) ^ i ≤ 2`. -/
private theorem sum_half_pow_le_two (r : ℕ) :
    ∑ i ∈ Finset.range r, (1 / 2 : ℝ) ^ i ≤ 2 := by
  have hclosed : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hclosed r]
  have hnonneg : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ r := by positivity
  linarith

/-- Geometric sum upper bound for quarter powers starting at `2`:
`∑ s ∈ Finset.Icc 2 n, (1 / 4 : ℝ) ^ s ≤ 1 / 12`. -/
private theorem sum_quarter_pow_Icc_le (n : ℕ) :
    ∑ s ∈ Finset.Icc 2 n, (1 / 4 : ℝ) ^ s ≤ 1 / 12 := by
  have hclosed : ∀ k : ℕ,
      ∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ (i + 2) = (1 / 12 : ℝ) - (1 / 12 : ℝ) * (1 / 4 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ, pow_succ]
      ring
  by_cases hn : n < 2
  · have hemp : Finset.Icc 2 n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    norm_num
  · have hbij : ∑ s ∈ Finset.Icc 2 n, (1 / 4 : ℝ) ^ s =
        ∑ i ∈ Finset.range (n - 1), (1 / 4 : ℝ) ^ (i + 2) := by
      refine Finset.sum_nbij' (fun s => s - 2) (fun i => i + 2) ?_ ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_Icc] at hs; simp only [Finset.mem_range]; omega
      · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
      · intro s hs; simp only [Finset.mem_Icc] at hs; omega
      · intro i _; omega
      · intro s hs; simp only [Finset.mem_Icc] at hs; congr 1; omega
    rw [hbij, hclosed (n - 1)]
    have hnn : (0 : ℝ) ≤ (1 / 12 : ℝ) * (1 / 4 : ℝ) ^ (n - 1) := by positivity
    linarith

/-- Elementary Stirling-free bound: `r ^ r ≤ 3 ^ r * r!` for every `r : ℕ`. -/
private theorem pow_le_three_pow_mul_factorial (r : ℕ) : r ^ r ≤ 3 ^ r * r.factorial := by
  have hstep : ∀ n : ℕ, 1 ≤ n → ((n + 1 : ℝ) ^ n) ≤ 3 * (n : ℝ) ^ n := by
    intro n hn
    have hbin : ((1 : ℝ) + (n : ℝ)) ^ n =
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (n : ℝ) ^ (n - j) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
    have hsplit : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (n : ℝ) ^ (n - j) =
        (n : ℝ) ^ n + ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * (n : ℝ) ^ (n - j) := by
      rw [Finset.sum_range_eq_add_Ico _ (by omega)]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      rfl
    have hterm : ∀ j ∈ Finset.Icc 1 n,
        (n.choose j : ℝ) * (n : ℝ) ^ (n - j) ≤ (n : ℝ) ^ n * (1 / 2 : ℝ) ^ (j - 1) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
      have hnat : n.choose j * 2 ^ (j - 1) ≤ n ^ j := by
        calc n.choose j * 2 ^ (j - 1)
            ≤ n.choose j * j.factorial := Nat.mul_le_mul_left _ (two_pow_pred_le_factorial j hj1)
          _ = j.factorial * n.choose j := mul_comm _ _
          _ = n.descFactorial j := (Nat.descFactorial_eq_factorial_mul_choose n j).symm
          _ ≤ n ^ j := Nat.descFactorial_le_pow n j
      have hreal : (n.choose j : ℝ) * (2 : ℝ) ^ (j - 1) ≤ (n : ℝ) ^ j := by exact_mod_cast hnat
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (j - 1) := by positivity
      have hdiv : (n.choose j : ℝ) ≤ (n : ℝ) ^ j / (2 : ℝ) ^ (j - 1) :=
        (le_div_iff₀ hpos).mpr hreal
      have hpow : (n : ℝ) ^ j * (n : ℝ) ^ (n - j) = (n : ℝ) ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hjn]
      calc (n.choose j : ℝ) * (n : ℝ) ^ (n - j)
          ≤ ((n : ℝ) ^ j / (2 : ℝ) ^ (j - 1)) * (n : ℝ) ^ (n - j) :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = ((n : ℝ) ^ j * (n : ℝ) ^ (n - j)) * (1 / (2 : ℝ) ^ (j - 1)) := by ring
        _ = (n : ℝ) ^ n * (1 / 2 : ℝ) ^ (j - 1) := by rw [hpow, one_div_pow]
    have hsum : ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * (n : ℝ) ^ (n - j) ≤
        2 * (n : ℝ) ^ n := by
      calc ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℝ) * (n : ℝ) ^ (n - j)
          ≤ ∑ j ∈ Finset.Icc 1 n, (n : ℝ) ^ n * (1 / 2 : ℝ) ^ (j - 1) :=
            Finset.sum_le_sum hterm
        _ = (n : ℝ) ^ n * ∑ j ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ (j - 1) := by
            rw [← Finset.mul_sum]
        _ = (n : ℝ) ^ n * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i := by
            congr 1
            refine Finset.sum_nbij' (fun j => j - 1) (fun i => i + 1) ?_ ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
            · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
            · intro j hj; simp only [Finset.mem_Icc] at hj; omega
            · intro i _; omega
            · intro j _; rfl
        _ ≤ (n : ℝ) ^ n * 2 := mul_le_mul_of_nonneg_left (sum_half_pow_le_two n) (by positivity)
        _ = 2 * (n : ℝ) ^ n := mul_comm _ _
    have hcomm : ((n : ℝ) + 1) ^ n = ((1 : ℝ) + (n : ℝ)) ^ n := by ring
    linarith
  induction r with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => norm_num
    | succ m =>
      have hreal_ih : (((m + 1 : ℕ) : ℝ) ^ (m + 1)) ≤ (3 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) := by
        exact_mod_cast ih
      have hst := hstep (m + 1) (by omega)
      have hreal : (((m + 2 : ℕ) : ℝ) ^ (m + 2)) ≤ (3 : ℝ) ^ (m + 2) * ((m + 2).factorial : ℝ) := by
        have hcast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        have hfac : ((m + 2).factorial : ℝ) = (((m + 1 : ℕ) : ℝ) + 1) * ((m + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hcast, pow_succ, hfac, pow_succ]
        have hpos : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by positivity
        calc (((m + 1 : ℕ) : ℝ) + 1) ^ (m + 1) * (((m + 1 : ℕ) : ℝ) + 1)
            ≤ (3 * ((m + 1 : ℕ) : ℝ) ^ (m + 1)) * (((m + 1 : ℕ) : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right hst hpos
          _ ≤ (3 * ((3 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ))) * (((m + 1 : ℕ) : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hreal_ih (by norm_num)) hpos
          _ = (3 : ℝ) ^ (m + 1) * 3 * ((((m + 1 : ℕ) : ℝ) + 1) * ((m + 1).factorial : ℝ)) := by ring
      exact_mod_cast hreal

/-- Elementary binomial upper bound: `(n.choose r : ℝ) ≤ (3 * n / r) ^ r` for all `r ≥ 1`. -/
private theorem choose_le_three_pow_div {n r : ℕ} (hr : 1 ≤ r) :
    (n.choose r : ℝ) ≤ (3 * (n : ℝ) / (r : ℝ)) ^ r := by
  have hnat : n.choose r * r ^ r ≤ (3 * n) ^ r := by
    calc n.choose r * r ^ r
        ≤ n.choose r * (3 ^ r * r.factorial) :=
          Nat.mul_le_mul_left _ (pow_le_three_pow_mul_factorial r)
      _ = 3 ^ r * (r.factorial * n.choose r) := by ring
      _ = 3 ^ r * n.descFactorial r := by rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ 3 ^ r * n ^ r := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n r)
      _ = (3 * n) ^ r := by rw [mul_pow]
  have hreal : (n.choose r : ℝ) * (r : ℝ) ^ r ≤ (3 * (n : ℝ)) ^ r := by exact_mod_cast hnat
  have hpos : (0 : ℝ) < (r : ℝ) ^ r := by positivity
  rw [div_pow]
  exact (le_div_iff₀ hpos).mpr hreal

/-- Exact permutation-agreement upper bound (`card_perm_agree_le`):
At most `(M - F.card)!` permutations of `Fin M` agree with `φ` on a subset `F ⊆ Fin M`. -/
private theorem card_perm_agree_le {M : ℕ} (F : Finset (Fin M)) (φ : Fin M → Fin M) :
    ((Finset.univ : Finset (Equiv.Perm (Fin M))).filter fun π => ∀ x ∈ F, π x = φ x).card ≤
      (M - F.card).factorial := by
  classical
  set S := (Finset.univ : Finset (Equiv.Perm (Fin M))).filter fun π => ∀ x ∈ F, π x = φ x
  by_cases hne : S.Nonempty
  · obtain ⟨π₀, hπ₀⟩ := hne
    have hπ₀F : ∀ x ∈ F, π₀ x = φ x := (Finset.mem_filter.mp hπ₀).2
    let f : S → Equiv.Perm {x : Fin M // x ∉ F} := fun ⟨π, hπ⟩ =>
      let σ : Equiv.Perm (Fin M) := π₀⁻¹ * π
      have hfix : ∀ x ∈ F, σ x = x := fun x hx => by
        change π₀.symm (π x) = x
        rw [(Finset.mem_filter.mp hπ).2 x hx, ← hπ₀F x hx, Equiv.symm_apply_apply]
      { toFun := fun ⟨x, hx⟩ => ⟨σ x, fun hmem => hx (by
          have := hfix (σ x) hmem
          have hEq : σ (σ x) = σ x := this
          have hEq2 : σ x = x := σ.injective hEq
          rwa [hEq2] at hmem)⟩
        invFun := fun ⟨x, hx⟩ => ⟨σ⁻¹ x, fun hmem => hx (by
          have hEq : σ (σ.symm x) = σ.symm x := hfix (σ⁻¹ x) hmem
          rw [Equiv.apply_symm_apply] at hEq
          change σ.symm x ∈ F at hmem
          rwa [← hEq] at hmem)⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (by simp [σ])
        right_inv := fun ⟨x, _⟩ => Subtype.ext (by simp [σ]) }
    have hf_inj : Function.Injective f := by
      rintro ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩ heq
      apply Subtype.ext
      apply Equiv.ext
      intro x
      by_cases hxF : x ∈ F
      · rw [(Finset.mem_filter.mp hπ₁).2 x hxF, (Finset.mem_filter.mp hπ₂).2 x hxF]
      · have hval := congrArg (fun e => (e ⟨x, hxF⟩).val) heq
        change π₀.symm (π₁ x) = π₀.symm (π₂ x) at hval
        exact π₀.symm.injective hval
    have hcard_le : Fintype.card S ≤ Fintype.card (Equiv.Perm {x : Fin M // x ∉ F}) :=
      Fintype.card_le_of_injective f hf_inj
    have hsub_card : Fintype.card {x : Fin M // x ∉ F} = M - F.card := by
      have h1 : Fintype.card {x : Fin M // x ∉ F} = (Finset.univ.filter fun x : Fin M => x ∉ F).card :=
        Fintype.card_subtype _
      rw [h1]
      have h2 : Finset.univ.filter (fun x : Fin M => x ∉ F) = Finset.univ \ F := by
        ext x; simp
      rw [h2, Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ, Fintype.card_fin]
    rw [Fintype.card_coe, Fintype.card_perm, hsub_card] at hcard_le
    exact hcard_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Inductive permutation image-avoidance bound on `F ⊔ U`. -/
private theorem card_perm_maps_into_aux {M : ℕ} (U : Finset (Fin M)) :
    ∀ (F A : Finset (Fin M)) (φ : Fin M → Fin M), Disjoint U F →
      ((Finset.univ : Finset (Equiv.Perm (Fin M))).filter
        fun π => (∀ x ∈ F, π x = φ x) ∧ (∀ u ∈ U, π u ∈ A)).card ≤
        (A \ F.image φ).card.descFactorial U.card * (M - (F.card + U.card)).factorial := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    intro F A φ _
    simp only [Finset.notMem_empty, false_implies, implies_true, and_true, Finset.card_empty,
      Nat.descFactorial_zero, one_mul, add_zero]
    exact card_perm_agree_le F φ
  | @insert u₀ U hu₀U ih =>
    intro F A φ hDisj
    have hu₀NotF : u₀ ∉ F := Finset.disjoint_left.mp hDisj (Finset.mem_insert_self u₀ U)
    have hDisjU : Disjoint U F :=
      Finset.disjoint_left.mpr fun u hu => Finset.disjoint_left.mp hDisj (Finset.mem_insert_of_mem hu)
    set S := (Finset.univ : Finset (Equiv.Perm (Fin M))).filter
      fun π => (∀ x ∈ F, π x = φ x) ∧ (∀ u ∈ insert u₀ U, π u ∈ A)
    set B := A \ F.image φ
    have hmaps : ∀ π ∈ S, π u₀ ∈ B := by
      intro π hπ
      obtain ⟨_, hF, hU⟩ := Finset.mem_filter.mp hπ
      refine Finset.mem_sdiff.mpr ⟨hU u₀ (Finset.mem_insert_self _ _), fun him => ?_⟩
      rcases Finset.mem_image.mp him with ⟨x, hxF, hxEq⟩
      have hEq : π u₀ = π x := by rw [hF x hxF, hxEq]
      exact hu₀NotF (π.injective hEq ▸ hxF)
    have hpart : S.card = ∑ v ∈ B, (S.filter fun π => π u₀ = v).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    rw [hpart]
    cases hB : B.card with
    | zero =>
      have hBemp : B = ∅ := Finset.card_eq_zero.mp hB
      simp [hBemp]
    | succ k =>
      have hfiber : ∀ v ∈ B, (S.filter fun π => π u₀ = v).card ≤
          k.descFactorial U.card * (M - (F.card + (insert u₀ U).card)).factorial := by
        intro v hvB
        let F' := insert u₀ F
        let φ' := Function.update φ u₀ v
        have hDisj' : Disjoint U F' := by
          rw [Finset.disjoint_insert_right]
          exact ⟨hu₀U, hDisjU⟩
        have hsub : S.filter (fun π => π u₀ = v) ⊆
            (Finset.univ : Finset (Equiv.Perm (Fin M))).filter
              fun π => (∀ x ∈ F', π x = φ' x) ∧ (∀ u ∈ U, π u ∈ A) := by
          intro π hπ
          obtain ⟨hπS, hπu₀⟩ := Finset.mem_filter.mp hπ
          obtain ⟨_, hF, hU⟩ := Finset.mem_filter.mp hπS
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun u hu => hU u (Finset.mem_insert_of_mem hu)⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxF
          · simpa [φ'] using hπu₀
          · have hne : x ≠ u₀ := fun h => hu₀NotF (h ▸ hxF)
            simpa [φ', hne] using hF x hxF
        have himEq : F'.image φ' = insert v (F.image φ) := by
          ext y
          simp only [F', Finset.mem_image, Finset.mem_insert]
          constructor
          · rintro ⟨x, rfl | hxF, rfl⟩
            · left; simp [φ']
            · right; refine ⟨x, hxF, ?_⟩
              have hne : x ≠ u₀ := fun h => hu₀NotF (h ▸ hxF)
              simp [φ', hne]
          · rintro (rfl | ⟨x, hxF, rfl⟩)
            · exact ⟨u₀, Or.inl rfl, by simp [φ']⟩
            · have hne : x ≠ u₀ := fun h => hu₀NotF (h ▸ hxF)
              exact ⟨x, Or.inr hxF, by simp [φ', hne]⟩
        have hdiffEq : A \ F'.image φ' = B.erase v := by
          rw [himEq]
          ext y
          simp only [B, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          tauto
        have hcardB' : (A \ F'.image φ').card = k := by
          rw [hdiffEq, Finset.card_erase_of_mem hvB, hB]; omega
        have hcardF' : F'.card + U.card = F.card + (insert u₀ U).card := by
          rw [Finset.card_insert_of_notMem hu₀NotF, Finset.card_insert_of_notMem hu₀U]
          omega
        calc (S.filter fun π => π u₀ = v).card
            ≤ ((Finset.univ : Finset (Equiv.Perm (Fin M))).filter
                fun π => (∀ x ∈ F', π x = φ' x) ∧ (∀ u ∈ U, π u ∈ A)).card :=
              Finset.card_le_card hsub
          _ ≤ (A \ F'.image φ').card.descFactorial U.card * (M - (F'.card + U.card)).factorial :=
              ih F' A φ' hDisj'
          _ = k.descFactorial U.card * (M - (F.card + (insert u₀ U).card)).factorial := by
              rw [hcardB', hcardF']
      calc ∑ v ∈ B, (S.filter fun π => π u₀ = v).card
          ≤ ∑ _ ∈ B, k.descFactorial U.card * (M - (F.card + (insert u₀ U).card)).factorial :=
            Finset.sum_le_sum hfiber
        _ = (k + 1) * (k.descFactorial U.card * (M - (F.card + (insert u₀ U).card)).factorial) := by
            rw [Finset.sum_const, smul_eq_mul, hB]
        _ = ((k + 1) * k.descFactorial U.card) * (M - (F.card + (insert u₀ U).card)).factorial := by ring
        _ = (k + 1).descFactorial (U.card + 1) * (M - (F.card + (insert u₀ U).card)).factorial := by
            rw [Nat.succ_descFactorial_succ]
        _ = (k + 1).descFactorial (insert u₀ U).card * (M - (F.card + (insert u₀ U).card)).factorial := by
            rw [Finset.card_insert_of_notMem hu₀U]

/-- Master permutation sampling bound (`card_perm_maps_into_le`):
The fraction of permutations `π : Equiv.Perm (Fin M)` mapping `U` into `A` is at most
`(|A| / M) ^ |U|`. -/
private theorem card_perm_maps_into_le {M : ℕ} (U A : Finset (Fin M)) (hM : 1 ≤ M) :
    (((Finset.univ : Finset (Equiv.Perm (Fin M))).filter fun π => ∀ u ∈ U, π u ∈ A).card : ℝ) ≤
      ((A.card : ℝ) / (M : ℝ)) ^ U.card * (M.factorial : ℝ) := by
  have h1 := card_perm_maps_into_aux U ∅ A id (Finset.disjoint_empty_right U)
  simp only [Finset.notMem_empty, false_implies, implies_true, true_and, Finset.image_empty,
    Finset.sdiff_empty, Finset.card_empty, zero_add] at h1
  have hUle : U.card ≤ M := by
    calc U.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_card (Finset.subset_univ U)
      _ = M := by simp
  have hAle : A.card ≤ M := by
    calc A.card ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_le_card (Finset.subset_univ A)
      _ = M := by simp
  have hdesc_fac : ∀ r : ℕ, r ≤ M → M.descFactorial r * (M - r).factorial = M.factorial := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Nat.descFactorial_succ]
      have hstep : (M - k) * (M - (k + 1)).factorial = (M - k).factorial := by
        have : M - k = (M - (k + 1)) + 1 := by omega
        rw [this, Nat.factorial_succ]
      calc (M - k) * M.descFactorial k * (M - (k + 1)).factorial
          = M.descFactorial k * ((M - k) * (M - (k + 1)).factorial) := by ring
        _ = M.descFactorial k * (M - k).factorial := by rw [hstep]
        _ = M.factorial := ih (by omega)
  have hdesc_ratio : ∀ r : ℕ, r ≤ M →
      A.card.descFactorial r * M ^ r ≤ A.card ^ r * M.descFactorial r := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      have hmul : (A.card - k) * M ≤ A.card * (M - k) := by
        by_cases hka : k ≤ A.card
        · have h1 : (A.card - k) * M + k * M = A.card * M := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hka]
          have h2 : A.card * (M - k) + A.card * k = A.card * M := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          have h3 : A.card * k ≤ k * M := by
            rw [mul_comm k M]
            exact Nat.mul_le_mul_right k hAle
          omega
        · have h0 : A.card - k = 0 := by omega
          rw [h0, zero_mul]
          exact Nat.zero_le _
      calc (A.card - k) * A.card.descFactorial k * (M ^ k * M)
          = ((A.card - k) * M) * (A.card.descFactorial k * M ^ k) := by ring
        _ ≤ (A.card * (M - k)) * (A.card ^ k * M.descFactorial k) :=
            Nat.mul_le_mul hmul (ih (by omega))
        _ = A.card ^ k * A.card * ((M - k) * M.descFactorial k) := by ring
  have hnat : A.card.descFactorial U.card * (M - U.card).factorial * M ^ U.card ≤
      A.card ^ U.card * M.factorial := by
    calc A.card.descFactorial U.card * (M - U.card).factorial * M ^ U.card
        = (A.card.descFactorial U.card * M ^ U.card) * (M - U.card).factorial := by ring
      _ ≤ (A.card ^ U.card * M.descFactorial U.card) * (M - U.card).factorial :=
          Nat.mul_le_mul_right _ (hdesc_ratio U.card hUle)
      _ = A.card ^ U.card * (M.descFactorial U.card * (M - U.card).factorial) := by ring
      _ = A.card ^ U.card * M.factorial := by rw [hdesc_fac U.card hUle]
  have hreal : (A.card.descFactorial U.card * (M - U.card).factorial : ℝ) * (M : ℝ) ^ U.card ≤
      (A.card : ℝ) ^ U.card * (M.factorial : ℝ) := by exact_mod_cast hnat
  have hpos : (0 : ℝ) < (M : ℝ) ^ U.card := by positivity
  have hdiv : (A.card.descFactorial U.card * (M - U.card).factorial : ℝ) ≤
      ((A.card : ℝ) / (M : ℝ)) ^ U.card * (M.factorial : ℝ) := by
    rw [div_pow, div_mul_eq_mul_div]
    exact (le_div_iff₀ hpos).mpr hreal
  have h1r : (((Finset.univ : Finset (Equiv.Perm (Fin M))).filter fun π => ∀ u ∈ U, π u ∈ A).card : ℝ) ≤
      (A.card.descFactorial U.card * (M - U.card).factorial : ℝ) := by exact_mod_cast h1
  exact h1r.trans hdiv

private abbrev SampleLeft (k : ℕ) :=
  Equiv.Perm (Fin (2 * k + 1)) × (Fin (2 * k + 1) → Fin (k - 1))

private abbrev SampleRight (k : ℕ) :=
  Equiv.Perm (Fin (3 * k)) × (Fin (2 * k + 1) → Fin (k - 1))

private abbrev SampleSpace (k : ℕ) := SampleLeft k × SampleRight k

private def sampleB {k : ℕ} (hk : 2 ≤ k) (g₂ : Equiv.Perm (Fin (2 * k + 1))) (i : Fin (2 * k + 1)) :
    Fin (2 * k) :=
  ⟨(g₂ i).val % k, by have := Nat.mod_lt (g₂ i).val (by omega : 0 < k); omega⟩

private def sampleA₁ {k : ℕ} (hk : 2 ≤ k) (g₂ : Equiv.Perm (Fin (2 * k + 1)))
    (δ : Fin (2 * k + 1) → Fin (k - 1)) (i : Fin (2 * k + 1)) : Fin (2 * k) :=
  ⟨((g₂ i).val % k + 1 + (δ i).val) % k, by
    have := Nat.mod_lt ((g₂ i).val % k + 1 + (δ i).val) (by omega : 0 < k); omega⟩

private def sampleC {k : ℕ} (hk : 2 ≤ k) (g₃ : Equiv.Perm (Fin (3 * k))) (i : Fin (2 * k + 1)) :
    Fin (2 * k) :=
  ⟨k + (g₃ ⟨i.val, by omega⟩).val % k, by
    have := Nat.mod_lt (g₃ ⟨i.val, by omega⟩).val (by omega : 0 < k); omega⟩

private def sampleA₂ {k : ℕ} (hk : 2 ≤ k) (g₃ : Equiv.Perm (Fin (3 * k)))
    (δ : Fin (2 * k + 1) → Fin (k - 1)) (i : Fin (2 * k + 1)) : Fin (2 * k) :=
  ⟨k + ((g₃ ⟨i.val, by omega⟩).val % k + 1 + (δ i).val) % k, by
    have := Nat.mod_lt ((g₃ ⟨i.val, by omega⟩).val % k + 1 + (δ i).val) (by omega : 0 < k); omega⟩

private def sampleVars {k : ℕ} (hk : 2 ≤ k) (ω : SampleSpace k) (i : Fin (2 * k + 1)) :
    Finset (Fin (2 * k)) :=
  {sampleA₁ hk ω.1.1 ω.1.2 i, sampleA₂ hk ω.2.1 ω.2.2 i,
   sampleB hk ω.1.1 i, sampleC hk ω.2.1 i}

private theorem sample_distinct {k : ℕ} (hk : 2 ≤ k) (ω : SampleSpace k) (i : Fin (2 * k + 1)) :
    sampleA₁ hk ω.1.1 ω.1.2 i ≠ sampleA₂ hk ω.2.1 ω.2.2 i ∧
    sampleA₁ hk ω.1.1 ω.1.2 i ≠ sampleB hk ω.1.1 i ∧
    sampleA₁ hk ω.1.1 ω.1.2 i ≠ sampleC hk ω.2.1 i ∧
    sampleA₂ hk ω.2.1 ω.2.2 i ≠ sampleB hk ω.1.1 i ∧
    sampleA₂ hk ω.2.1 ω.2.2 i ≠ sampleC hk ω.2.1 i ∧
    sampleB hk ω.1.1 i ≠ sampleC hk ω.2.1 i := by
  have hmod_ne : ∀ r d : ℕ, r < k → d < k - 1 → (r + 1 + d) % k ≠ r := by
    intro r d hr hd heq
    have hlt : 1 + d < k := by omega
    by_cases hsum : r + 1 + d < k
    · rw [Nat.mod_eq_of_lt hsum] at heq; omega
    · have hlt2 : r + 1 + d - k < k := by omega
      have hmod : (r + 1 + d) % k = r + 1 + d - k := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
      rw [hmod] at heq; omega
  have h1 : (sampleA₁ hk ω.1.1 ω.1.2 i).val < k := Nat.mod_lt _ (by omega)
  have h2 : k ≤ (sampleA₂ hk ω.2.1 ω.2.2 i).val := Nat.le_add_right _ _
  have h3 : (sampleB hk ω.1.1 i).val < k := Nat.mod_lt _ (by omega)
  have h4 : k ≤ (sampleC hk ω.2.1 i).val := Nat.le_add_right _ _
  refine ⟨fun h => by have := congrArg Fin.val h; omega,
          fun h => hmod_ne _ _ (Nat.mod_lt _ (by omega)) (ω.1.2 i).isLt (congrArg Fin.val h),
          fun h => by have := congrArg Fin.val h; omega,
          fun h => by have := congrArg Fin.val h; omega,
          fun h => hmod_ne ((ω.2.1 ⟨i.val, by omega⟩).val % k) (ω.2.2 i).val
            (Nat.mod_lt _ (by omega)) (ω.2.2 i).isLt (by
            have hv := congrArg Fin.val h
            simp only [sampleA₂, sampleC] at hv
            omega),
          fun h => by have := congrArg Fin.val h; omega⟩

private theorem sample_quadDeg_le_three {k : ℕ} (hk : 2 ≤ k) (ω : SampleSpace k) (v : Fin (2 * k)) :
    (Finset.univ.filter fun i : Fin (2 * k + 1) =>
      sampleB hk ω.1.1 i = v ∨ sampleC hk ω.2.1 i = v).card ≤ 3 := by
  by_cases hv : v.val < k
  · have hsub : (Finset.univ.filter fun i : Fin (2 * k + 1) =>
        sampleB hk ω.1.1 i = v ∨ sampleC hk ω.2.1 i = v).image ω.1.1 ⊆
        Finset.univ.filter fun x : Fin (2 * k + 1) => x.val % k = v.val := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases (Finset.mem_filter.mp hi).2 with hb | hc
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Fin.val hb⟩
      · exfalso; have := congrArg Fin.val hc; simp only [sampleC] at this; omega
    have hcard_res : (Finset.univ.filter fun x : Fin (2 * k + 1) => x.val % k = v.val).card ≤ 3 := by
      have hmap : (Finset.univ.filter fun x : Fin (2 * k + 1) => x.val % k = v.val).card ≤
          (Finset.range 3).card := by
        refine Finset.card_le_card_of_injOn (fun x => x.val / k)
          (fun x _ => Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by omega))) ?_
        intro x hx y hy hdiv
        dsimp only at hdiv
        have hmx := (Finset.mem_filter.mp hx).2
        have hmy := (Finset.mem_filter.mp hy).2
        apply Fin.ext
        rw [← Nat.div_add_mod x.val k, ← Nat.div_add_mod y.val k, hdiv, hmx, hmy]
      simpa using hmap
    calc (Finset.univ.filter fun i : Fin (2 * k + 1) =>
            sampleB hk ω.1.1 i = v ∨ sampleC hk ω.2.1 i = v).card
        = ((Finset.univ.filter fun i : Fin (2 * k + 1) =>
            sampleB hk ω.1.1 i = v ∨ sampleC hk ω.2.1 i = v).image ω.1.1).card :=
          (Finset.card_image_of_injective _ ω.1.1.injective).symm
      _ ≤ (Finset.univ.filter fun x : Fin (2 * k + 1) => x.val % k = v.val).card :=
          Finset.card_le_card hsub
      _ ≤ 3 := hcard_res
  · let emb : Fin (2 * k + 1) → Fin (3 * k) := fun i => ω.2.1 ⟨i.val, by omega⟩
    have hemb_inj : Function.Injective emb := by
      intro i j hij
      have hEq : (⟨i.val, by omega⟩ : Fin (3 * k)) = ⟨j.val, by omega⟩ := ω.2.1.injective hij
      exact Fin.ext (congrArg (Fin.val : Fin (3 * k) → ℕ) hEq)
    have hsub : (Finset.univ.filter fun i : Fin (2 * k + 1) =>
        sampleB hk ω.1.1 i = v ∨ sampleC hk ω.2.1 i = v).image emb ⊆
        Finset.univ.filter fun x : Fin (3 * k) => x.val % k = v.val - k := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases (Finset.mem_filter.mp hi).2 with hb | hc
      · exfalso; have := congrArg Fin.val hb; simp only [sampleB] at this
        have := Nat.mod_lt (ω.1.1 i).val (by omega : 0 < k); omega
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hcv := congrArg Fin.val hc
        simp only [emb, sampleC] at hcv ⊢
        omega
    have hcard_res : (Finset.univ.filter fun x : Fin (3 * k) => x.val % k = v.val - k).card ≤ 3 := by
      have hmap : (Finset.univ.filter fun x : Fin (3 * k) => x.val % k = v.val - k).card ≤
          (Finset.range 3).card := by
        refine Finset.card_le_card_of_injOn (fun x => x.val / k)
          (fun x _ => Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by omega))) ?_
        intro x hx y hy hdiv
        dsimp only at hdiv
        have hmx := (Finset.mem_filter.mp hx).2
        have hmy := (Finset.mem_filter.mp hy).2
        apply Fin.ext
        rw [← Nat.div_add_mod x.val k, ← Nat.div_add_mod y.val k, hdiv, hmx, hmy]
      simpa using hmap
    calc (Finset.univ.filter fun i : Fin (2 * k + 1) =>
            sampleB hk ω.1.1 i = v ∨ sampleC hk ω.2.1 i = v).card
        = ((Finset.univ.filter fun i : Fin (2 * k + 1) =>
            sampleB hk ω.1.1 i = v ∨ sampleC hk ω.2.1 i = v).image emb).card :=
          (Finset.card_image_of_injective _ hemb_inj).symm
      _ ≤ (Finset.univ.filter fun x : Fin (3 * k) => x.val % k = v.val - k).card :=
          Finset.card_le_card hsub
      _ ≤ 3 := hcard_res

/-- **Collision Bad-Event Bound (`card_badColl_le`):**
For `k ≥ 20`, at most `(3 / 4)` of `SampleSpace k` has any quadratic pair collision `{b i, c i} = {b j, c j}` (`i ≠ j`). -/
private theorem card_badColl_le {k : ℕ} (hk : 20 ≤ k) :
    let hk2 : 2 ≤ k := by omega
    (((Finset.univ : Finset (SampleSpace k)).filter fun ω =>
      ∃ i j : Fin (2 * k + 1), i ≠ j ∧
        ({sampleB hk2 ω.1.1 i, sampleC hk2 ω.2.1 i} : Finset (Fin (2 * k))) =
          {sampleB hk2 ω.1.1 j, sampleC hk2 ω.2.1 j}).card : ℝ) ≤
      (3 / 4 : ℝ) * (Fintype.card (SampleSpace k) : ℝ) := by
  classical
  have hk2 : 2 ≤ k := by omega
  dsimp only
  -- For any fixed `g₂ : Perm (Fin (2*k+1))`, count unordered pairs `i < j` with `sampleB g₂ i = sampleB g₂ j`: ≤ `k + 2`.
  have hpairsB : ∀ g₂ : Equiv.Perm (Fin (2 * k + 1)),
      ((upperPairs (2 * k + 1)).filter fun p => sampleB hk2 g₂ p.1 = sampleB hk2 g₂ p.2).card ≤ k + 2 := by
    intro g₂
    have hmap : ((upperPairs (2 * k + 1)).filter fun p => sampleB hk2 g₂ p.1 = sampleB hk2 g₂ p.2).card =
        ((Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter
          fun p => p.1 < p.2 ∧ (g₂ p.1).val % k = (g₂ p.2).val % k).card := by
      congr 1; ext p; simp [mem_upperPairs, sampleB, Fin.ext_iff]
    rw [hmap]
    -- Map `(i, j)` to `(min (g₂ i) (g₂ j), max (g₂ i) (g₂ j))` in `Fin (2*k+1) × Fin (2*k+1)`!
    let φ : Fin (2 * k + 1) × Fin (2 * k + 1) → Fin (2 * k + 1) × Fin (2 * k + 1) :=
      fun p => if g₂ p.1 < g₂ p.2 then (g₂ p.1, g₂ p.2) else (g₂ p.2, g₂ p.1)
    have hφ_inj : Set.InjOn φ
        (↑((Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter
          fun p => p.1 < p.2 ∧ (g₂ p.1).val % k = (g₂ p.2).val % k)) := by
      intro p hp q hq heq
      have hplt : p.1 < p.2 := (Finset.mem_filter.mp hp).2.1
      have hqlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2.1
      dsimp only [φ] at heq
      split_ifs at heq with h1 h2
      · have e1 := g₂.injective (congrArg Prod.fst heq)
        have e2 := g₂.injective (congrArg Prod.snd heq)
        exact Prod.ext e1 e2
      · have e1 := g₂.injective (congrArg Prod.fst heq)
        have e2 := g₂.injective (congrArg Prod.snd heq)
        have := e1 ▸ e2 ▸ hplt
        exact (lt_asymm this hqlt).elim
      · have e1 := g₂.injective (congrArg Prod.fst heq)
        have e2 := g₂.injective (congrArg Prod.snd heq)
        have := e1 ▸ e2 ▸ hplt
        exact (lt_asymm this hqlt).elim
      · have e1 := g₂.injective (congrArg Prod.fst heq)
        have e2 := g₂.injective (congrArg Prod.snd heq)
        exact Prod.ext e2 e1
    set T := (Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter
      fun q => q.1 < q.2 ∧ q.1.val % k = q.2.val % k
    have hmaps : ∀ p ∈ ((Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter
        fun p => p.1 < p.2 ∧ (g₂ p.1).val % k = (g₂ p.2).val % k), φ p ∈ T := by
      intro p hp
      obtain ⟨_, hlt, hmod⟩ := Finset.mem_filter.mp hp
      have hne : g₂ p.1 ≠ g₂ p.2 := fun h => ne_of_lt hlt (g₂.injective h)
      dsimp only [φ]
      split_ifs with h1
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hmod⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp h1) hne.symm, hmod.symm⟩
    have hleT : ((Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter
        fun p => p.1 < p.2 ∧ (g₂ p.1).val % k = (g₂ p.2).val % k).card ≤ T.card :=
      Finset.card_le_card_of_injOn φ hmaps hφ_inj
    -- Count `T`: every `(a, b) ∈ T` has either `b = a + k` (at most `k + 1` choices: `a ≤ k`) or `b = a + 2*k` (`a = 0, b = 2*k`, 1 choice)!
    let diagImg : Finset (Fin (2 * k + 1) × Fin (2 * k + 1)) :=
      (Finset.univ : Finset (Fin (k + 1))).image fun a => (⟨a.val, by omega⟩, ⟨a.val + k, by omega⟩)
    have hTsub : T ⊆ diagImg ∪ {(⟨0, by omega⟩, ⟨2 * k, by omega⟩)} := by
      intro ⟨a, b⟩ hab
      obtain ⟨_, hlt, hmod⟩ := Finset.mem_filter.mp hab
      dsimp only at hlt hmod
      have hltv : a.val < b.val := hlt
      set qa := a.val / k
      set qb := b.val / k
      have ha_eq : k * qa + a.val % k = a.val := Nat.div_add_mod a.val k
      have hb_eq : k * qb + b.val % k = b.val := Nat.div_add_mod b.val k
      have hda : qa < 3 := Nat.div_lt_of_lt_mul (by omega)
      have hdb : qb < 3 := Nat.div_lt_of_lt_mul (by omega)
      have hcases : b.val = a.val + k ∨ (a.val = 0 ∧ b.val = 2 * k) := by
        have hq : qa = 0 ∨ qa = 1 ∨ qa = 2 := by
          match qa, hda with
          | 0, _ => exact Or.inl rfl
          | 1, _ => exact Or.inr (Or.inl rfl)
          | 2, _ => exact Or.inr (Or.inr rfl)
        have hqb : qb = 0 ∨ qb = 1 ∨ qb = 2 := by
          match qb, hdb with
          | 0, _ => exact Or.inl rfl
          | 1, _ => exact Or.inr (Or.inl rfl)
          | 2, _ => exact Or.inr (Or.inr rfl)
        rcases hq with h1 | h1 | h1 <;> rcases hqb with h2 | h2 | h2 <;>
          simp only [h1, h2] at ha_eq hb_eq <;> omega
      rcases hcases with hdiff | ⟨ha0, hb2k⟩
      · apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨⟨a.val, by omega⟩, Finset.mem_univ _, ?_⟩
        ext <;> simp [hdiff]
      · apply Finset.mem_union_right
        simp only [Finset.mem_singleton]
        ext <;> simp [ha0, hb2k]
    have hTcard : T.card ≤ k + 2 := by
      calc T.card
          ≤ (diagImg ∪ {(⟨0, by omega⟩, ⟨2 * k, by omega⟩)}).card := Finset.card_le_card hTsub
        _ ≤ diagImg.card + 1 := Finset.card_union_le _ _
        _ ≤ (Finset.univ : Finset (Fin (k + 1))).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = k + 2 := by simp
    exact hleT.trans hTcard
  -- For any fixed distinct `i ≠ j` in `Fin (2*k+1)`, count `g₃ : Perm (Fin (3*k))` with `sampleC g₃ i = sampleC g₃ j`: ≤ `6 * k * (3*k - 2)!`.
  have hcollC : ∀ i j : Fin (2 * k + 1), i ≠ j →
      ((Finset.univ : Finset (Equiv.Perm (Fin (3 * k)))).filter
        fun g₃ => sampleC hk2 g₃ i = sampleC hk2 g₃ j).card ≤ 6 * k * (3 * k - 2).factorial := by
    intro i j hij
    let i' : Fin (3 * k) := ⟨i.val, by omega⟩
    let j' : Fin (3 * k) := ⟨j.val, by omega⟩
    have hij' : i' ≠ j' := fun h => hij (Fin.ext (congrArg (Fin.val : Fin (3 * k) → ℕ) h))
    set G := (Finset.univ : Finset (Equiv.Perm (Fin (3 * k)))).filter
      fun g₃ => sampleC hk2 g₃ i = sampleC hk2 g₃ j
    set P := (Finset.univ : Finset (Fin (3 * k) × Fin (3 * k))).filter
      fun xy => xy.1 ≠ xy.2 ∧ xy.1.val % k = xy.2.val % k
    have hmaps : ∀ g₃ ∈ G, (g₃ i', g₃ j') ∈ P := by
      intro g₃ hg₃
      have heq := congrArg Fin.val (Finset.mem_filter.mp hg₃).2
      simp only [sampleC] at heq
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hij' (g₃.injective h), ?_⟩
      change (g₃ ⟨i.val, by omega⟩).val % k = (g₃ ⟨j.val, by omega⟩).val % k
      omega
    have hpart : G.card = ∑ xy ∈ P, (G.filter fun g₃ => (g₃ i', g₃ j') = xy).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    have hfib : ∀ xy ∈ P, (G.filter fun g₃ => (g₃ i', g₃ j') = xy).card ≤ (3 * k - 2).factorial := by
      intro xy _
      let F : Finset (Fin (3 * k)) := {i', j'}
      let φ : Fin (3 * k) → Fin (3 * k) := fun u => if u = i' then xy.1 else xy.2
      have hsub : G.filter (fun g₃ => (g₃ i', g₃ j') = xy) ⊆
          (Finset.univ : Finset (Equiv.Perm (Fin (3 * k)))).filter fun g₃ => ∀ u ∈ F, g₃ u = φ u := by
        intro g₃ hg₃
        have hpair := (Finset.mem_filter.mp hg₃).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · simpa [φ] using congrArg Prod.fst hpair
        · simpa [φ, hij'.symm] using congrArg Prod.snd hpair
      have hcardF : F.card = 2 := Finset.card_pair hij'
      calc (G.filter fun g₃ => (g₃ i', g₃ j') = xy).card
          ≤ ((Finset.univ : Finset (Equiv.Perm (Fin (3 * k)))).filter fun g₃ => ∀ u ∈ F, g₃ u = φ u).card :=
            Finset.card_le_card hsub
        _ ≤ (3 * k - F.card).factorial := card_perm_agree_le F φ
        _ = (3 * k - 2).factorial := by rw [hcardF]
    have hPcard : P.card ≤ 6 * k := by
      have hpartP : P.card = ∑ x : Fin (3 * k), (P.filter fun xy => xy.1 = x).card :=
        Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
      rw [hpartP]
      have hrow : ∀ x : Fin (3 * k), (P.filter fun xy => xy.1 = x).card ≤ 2 := by
        intro x
        have hsub : (P.filter fun xy => xy.1 = x).image Prod.snd ⊆
            (Finset.univ.filter fun y : Fin (3 * k) => y.val % k = x.val % k).erase x := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨⟨u, v⟩, huv, rfl⟩
          obtain ⟨hP, rfl⟩ := Finset.mem_filter.mp huv
          obtain ⟨_, hne, hmod⟩ := Finset.mem_filter.mp hP
          exact Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmod.symm⟩⟩
        have hres : (Finset.univ.filter fun y : Fin (3 * k) => y.val % k = x.val % k).card ≤ 3 := by
          have hmap : (Finset.univ.filter fun y : Fin (3 * k) => y.val % k = x.val % k).card ≤
              (Finset.range 3).card := by
            refine Finset.card_le_card_of_injOn (fun y => y.val / k)
              (fun y _ => Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by omega))) ?_
            intro a ha b hb hdiv
            dsimp only at hdiv
            have hma := (Finset.mem_filter.mp ha).2
            have hmb := (Finset.mem_filter.mp hb).2
            apply Fin.ext
            rw [← Nat.div_add_mod a.val k, ← Nat.div_add_mod b.val k, hdiv, hma, hmb]
          simpa using hmap
        have hxmem : x ∈ Finset.univ.filter fun y : Fin (3 * k) => y.val % k = x.val % k :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have himEq : ((P.filter fun xy => xy.1 = x).image Prod.snd).card = (P.filter fun xy => xy.1 = x).card :=
          Finset.card_image_of_injOn fun a ha b hb heq =>
            Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) heq
        calc (P.filter fun xy => xy.1 = x).card
            = ((P.filter fun xy => xy.1 = x).image Prod.snd).card := himEq.symm
          _ ≤ ((Finset.univ.filter fun y : Fin (3 * k) => y.val % k = x.val % k).erase x).card :=
              Finset.card_le_card hsub
          _ = (Finset.univ.filter fun y : Fin (3 * k) => y.val % k = x.val % k).card - 1 :=
              Finset.card_erase_of_mem hxmem
          _ ≤ 2 := by omega
      calc ∑ x : Fin (3 * k), (P.filter fun xy => xy.1 = x).card
          ≤ ∑ _ : Fin (3 * k), 2 := Finset.sum_le_sum fun x _ => hrow x
        _ = 6 * k := by simp; ring
    rw [hpart]
    calc ∑ xy ∈ P, (G.filter fun g₃ => (g₃ i', g₃ j') = xy).card
        ≤ ∑ _ ∈ P, (3 * k - 2).factorial := Finset.sum_le_sum hfib
      _ = P.card * (3 * k - 2).factorial := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 6 * k * (3 * k - 2).factorial := Nat.mul_le_mul_right _ hPcard
  -- Combine over `SampleSpace k = (Perm (2k+1) × δ_a) × (Perm (3k) × δ_b)`!
  set Bad := (Finset.univ : Finset (SampleSpace k)).filter fun ω =>
    ∃ i j : Fin (2 * k + 1), i ≠ j ∧
      ({sampleB hk2 ω.1.1 i, sampleC hk2 ω.2.1 i} : Finset (Fin (2 * k))) =
        {sampleB hk2 ω.1.1 j, sampleC hk2 ω.2.1 j}
  -- Partition `Bad` by `ω.1.1 : Perm (Fin (2*k+1))`!
  have hpartBad : Bad.card = ∑ g₂ : Equiv.Perm (Fin (2 * k + 1)), (Bad.filter fun ω => ω.1.1 = g₂).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
  have hrowBad : ∀ g₂ : Equiv.Perm (Fin (2 * k + 1)),
      (Bad.filter fun ω => ω.1.1 = g₂).card ≤
        (k + 2) * (6 * k * (3 * k - 2).factorial) * (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2 := by
    intro g₂
    set Bpairs := (upperPairs (2 * k + 1)).filter fun p => sampleB hk2 g₂ p.1 = sampleB hk2 g₂ p.2
    have hsub : Bad.filter (fun ω => ω.1.1 = g₂) ⊆
        Bpairs.biUnion fun p =>
          (Finset.univ : Finset (SampleSpace k)).filter fun ω =>
            ω.1.1 = g₂ ∧ sampleC hk2 ω.2.1 p.1 = sampleC hk2 ω.2.1 p.2 := by
      intro ω hω
      obtain ⟨hBad, hg₂⟩ := Finset.mem_filter.mp hω
      obtain ⟨i, j, hij, hpairEq⟩ := (Finset.mem_filter.mp hBad).2
      have hBCeq : sampleB hk2 ω.1.1 i = sampleB hk2 ω.1.1 j ∧ sampleC hk2 ω.2.1 i = sampleC hk2 ω.2.1 j := by
        have hbi : sampleB hk2 ω.1.1 i ∈ ({sampleB hk2 ω.1.1 j, sampleC hk2 ω.2.1 j} : Finset _) := by
          rw [← hpairEq]; simp
        have hci : sampleC hk2 ω.2.1 i ∈ ({sampleB hk2 ω.1.1 j, sampleC hk2 ω.2.1 j} : Finset _) := by
          rw [← hpairEq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hbi hci
        constructor
        · rcases hbi with h | h
          · exact h
          · exfalso; have hv := congrArg Fin.val h; simp only [sampleB, sampleC] at hv
            have := Nat.mod_lt (ω.1.1 i).val (by omega : 0 < k); omega
        · rcases hci with h | h
          · exfalso; have hv := congrArg Fin.val h; simp only [sampleB, sampleC] at hv
            have := Nat.mod_lt (ω.1.1 j).val (by omega : 0 < k); omega
          · exact h
      rw [hg₂] at hBCeq
      by_cases hlt : i < j
      · exact Finset.mem_biUnion.mpr ⟨(i, j),
          Finset.mem_filter.mpr ⟨(mem_upperPairs _).mpr hlt, hBCeq.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₂, hBCeq.2⟩⟩
      · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) hij.symm
        exact Finset.mem_biUnion.mpr ⟨(j, i),
          Finset.mem_filter.mpr ⟨(mem_upperPairs _).mpr hgt, hBCeq.1.symm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₂, hBCeq.2.symm⟩⟩
    have heach : ∀ p ∈ Bpairs,
        ((Finset.univ : Finset (SampleSpace k)).filter fun ω =>
          ω.1.1 = g₂ ∧ sampleC hk2 ω.2.1 p.1 = sampleC hk2 ω.2.1 p.2).card ≤
          6 * k * (3 * k - 2).factorial * (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2 := by
      intro p hp
      have hne : p.1 ≠ p.2 := ne_of_lt ((mem_upperPairs p).mp (Finset.mem_filter.mp hp).1)
      have heq_prod : ((Finset.univ : Finset (SampleSpace k)).filter fun ω =>
            ω.1.1 = g₂ ∧ sampleC hk2 ω.2.1 p.1 = sampleC hk2 ω.2.1 p.2) =
          (({g₂} : Finset _) ×ˢ (Finset.univ : Finset (Fin (2 * k + 1) → Fin (k - 1)))) ×ˢ
          (((Finset.univ : Finset (Equiv.Perm (Fin (3 * k)))).filter
            fun g₃ => sampleC hk2 g₃ p.1 = sampleC hk2 g₃ p.2) ×ˢ
            (Finset.univ : Finset (Fin (2 * k + 1) → Fin (k - 1)))) := by
        ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
        simp [eq_comm]
      rw [heq_prod, Finset.card_product, Finset.card_product, Finset.card_product,
        Finset.card_singleton, one_mul, Finset.card_univ]
      have hC := hcollC p.1 p.2 hne
      calc Fintype.card (Fin (2 * k + 1) → Fin (k - 1)) *
            (((Finset.univ : Finset (Equiv.Perm (Fin (3 * k)))).filter
              fun g₃ => sampleC hk2 g₃ p.1 = sampleC hk2 g₃ p.2).card *
              Fintype.card (Fin (2 * k + 1) → Fin (k - 1)))
          = ((Finset.univ : Finset (Equiv.Perm (Fin (3 * k)))).filter
              fun g₃ => sampleC hk2 g₃ p.1 = sampleC hk2 g₃ p.2).card *
              (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2 := by ring
        _ ≤ (6 * k * (3 * k - 2).factorial) * (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2 :=
            Nat.mul_le_mul_right _ hC
    calc (Bad.filter fun ω => ω.1.1 = g₂).card
        ≤ (Bpairs.biUnion fun p =>
            (Finset.univ : Finset (SampleSpace k)).filter fun ω =>
              ω.1.1 = g₂ ∧ sampleC hk2 ω.2.1 p.1 = sampleC hk2 ω.2.1 p.2).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ Bpairs, ((Finset.univ : Finset (SampleSpace k)).filter fun ω =>
            ω.1.1 = g₂ ∧ sampleC hk2 ω.2.1 p.1 = sampleC hk2 ω.2.1 p.2).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ Bpairs, 6 * k * (3 * k - 2).factorial *
            (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2 :=
          Finset.sum_le_sum heach
      _ = Bpairs.card * (6 * k * (3 * k - 2).factorial *
            (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (k + 2) * (6 * k * (3 * k - 2).factorial *
            (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2) :=
          Nat.mul_le_mul_right _ (hpairsB g₂)
      _ = (k + 2) * (6 * k * (3 * k - 2).factorial) *
            (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2 := by ring
  have hBadNat : Bad.card ≤ (2 * k + 1).factorial * ((k + 2) * (6 * k * (3 * k - 2).factorial)) *
      (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2 := by
    rw [hpartBad]
    calc ∑ g₂ : Equiv.Perm (Fin (2 * k + 1)), (Bad.filter fun ω => ω.1.1 = g₂).card
        ≤ ∑ _ : Equiv.Perm (Fin (2 * k + 1)),
            (k + 2) * (6 * k * (3 * k - 2).factorial) *
              (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2 :=
          Finset.sum_le_sum fun g₂ _ => hrowBad g₂
      _ = (2 * k + 1).factorial * ((k + 2) * (6 * k * (3 * k - 2).factorial)) *
            (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            smul_eq_mul]
          ring
  have hTotalCard : Fintype.card (SampleSpace k) =
      (2 * k + 1).factorial * (3 * k).factorial *
        (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2 := by
    simp only [SampleSpace, SampleLeft, SampleRight, Fintype.card_prod, Fintype.card_perm,
      Fintype.card_fin]
    ring
  have hfac3k : (3 * k).factorial = 3 * k * (3 * k - 1) * (3 * k - 2).factorial := by
    have h1 : 3 * k = (3 * k - 1) + 1 := by omega
    have h2 : 3 * k - 1 = (3 * k - 2) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ, ← h1]
    conv_lhs => rw [h2, Nat.factorial_succ, ← h2]
    ring
  have h4bad : 4 * Bad.card ≤ 3 * Fintype.card (SampleSpace k) := by
    have h34 : 4 * ((k + 2) * (6 * k)) ≤ 3 * (3 * k * (3 * k - 1)) := by
      zify [show 1 ≤ 3 * k by omega]
      nlinarith
    calc 4 * Bad.card
        ≤ 4 * ((2 * k + 1).factorial * ((k + 2) * (6 * k * (3 * k - 2).factorial)) *
            (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2) :=
          Nat.mul_le_mul_left 4 hBadNat
      _ = (4 * ((k + 2) * (6 * k))) *
            ((2 * k + 1).factorial * (3 * k - 2).factorial *
              (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2) := by ring
      _ ≤ (3 * (3 * k * (3 * k - 1))) *
            ((2 * k + 1).factorial * (3 * k - 2).factorial *
              (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2) :=
          Nat.mul_le_mul_right _ h34
      _ = 3 * ((2 * k + 1).factorial * (3 * k * (3 * k - 1) * (3 * k - 2).factorial) *
            (Fintype.card (Fin (2 * k + 1) → Fin (k - 1))) ^ 2) := by ring
      _ = 3 * Fintype.card (SampleSpace k) := by rw [← hfac3k, ← hTotalCard]
  have hreal : (4 : ℝ) * (Bad.card : ℝ) ≤ 3 * (Fintype.card (SampleSpace k) : ℝ) := by
    exact_mod_cast h4bad
  linarith

/-- Injectivity of cyclic shift `d ↦ (r + 1 + d) % k` on `0 ≤ d < k - 1`. -/
private theorem mod_add_one_inj {k r d₁ d₂ : ℕ} (hk : 2 ≤ k) (hr : r < k)
    (hd₁ : d₁ < k - 1) (hd₂ : d₂ < k - 1) (h : (r + 1 + d₁) % k = (r + 1 + d₂) % k) :
    d₁ = d₂ := by
  by_cases hs1 : r + 1 + d₁ < k <;> by_cases hs2 : r + 1 + d₂ < k
  · rw [Nat.mod_eq_of_lt hs1, Nat.mod_eq_of_lt hs2] at h; omega
  · rw [Nat.mod_eq_of_lt hs1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hs2] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

/-- Left-factor `(g₂, δ_a)` containment bound for `card_sample_contained_le`. -/
private theorem card_sampleLeft_contained_le {k : ℕ} (hk : 20 ≤ k)
    (U : Finset (Fin (2 * k + 1))) (T₀ : Finset (Fin (2 * k)))
    (hT₀lt : ∀ v ∈ T₀, v.val < k) (hT₀ge2 : 2 ≤ T₀.card) :
    let hk2 : 2 ≤ k := by omega
    (((Finset.univ : Finset (SampleLeft k)).filter
      fun l => ∀ i ∈ U, sampleB hk2 l.1 i ∈ T₀ ∧ sampleA₁ hk2 l.1 l.2 i ∈ T₀).card : ℝ) ≤
      ((5 / 4 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card *
      ((6 / 5 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card *
      (((2 * k + 1).factorial : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) := by
  classical
  have hk2 : 2 ≤ k := by omega
  dsimp only
  set LSet := (Finset.univ : Finset (SampleLeft k)).filter
    fun l => ∀ i ∈ U, sampleB hk2 l.1 i ∈ T₀ ∧ sampleA₁ hk2 l.1 l.2 i ∈ T₀
  let proj₂ : Fin (2 * k + 1) → Fin (2 * k) := fun x =>
    ⟨x.val % k, by have := Nat.mod_lt x.val (by omega : 0 < k); omega⟩
  set A₂ : Finset (Fin (2 * k + 1)) := Finset.univ.filter fun x => proj₂ x ∈ T₀
  have hA₂card : A₂.card ≤ 2 * T₀.card + 1 := by
    have hpart : A₂.card = ∑ v ∈ T₀, (A₂.filter fun x => proj₂ x = v).card :=
      Finset.card_eq_sum_card_fiberwise fun x hx => (Finset.mem_filter.mp hx).2
    rw [hpart]
    have hfib : ∀ v ∈ T₀, (A₂.filter fun x => proj₂ x = v).card ≤ if v.val = 0 then 3 else 2 := by
      intro v hv
      have hvlt : v.val < k := hT₀lt v hv
      split_ifs with hv0
      · have hmap : (A₂.filter fun x => proj₂ x = v).card ≤ (Finset.range 3).card := by
          refine Finset.card_le_card_of_injOn (fun x => x.val / k)
            (fun x _ => Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by omega))) ?_
          intro a ha b hb hdiv
          dsimp only at hdiv
          have hma : a.val % k = v.val := congrArg Fin.val (Finset.mem_filter.mp ha).2
          have hmb : b.val % k = v.val := congrArg Fin.val (Finset.mem_filter.mp hb).2
          apply Fin.ext
          rw [← Nat.div_add_mod a.val k, ← Nat.div_add_mod b.val k, hdiv, hma, hmb]
        simpa using hmap
      · have hmap : (A₂.filter fun x => proj₂ x = v).card ≤ (Finset.range 2).card := by
          refine Finset.card_le_card_of_injOn (fun x => x.val / k)
            (fun x hx => Finset.mem_range.mpr (by
              have hm : x.val % k = v.val := congrArg Fin.val (Finset.mem_filter.mp hx).2
              have hxlt : x.val < 2 * k := by
                by_contra hge
                have hxeq : x.val = 2 * k := by omega
                rw [hxeq, Nat.mul_mod_left] at hm
                exact hv0 hm.symm
              exact Nat.div_lt_of_lt_mul (by omega))) ?_
          intro a ha b hb hdiv
          dsimp only at hdiv
          have hma : a.val % k = v.val := congrArg Fin.val (Finset.mem_filter.mp ha).2
          have hmb : b.val % k = v.val := congrArg Fin.val (Finset.mem_filter.mp hb).2
          apply Fin.ext
          rw [← Nat.div_add_mod a.val k, ← Nat.div_add_mod b.val k, hdiv, hma, hmb]
        simpa using hmap
    calc ∑ v ∈ T₀, (A₂.filter fun x => proj₂ x = v).card
        ≤ ∑ v ∈ T₀, (if v.val = 0 then 3 else 2) := Finset.sum_le_sum hfib
      _ = ∑ v ∈ T₀, (2 + if v.val = 0 then 1 else 0) :=
          Finset.sum_congr rfl fun v _ => by split_ifs <;> rfl
      _ = 2 * T₀.card + ∑ v ∈ T₀, (if v.val = 0 then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * T₀.card + 1 := by
          have hle1 : (∑ v ∈ T₀, if v.val = 0 then 1 else 0) ≤ 1 := by
            rw [← Finset.card_filter]
            refine Finset.card_le_one.mpr fun a ha b hb => ?_
            exact Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
          omega
  set GoodG₂ := (Finset.univ : Finset (Equiv.Perm (Fin (2 * k + 1)))).filter fun g₂ => ∀ i ∈ U, g₂ i ∈ A₂
  have hLcard_nat : LSet.card ≤ GoodG₂.card * T₀.card ^ U.card * (k - 1) ^ (2 * k + 1 - U.card) := by
    have hpart : LSet.card = ∑ g₂ ∈ GoodG₂, (LSet.filter fun l => l.1 = g₂).card := by
      refine Finset.card_eq_sum_card_fiberwise fun l hl => ?_
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hl).2 i hi).1⟩
    rw [hpart]
    have hfib : ∀ g₂ ∈ GoodG₂,
        (LSet.filter fun l => l.1 = g₂).card ≤ T₀.card ^ U.card * (k - 1) ^ (2 * k + 1 - U.card) := by
      intro g₂ _
      let allowed : Fin (2 * k + 1) → Finset (Fin (k - 1)) := fun i =>
        if i ∈ U then
          Finset.univ.filter fun d =>
            (⟨((g₂ i).val % k + 1 + d.val) % k, by
              have := Nat.mod_lt ((g₂ i).val % k + 1 + d.val) (by omega : 0 < k); omega⟩ : Fin (2 * k)) ∈ T₀
        else Finset.univ
      have hsub : (LSet.filter fun l => l.1 = g₂).image Prod.snd ⊆ Fintype.piFinset allowed := by
        intro δ hδ
        rcases Finset.mem_image.mp hδ with ⟨⟨g, δ'⟩, hmem, rfl⟩
        obtain ⟨hL, rfl⟩ := Finset.mem_filter.mp hmem
        refine Fintype.mem_piFinset.mpr fun i => ?_
        dsimp only [allowed]
        split_ifs with hiU
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hL).2 i hiU).2⟩
        · exact Finset.mem_univ _
      have hallow_card : ∀ i : Fin (2 * k + 1), (allowed i).card ≤ if i ∈ U then T₀.card else k - 1 := by
        intro i
        dsimp only [allowed]
        split_ifs with hiU
        · refine Finset.card_le_card_of_injOn
            (fun d : Fin (k - 1) => (⟨((g₂ i).val % k + 1 + d.val) % k, by
              have := Nat.mod_lt ((g₂ i).val % k + 1 + d.val) (by omega : 0 < k); omega⟩ : Fin (2 * k)))
            (fun d hd => (Finset.mem_filter.mp hd).2) ?_
          intro d₁ _ d₂ _ heq
          exact Fin.ext (mod_add_one_inj hk2 (Nat.mod_lt _ (by omega)) d₁.isLt d₂.isLt
            (congrArg Fin.val heq))
        · simp
      have himEq : ((LSet.filter fun l => l.1 = g₂).image Prod.snd).card = (LSet.filter fun l => l.1 = g₂).card :=
        Finset.card_image_of_injOn fun a ha b hb heq =>
          Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) heq
      calc (LSet.filter fun l => l.1 = g₂).card
          = ((LSet.filter fun l => l.1 = g₂).image Prod.snd).card := himEq.symm
        _ ≤ (Fintype.piFinset allowed).card := Finset.card_le_card hsub
        _ = ∏ i : Fin (2 * k + 1), (allowed i).card := Fintype.card_piFinset allowed
        _ ≤ ∏ i : Fin (2 * k + 1), (if i ∈ U then T₀.card else k - 1) :=
            Finset.prod_le_prod fun i _ => hallow_card i
        _ = (∏ _ ∈ U, T₀.card) * (∏ _ ∈ Finset.univ \ U, (k - 1)) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ U)]
            congr 1
            · have hf : Finset.univ.filter (fun i : Fin (2 * k + 1) => i ∈ U) = U := by ext i; simp
              rw [hf]; exact Finset.prod_congr rfl fun i hi => by simp [hi]
            · have hf : Finset.univ.filter (fun i : Fin (2 * k + 1) => i ∉ U) = Finset.univ \ U := by ext i; simp
              rw [hf]; exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]
        _ = T₀.card ^ U.card * (k - 1) ^ (2 * k + 1 - U.card) := by
            rw [Finset.prod_const, Finset.prod_const,
                Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    calc ∑ g₂ ∈ GoodG₂, (LSet.filter fun l => l.1 = g₂).card
        ≤ ∑ _ ∈ GoodG₂, T₀.card ^ U.card * (k - 1) ^ (2 * k + 1 - U.card) := Finset.sum_le_sum hfib
      _ = GoodG₂.card * T₀.card ^ U.card * (k - 1) ^ (2 * k + 1 - U.card) := by
          rw [Finset.sum_const, smul_eq_mul]; ring
  have hG2 := card_perm_maps_into_le U A₂ (by omega)
  have hA2ratio : (A₂.card : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ≤ (5 / 4 : ℝ) * (T₀.card : ℝ) / (k : ℝ) := by
    have h1 : (A₂.card : ℝ) ≤ (5 / 2 : ℝ) * (T₀.card : ℝ) := by
      have hnat : 2 * A₂.card ≤ 5 * T₀.card := by omega
      have hr : (2 : ℝ) * (A₂.card : ℝ) ≤ 5 * (T₀.card : ℝ) := by exact_mod_cast hnat
      linarith
    have hpos1 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
    have hden : (2 : ℝ) * (k : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc (A₂.card : ℝ) / ((2 * k + 1 : ℕ) : ℝ)
        ≤ ((5 / 2 : ℝ) * (T₀.card : ℝ)) / ((2 * k + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right h1 (le_of_lt hpos1)
      _ ≤ ((5 / 2 : ℝ) * (T₀.card : ℝ)) / (2 * (k : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (5 / 4 : ℝ) * (T₀.card : ℝ) / (k : ℝ) := by ring
  have hkm1 : (1 : ℝ) / ((k - 1 : ℕ) : ℝ) ≤ (6 / 5 : ℝ) / (k : ℝ) := by
    have hpos1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      have : 1 ≤ k - 1 := by omega
      exact_mod_cast this
    have hpos2 : (0 : ℝ) < (k : ℝ) := by positivity
    rw [div_le_div_iff₀ hpos1 hpos2]
    have hnat : 5 * k ≤ 6 * (k - 1) := by omega
    have hr : (5 : ℝ) * (k : ℝ) ≤ 6 * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hUle : U.card ≤ 2 * k + 1 := by
    calc U.card ≤ (Finset.univ : Finset (Fin (2 * k + 1))).card := Finset.card_le_card (Finset.subset_univ U)
      _ = 2 * k + 1 := by simp
  have hpow_split : ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1) =
      ((k - 1 : ℕ) : ℝ) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1 - U.card) := by
    rw [← pow_add, Nat.add_sub_of_le hUle]
  have hbase1 : ((A₂.card : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) ^ U.card ≤
      ((5 / 4 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card :=
    pow_le_pow_left₀ (by positivity) hA2ratio U.card
  have hbase2 : ((T₀.card : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ U.card ≤
      ((6 / 5 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card := by
    refine pow_le_pow_left₀ (by positivity) ?_ U.card
    have hmul := mul_le_mul_of_nonneg_left hkm1 (show (0 : ℝ) ≤ (T₀.card : ℝ) by positivity)
    linarith [show (T₀.card : ℝ) * ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) = (T₀.card : ℝ) / ((k - 1 : ℕ) : ℝ) by ring,
              show (T₀.card : ℝ) * ((6 / 5 : ℝ) / (k : ℝ)) = (6 / 5 : ℝ) * (T₀.card : ℝ) / (k : ℝ) by ring]
  have hLr : (LSet.card : ℝ) ≤ (GoodG₂.card : ℝ) * (T₀.card : ℝ) ^ U.card *
      ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1 - U.card) := by exact_mod_cast hLcard_nat
  have hposk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 1 ≤ k - 1 := by omega
    exact_mod_cast this
  have hrew : (T₀.card : ℝ) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1 - U.card) =
      ((T₀.card : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1) := by
    rw [hpow_split, div_pow]
    field_simp
  calc (LSet.card : ℝ)
      ≤ (GoodG₂.card : ℝ) * ((T₀.card : ℝ) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1 - U.card)) := by linarith
    _ = (GoodG₂.card : ℝ) * (((T₀.card : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) := by
        rw [hrew]
    _ ≤ (((A₂.card : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) ^ U.card * ((2 * k + 1).factorial : ℝ)) *
        (((T₀.card : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) :=
        mul_le_mul_of_nonneg_right hG2 (by positivity)
    _ ≤ (((5 / 4 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card * ((2 * k + 1).factorial : ℝ)) *
        (((6 / 5 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hbase1 (by positivity))
          (mul_le_mul_of_nonneg_right hbase2 (by positivity)) (by positivity) (by positivity)
    _ = ((5 / 4 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card *
        ((6 / 5 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card *
        (((2 * k + 1).factorial : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) := by ring

/-- Right-factor `(g₃, δ_b)` containment bound for `card_sample_contained_le`. -/
private theorem card_sampleRight_contained_le {k : ℕ} (hk : 20 ≤ k)
    (U : Finset (Fin (2 * k + 1))) (T₁ : Finset (Fin (2 * k))) :
    let hk2 : 2 ≤ k := by omega
    (((Finset.univ : Finset (SampleRight k)).filter
      fun r => ∀ i ∈ U, sampleC hk2 r.1 i ∈ T₁ ∧ sampleA₂ hk2 r.1 r.2 i ∈ T₁).card : ℝ) ≤
      ((T₁.card : ℝ) / (k : ℝ)) ^ U.card *
      ((6 / 5 : ℝ) * (T₁.card : ℝ) / (k : ℝ)) ^ U.card *
      (((3 * k).factorial : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) := by
  classical
  have hk2 : 2 ≤ k := by omega
  dsimp only
  set RSet := (Finset.univ : Finset (SampleRight k)).filter
    fun r => ∀ i ∈ U, sampleC hk2 r.1 i ∈ T₁ ∧ sampleA₂ hk2 r.1 r.2 i ∈ T₁
  let embU : Fin (2 * k + 1) ↪ Fin (3 * k) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (congrArg (Fin.val : Fin (3 * k) → ℕ) h)⟩
  set U3 : Finset (Fin (3 * k)) := U.map embU
  have hU3card : U3.card = U.card := Finset.card_map embU
  let proj₃ : Fin (3 * k) → Fin (2 * k) := fun x =>
    ⟨k + x.val % k, by have := Nat.mod_lt x.val (by omega : 0 < k); omega⟩
  set A₃ : Finset (Fin (3 * k)) := Finset.univ.filter fun x => proj₃ x ∈ T₁
  have hA₃card : A₃.card ≤ 3 * T₁.card := by
    have hpart : A₃.card = ∑ v ∈ T₁, (A₃.filter fun x => proj₃ x = v).card :=
      Finset.card_eq_sum_card_fiberwise fun x hx => (Finset.mem_filter.mp hx).2
    rw [hpart]
    have hfib : ∀ v ∈ T₁, (A₃.filter fun x => proj₃ x = v).card ≤ 3 := by
      intro v _
      have hmap : (A₃.filter fun x => proj₃ x = v).card ≤ (Finset.range 3).card := by
        refine Finset.card_le_card_of_injOn (fun x => x.val / k)
          (fun x _ => Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by omega))) ?_
        intro a ha b hb hdiv
        dsimp only at hdiv
        have hma : k + a.val % k = v.val := congrArg Fin.val (Finset.mem_filter.mp ha).2
        have hmb : k + b.val % k = v.val := congrArg Fin.val (Finset.mem_filter.mp hb).2
        have hmab : a.val % k = b.val % k := by omega
        apply Fin.ext
        rw [← Nat.div_add_mod a.val k, ← Nat.div_add_mod b.val k, hdiv, hmab]
      simpa using hmap
    calc ∑ v ∈ T₁, (A₃.filter fun x => proj₃ x = v).card
        ≤ ∑ _ ∈ T₁, 3 := Finset.sum_le_sum hfib
      _ = 3 * T₁.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  set GoodG₃ := (Finset.univ : Finset (Equiv.Perm (Fin (3 * k)))).filter fun g₃ => ∀ u ∈ U3, g₃ u ∈ A₃
  have hRcard_nat : RSet.card ≤ GoodG₃.card * T₁.card ^ U.card * (k - 1) ^ (2 * k + 1 - U.card) := by
    have hpart : RSet.card = ∑ g₃ ∈ GoodG₃, (RSet.filter fun r => r.1 = g₃).card := by
      refine Finset.card_eq_sum_card_fiberwise fun r hr => ?_
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩
      rcases Finset.mem_map.mp hu with ⟨i, hi, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hr).2 i hi).1⟩
    rw [hpart]
    have hfib : ∀ g₃ ∈ GoodG₃,
        (RSet.filter fun r => r.1 = g₃).card ≤ T₁.card ^ U.card * (k - 1) ^ (2 * k + 1 - U.card) := by
      intro g₃ _
      let allowed : Fin (2 * k + 1) → Finset (Fin (k - 1)) := fun i =>
        if i ∈ U then
          Finset.univ.filter fun d =>
            (⟨k + ((g₃ ⟨i.val, by omega⟩).val % k + 1 + d.val) % k, by
              have := Nat.mod_lt ((g₃ ⟨i.val, by omega⟩).val % k + 1 + d.val) (by omega : 0 < k); omega⟩ : Fin (2 * k)) ∈ T₁
        else Finset.univ
      have hsub : (RSet.filter fun r => r.1 = g₃).image Prod.snd ⊆ Fintype.piFinset allowed := by
        intro δ hδ
        rcases Finset.mem_image.mp hδ with ⟨⟨g, δ'⟩, hmem, rfl⟩
        obtain ⟨hR, rfl⟩ := Finset.mem_filter.mp hmem
        refine Fintype.mem_piFinset.mpr fun i => ?_
        dsimp only [allowed]
        split_ifs with hiU
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hR).2 i hiU).2⟩
        · exact Finset.mem_univ _
      have hallow_card : ∀ i : Fin (2 * k + 1), (allowed i).card ≤ if i ∈ U then T₁.card else k - 1 := by
        intro i
        dsimp only [allowed]
        split_ifs with hiU
        · refine Finset.card_le_card_of_injOn
            (fun d : Fin (k - 1) => (⟨k + ((g₃ ⟨i.val, by omega⟩).val % k + 1 + d.val) % k, by
              have := Nat.mod_lt ((g₃ ⟨i.val, by omega⟩).val % k + 1 + d.val) (by omega : 0 < k); omega⟩ : Fin (2 * k)))
            (fun d hd => (Finset.mem_filter.mp hd).2) ?_
          intro d₁ _ d₂ _ heq
          have hv := congrArg Fin.val heq
          dsimp only at hv
          exact Fin.ext (mod_add_one_inj hk2 (r := (g₃ ⟨i.val, by omega⟩).val % k)
            (Nat.mod_lt _ (by omega)) d₁.isLt d₂.isLt (Nat.add_left_cancel hv))
        · simp
      have himEq : ((RSet.filter fun r => r.1 = g₃).image Prod.snd).card = (RSet.filter fun r => r.1 = g₃).card :=
        Finset.card_image_of_injOn fun a ha b hb heq =>
          Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) heq
      calc (RSet.filter fun r => r.1 = g₃).card
          = ((RSet.filter fun r => r.1 = g₃).image Prod.snd).card := himEq.symm
        _ ≤ (Fintype.piFinset allowed).card := Finset.card_le_card hsub
        _ = ∏ i : Fin (2 * k + 1), (allowed i).card := Fintype.card_piFinset allowed
        _ ≤ ∏ i : Fin (2 * k + 1), (if i ∈ U then T₁.card else k - 1) :=
            Finset.prod_le_prod fun i _ => hallow_card i
        _ = (∏ _ ∈ U, T₁.card) * (∏ _ ∈ Finset.univ \ U, (k - 1)) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ U)]
            congr 1
            · have hf : Finset.univ.filter (fun i : Fin (2 * k + 1) => i ∈ U) = U := by ext i; simp
              rw [hf]; exact Finset.prod_congr rfl fun i hi => by simp [hi]
            · have hf : Finset.univ.filter (fun i : Fin (2 * k + 1) => i ∉ U) = Finset.univ \ U := by ext i; simp
              rw [hf]; exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]
        _ = T₁.card ^ U.card * (k - 1) ^ (2 * k + 1 - U.card) := by
            rw [Finset.prod_const, Finset.prod_const,
                Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    calc ∑ g₃ ∈ GoodG₃, (RSet.filter fun r => r.1 = g₃).card
        ≤ ∑ _ ∈ GoodG₃, T₁.card ^ U.card * (k - 1) ^ (2 * k + 1 - U.card) := Finset.sum_le_sum hfib
      _ = GoodG₃.card * T₁.card ^ U.card * (k - 1) ^ (2 * k + 1 - U.card) := by
          rw [Finset.sum_const, smul_eq_mul]; ring
  have hG3 := card_perm_maps_into_le U3 A₃ (by omega)
  rw [hU3card] at hG3
  have hA3ratio : (A₃.card : ℝ) / ((3 * k : ℕ) : ℝ) ≤ (T₁.card : ℝ) / (k : ℝ) := by
    have h1 : (A₃.card : ℝ) ≤ 3 * (T₁.card : ℝ) := by exact_mod_cast hA₃card
    have hcast : ((3 * k : ℕ) : ℝ) = 3 * (k : ℝ) := by push_cast; ring
    rw [hcast]
    calc (A₃.card : ℝ) / (3 * (k : ℝ))
        ≤ (3 * (T₁.card : ℝ)) / (3 * (k : ℝ)) := div_le_div_of_nonneg_right h1 (by positivity)
      _ = (T₁.card : ℝ) / (k : ℝ) := by field_simp
  have hkm1 : (1 : ℝ) / ((k - 1 : ℕ) : ℝ) ≤ (6 / 5 : ℝ) / (k : ℝ) := by
    have hpos1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      have : 1 ≤ k - 1 := by omega
      exact_mod_cast this
    have hpos2 : (0 : ℝ) < (k : ℝ) := by positivity
    rw [div_le_div_iff₀ hpos1 hpos2]
    have hnat : 5 * k ≤ 6 * (k - 1) := by omega
    have hr : (5 : ℝ) * (k : ℝ) ≤ 6 * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hUle : U.card ≤ 2 * k + 1 := by
    calc U.card ≤ (Finset.univ : Finset (Fin (2 * k + 1))).card := Finset.card_le_card (Finset.subset_univ U)
      _ = 2 * k + 1 := by simp
  have hpow_split : ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1) =
      ((k - 1 : ℕ) : ℝ) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1 - U.card) := by
    rw [← pow_add, Nat.add_sub_of_le hUle]
  have hbase1 : ((A₃.card : ℝ) / ((3 * k : ℕ) : ℝ)) ^ U.card ≤
      ((T₁.card : ℝ) / (k : ℝ)) ^ U.card :=
    pow_le_pow_left₀ (by positivity) hA3ratio U.card
  have hbase2 : ((T₁.card : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ U.card ≤
      ((6 / 5 : ℝ) * (T₁.card : ℝ) / (k : ℝ)) ^ U.card := by
    refine pow_le_pow_left₀ (by positivity) ?_ U.card
    have hmul := mul_le_mul_of_nonneg_left hkm1 (show (0 : ℝ) ≤ (T₁.card : ℝ) by positivity)
    linarith [show (T₁.card : ℝ) * ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) = (T₁.card : ℝ) / ((k - 1 : ℕ) : ℝ) by ring,
              show (T₁.card : ℝ) * ((6 / 5 : ℝ) / (k : ℝ)) = (6 / 5 : ℝ) * (T₁.card : ℝ) / (k : ℝ) by ring]
  have hRr : (RSet.card : ℝ) ≤ (GoodG₃.card : ℝ) * (T₁.card : ℝ) ^ U.card *
      ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1 - U.card) := by exact_mod_cast hRcard_nat
  have hposk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 1 ≤ k - 1 := by omega
    exact_mod_cast this
  have hrew : (T₁.card : ℝ) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1 - U.card) =
      ((T₁.card : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1) := by
    rw [hpow_split, div_pow]
    field_simp
  calc (RSet.card : ℝ)
      ≤ (GoodG₃.card : ℝ) * ((T₁.card : ℝ) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1 - U.card)) := by linarith
    _ = (GoodG₃.card : ℝ) * (((T₁.card : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) := by
        rw [hrew]
    _ ≤ (((A₃.card : ℝ) / ((3 * k : ℕ) : ℝ)) ^ U.card * ((3 * k).factorial : ℝ)) *
        (((T₁.card : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) :=
        mul_le_mul_of_nonneg_right hG3 (by positivity)
    _ ≤ (((T₁.card : ℝ) / (k : ℝ)) ^ U.card * ((3 * k).factorial : ℝ)) *
        (((6 / 5 : ℝ) * (T₁.card : ℝ) / (k : ℝ)) ^ U.card * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hbase1 (by positivity))
          (mul_le_mul_of_nonneg_right hbase2 (by positivity)) (by positivity) (by positivity)
    _ = ((T₁.card : ℝ) / (k : ℝ)) ^ U.card *
        ((6 / 5 : ℝ) * (T₁.card : ℝ) / (k : ℝ)) ^ U.card *
        (((3 * k).factorial : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) := by ring

/-- **Per-`(U, T)` Containment Probability Bound (`card_sample_contained_le`):**
For `k ≥ 20`, any `U ⊆ Fin (2*k+1)` of size `s ≥ 1`, and any `T ⊆ Fin (2*k)` of size `t`, the
number of samples `ω : SampleSpace k` with `∀ i ∈ U, sampleVars hk ω i ⊆ T` is at most
`(2 * (t / (2 * k)) ^ 4) ^ s * |SampleSpace k|`. -/
private theorem card_sample_contained_le {k : ℕ} (hk : 20 ≤ k)
    (U : Finset (Fin (2 * k + 1))) (hU1 : 1 ≤ U.card) (T : Finset (Fin (2 * k))) :
    let hk2 : 2 ≤ k := by omega
    (((Finset.univ : Finset (SampleSpace k)).filter
      fun ω => ∀ i ∈ U, sampleVars hk2 ω i ⊆ T).card : ℝ) ≤
      (2 * ((T.card : ℝ) / (2 * (k : ℝ))) ^ 4) ^ U.card * (Fintype.card (SampleSpace k) : ℝ) := by
  classical
  have hk2 : 2 ≤ k := by omega
  dsimp only
  set S := (Finset.univ : Finset (SampleSpace k)).filter fun ω => ∀ i ∈ U, sampleVars hk2 ω i ⊆ T
  set T₀ := T.filter fun v => v.val < k
  set T₁ := T.filter fun v => ¬ v.val < k
  have hTsum : T₀.card + T₁.card = T.card := by
    simpa [T₀, T₁] using Finset.card_filter_add_card_filter_not (s := T) (p := fun v : Fin (2 * k) => v.val < k)
  by_cases hne : S.Nonempty
  · obtain ⟨ω₀, hω₀⟩ := hne
    have hω₀T := (Finset.mem_filter.mp hω₀).2
    obtain ⟨i₀, hi₀U⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    have hdist₀ := sample_distinct hk2 ω₀ i₀
    have hT₀ge2 : 2 ≤ T₀.card := by
      have hsub : ({sampleA₁ hk2 ω₀.1.1 ω₀.1.2 i₀, sampleB hk2 ω₀.1.1 i₀} : Finset _) ⊆ T₀ := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hω₀T i₀ hi₀U (by simp [sampleVars]), Nat.mod_lt _ (by omega)⟩
        · exact Finset.mem_filter.mpr ⟨hω₀T i₀ hi₀U (by simp [sampleVars]), Nat.mod_lt _ (by omega)⟩
      calc 2 = ({sampleA₁ hk2 ω₀.1.1 ω₀.1.2 i₀, sampleB hk2 ω₀.1.1 i₀} : Finset _).card :=
              (Finset.card_pair hdist₀.2.1).symm
        _ ≤ T₀.card := Finset.card_le_card hsub
    set LSet := (Finset.univ : Finset (SampleLeft k)).filter
      fun l => ∀ i ∈ U, sampleB hk2 l.1 i ∈ T₀ ∧ sampleA₁ hk2 l.1 l.2 i ∈ T₀
    set RSet := (Finset.univ : Finset (SampleRight k)).filter
      fun r => ∀ i ∈ U, sampleC hk2 r.1 i ∈ T₁ ∧ sampleA₂ hk2 r.1 r.2 i ∈ T₁
    have hSsub : S ⊆ LSet ×ˢ RSet := by
      intro ω hω
      have hT := (Finset.mem_filter.mp hω).2
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩⟩
      · exact ⟨Finset.mem_filter.mpr ⟨hT i hi (by simp [sampleVars]), Nat.mod_lt _ (by omega)⟩,
               Finset.mem_filter.mpr ⟨hT i hi (by simp [sampleVars]), Nat.mod_lt _ (by omega)⟩⟩
      · exact ⟨Finset.mem_filter.mpr ⟨hT i hi (by simp [sampleVars]), by simp [sampleC]⟩,
               Finset.mem_filter.mpr ⟨hT i hi (by simp [sampleVars]), by simp [sampleA₂]⟩⟩
    have hLreal : (LSet.card : ℝ) ≤
        ((5 / 4 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card *
        ((6 / 5 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card *
        (((2 * k + 1).factorial : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) :=
      card_sampleLeft_contained_le hk U T₀ (fun v hv => (Finset.mem_filter.mp hv).2) hT₀ge2
    have hRreal : (RSet.card : ℝ) ≤
        ((T₁.card : ℝ) / (k : ℝ)) ^ U.card *
        ((6 / 5 : ℝ) * (T₁.card : ℝ) / (k : ℝ)) ^ U.card *
        (((3 * k).factorial : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) :=
      card_sampleRight_contained_le hk U T₁
    have hamgm : ((5 / 4 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) *
        ((6 / 5 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) *
        ((T₁.card : ℝ) / (k : ℝ)) *
        ((6 / 5 : ℝ) * (T₁.card : ℝ) / (k : ℝ)) ≤
        2 * ((T.card : ℝ) / (2 * (k : ℝ))) ^ 4 := by
      have hts : (T₀.card : ℝ) + (T₁.card : ℝ) = (T.card : ℝ) := by exact_mod_cast hTsum
      have hprod4 : 4 * (T₀.card : ℝ) * (T₁.card : ℝ) ≤ (T.card : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ((T₀.card : ℝ) - (T₁.card : ℝ))]
      have hsq : (4 * (T₀.card : ℝ) * (T₁.card : ℝ)) ^ 2 ≤ ((T.card : ℝ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hprod4 2
      have hkpos : (0 : ℝ) < (k : ℝ) ^ 4 := by positivity
      have hnum : (9 / 5 : ℝ) * ((T₀.card : ℝ) ^ 2 * (T₁.card : ℝ) ^ 2) ≤ (2 / 16 : ℝ) * (T.card : ℝ) ^ 4 := by
        nlinarith
      have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hkpos)
      calc ((5 / 4 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) *
            ((6 / 5 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) *
            ((T₁.card : ℝ) / (k : ℝ)) *
            ((6 / 5 : ℝ) * (T₁.card : ℝ) / (k : ℝ))
          = ((9 / 5 : ℝ) * ((T₀.card : ℝ) ^ 2 * (T₁.card : ℝ) ^ 2)) / (k : ℝ) ^ 4 := by ring
        _ ≤ ((2 / 16 : ℝ) * (T.card : ℝ) ^ 4) / (k : ℝ) ^ 4 := hdiv
        _ = 2 * ((T.card : ℝ) / (2 * (k : ℝ))) ^ 4 := by ring
    have hTotal : (Fintype.card (SampleSpace k) : ℝ) =
        (((2 * k + 1).factorial : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) *
        (((3 * k).factorial : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1)) := by
      have hnat : Fintype.card (SampleSpace k) =
          ((2 * k + 1).factorial * (k - 1) ^ (2 * k + 1)) *
          ((3 * k).factorial * (k - 1) ^ (2 * k + 1)) := by
        simp only [SampleSpace, SampleLeft, SampleRight, Fintype.card_prod, Fintype.card_perm,
          Fintype.card_fun, Fintype.card_fin]
      exact_mod_cast hnat
    have hSle : (S.card : ℝ) ≤ (LSet.card : ℝ) * (RSet.card : ℝ) := by
      have hnat : S.card ≤ LSet.card * RSet.card := by
        calc S.card ≤ (LSet ×ˢ RSet).card := Finset.card_le_card hSsub
          _ = LSet.card * RSet.card := Finset.card_product _ _
      exact_mod_cast hnat
    have hpow4 : ((5 / 4 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card *
        ((6 / 5 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card *
        (((T₁.card : ℝ) / (k : ℝ)) ^ U.card * ((6 / 5 : ℝ) * (T₁.card : ℝ) / (k : ℝ)) ^ U.card) ≤
        (2 * ((T.card : ℝ) / (2 * (k : ℝ))) ^ 4) ^ U.card := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ U.card
      linarith [hamgm]
    calc (S.card : ℝ)
        ≤ (LSet.card : ℝ) * (RSet.card : ℝ) := hSle
      _ ≤ (((5 / 4 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card *
            ((6 / 5 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card *
            (((2 * k + 1).factorial : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1))) *
          (((T₁.card : ℝ) / (k : ℝ)) ^ U.card *
            ((6 / 5 : ℝ) * (T₁.card : ℝ) / (k : ℝ)) ^ U.card *
            (((3 * k).factorial : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (2 * k + 1))) :=
          mul_le_mul hLreal hRreal (by positivity) (by positivity)
      _ = (((5 / 4 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card *
            ((6 / 5 : ℝ) * (T₀.card : ℝ) / (k : ℝ)) ^ U.card *
            (((T₁.card : ℝ) / (k : ℝ)) ^ U.card * ((6 / 5 : ℝ) * (T₁.card : ℝ) / (k : ℝ)) ^ U.card)) *
          (Fintype.card (SampleSpace k) : ℝ) := by rw [hTotal]; ring
      _ ≤ (2 * ((T.card : ℝ) / (2 * (k : ℝ))) ^ 4) ^ U.card * (Fintype.card (SampleSpace k) : ℝ) :=
          mul_le_mul_of_nonneg_right hpow4 (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- **Expansion Bad-Event Bound (`card_badExp_le`):**
For `k ≥ 20` and `s_max := (2 * k) / 2 ^ 92`, at most `(1 / 12)` of `SampleSpace k` fails
`(s_max, 23 / 8)` 4-variable expansion! -/
private theorem card_badExp_le {k : ℕ} (hk : 20 ≤ k) :
    let hk2 : 2 ≤ k := by omega
    let s_max := (2 * k) / 2 ^ 92
    (((Finset.univ : Finset (SampleSpace k)).filter fun ω =>
      ∃ U : Finset (Fin (2 * k + 1)), 1 ≤ U.card ∧ U.card ≤ s_max ∧
        8 * (U.biUnion (sampleVars hk2 ω)).card < 23 * U.card).card : ℝ) ≤
      (1 / 12 : ℝ) * (Fintype.card (SampleSpace k) : ℝ) := by
  classical
  have hk2 : 2 ≤ k := by omega
  set s_max := (2 * k) / 2 ^ 92
  dsimp only
  set Bad := (Finset.univ : Finset (SampleSpace k)).filter fun ω =>
    ∃ U : Finset (Fin (2 * k + 1)), 1 ≤ U.card ∧ U.card ≤ s_max ∧
      8 * (U.biUnion (sampleVars hk2 ω)).card < 23 * U.card
  -- Notice `U.card = 1` NEVER fails because `|(sampleVars hk2 ω i)| = 4` and `8 * 4 = 32 ≥ 23`!
  have hsub : Bad ⊆ (Finset.Icc 2 s_max).biUnion fun s =>
      ((Finset.univ : Finset (Fin (2 * k + 1))).powersetCard s).biUnion fun U =>
        ((Finset.univ : Finset (Fin (2 * k))).powersetCard ((23 * s - 1) / 8)).biUnion fun T =>
          (Finset.univ : Finset (SampleSpace k)).filter fun ω => ∀ i ∈ U, sampleVars hk2 ω i ⊆ T := by
    intro ω hω
    obtain ⟨U, hU1, hUle, hUbad⟩ := (Finset.mem_filter.mp hω).2
    have hUge2 : 2 ≤ U.card := by
      by_contra hlt
      have hEq1 : U.card = 1 := by omega
      obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hEq1
      have hd := sample_distinct hk2 ω i₀
      have hcard4 : (sampleVars hk2 ω i₀).card = 4 := by
        unfold sampleVars
        rw [Finset.card_insert_of_notMem (by simp [hd.1, hd.2.1, hd.2.2.1]),
            Finset.card_insert_of_notMem (by simp [hd.2.2.2.1, hd.2.2.2.2.1]),
            Finset.card_pair hd.2.2.2.2.2]
      simp only [Finset.singleton_biUnion, Finset.card_singleton, hcard4] at hUbad
      omega
    set s := U.card
    set t := (23 * s - 1) / 8
    have hNle : (U.biUnion (sampleVars hk2 ω)).card ≤ t := by omega
    have htle : t ≤ Fintype.card (Fin (2 * k)) := by
      rw [Fintype.card_fin]
      omega
    obtain ⟨T, hsubT, hTcard⟩ := Finset.exists_superset_card_eq hNle htle
    refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨hUge2, hUle⟩,
      Finset.mem_biUnion.mpr ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
        Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩⟩⟩⟩
    exact (Finset.subset_biUnion_of_mem (sampleVars hk2 ω) hi).trans hsubT
  -- Per-size `s ∈ Icc 2 s_max` bound: `B(s) ≤ (1 / 4) ^ s * |SampleSpace k|`!
  have hper_s : ∀ s ∈ Finset.Icc 2 s_max,
      ((((Finset.univ : Finset (Fin (2 * k + 1))).powersetCard s).biUnion fun U =>
        ((Finset.univ : Finset (Fin (2 * k))).powersetCard ((23 * s - 1) / 8)).biUnion fun T =>
          (Finset.univ : Finset (SampleSpace k)).filter fun ω => ∀ i ∈ U, sampleVars hk2 ω i ⊆ T).card : ℝ) ≤
        (1 / 4 : ℝ) ^ s * (Fintype.card (SampleSpace k) : ℝ) := by
    intro s hs
    have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
    have hsle : s ≤ s_max := (Finset.mem_Icc.mp hs).2
    set t := (23 * s - 1) / 8
    have ht1 : 1 ≤ t := by omega
    have h8t : 8 * t ≤ 23 * s := by omega
    have ht3s : t ≤ 3 * s := by omega
    have htlem : t ≤ 2 * k := by omega
    set m : ℕ := 2 * k
    have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    have hspos : (0 : ℝ) < (s : ℝ) := by positivity
    have htpos : (0 : ℝ) < (t : ℝ) := by positivity
    have hsm_ratio : (s : ℝ) / (m : ℝ) ≤ 1 / (2 : ℝ) ^ 92 := by
      have hnat : s * 2 ^ 92 ≤ m := by omega
      have hr : (s : ℝ) * (2 : ℝ) ^ 92 ≤ (m : ℝ) := by exact_mod_cast hnat
      rw [div_le_div_iff₀ hmpos (by positivity)]
      linarith
    -- First sum over `(U, T)`:
    have hsumUT :
        ((((Finset.univ : Finset (Fin (2 * k + 1))).powersetCard s).biUnion fun U =>
          ((Finset.univ : Finset (Fin (2 * k))).powersetCard t).biUnion fun T =>
            (Finset.univ : Finset (SampleSpace k)).filter fun ω => ∀ i ∈ U, sampleVars hk2 ω i ⊆ T).card : ℝ) ≤
          ((m + 1).choose s : ℝ) * (m.choose t : ℝ) *
            (2 * ((t : ℝ) / (m : ℝ)) ^ 4) ^ s * (Fintype.card (SampleSpace k) : ℝ) := by
      have h1 : (((Finset.univ : Finset (Fin (2 * k + 1))).powersetCard s).biUnion fun U =>
          ((Finset.univ : Finset (Fin (2 * k))).powersetCard t).biUnion fun T =>
            (Finset.univ : Finset (SampleSpace k)).filter fun ω => ∀ i ∈ U, sampleVars hk2 ω i ⊆ T).card ≤
          ∑ U ∈ (Finset.univ : Finset (Fin (2 * k + 1))).powersetCard s,
            ∑ T ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard t,
              ((Finset.univ : Finset (SampleSpace k)).filter fun ω => ∀ i ∈ U, sampleVars hk2 ω i ⊆ T).card := by
        calc _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin (2 * k + 1))).powersetCard s,
              (((Finset.univ : Finset (Fin (2 * k))).powersetCard t).biUnion fun T =>
                (Finset.univ : Finset (SampleSpace k)).filter fun ω => ∀ i ∈ U, sampleVars hk2 ω i ⊆ T).card :=
              Finset.card_biUnion_le
          _ ≤ _ := Finset.sum_le_sum fun U _ => Finset.card_biUnion_le
      have h1r : ((((Finset.univ : Finset (Fin (2 * k + 1))).powersetCard s).biUnion fun U =>
          ((Finset.univ : Finset (Fin (2 * k))).powersetCard t).biUnion fun T =>
            (Finset.univ : Finset (SampleSpace k)).filter fun ω => ∀ i ∈ U, sampleVars hk2 ω i ⊆ T).card : ℝ) ≤
          ∑ U ∈ (Finset.univ : Finset (Fin (2 * k + 1))).powersetCard s,
            ∑ T ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard t,
              (((Finset.univ : Finset (SampleSpace k)).filter fun ω => ∀ i ∈ U, sampleVars hk2 ω i ⊆ T).card : ℝ) := by
        exact_mod_cast h1
      calc _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin (2 * k + 1))).powersetCard s,
              ∑ T ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard t,
                (2 * ((t : ℝ) / (m : ℝ)) ^ 4) ^ s * (Fintype.card (SampleSpace k) : ℝ) := by
            refine h1r.trans (Finset.sum_le_sum fun U hU => Finset.sum_le_sum fun T hT => ?_)
            have hUc : U.card = s := (Finset.mem_powersetCard.mp hU).2
            have hTc : T.card = t := (Finset.mem_powersetCard.mp hT).2
            have hbound := card_sample_contained_le hk U (by omega) T
            rw [hUc, hTc] at hbound
            simpa [m] using hbound
        _ = ((m + 1).choose s : ℝ) * (m.choose t : ℝ) *
              (2 * ((t : ℝ) / (m : ℝ)) ^ 4) ^ s * (Fintype.card (SampleSpace k) : ℝ) := by
            simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, m]
            ring
    -- Now bound `B := ((m + 1).choose s) * (m.choose t) * (2 * (t / m)^4)^s ≤ (1 / 4)^s` via 8th powers!
    set B : ℝ := ((m + 1).choose s : ℝ) * (m.choose t : ℝ) * (2 * ((t : ℝ) / (m : ℝ)) ^ 4) ^ s
    have hB_le : B ≤ (1 / 4 : ℝ) ^ s := by
      have hBnn : 0 ≤ B := by positivity
      have hch1 : ((m + 1).choose s : ℝ) ≤ (4 * (m : ℝ) / (s : ℝ)) ^ s := by
        have h := choose_le_three_pow_div (n := m + 1) (r := s) (by omega)
        refine h.trans (pow_le_pow_left₀ (by positivity) ?_ s)
        have h34 : 3 * ((m + 1 : ℕ) : ℝ) ≤ 4 * (m : ℝ) := by
          have : 3 * (m + 1) ≤ 4 * m := by omega
          exact_mod_cast this
        exact div_le_div_of_nonneg_right h34 (le_of_lt hspos)
      have hch2 : (m.choose t : ℝ) ≤ (3 * (m : ℝ) / (t : ℝ)) ^ t :=
        choose_le_three_pow_div (n := m) (r := t) ht1
      have hch2_pow8 : (m.choose t : ℝ) ^ 8 ≤ (3 * (m : ℝ) / (t : ℝ)) ^ (23 * s) := by
        have hge1 : (1 : ℝ) ≤ 3 * (m : ℝ) / (t : ℝ) := by
          rw [le_div_iff₀ htpos, one_mul]
          have : t ≤ 3 * m := by omega
          exact_mod_cast this
        calc (m.choose t : ℝ) ^ 8
            ≤ ((3 * (m : ℝ) / (t : ℝ)) ^ t) ^ 8 := pow_le_pow_left₀ (by positivity) hch2 8
          _ = (3 * (m : ℝ) / (t : ℝ)) ^ (8 * t) := by rw [← pow_mul, Nat.mul_comm t 8]
          _ ≤ (3 * (m : ℝ) / (t : ℝ)) ^ (23 * s) := pow_le_pow_right₀ hge1 h8t
      have ht_over_s : (t : ℝ) / (s : ℝ) ≤ 3 := by
        rw [div_le_iff₀ hspos]; exact_mod_cast ht3s
      have ht_over_m : (t : ℝ) / (m : ℝ) ≤ 3 * ((s : ℝ) / (m : ℝ)) := by
        have : (t : ℝ) ≤ 3 * (s : ℝ) := by exact_mod_cast ht3s
        have hdiv := div_le_div_of_nonneg_right this (le_of_lt hmpos)
        linarith [show (3 * (s : ℝ)) / (m : ℝ) = 3 * ((s : ℝ) / (m : ℝ)) by ring]
      have hbase : (4 ^ 8 * 3 ^ 23 * 2 ^ 8 : ℝ) * ((t : ℝ) / (s : ℝ)) ^ 8 * ((t : ℝ) / (m : ℝ)) ≤
          (1 / 4 : ℝ) ^ 8 := by
        have hconst : (4 ^ 8 * 3 ^ 23 * 2 ^ 8 * 3 ^ 8 * 3 : ℝ) ≤ (2 : ℝ) ^ 75 := by norm_num
        calc (4 ^ 8 * 3 ^ 23 * 2 ^ 8 : ℝ) * ((t : ℝ) / (s : ℝ)) ^ 8 * ((t : ℝ) / (m : ℝ))
            ≤ (4 ^ 8 * 3 ^ 23 * 2 ^ 8 : ℝ) * (3 : ℝ) ^ 8 * (3 * ((s : ℝ) / (m : ℝ))) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) ht_over_s 8) (by positivity))
                ht_over_m (by positivity) (by positivity)
          _ = (4 ^ 8 * 3 ^ 23 * 2 ^ 8 * 3 ^ 8 * 3 : ℝ) * ((s : ℝ) / (m : ℝ)) := by ring
          _ ≤ (2 : ℝ) ^ 75 * (1 / (2 : ℝ) ^ 92) :=
              mul_le_mul hconst hsm_ratio (by positivity) (by positivity)
          _ ≤ (1 / 4 : ℝ) ^ 8 := by norm_num
      have hB8 : B ^ 8 ≤ ((1 / 4 : ℝ) ^ s) ^ 8 := by
        have hident : ((4 * (m : ℝ) / (s : ℝ)) ^ s) ^ 8 * (3 * (m : ℝ) / (t : ℝ)) ^ (23 * s) *
            ((2 * ((t : ℝ) / (m : ℝ)) ^ 4) ^ s) ^ 8 =
            ((4 ^ 8 * 3 ^ 23 * 2 ^ 8 : ℝ) * ((t : ℝ) / (s : ℝ)) ^ 8 * ((t : ℝ) / (m : ℝ))) ^ s := by
          have h1 : ((4 * (m : ℝ) / (s : ℝ)) ^ s) ^ 8 = ((4 * (m : ℝ) / (s : ℝ)) ^ 8) ^ s := by
            rw [← pow_mul, Nat.mul_comm s 8, pow_mul]
          have h2 : (3 * (m : ℝ) / (t : ℝ)) ^ (23 * s) = ((3 * (m : ℝ) / (t : ℝ)) ^ 23) ^ s := by
            rw [pow_mul]
          have h3 : ((2 * ((t : ℝ) / (m : ℝ)) ^ 4) ^ s) ^ 8 = ((2 * ((t : ℝ) / (m : ℝ)) ^ 4) ^ 8) ^ s := by
            rw [← pow_mul, Nat.mul_comm s 8, pow_mul]
          rw [h1, h2, h3, ← mul_pow, ← mul_pow]
          congr 1
          field_simp
        calc B ^ 8
            = ((m + 1).choose s : ℝ) ^ 8 * (m.choose t : ℝ) ^ 8 * ((2 * ((t : ℝ) / (m : ℝ)) ^ 4) ^ s) ^ 8 := by
              dsimp only [B]; ring
          _ ≤ ((4 * (m : ℝ) / (s : ℝ)) ^ s) ^ 8 * (3 * (m : ℝ) / (t : ℝ)) ^ (23 * s) *
                ((2 * ((t : ℝ) / (m : ℝ)) ^ 4) ^ s) ^ 8 := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul (pow_le_pow_left₀ (by positivity) hch1 8) hch2_pow8 (by positivity) (by positivity))
                (by positivity)
          _ = ((4 ^ 8 * 3 ^ 23 * 2 ^ 8 : ℝ) * ((t : ℝ) / (s : ℝ)) ^ 8 * ((t : ℝ) / (m : ℝ))) ^ s := hident
          _ ≤ ((1 / 4 : ℝ) ^ 8) ^ s := pow_le_pow_left₀ (by positivity) hbase s
          _ = ((1 / 4 : ℝ) ^ s) ^ 8 := by rw [← pow_mul, mul_comm, pow_mul]
      by_contra hgt
      push Not at hgt
      have hstrict : ((1 / 4 : ℝ) ^ s) ^ 8 < B ^ 8 :=
        pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
      linarith
    exact hsumUT.trans (mul_le_mul_of_nonneg_right hB_le (by positivity))
  -- Sum over `s ∈ Finset.Icc 2 s_max`!
  have hBad_nat : Bad.card ≤ ∑ s ∈ Finset.Icc 2 s_max,
      (((Finset.univ : Finset (Fin (2 * k + 1))).powersetCard s).biUnion fun U =>
        ((Finset.univ : Finset (Fin (2 * k))).powersetCard ((23 * s - 1) / 8)).biUnion fun T =>
          (Finset.univ : Finset (SampleSpace k)).filter fun ω => ∀ i ∈ U, sampleVars hk2 ω i ⊆ T).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hBad_real : (Bad.card : ℝ) ≤ ∑ s ∈ Finset.Icc 2 s_max,
      ((((Finset.univ : Finset (Fin (2 * k + 1))).powersetCard s).biUnion fun U =>
        ((Finset.univ : Finset (Fin (2 * k))).powersetCard ((23 * s - 1) / 8)).biUnion fun T =>
          (Finset.univ : Finset (SampleSpace k)).filter fun ω => ∀ i ∈ U, sampleVars hk2 ω i ⊆ T).card : ℝ) := by
    exact_mod_cast hBad_nat
  calc (Bad.card : ℝ)
      ≤ ∑ s ∈ Finset.Icc 2 s_max, ((1 / 4 : ℝ) ^ s * (Fintype.card (SampleSpace k) : ℝ)) :=
        hBad_real.trans (Finset.sum_le_sum hper_s)
    _ = (∑ s ∈ Finset.Icc 2 s_max, (1 / 4 : ℝ) ^ s) * (Fintype.card (SampleSpace k) : ℝ) := by
        rw [← Finset.sum_mul]
    _ ≤ (1 / 12 : ℝ) * (Fintype.card (SampleSpace k) : ℝ) :=
        mul_le_mul_of_nonneg_right (sum_quarter_pow_Icc_le s_max) (by positivity)

/-- **Existence of Stretching Boundary-Expanding `Goldreich4` Printers (`exists_expanding_goldreich4_spec`):**
For every `k ≥ 20`, there exists a stretching `Goldreich4Spec (2 * k) (2 * k + 1) 3`
(`m = 2 * k` dials, `N = m + 1` pins, max quadratic degree `Δ_Q = 3`, four distinct wires per pin,
and pairwise-distinct quadratic pairs) satisfying `(s_max, 23 / 8)` 4-variable boundary
expansion with `s_max = (2 * k) / 2 ^ 92`. -/
theorem exists_expanding_goldreich4_spec (k : ℕ) (hk : 20 ≤ k) :
    ∃ spec : Goldreich4Spec (2 * k) (2 * k + 1) 3,
      IsGoldreich4BoundaryExpander spec ((2 * k) / 2 ^ 92) := by
  classical
  have hk2 : 2 ≤ k := by omega
  set s_max := (2 * k) / 2 ^ 92
  set Bad1 := (Finset.univ : Finset (SampleSpace k)).filter fun ω =>
    ∃ i j : Fin (2 * k + 1), i ≠ j ∧
      ({sampleB hk2 ω.1.1 i, sampleC hk2 ω.2.1 i} : Finset (Fin (2 * k))) =
        {sampleB hk2 ω.1.1 j, sampleC hk2 ω.2.1 j}
  set Bad2 := (Finset.univ : Finset (SampleSpace k)).filter fun ω =>
    ∃ U : Finset (Fin (2 * k + 1)), 1 ≤ U.card ∧ U.card ≤ s_max ∧
      8 * (U.biUnion (sampleVars hk2 ω)).card < 23 * U.card
  have h1 : (Bad1.card : ℝ) ≤ (3 / 4 : ℝ) * (Fintype.card (SampleSpace k) : ℝ) := card_badColl_le hk
  have h2 : (Bad2.card : ℝ) ≤ (1 / 12 : ℝ) * (Fintype.card (SampleSpace k) : ℝ) := card_badExp_le hk
  have hpos : 0 < Fintype.card (SampleSpace k) := by
    have : Nonempty (Fin (k - 1)) := ⟨⟨0, by omega⟩⟩
    exact Fintype.card_pos
  have hposR : (0 : ℝ) < (Fintype.card (SampleSpace k) : ℝ) := by exact_mod_cast hpos
  have hunion : ((Bad1 ∪ Bad2).card : ℝ) < (Fintype.card (SampleSpace k) : ℝ) := by
    have hle : ((Bad1 ∪ Bad2).card : ℝ) ≤ (Bad1.card : ℝ) + (Bad2.card : ℝ) := by
      exact_mod_cast Finset.card_union_le Bad1 Bad2
    linarith
  have hstrict_nat : (Bad1 ∪ Bad2).card < (Finset.univ : Finset (SampleSpace k)).card := by
    rw [Finset.card_univ]
    exact_mod_cast hunion
  obtain ⟨ω, _, hωNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hstrict_nat
  have hω1 : ω ∉ Bad1 := fun h => hωNot (Finset.mem_union_left _ h)
  have hω2 : ω ∉ Bad2 := fun h => hωNot (Finset.mem_union_right _ h)
  let spec : Goldreich4Spec (2 * k) (2 * k + 1) 3 :=
    { constBit := fun _ => 0
      a₁ := sampleA₁ hk2 ω.1.1 ω.1.2
      a₂ := sampleA₂ hk2 ω.2.1 ω.2.2
      b := sampleB hk2 ω.1.1
      c := sampleC hk2 ω.2.1
      hDistinct := sample_distinct hk2 ω
      hQuadDistinct := fun i j hij heq => hω1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, j, hij, heq⟩)
      hQuadDeg := sample_quadDeg_le_three hk2 ω }
  refine ⟨spec, fun U hU1 hUle => ?_⟩
  by_contra hlt
  push Not at hlt
  exact hω2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, U, hU1, hUle, hlt⟩)

end AlgebraicRigidityIPS.Expansion
