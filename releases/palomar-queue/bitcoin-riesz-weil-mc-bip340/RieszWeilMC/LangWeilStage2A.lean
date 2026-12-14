module

public import Mathlib
public import RieszWeilMC.CurvePrimes
public import RieszWeilMC.LangWeilModel
public import RieszWeilMC.WeilCharSumEngine
public import RieszWeilMC.Secp256k1
public import RieszWeilMC.P521
public import RieszWeilMC.LangWeilStage1B

/-!
# Unconditional Full `E1` Lang–Weil Character-Sum Engine (Stage 2A: Sections 6A–6B-3)

First half of Stage 2 (strictly `< 6,000` lines):
* Section 6A / 6B-1 / 6C-1: Multi-pole valuations, universal elliptic Laurent series, and
  Artin–Schreier ramified Riemann–Roch direct-sum dimension identity.
* Sections 6B-2 / 6B-3: Local Laurent embeddings, product formula, `q`-power Frobenius descent,
  and local valuations of `f_{P₀} = ξ x(L(Q) + R₀) + η y(L(Q) + R₀) + c`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 65536
set_option linter.concreteInstances false

namespace RieszWeilMC

open scoped BigOperators Polynomial
open Finset Polynomial RieszWeilMC.WeilCharSumEngine

section Section6MultiPoleEngine

open scoped Classical

lemma finset_sum_pow_char_pow {A : Type*} [CommRing A] {p : ℕ} [hp : Fact p.Prime] [CharP A p]
    (k : ℕ) {α : Type*} (s : Finset α) (f : α → A) :
    (∑ x ∈ s, f x) ^ (p ^ k) = ∑ x ∈ s, (f x) ^ (p ^ k) := by
  have hQ0 : p ^ k ≠ 0 := pow_ne_zero k hp.out.ne_zero
  induction s using Finset.induction with
  | empty => simp [zero_pow hQ0]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_pow, ih]

/-- Abstract discrete valuation with 1-dimensional residue field on an `L`-algebra `R_L`
(supporting multi-pole Bombieri–Stepanov Frobenius linear independence via change of basis over `L`). -/
structure MultiPoleVal (L R_L : Type*) [Field L] [CommRing R_L] [Algebra L R_L] where
  val : R_L → WithTop ℤ
  val_zero : val 0 = ⊤
  val_one : val 1 = (0 : ℤ)
  val_eq_top_iff : ∀ x, val x = ⊤ ↔ x = 0
  val_add_ge : ∀ x y, min (val x) (val y) ≤ val (x + y)
  val_mul : ∀ x y, val (x * y) = val x + val y
  val_smul : ∀ {c : L}, c ≠ 0 → ∀ x, val (c • x) = val x
  val_cancel : ∀ x y (d : ℤ), val x = (d : ℤ) → val y = (d : ℤ) →
    ∃ c : L, (d : ℤ) < val (x - c • y)

namespace MultiPoleVal

variable {L R_L : Type*} [Field L] [CommRing R_L] [Algebra L R_L] (V : MultiPoleVal L R_L)

lemma nontrivial (V : MultiPoleVal L R_L) : Nontrivial R_L :=
  ⟨⟨1, 0, fun h => by
    have h1 := V.val_one
    rw [h, V.val_zero] at h1
    exact WithTop.top_ne_coe h1⟩⟩

lemma val_ne_top_of_ne_zero {x : R_L} (hx : x ≠ 0) : V.val x ≠ ⊤ :=
  fun h => hx ((V.val_eq_top_iff x).mp h)

noncomputable def intVal (x : R_L) : ℤ := (V.val x).untopD 0

lemma val_eq_intVal {x : R_L} (hx : x ≠ 0) : V.val x = (V.intVal x : ℤ) := by
  have hnt := V.val_ne_top_of_ne_zero hx
  cases h : V.val x with
  | top => exact absurd h hnt
  | coe d => simp [intVal, h]

lemma val_neg (x : R_L) : V.val (-x) = V.val x := by
  have h : -x = (-1 : L) • x := by rw [neg_one_smul]
  rw [h, V.val_smul (neg_ne_zero.mpr one_ne_zero)]

lemma val_pow_coe {x : R_L} {d : ℤ} (hx : V.val x = (d : ℤ)) :
    ∀ n : ℕ, V.val (x ^ n) = (((n : ℤ) * d : ℤ) : WithTop ℤ)
  | 0 => by simp [V.val_one]
  | n + 1 => by
    rw [pow_succ, V.val_mul, val_pow_coe hx n, hx, ← WithTop.coe_add]
    congr 1; push_cast; ring

lemma val_add_eq_left_of_lt {x y : R_L} (h : V.val x < V.val y) :
    V.val (x + y) = V.val x := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have h1 : min (V.val (x + y)) (V.val (-y)) ≤ V.val ((x + y) + (-y)) := V.val_add_ge _ _
    rw [add_neg_cancel_right, V.val_neg] at h1
    have hlt : V.val x < min (V.val (x + y)) (V.val y) := lt_min hgt h
    exact not_le_of_gt hlt h1
  · exact (min_eq_left h.le).symm ▸ V.val_add_ge x y

lemma sum_ne_zero_of_unique_min_val {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → R_L) {i₀ : ι} (hi₀ : i₀ ∈ s) (hfi₀ : f i₀ ≠ 0)
    (hmin : ∀ i ∈ s, i ≠ i₀ → V.val (f i₀) < V.val (f i)) :
    ∑ i ∈ s, f i ≠ 0 := by
  rw [← Finset.add_sum_erase s f hi₀]
  have hlt : V.val (f i₀) < V.val (∑ i ∈ s.erase i₀, f i) := by
    have hsub : ∀ t : Finset ι, (∀ i ∈ t, V.val (f i₀) < V.val (f i)) →
        V.val (f i₀) < V.val (∑ i ∈ t, f i) := fun t ht => by
      induction t using Finset.induction with
      | empty =>
        rw [Finset.sum_empty, V.val_zero, V.val_eq_intVal hfi₀]
        exact WithTop.coe_lt_top _
      | insert a u hau ih =>
        rw [Finset.sum_insert hau]
        exact (lt_min (ht a (Finset.mem_insert_self a u))
          (ih fun i hi => ht i (Finset.mem_insert_of_mem hi))).trans_le (V.val_add_ge _ _)
    exact hsub (s.erase i₀) fun i hi => hmin i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  have heq := V.val_add_eq_left_of_lt hlt
  intro h0
  rw [h0, V.val_zero] at heq
  exact hfi₀ ((V.val_eq_top_iff _).mp heq.symm)

/-- Automatic distinct-valuation basis of any `L`-subspace `W ⊆ R_L` whose nonzero elements
have valuations bounded inside `[A, B]`. -/
theorem exists_distinct_val_basis (W : Submodule L R_L) (A B : ℤ)
    (hbound : ∀ x : W, (x : R_L) ≠ 0 → (A : WithTop ℤ) ≤ V.val x.1 ∧ V.val x.1 ≤ (B : WithTop ℤ)) :
    let vals : Finset ℤ := (Finset.Icc A B).filter fun d => ∃ x : W, V.val x.1 = (d : ℤ)
    ∃ w : vals → W,
      (∀ d : vals, V.val (w d : R_L) = (d.1 : ℤ)) ∧
      LinearIndependent L w ∧
      Submodule.span L (Set.range w) = ⊤ := by
  intro vals
  have hex : ∀ d : vals, ∃ x : W, V.val x.1 = (d.1 : ℤ) := fun d => (Finset.mem_filter.mp d.2).2
  choose w hw using hex
  have hli : LinearIndependent L w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnot; push Not at hnot
    obtain ⟨d_nz, hd_nz⟩ := hnot
    let T : Finset vals := Finset.univ.filter fun d => c d ≠ 0
    have hT_ne : T.Nonempty := ⟨d_nz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_nz⟩⟩
    obtain ⟨d₀, hd₀_T, hd₀_min⟩ := Finset.exists_min_image T (fun d => d.1) hT_ne
    have hsum0 : (∑ d ∈ T, c d • (w d : R_L)) = 0 := by
      have hval := congrArg W.subtype hc
      rw [map_sum, map_zero] at hval
      simp only [Submodule.coe_subtype, SetLike.val_smul] at hval
      rw [← hval]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun d _ hd_not => ?_
      have hc0 : c d = 0 := by by_contra hne; exact hd_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [hc0, zero_smul]
    have hd₀_ne : c d₀ • (w d₀ : R_L) ≠ 0 := by
      intro h0
      have hd := V.val_smul (Finset.mem_filter.mp hd₀_T).2 (w d₀ : R_L)
      rw [h0, V.val_zero, hw d₀] at hd
      exact WithTop.top_ne_coe hd
    exact V.sum_ne_zero_of_unique_min_val T (fun d => c d • (w d : R_L)) hd₀_T hd₀_ne
      (fun d hd hne => by
        rw [V.val_smul (Finset.mem_filter.mp hd).2, V.val_smul (Finset.mem_filter.mp hd₀_T).2, hw d, hw d₀]
        have hle := hd₀_min d hd
        have hval_ne : d₀.1 ≠ d.1 := fun e => hne (Subtype.ext e.symm)
        exact WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hle hval_ne)) hsum0
  have hspan : Submodule.span L (Set.range w) = ⊤ := by
    rw [eq_top_iff]
    have hind : ∀ k : ℕ, ∀ x : W, ((x : R_L) ≠ 0 → (B - V.intVal x.1).toNat ≤ k) →
        x ∈ Submodule.span L (Set.range w) := fun k => by
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro x hx
        by_cases hx0 : (x : R_L) = 0
        · rw [show x = 0 from Subtype.ext hx0]; exact Submodule.zero_mem _
        · have hvx : V.val x.1 = (V.intVal x.1 : ℤ) := V.val_eq_intVal hx0
          obtain ⟨hA, hB⟩ := hbound x hx0
          rw [hvx] at hA hB
          have hA' : A ≤ V.intVal x.1 := WithTop.coe_le_coe.mp hA
          have hB' : V.intVal x.1 ≤ B := WithTop.coe_le_coe.mp hB
          have hmem : V.intVal x.1 ∈ vals :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hA', hB'⟩, ⟨x, hvx⟩⟩
          let d_sub : vals := ⟨V.intVal x.1, hmem⟩
          obtain ⟨c, hc_gt⟩ := V.val_cancel x.1 (w d_sub).1 (V.intVal x.1) hvx (hw d_sub)
          let y : W := x - c • w d_sub
          have hy_mem : y ∈ Submodule.span L (Set.range w) := by
            by_cases hy0 : (y : R_L) = 0
            · rw [show y = 0 from Subtype.ext hy0]; exact Submodule.zero_mem _
            · have hvy : V.val y.1 = (V.intVal y.1 : ℤ) := V.val_eq_intVal hy0
              have hgt : V.intVal x.1 < V.intVal y.1 := by
                have hc' : ((V.intVal x.1 : ℤ) : WithTop ℤ) < V.val y.1 := hc_gt
                rw [hvy] at hc'; exact WithTop.coe_lt_coe.mp hc'
              have hBy' : V.intVal y.1 ≤ B := WithTop.coe_le_coe.mp (hvy ▸ (hbound y hy0).2)
              have hlt_k : (B - V.intVal y.1).toNat < k := by
                have hxk := hx hx0; omega
              exact ih (B - V.intVal y.1).toNat hlt_k y (fun _ => le_rfl)
          have hx_eq : x = y + c • w d_sub := by dsimp only [y]; abel
          rw [hx_eq]
          exact Submodule.add_mem _ hy_mem
            (Submodule.smul_mem _ c (Submodule.subset_span ⟨d_sub, rfl⟩))
    intro x _
    by_cases hx0 : (x : R_L) = 0
    · rw [show x = 0 from Subtype.ext hx0]; exact Submodule.zero_mem _
    · exact hind (B - V.intVal x.1).toNat x (fun _ => le_rfl)
  exact ⟨w, hw, hli, hspan⟩

/-- Multi-pole Bombieri Frobenius linear independence for a distinct-valuation family with
valuations in `[A, B]` of width `B - A < Q`. -/
theorem frob_linIndep_distinct_val {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : ℕ} {A B : ℤ} (hwidth : B - A < (Q : ℤ))
    (w : ι → R_L) (d : ι → ℤ) (hw : ∀ i, V.val (w i) = (d i : ℤ))
    (hd_inj : Function.Injective d) (hd_rng : ∀ i, A ≤ d i ∧ d i ≤ B)
    (g : ι → R_L) (hsum : ∑ i : ι, w i * (g i) ^ Q = 0) :
    ∀ i : ι, g i = 0 := by
  by_contra hnot; push Not at hnot
  obtain ⟨i_nz, hi_nz⟩ := hnot
  have hQ_pos : 0 < Q := by have := hd_rng i_nz; omega
  let T : Finset ι := Finset.univ.filter fun i => g i ≠ 0
  have hT_ne : T.Nonempty := ⟨i_nz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_nz⟩⟩
  let wval : ι → ℤ := fun i => d i + (Q : ℤ) * V.intVal (g i)
  have hterm_val : ∀ i ∈ T, V.val (w i * (g i) ^ Q) = (wval i : ℤ) := fun i hi => by
    have hgi : g i ≠ 0 := (Finset.mem_filter.mp hi).2
    rw [V.val_mul, hw i, V.val_pow_coe (V.val_eq_intVal hgi) Q, ← WithTop.coe_add]
  have hwval_inj : Set.InjOn wval (T : Set ι) := by
    intro i _ j _ hij
    dsimp only [wval] at hij
    have h1 := hd_rng i; have h2 := hd_rng j
    have hdiff : d i - d j = (Q : ℤ) * (V.intVal (g j) - V.intVal (g i)) := by linarith
    have hq0 : V.intVal (g j) - V.intVal (g i) = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (Q : ℤ) * (V.intVal (g j) - V.intVal (g i)) ≤ -(Q : ℤ) := by nlinarith
        linarith
      · have : (Q : ℤ) ≤ (Q : ℤ) * (V.intVal (g j) - V.intVal (g i)) := by nlinarith
        linarith
    have hdi : d i = d j := by rw [hq0, mul_zero] at hdiff; linarith
    exact hd_inj hdi
  obtain ⟨i₀, hi₀_T, hi₀_min⟩ := Finset.exists_min_image T wval hT_ne
  have hsumT : ∑ i ∈ T, w i * (g i) ^ Q = 0 := by
    rw [← hsum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi_not => ?_
    have hgi0 : g i = 0 := by by_contra hne; exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    rw [hgi0, zero_pow hQ_pos.ne', mul_zero]
  have hti₀_ne : w i₀ * (g i₀) ^ Q ≠ 0 := by
    intro h0
    have h := hterm_val i₀ hi₀_T
    rw [h0, V.val_zero] at h
    exact WithTop.top_ne_coe h
  exact V.sum_ne_zero_of_unique_min_val T (fun i => w i * (g i) ^ Q) hi₀_T hti₀_ne
    (fun i hi hne => by
      rw [hterm_val i hi, hterm_val i₀ hi₀_T]
      have hle := hi₀_min i hi
      have hval_ne : wval i₀ ≠ wval i := fun e => hne (hwval_inj hi hi₀_T e.symm)
      exact WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hle hval_ne)) hsumT

/-- Frobenius linear independence transferred through ANY `L`-basis change over a perfect field `L`! -/
theorem frob_linIndep_changeOfBasis {p k : ℕ} [hp : Fact p.Prime] [CharP L p]
    (hperf : ∀ c : L, ∃ r : L, r ^ (p ^ k) = c)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : ℤ} (hwidth : B - A < ((p ^ k : ℕ) : ℤ))
    (u : ι → R_L) (hu_li : LinearIndependent L u)
    (hbound : ∀ x ∈ Submodule.span L (Set.range u), x ≠ 0 →
      (A : WithTop ℤ) ≤ V.val x ∧ V.val x ≤ (B : WithTop ℤ))
    (g : ι → R_L) (hsum : ∑ i : ι, u i * (g i) ^ (p ^ k) = 0) :
    ∀ i : ι, g i = 0 := by
  have : Nontrivial R_L := MultiPoleVal.nontrivial V
  have hcharR : CharP R_L p := charP_of_injective_algebraMap (algebraMap L R_L).injective p
  set Q := p ^ k
  have hQ0 : Q ≠ 0 := pow_ne_zero k hp.out.ne_zero
  let W : Submodule L R_L := Submodule.span L (Set.range u)
  let bU : Module.Basis ι L W := Module.Basis.span hu_li
  have hbU_val : ∀ i : ι, (bU i : R_L) = u i := fun i => by
    dsimp only [bU]; rw [Module.Basis.span_apply]
  obtain ⟨w, hw_val, hw_li, hw_span⟩ := V.exists_distinct_val_basis W A B
    (fun x hx => hbound x.1 x.2 hx)
  let vals := (Finset.Icc A B).filter fun d => ∃ x : W, V.val x.1 = (d : ℤ)
  let bW : Module.Basis vals L W := Module.Basis.mk hw_li (by rw [hw_span])
  have hbW_val : ∀ r : vals, (bW r : R_L) = (w r : R_L) := fun r => by
    dsimp only [bW]; rw [Module.Basis.coe_mk]
  let M : ι → vals → L := fun i r => bW.repr (bU i) r
  let N : vals → ι → L := fun r j => bU.repr (bW r) j
  have hu_expand : ∀ i : ι, u i = ∑ r : vals, M i r • (w r : R_L) := fun i => by
    have h := bW.sum_repr (bU i)
    have hval := congrArg W.subtype h
    rw [map_sum] at hval
    simp only [Submodule.coe_subtype, SetLike.val_smul, hbU_val, hbW_val] at hval
    exact hval.symm
  have hMN : ∀ i j : ι, ∑ r : vals, M i r * N r j = if i = j then 1 else 0 := fun i j => by
    have h1 := congrArg (Finsupp.applyAddHom j) (congrArg bU.repr (bW.sum_repr (bU i)))
    rw [map_sum, map_sum, bU.repr_self] at h1
    simpa only [Finsupp.applyAddHom_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_apply] using h1
  choose c hc using fun i r => hperf (M i r)
  choose d hd using fun r j => hperf (N r j)
  have hcd : ∀ i j : ι, ∑ r : vals, c i r * d r j = if i = j then 1 else 0 := fun i j => by
    have hpow : (∑ r : vals, c i r * d r j) ^ Q = (if i = j then (1 : L) else 0) ^ Q := by
      rw [finset_sum_pow_char_pow k]
      have hterm : ∑ r : vals, (c i r * d r j) ^ Q = ∑ r : vals, M i r * N r j :=
        Finset.sum_congr rfl fun r _ => by rw [mul_pow, hc i r, hd r j]
      rw [hterm, hMN i j]
      split_ifs
      · simp
      · simp [zero_pow hQ0]
    have hsub : ((∑ r : vals, c i r * d r j) - (if i = j then (1 : L) else 0)) ^ Q = 0 := by
      rw [sub_pow_char_pow, hpow, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  -- Rewrite `∑ i, u i * (g i) ^ Q = ∑ r, (w r) * (∑ i, c i r • g i) ^ Q = 0`!
  have hsum_w : ∑ r : vals, (w r : R_L) * (∑ i : ι, c i r • g i) ^ Q = 0 := by
    rw [← hsum]
    calc ∑ r : vals, (w r : R_L) * (∑ i : ι, c i r • g i) ^ Q
        = ∑ r : vals, (w r : R_L) * ∑ i : ι, (c i r • g i) ^ Q := by
            refine Finset.sum_congr rfl fun r _ => by rw [finset_sum_pow_char_pow k]
      _ = ∑ r : vals, ∑ i : ι, M i r • (w r : R_L) * (g i) ^ Q := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [_root_.smul_pow, hc i r, Algebra.smul_def, Algebra.smul_def]; ring
      _ = ∑ i : ι, (∑ r : vals, M i r • (w r : R_L)) * (g i) ^ Q := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ i : ι, u i * (g i) ^ Q :=
            Finset.sum_congr rfl fun i _ => by rw [← hu_expand i]
  have hcg0 : ∀ r : vals, ∑ i : ι, c i r • g i = 0 :=
    V.frob_linIndep_distinct_val hwidth (fun r : vals => (w r : R_L)) (fun r : vals => r.1)
      hw_val (fun _ _ h => Subtype.ext h)
      (fun r => Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1)
      (fun r => ∑ i : ι, c i r • g i) hsum_w
  intro j
  calc g j = ∑ i : ι, (if i = j then (1 : L) else 0) • g i := by simp
    _ = ∑ i : ι, (∑ r : vals, c i r * d r j) • g i :=
          Finset.sum_congr rfl fun i _ => by rw [hcd i j]
    _ = ∑ r : vals, d r j • ∑ i : ι, c i r • g i := by
          simp_rw [Finset.sum_smul, Finset.smul_sum, mul_comm (c _ _), mul_smul]
          exact Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero fun r _ => by rw [hcg0 r, smul_zero]

end MultiPoleVal

/-- `[ADVANCE]` **ABSTRACT MULTI-POLE BOMBIERI–STEPANOV POINT-BOUND ENGINE:**
Handles arbitrary multi-pole covers over `K = 𝔽_{p^{2k}}` (even when NONE of the poles is
`K`-rational!) by passing to a perfect extension `L / K` for the valuation window & Frobenius
change-of-basis non-vanishing argument! -/
theorem multiPole_bombieri_point_bound
    {p k : ℕ} [hp : Fact p.Prime]
    {K L R R_L : Type*} [Field K] [Fintype K] [CharP K p]
    [Field L] [CharP L p] [Algebra K L]
    [CommRing R] [Algebra K R]
    [CommRing R_L] [Algebra K R_L] [Algebra L R_L] [IsScalarTower K L R_L]
    (hcard : Fintype.card K = (p ^ k) ^ 2)
    (hperf : ∀ c : L, ∃ r : L, r ^ (p ^ k) = c)
    (emb : R →ₐ[K] R_L) (hemb_inj : Function.Injective emb)
    (V : MultiPoleVal L R_L)
    (V₁ V₂ V₃ V₁₂ : Submodule K R)
    [Module.Finite K V₁] [Module.Finite K V₂] [Module.Finite K V₃]
    (hprod3 : ∀ x ∈ V₁, ∀ y ∈ V₂, x ^ (p ^ k) * y ∈ V₃)
    (hprod12 : ∀ x ∈ V₁, ∀ y ∈ V₂, x * y ^ (p ^ k) ∈ V₁₂)
    (hdim : Module.finrank K V₃ < Module.finrank K V₁ * Module.finrank K V₂)
    (A B : ℤ) (hwidth : B - A < ((p ^ k : ℕ) : ℤ))
    (hLI_L : ∀ (u : Fin (Module.finrank K V₁) → V₁),
      LinearIndependent K u → LinearIndependent L (fun i => emb (u i).1))
    (hwin : ∀ x ∈ Submodule.span L (emb '' (V₁ : Set R)), x ≠ 0 →
      (A : WithTop ℤ) ≤ V.val x ∧ V.val x ≤ (B : WithTop ℤ))
    (S : Finset (R →ₐ[K] K)) (Dzero : ℕ)
    (hbezout : ∀ W ∈ V₁₂, W ≠ 0 → (S.filter fun P => P W = 0).card ≤ Dzero) :
    (∃ W ∈ V₁₂, W ≠ 0 ∧ ∀ P ∈ S, P W = 0) ∧ S.card ≤ Dzero := by
  set Q := p ^ k
  have hQ0 : Q ≠ 0 := pow_ne_zero k hp.out.ne_zero
  have : Nontrivial R_L := MultiPoleVal.nontrivial V
  have : Nontrivial R := ⟨⟨1, 0, fun h => by
    have h1 := congrArg emb h; rw [map_one, map_zero] at h1; exact one_ne_zero h1⟩⟩
  have hcharR : CharP R p := charP_of_injective_algebraMap (algebraMap K R).injective p
  let b₁ : Module.Basis (Fin (Module.finrank K V₁)) K V₁ := Module.finBasis K V₁
  let b₂ : Module.Basis (Fin (Module.finrank K V₂)) K V₂ := Module.finBasis K V₂
  let Φ : (Fin (Module.finrank K V₁) × Fin (Module.finrank K V₂) → K) →ₗ[K] V₃ :=
    { toFun := fun a =>
        ∑ ij : Fin (Module.finrank K V₁) × Fin (Module.finrank K V₂),
          a ij • ⟨(b₁ ij.1 : R) ^ Q * (b₂ ij.2 : R), hprod3 _ (b₁ ij.1).2 _ (b₂ ij.2).2⟩
      map_add' := fun a b => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  have hrank_lt : Module.finrank K V₃ <
      Module.finrank K (Fin (Module.finrank K V₁) × Fin (Module.finrank K V₂) → K) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Module.finrank_self, smul_eq_mul, mul_one]
    exact hdim
  have hker : ∃ a, a ≠ 0 ∧ Φ a = 0 := by
    by_contra h; push Not at h
    have hinj : Function.Injective Φ := LinearMap.ker_eq_bot.mp (by
      rw [Submodule.eq_bot_iff]; intro a ha; by_contra ha0; exact h a ha0 ha)
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨a, ha_ne0, hΦa⟩ := hker
  have ha_sum0 : ∑ i, ∑ j, a (i, j) • ((b₁ i : R) ^ Q * (b₂ j : R)) = 0 := by
    have hval := congrArg V₃.subtype hΦa
    rw [map_zero] at hval
    dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk] at hval
    rw [map_sum] at hval
    simp only [Submodule.coe_subtype, SetLike.val_smul] at hval
    rwa [Fintype.sum_prod_type] at hval
  let g : Fin (Module.finrank K V₁) → R := fun i => ∑ j, a (i, j) • (b₂ j : R)
  let W : R := ∑ i, (b₁ i : R) * (g i) ^ Q
  have hW_expand : W = ∑ i, ∑ j, (a (i, j) ^ Q) • ((b₁ i : R) * (b₂ j : R) ^ Q) := by
    dsimp only [W, g]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [finset_sum_pow_char_pow k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.smul_pow, Algebra.smul_def, Algebra.smul_def]; ring
  have hW_mem : W ∈ V₁₂ := by
    rw [hW_expand]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (hprod12 _ (b₁ i).2 _ (b₂ j).2)
  have hW_van : ∀ P ∈ S, P W = 0 := fun P _ => by
    rw [hW_expand, map_sum]
    have hterm : ∑ i, P (∑ j, (a (i, j) ^ Q) • ((b₁ i : R) * (b₂ j : R) ^ Q)) =
        (P (∑ i, ∑ j, a (i, j) • ((b₁ i : R) ^ Q * (b₂ j : R)))) ^ Q := by
      rw [map_sum, finset_sum_pow_char_pow k]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, map_sum, finset_sum_pow_char_pow k]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_smul, map_mul, map_pow, smul_eq_mul, mul_pow, ← pow_mul]
      have hcard_pow : P (b₁ i : R) ^ (Q * Q) = P (b₁ i : R) := by
        rw [← sq, ← hcard, FiniteField.pow_card]
      rw [hcard_pow]
    rw [hterm, ha_sum0, map_zero, zero_pow hQ0]
  have hW_ne0 : W ≠ 0 := by
    intro hW0
    have hemb0 : ∑ i, emb (b₁ i : R) * (emb (g i)) ^ Q = 0 := by
      have h := congrArg emb hW0
      rw [map_zero] at h
      dsimp only [W] at h
      rw [map_sum] at h
      simpa only [map_mul, map_pow] using h
    have hspan_sub : Submodule.span L (Set.range (fun i => emb (b₁ i : R))) ≤
        Submodule.span L (emb '' (V₁ : Set R)) := by
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨(b₁ i : R), (b₁ i).2, rfl⟩
    have hg0_emb := V.frob_linIndep_changeOfBasis hperf hwidth
      (fun i => emb (b₁ i : R)) (hLI_L b₁ b₁.linearIndependent)
      (fun x hx hx0 => hwin x (hspan_sub hx) hx0)
      (fun i => emb (g i)) hemb0
    apply ha_ne0
    funext ⟨i, j⟩
    have hgi0 : g i = 0 := hemb_inj ((hg0_emb i).trans (map_zero emb).symm)
    have hgi_sub : ∑ j', a (i, j') • b₂ j' = 0 := by
      apply Subtype.ext
      change V₂.subtype (∑ j', a (i, j') • b₂ j') = 0
      rw [map_sum]
      exact hgi0
    exact (Fintype.linearIndependent_iff.mp b₂.linearIndependent (fun j' => a (i, j')) hgi_sub) j
  have hcard_le : S.card ≤ Dzero := by
    have hfilt : S.filter (fun P => P W = 0) = S := Finset.filter_true_of_mem hW_van
    rw [← hfilt]
    exact hbezout W hW_mem hW_ne0
  exact ⟨⟨W, hW_mem, hW_ne0, hW_van⟩, hcard_le⟩


/-! ### 6B-1. Universal Elliptic Laurent Series `(xO, yO) ∈ E(K((u)))` & Exact Order Lemmas -/

/-! ### 1. Universal Elliptic Laurent Series `(xO, yO) ∈ E(K((u)))` -/

/-- Strong recursion defining `u_n` of `U(T) ∈ K[[T]]` solving
`U + 2 U^2 + U^3 + a T^2 + a T^2 U + b T^3 = 0` with `u_0 = u_1 = 0`. -/
def ellUCoeff {K : Type*} [CommRing K] (a b : K) : ℕ → K :=
  WellFounded.fix Nat.lt_wfRel.wf fun m ih =>
    match m with
    | 0 => 0
    | 1 => 0
    | k + 2 =>
      let s2 := (Finset.HasAntidiagonal.antidiagonal (k + 2)).filter
        (fun p => p.1 < k + 2 ∧ p.2 < k + 2)
      let c2 : K := ∑ p ∈ s2.attach,
        ih p.1.1 (Finset.mem_filter.mp p.2).2.1 * ih p.1.2 (Finset.mem_filter.mp p.2).2.2
      let c3 : K := ∑ p ∈ s2.attach,
        ih p.1.1 (Finset.mem_filter.mp p.2).2.1 *
          ∑ q ∈ ((Finset.HasAntidiagonal.antidiagonal p.1.2).filter
              (fun q => q.1 < k + 2 ∧ q.2 < k + 2)).attach,
            ih q.1.1 (Finset.mem_filter.mp q.2).2.1 * ih q.1.2 (Finset.mem_filter.mp q.2).2.2
      let tot : K := 2 * c2 + c3 + (if k = 0 then a else 0) + a * ih k (show k < k + 2 by omega) + (if k = 1 then b else 0);
      -tot

lemma ellUCoeff_zero {K : Type*} [CommRing K] (a b : K) : ellUCoeff a b 0 = 0 := by
  unfold ellUCoeff; rw [WellFounded.fix_eq]

lemma ellUCoeff_one {K : Type*} [CommRing K] (a b : K) : ellUCoeff a b 1 = 0 := by
  unfold ellUCoeff; rw [WellFounded.fix_eq]

lemma ellUCoeff_succ_succ {K : Type*} [CommRing K] (a b : K) (k : ℕ) :
    ellUCoeff a b (k + 2) =
      -(2 * (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (k + 2)).filter
            (fun p => p.1 < k + 2 ∧ p.2 < k + 2),
          ellUCoeff a b p.1 * ellUCoeff a b p.2) +
        (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (k + 2)).filter
            (fun p => p.1 < k + 2 ∧ p.2 < k + 2),
          ellUCoeff a b p.1 *
            ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal p.2).filter
                (fun q => q.1 < k + 2 ∧ q.2 < k + 2),
              ellUCoeff a b q.1 * ellUCoeff a b q.2) +
        (if k = 0 then a else 0) + a * ellUCoeff a b k + (if k = 1 then b else 0)) := by
  conv_lhs => unfold ellUCoeff; rw [WellFounded.fix_eq]
  dsimp only
  congr 1; congr 1; congr 1; congr 1; congr 1
  · congr 1
    rw [← Finset.sum_attach (s := (Finset.HasAntidiagonal.antidiagonal (k + 2)).filter
      (fun p => p.1 < k + 2 ∧ p.2 < k + 2))]
    rfl
  · rw [← Finset.sum_attach (s := (Finset.HasAntidiagonal.antidiagonal (k + 2)).filter
      (fun p => p.1 < k + 2 ∧ p.2 < k + 2))]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [← Finset.sum_attach (s := (Finset.HasAntidiagonal.antidiagonal p.1.2).filter
      (fun q => q.1 < k + 2 ∧ q.2 < k + 2))]
    rfl

lemma ellUCoeff_map {K K' : Type*} [CommRing K] [CommRing K'] (φ : K →+* K') (a b : K) :
    ∀ n : ℕ, ellUCoeff (φ a) (φ b) n = φ (ellUCoeff a b n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [ellUCoeff_zero, ellUCoeff_zero, map_zero]
    | 1 => rw [ellUCoeff_one, ellUCoeff_one, map_zero]
    | n + 2 =>
      rw [ellUCoeff_succ_succ, ellUCoeff_succ_succ]
      simp only [map_neg, map_add, map_mul, map_ofNat, map_sum]
      congr 1
      have h2 : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (n + 2)).filter
            (fun p => p.1 < n + 2 ∧ p.2 < n + 2),
          ellUCoeff (φ a) (φ b) p.1 * ellUCoeff (φ a) (φ b) p.2 =
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (n + 2)).filter
            (fun p => p.1 < n + 2 ∧ p.2 < n + 2),
            φ (ellUCoeff a b p.1) * φ (ellUCoeff a b p.2) :=
        Finset.sum_congr rfl fun p hp => by
          have hlt := (Finset.mem_filter.mp hp).2
          rw [ih p.1 hlt.1, ih p.2 hlt.2]
      have h3 : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (n + 2)).filter
            (fun p => p.1 < n + 2 ∧ p.2 < n + 2),
          ellUCoeff (φ a) (φ b) p.1 *
            ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal p.2).filter
              (fun q => q.1 < n + 2 ∧ q.2 < n + 2),
              ellUCoeff (φ a) (φ b) q.1 * ellUCoeff (φ a) (φ b) q.2 =
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (n + 2)).filter
            (fun p => p.1 < n + 2 ∧ p.2 < n + 2),
            φ (ellUCoeff a b p.1) *
              ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal p.2).filter
                (fun q => q.1 < n + 2 ∧ q.2 < n + 2),
                φ (ellUCoeff a b q.1) * φ (ellUCoeff a b q.2) :=
        Finset.sum_congr rfl fun p hp => by
          have hlt := (Finset.mem_filter.mp hp).2
          rw [ih p.1 hlt.1]
          congr 1
          exact Finset.sum_congr rfl fun q hq => by
            have hqlt := (Finset.mem_filter.mp hq).2
            rw [ih q.1 hqlt.1, ih q.2 hqlt.2]
      rw [h2, h3, ih n (by omega)]
      have hif1 : (if n = 0 then φ a else 0) = φ (if n = 0 then a else 0) := by split_ifs <;> simp
      have hif2 : (if n = 1 then φ b else 0) = φ (if n = 1 then b else 0) := by split_ifs <;> simp
      rw [hif1, hif2]

noncomputable def ellU {K : Type*} [CommRing K] (a b : K) : PowerSeries K :=
  PowerSeries.mk (ellUCoeff a b)

noncomputable def ellW {K : Type*} [CommRing K] (a b : K) : PowerSeries K :=
  1 + ellU a b

lemma ellW_coeff_zero {K : Type*} [CommRing K] (a b : K) :
    PowerSeries.coeff 0 (ellW a b) = 1 := by
  simp [ellW, ellU, ellUCoeff_zero]

lemma ellW_eq {K : Type*} [CommRing K] (a b : K) :
    (ellW a b) ^ 3 - (ellW a b) ^ 2 + PowerSeries.C a * PowerSeries.X ^ 2 * ellW a b +
      PowerSeries.C b * PowerSeries.X ^ 3 = 0 := by
  have hU : ellU a b + 2 * (ellU a b) ^ 2 + (ellU a b) ^ 3 +
      PowerSeries.C a * PowerSeries.X ^ 2 + PowerSeries.C a * PowerSeries.X ^ 2 * ellU a b +
      PowerSeries.C b * PowerSeries.X ^ 3 = 0 := by
    ext n
    simp only [map_add, map_zero]
    have hcoeff_U : ∀ k, PowerSeries.coeff k (ellU a b) = ellUCoeff a b k := fun k => by
      simp [ellU]
    have hcoeff_U2 : ∀ k, PowerSeries.coeff k ((ellU a b) ^ 2) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, ellUCoeff a b p.1 * ellUCoeff a b p.2 := fun k => by
      rw [sq, PowerSeries.coeff_mul]
      exact Finset.sum_congr rfl fun p _ => by rw [hcoeff_U, hcoeff_U]
    have hcoeff_U3 : ∀ k, PowerSeries.coeff k ((ellU a b) ^ 3) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, ellUCoeff a b p.1 *
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, ellUCoeff a b q.1 * ellUCoeff a b q.2 := fun k => by
      rw [pow_succ', PowerSeries.coeff_mul]
      exact Finset.sum_congr rfl fun p _ => by rw [hcoeff_U, hcoeff_U2]
    have hcoeff_X2 : ∀ k, PowerSeries.coeff k (PowerSeries.C a * PowerSeries.X ^ 2) =
        if k = 2 then a else 0 := fun k => by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; split_ifs <;> simp
    have hcoeff_X3 : ∀ k, PowerSeries.coeff k (PowerSeries.C b * PowerSeries.X ^ 3) =
        if k = 3 then b else 0 := fun k => by
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; split_ifs <;> simp
    have hcoeff_X2U : ∀ k, PowerSeries.coeff k (PowerSeries.C a * PowerSeries.X ^ 2 * ellU a b) =
        if 2 ≤ k then a * ellUCoeff a b (k - 2) else 0 := fun k => by
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
      split_ifs with hk
      · rw [Finset.sum_eq_single (2, k - 2)]
        · rw [PowerSeries.coeff_X_pow, ite_eq_left rfl, one_mul, hcoeff_U]
        · intro p hp hne
          rw [PowerSeries.coeff_X_pow]
          have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have hp1 : p.1 ≠ 2 := fun h => hne (Prod.ext h (by omega))
          rw [ite_eq_right hp1, zero_mul]
        · intro hnot
          exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hnot
      · rw [Finset.sum_eq_zero]
        · rw [mul_zero]
        · intro p hp
          have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega), zero_mul]
    have h2mul : PowerSeries.coeff n (2 * (ellU a b) ^ 2) = 2 * PowerSeries.coeff n ((ellU a b) ^ 2) := by
      have h : (2 : PowerSeries K) * (ellU a b) ^ 2 = (ellU a b) ^ 2 + (ellU a b) ^ 2 := two_mul _
      rw [h, map_add, two_mul]
    rw [hcoeff_U, h2mul, hcoeff_U2, hcoeff_U3, hcoeff_X2, hcoeff_X2U, hcoeff_X3]
    match n with
    | 0 =>
      have h0 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 0, ellUCoeff a b p.1 * ellUCoeff a b p.2 = 0 :=
        Finset.sum_eq_zero fun p hp => by
          have hsum : p.1 + p.2 = 0 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have hp1 : p.1 = 0 := by omega
          rw [hp1, ellUCoeff_zero, zero_mul]
      have h1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 0, ellUCoeff a b p.1 *
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, ellUCoeff a b q.1 * ellUCoeff a b q.2 = 0 :=
        Finset.sum_eq_zero fun p hp => by
          have hsum : p.1 + p.2 = 0 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have hp1 : p.1 = 0 := by omega
          rw [hp1, ellUCoeff_zero, zero_mul]
      rw [h0, h1, ellUCoeff_zero]; simp
    | 1 =>
      have h0 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 1, ellUCoeff a b p.1 * ellUCoeff a b p.2 = 0 :=
        Finset.sum_eq_zero fun p hp => by
          have hsum : p.1 + p.2 = 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have : p.1 = 0 ∨ p.1 = 1 := by omega
          rcases this with h | h
          · rw [h, ellUCoeff_zero, zero_mul]
          · rw [h, ellUCoeff_one, zero_mul]
      have h1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 1, ellUCoeff a b p.1 *
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, ellUCoeff a b q.1 * ellUCoeff a b q.2 = 0 :=
        Finset.sum_eq_zero fun p hp => by
          have hsum : p.1 + p.2 = 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          have : p.1 = 0 ∨ p.1 = 1 := by omega
          rcases this with h | h
          · rw [h, ellUCoeff_zero, zero_mul]
          · rw [h, ellUCoeff_one, zero_mul]
      rw [h0, h1, ellUCoeff_one]; simp
    | n + 2 =>
      have hfilt2 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 2), ellUCoeff a b p.1 * ellUCoeff a b p.2 =
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (n + 2)).filter (fun p => p.1 < n + 2 ∧ p.2 < n + 2),
            ellUCoeff a b p.1 * ellUCoeff a b p.2 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
        have hsum : p.1 + p.2 = n + 2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have hor : n + 2 ≤ p.1 ∨ n + 2 ≤ p.2 := by
          by_contra h; push Not at h; exact hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
        rcases hor with h1 | h2
        · have : p.2 = 0 := by omega
          rw [this, ellUCoeff_zero, mul_zero]
        · have : p.1 = 0 := by omega
          rw [this, ellUCoeff_zero, zero_mul]
      have hfilt3 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 2), ellUCoeff a b p.1 *
            ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, ellUCoeff a b q.1 * ellUCoeff a b q.2 =
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (n + 2)).filter (fun p => p.1 < n + 2 ∧ p.2 < n + 2),
            ellUCoeff a b p.1 *
              ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal p.2).filter (fun q => q.1 < n + 2 ∧ q.2 < n + 2),
                ellUCoeff a b q.1 * ellUCoeff a b q.2 := by
        calc ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 2), ellUCoeff a b p.1 *
              ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, ellUCoeff a b q.1 * ellUCoeff a b q.2
            = ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (n + 2)).filter (fun p => p.1 < n + 2 ∧ p.2 < n + 2),
                ellUCoeff a b p.1 *
                  ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, ellUCoeff a b q.1 * ellUCoeff a b q.2 := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
              have hsum : p.1 + p.2 = n + 2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
              have hor : n + 2 ≤ p.1 ∨ n + 2 ≤ p.2 := by
                by_contra h; push Not at h; exact hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
              rcases hor with h1 | h2
              · have hp2 : p.2 = 0 := by omega
                rw [hp2]
                have hq0 : ∑ q ∈ Finset.HasAntidiagonal.antidiagonal 0, ellUCoeff a b q.1 * ellUCoeff a b q.2 = 0 :=
                  Finset.sum_eq_zero fun q hq => by
                    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
                    have hq1 : q.1 = 0 := by omega
                    rw [hq1, ellUCoeff_zero, zero_mul]
                rw [hq0, mul_zero]
              · have hp1 : p.1 = 0 := by omega
                rw [hp1, ellUCoeff_zero, zero_mul]
          _ = _ := Finset.sum_congr rfl fun p hp => by
              congr 1
              have hp2 : p.2 < n + 2 := (Finset.mem_filter.mp hp).2.2
              have heq : (Finset.HasAntidiagonal.antidiagonal p.2).filter (fun q => q.1 < n + 2 ∧ q.2 < n + 2) =
                  Finset.HasAntidiagonal.antidiagonal p.2 :=
                Finset.filter_true_of_mem fun q hq => by
                  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq; omega
              rw [heq]
      rw [hfilt2, hfilt3, ite_eq_left (by omega : 2 ≤ n + 2), Nat.add_sub_cancel]
      have hif2 : (if n + 2 = 2 then a else 0) = if n = 0 then a else 0 := by
        split_ifs <;> first | rfl | omega
      have hif3 : (if n + 2 = 3 then b else 0) = if n = 1 then b else 0 := by
        split_ifs <;> first | rfl | omega
      rw [hif2, hif3, ellUCoeff_succ_succ]
      ring
  unfold ellW
  linear_combination hU

/-- The doubling-exponent ring hom `f(T) ↦ f(u^2)` on `LaurentSeries K`. -/
noncomputable def laurentSubstSq (K : Type*) [CommRing K] : LaurentSeries K →+* LaurentSeries K :=
  HahnSeries.embDomainRingHom (AddMonoidHom.mulLeft (2 : ℤ))
    (fun a b h => by dsimp at h; omega)
    (fun a b => by dsimp; omega)

lemma laurentSubstSq_coeff_even {K : Type*} [CommRing K] (f : LaurentSeries K) (k : ℤ) :
    (laurentSubstSq K f).coeff (2 * k) = f.coeff k := by
  let emb : ℤ ↪o ℤ :=
    ⟨⟨AddMonoidHom.mulLeft (2 : ℤ), fun a b h => by dsimp at h; omega⟩,
      fun {a b} => show 2 * a ≤ 2 * b ↔ a ≤ b by omega⟩
  exact HahnSeries.embDomain_coeff (f := emb) (x := f) (a := k)

lemma laurentSubstSq_coeff_odd {K : Type*} [CommRing K] (f : LaurentSeries K) {m : ℤ}
    (hm : ∀ k : ℤ, 2 * k ≠ m) : (laurentSubstSq K f).coeff m = 0 := by
  let emb : ℤ ↪o ℤ :=
    ⟨⟨AddMonoidHom.mulLeft (2 : ℤ), fun a b h => by dsimp at h; omega⟩,
      fun {a b} => show 2 * a ≤ 2 * b ↔ a ≤ b by omega⟩
  exact HahnSeries.embDomain_of_notMem_range (f := emb) (x := f) (fun ⟨k, hk⟩ => hm k hk)

lemma laurentSubstSq_single {K : Type*} [CommRing K] (n : ℤ) (r : K) :
    laurentSubstSq K (HahnSeries.single n r) = HahnSeries.single (2 * n) r := by
  ext m
  by_cases hm : ∃ k : ℤ, 2 * k = m
  · rcases hm with ⟨k, rfl⟩
    rw [laurentSubstSq_coeff_even, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> first | rfl | omega
  · rw [laurentSubstSq_coeff_odd _ (fun k hk => hm ⟨k, hk⟩), HahnSeries.coeff_single,
      ite_eq_right (fun h => hm ⟨n, h.symm⟩)]

lemma ofPowerSeries_coeff_nat {K : Type*} [CommRing K] (f : PowerSeries K) (n : ℕ) :
    (HahnSeries.ofPowerSeries ℤ K f).coeff (n : ℤ) = PowerSeries.coeff n f := by
  rw [HahnSeries.ofPowerSeries_apply]
  exact HahnSeries.embDomain_coeff (f := Nat.castOrderEmbedding) (a := n)

lemma ofPowerSeries_coeff_neg {K : Type*} [CommRing K] (f : PowerSeries K) {m : ℤ} (hm : m < 0) :
    (HahnSeries.ofPowerSeries ℤ K f).coeff m = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨n, hn⟩; change (n : ℤ) = m at hn; omega

lemma ofPowerSeries_X {K : Type*} [CommRing K] :
    HahnSeries.ofPowerSeries ℤ K (PowerSeries.X : PowerSeries K) = HahnSeries.single (1 : ℤ) 1 := by
  ext m
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm
    rw [ofPowerSeries_coeff_nat, PowerSeries.coeff_X, HahnSeries.coeff_single]
    split_ifs <;> first | rfl | omega
  · rw [ofPowerSeries_coeff_neg _ (not_le.mp hm), HahnSeries.coeff_single, ite_eq_right (by omega)]

/-- `ellWSq a b = W(u^2) ∈ K((u))`, satisfying `w^3 - w^2 + a u^4 w + b u^6 = 0` and `w(0) = 1`. -/
noncomputable def ellWSq {K : Type*} [CommRing K] (a b : K) : LaurentSeries K :=
  laurentSubstSq K (HahnSeries.ofPowerSeries ℤ K (ellW a b))

lemma ellWSq_coeff_zero {K : Type*} [CommRing K] (a b : K) :
    (ellWSq a b).coeff 0 = 1 := by
  have h : (0 : ℤ) = 2 * (0 : ℤ) := by norm_num
  rw [ellWSq, h, laurentSubstSq_coeff_even]
  exact (ofPowerSeries_coeff_nat (ellW a b) 0).trans (ellW_coeff_zero a b)

lemma ellWSq_coeff_neg {K : Type*} [CommRing K] (a b : K) {m : ℤ} (hm : m < 0) :
    (ellWSq a b).coeff m = 0 := by
  unfold ellWSq
  by_cases h : ∃ k : ℤ, 2 * k = m
  · rcases h with ⟨k, rfl⟩
    rw [laurentSubstSq_coeff_even]
    exact ofPowerSeries_coeff_neg _ (by omega)
  · exact laurentSubstSq_coeff_odd _ (fun k hk => h ⟨k, hk⟩)

lemma orderTop_ge_of_coeff_zero_lt {K : Type*} [Field K] {f : LaurentSeries K} {a : ℤ}
    (h : ∀ m : ℤ, m < a → f.coeff m = 0) : (a : WithTop ℤ) ≤ f.orderTop := by
  by_cases hf : f = 0
  · subst hf; simp [HahnSeries.orderTop_zero]
  · rw [HahnSeries.orderTop_of_ne_zero hf]
    apply WithTop.coe_le_coe.mpr
    by_contra hlt
    have hmem := Set.IsWF.min_mem f.isPWO_support.isWF (HahnSeries.support_nonempty_iff.mpr hf)
    exact hmem (h _ (not_le.mp hlt))

lemma ellWSq_orderTop {K : Type*} [Field K] (a b : K) :
    (ellWSq a b).orderTop = ((0 : ℤ) : WithTop ℤ) :=
  le_antisymm
    (HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [ellWSq_coeff_zero]; exact one_ne_zero))
    (orderTop_ge_of_coeff_zero_lt fun _ hm => ellWSq_coeff_neg a b hm)

lemma ellWSq_eq {K : Type*} [CommRing K] (a b : K) :
    (ellWSq a b) ^ 3 - (ellWSq a b) ^ 2 +
      HahnSeries.C a * HahnSeries.single 4 1 * ellWSq a b +
      HahnSeries.C b * HahnSeries.single 6 1 = 0 := by
  have h1 := congrArg ((laurentSubstSq K).comp (HahnSeries.ofPowerSeries ℤ K)) (ellW_eq a b)
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, RingHom.comp_apply,
    HahnSeries.ofPowerSeries_C, ofPowerSeries_X] at h1
  have hC : ∀ c : K, laurentSubstSq K (HahnSeries.C c) = HahnSeries.C c := fun c => by
    rw [HahnSeries.C_apply, laurentSubstSq_single, mul_zero]
  have h1s : laurentSubstSq K (HahnSeries.single (1 : ℤ) 1) = HahnSeries.single (2 : ℤ) 1 := by
    rw [laurentSubstSq_single, mul_one]
  rw [hC, hC, h1s] at h1
  have h2 : (HahnSeries.single (2 : ℤ) (1 : K)) ^ 2 = HahnSeries.single 4 1 := by
    rw [sq, HahnSeries.single_mul_single]; norm_num
  have h3 : (HahnSeries.single (2 : ℤ) (1 : K)) ^ 3 = HahnSeries.single 6 1 := by
    rw [pow_succ, h2, HahnSeries.single_mul_single]; norm_num
  rw [h2, h3] at h1
  exact h1

/-- Universal elliptic Laurent coordinates `(xO, yO) ∈ E(K((u)))`. -/
noncomputable def xO {K : Type*} [CommRing K] (a b : K) : LaurentSeries K :=
  HahnSeries.single (-2 : ℤ) 1 * ellWSq a b

noncomputable def yO {K : Type*} [CommRing K] (a b : K) : LaurentSeries K :=
  HahnSeries.single (-3 : ℤ) 1 * ellWSq a b

lemma yO_sq {K : Type*} [CommRing K] (a b : K) :
    (yO a b) ^ 2 = (xO a b) ^ 3 + HahnSeries.C a * xO a b + HahnSeries.C b := by
  unfold xO yO
  have hs : ∀ (m n : ℤ), HahnSeries.single m (1 : K) * HahnSeries.single n 1 =
      HahnSeries.single (m + n) 1 := fun m n => by rw [HahnSeries.single_mul_single, one_mul]
  have h1 : (HahnSeries.single (-3 : ℤ) (1 : K) * ellWSq a b) ^ 2 =
      HahnSeries.single (-6 : ℤ) 1 * (ellWSq a b) ^ 2 := by
    rw [mul_pow, sq, hs]; norm_num
  have h2 : (HahnSeries.single (-2 : ℤ) (1 : K) * ellWSq a b) ^ 3 =
      HahnSeries.single (-6 : ℤ) 1 * (ellWSq a b) ^ 3 := by
    rw [mul_pow, pow_succ, sq, hs, hs]; norm_num
  have h3 : HahnSeries.C a * (HahnSeries.single (-2 : ℤ) 1 * ellWSq a b) =
      HahnSeries.single (-6 : ℤ) 1 * (HahnSeries.C a * HahnSeries.single 4 1 * ellWSq a b) := by
    calc HahnSeries.C a * (HahnSeries.single (-2 : ℤ) 1 * ellWSq a b)
        = HahnSeries.C a * ((HahnSeries.single (-6 : ℤ) 1 * HahnSeries.single 4 1) * ellWSq a b) := by
          rw [hs]; norm_num
      _ = _ := by ring
  have h4 : HahnSeries.C b = HahnSeries.single (-6 : ℤ) 1 * (HahnSeries.C b * HahnSeries.single 6 1) := by
    calc HahnSeries.C b = HahnSeries.C b * HahnSeries.single (0 : ℤ) 1 := by
          rw [← HahnSeries.C_apply, map_one, mul_one]
      _ = HahnSeries.C b * (HahnSeries.single (-6 : ℤ) 1 * HahnSeries.single 6 1) := by
          rw [hs]; norm_num
      _ = _ := by ring
  rw [h1, h2, h3, h4]
  have hEq := ellWSq_eq a b
  linear_combination -(HahnSeries.single (-6 : ℤ) (1 : K)) * hEq

lemma xO_orderTop {K : Type*} [Field K] (a b : K) :
    (xO a b).orderTop = ((-2 : ℤ) : WithTop ℤ) := by
  unfold xO
  rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single one_ne_zero, ellWSq_orderTop]
  rfl

lemma yO_orderTop {K : Type*} [Field K] (a b : K) :
    (yO a b).orderTop = ((-3 : ℤ) : WithTop ℤ) := by
  unfold yO
  rw [HahnSeries.orderTop_mul, HahnSeries.orderTop_single one_ne_zero, ellWSq_orderTop]
  rfl

/-! ### 2. Helper Lemmas for `HahnSeries.orderTop` on `LaurentSeries K` -/

lemma orderTop_pow {K : Type*} [Field K] (x : LaurentSeries K) :
    ∀ n : ℕ, (x ^ n).orderTop = match x.orderTop with
      | ⊤ => if n = 0 then (0 : ℤ) else ⊤
      | (d : ℤ) => ((n : ℤ) * d : ℤ)
  | 0 => by cases h : x.orderTop <;> simp [HahnSeries.orderTop_one]
  | n + 1 => by
    rw [pow_succ, HahnSeries.orderTop_mul, orderTop_pow x n]
    cases h : x.orderTop with
    | top => simp
    | coe d =>
      rw [← WithTop.coe_add]
      congr 1; push_cast; ring

lemma orderTop_pow_of_eq {K : Type*} [Field K] {x : LaurentSeries K} {d : ℤ}
    (hx : x.orderTop = (d : ℤ)) (n : ℕ) :
    (x ^ n).orderTop = (((n : ℤ) * d : ℤ) : WithTop ℤ) := by
  rw [orderTop_pow, hx]

lemma orderTop_C_of_ne {K : Type*} [Field K] {c : K} (hc : c ≠ 0) :
    (HahnSeries.C c : LaurentSeries K).orderTop = ((0 : ℤ) : WithTop ℤ) := by
  rw [HahnSeries.C_apply, HahnSeries.orderTop_single hc]

lemma orderTop_C_ge_zero {K : Type*} [Field K] (c : K) :
    ((0 : ℤ) : WithTop ℤ) ≤ (HahnSeries.C c : LaurentSeries K).orderTop := by
  by_cases hc : c = 0
  · subst hc; simp [HahnSeries.orderTop_zero]
  · rw [orderTop_C_of_ne hc]

lemma orderTop_neg_eq {K : Type*} [Field K] (x : LaurentSeries K) :
    (-x).orderTop = x.orderTop := by
  have h : -x = HahnSeries.C (-1 : K) * x := by rw [map_neg, map_one, neg_one_mul]
  rw [h, HahnSeries.orderTop_mul, orderTop_C_of_ne (neg_ne_zero.mpr one_ne_zero)]
  cases x.orderTop <;> simp

lemma orderTop_sub_ge {K : Type*} [Field K] (x y : LaurentSeries K) :
    min x.orderTop y.orderTop ≤ (x - y).orderTop := by
  rw [sub_eq_add_neg, ← orderTop_neg_eq y]
  exact HahnSeries.min_orderTop_le_orderTop_add

lemma orderTop_sub_eq_left {K : Type*} [Field K] {x y : LaurentSeries K}
    (h : x.orderTop < y.orderTop) : (x - y).orderTop = x.orderTop := by
  rw [sub_eq_add_neg]
  exact HahnSeries.orderTop_add_eq_left (by rwa [orderTop_neg_eq])

lemma orderTop_div_of_eq {K : Type*} [Field K] {x y : LaurentSeries K} {dx dy : ℤ}
    (hx : x.orderTop = (dx : ℤ)) (hy : y.orderTop = (dy : ℤ)) :
    (x / y).orderTop = ((dx - dy : ℤ) : WithTop ℤ) := by
  have hy0 : y ≠ 0 := fun h => by rw [h, HahnSeries.orderTop_zero] at hy; cases hy
  have hmul : (x / y * y).orderTop = x.orderTop := by rw [div_mul_cancel₀ _ hy0]
  rw [HahnSeries.orderTop_mul, hx, hy] at hmul
  cases h : (x / y).orderTop with
  | top => rw [h, WithTop.top_add] at hmul; cases hmul
  | coe dz =>
    rw [h, ← WithTop.coe_add] at hmul
    have := WithTop.coe_injective hmul
    congr 1; omega

lemma orderTop_div_ge {K : Type*} [Field K] {x y : LaurentSeries K} {dx dy : ℤ}
    (hx : (dx : WithTop ℤ) ≤ x.orderTop) (hy : y.orderTop = (dy : ℤ)) :
    ((dx - dy : ℤ) : WithTop ℤ) ≤ (x / y).orderTop := by
  have hy0 : y ≠ 0 := fun h => by rw [h, HahnSeries.orderTop_zero] at hy; cases hy
  have hmul : (x / y * y).orderTop = x.orderTop := by rw [div_mul_cancel₀ _ hy0]
  rw [HahnSeries.orderTop_mul, hy] at hmul
  cases h : (x / y).orderTop with
  | top => exact le_top
  | coe dz =>
    rw [h, ← WithTop.coe_add] at hmul
    rw [← hmul] at hx
    exact WithTop.coe_le_coe.mpr (by have := WithTop.coe_le_coe.mp hx; omega)

lemma orderTop_mul_ge {K : Type*} [Field K] {x y : LaurentSeries K} {dx dy : ℤ}
    (hx : (dx : WithTop ℤ) ≤ x.orderTop) (hy : (dy : WithTop ℤ) ≤ y.orderTop) :
    ((dx + dy : ℤ) : WithTop ℤ) ≤ (x * y).orderTop := by
  rw [HahnSeries.orderTop_mul, WithTop.coe_add]
  exact add_le_add hx hy

lemma orderTop_add_ge {K : Type*} [Field K] {x y : LaurentSeries K} {d : ℤ}
    (hx : (d : WithTop ℤ) ≤ x.orderTop) (hy : (d : WithTop ℤ) ≤ y.orderTop) :
    (d : WithTop ℤ) ≤ (x + y).orderTop :=
  (le_min hx hy).trans HahnSeries.min_orderTop_le_orderTop_add

lemma orderTop_sub_ge_of {K : Type*} [Field K] {x y : LaurentSeries K} {d : ℤ}
    (hx : (d : WithTop ℤ) ≤ x.orderTop) (hy : (d : WithTop ℤ) ≤ y.orderTop) :
    (d : WithTop ℤ) ≤ (x - y).orderTop :=
  (le_min hx hy).trans (orderTop_sub_ge x y)

lemma orderTop_add_gt_of {K : Type*} [Field K] {x y : LaurentSeries K} {d : ℤ}
    (hx : (d : WithTop ℤ) < x.orderTop) (hy : (d : WithTop ℤ) < y.orderTop) :
    (d : WithTop ℤ) < (x + y).orderTop :=
  (lt_min hx hy).trans_le HahnSeries.min_orderTop_le_orderTop_add

lemma orderTop_sub_gt_of {K : Type*} [Field K] {x y : LaurentSeries K} {d : ℤ}
    (hx : (d : WithTop ℤ) < x.orderTop) (hy : (d : WithTop ℤ) < y.orderTop) :
    (d : WithTop ℤ) < (x - y).orderTop :=
  (lt_min hx hy).trans_le (orderTop_sub_ge x y)

/-! ### 3. The Two 2-Line `ring` Order Lemmas (`lang_laurent_orders` & `add_const_laurent_orders`) -/

/-- Exact Laurent orders of `L(P_u) = Frob(P_u) - P_u`: `X_L` has order `-2`, `Y_L` has order `-3`. -/
theorem lang_laurent_orders {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {K : Type*} [Field K] [CharP K p] [Algebra (ZMod p) K] (a b : ZMod p) :
    let aK : K := algebraMap (ZMod p) K a
    let bK : K := algebraMap (ZMod p) K b
    let X₀ : LaurentSeries K := xO aK bK
    let Y₀ : LaurentSeries K := yO aK bK
    let Xp : LaurentSeries K := X₀ ^ p
    let Yp : LaurentSeries K := Y₀ ^ p
    let lam : LaurentSeries K := (Yp + Y₀) / (Xp - X₀)
    let XL : LaurentSeries K := lam ^ 2 - Xp - X₀
    let YL : LaurentSeries K := -(lam * (XL - Xp) + Yp)
    Xp ≠ X₀ ∧ XL.orderTop = ((-2 : ℤ) : WithTop ℤ) ∧
      (YL ^ 2 = XL ^ 3 + HahnSeries.C aK * XL + HahnSeries.C bK →
        YL.orderTop = ((-3 : ℤ) : WithTop ℤ)) := by
  intro aK bK X₀ Y₀ Xp Yp lam XL YL
  have hX₀ : X₀.orderTop = ((-2 : ℤ) : WithTop ℤ) := xO_orderTop aK bK
  have hY₀ : Y₀.orderTop = ((-3 : ℤ) : WithTop ℤ) := yO_orderTop aK bK
  have hXp : Xp.orderTop = ((-(2 * (p : ℤ)) : ℤ) : WithTop ℤ) := by
    dsimp only [Xp]; rw [orderTop_pow_of_eq hX₀ p]; congr 1; ring
  have hYp : Yp.orderTop = ((-(3 * (p : ℤ)) : ℤ) : WithTop ℤ) := by
    dsimp only [Yp]; rw [orderTop_pow_of_eq hY₀ p]; congr 1; ring
  have hden : (Xp - X₀).orderTop = ((-(2 * (p : ℤ)) : ℤ) : WithTop ℤ) := by
    rw [orderTop_sub_eq_left (by rw [hXp, hX₀]; exact WithTop.coe_lt_coe.mpr (by omega)), hXp]
  have hne : Xp ≠ X₀ := fun h => by rw [h, sub_self, HahnSeries.orderTop_zero] at hden; cases hden
  have hsub_ne : Xp - X₀ ≠ 0 := sub_ne_zero.mpr hne
  have heq0 : Y₀ ^ 2 = X₀ ^ 3 + HahnSeries.C aK * X₀ + HahnSeries.C bK := yO_sq aK bK
  have heqp : Yp ^ 2 = Xp ^ 3 + HahnSeries.C aK * Xp + HahnSeries.C bK := by
    have hpow := congrArg (· ^ p) heq0
    have hCa : (HahnSeries.C aK : LaurentSeries K) ^ p = HahnSeries.C aK := by
      rw [← map_pow, show aK ^ p = aK by
        dsimp only [aK]; rw [← map_pow, ZMod.pow_card]]
    have hCb : (HahnSeries.C bK : LaurentSeries K) ^ p = HahnSeries.C bK := by
      rw [← map_pow, show bK ^ p = bK by
        dsimp only [bK]; rw [← map_pow, ZMod.pow_card]]
    have hchar : CharP (LaurentSeries K) p :=
      charP_of_injective_algebraMap (algebraMap K (LaurentSeries K)).injective p
    simp only [add_pow_char, mul_pow, ← pow_mul, hCa, hCb] at hpow
    have h2p : 2 * p = p * 2 := mul_comm 2 p
    have h3p : 3 * p = p * 3 := mul_comm 3 p
    rw [h2p, h3p, pow_mul, pow_mul] at hpow
    exact hpow
  have hid : (Xp - X₀) ^ 2 * XL =
      Xp ^ 2 * X₀ + (Xp * X₀ ^ 2 + (2 : LaurentSeries K) * Yp * Y₀ +
        HahnSeries.C aK * (Xp + X₀) + HahnSeries.C (2 * bK)) := by
    dsimp only [XL, lam]
    have h1 : (Xp - X₀) ^ 2 * (((Yp + Y₀) / (Xp - X₀)) ^ 2 - Xp - X₀) =
        (Yp + Y₀) ^ 2 - (Xp + X₀) * (Xp - X₀) ^ 2 := by
      field_simp [hsub_ne]; ring
    rw [h1]
    have h2 : HahnSeries.C (2 * bK) = (2 : LaurentSeries K) * HahnSeries.C bK := by
      rw [map_mul, map_ofNat]
    rw [h2]
    linear_combination heqp + heq0
  have ht1 : (Xp ^ 2 * X₀).orderTop = ((-(4 * (p : ℤ) + 2) : ℤ) : WithTop ℤ) := by
    rw [HahnSeries.orderTop_mul, orderTop_pow_of_eq hXp 2, hX₀, ← WithTop.coe_add]
    congr 1; ring
  have hgt_rest : ((-(4 * (p : ℤ) + 2) : ℤ) : WithTop ℤ) <
      (Xp * X₀ ^ 2 + (2 : LaurentSeries K) * Yp * Y₀ +
        HahnSeries.C aK * (Xp + X₀) + HahnSeries.C (2 * bK)).orderTop := by
    have h2_ge : ((-(4 * (p : ℤ) + 2) : ℤ) : WithTop ℤ) < (Xp * X₀ ^ 2).orderTop := by
      rw [HahnSeries.orderTop_mul, hXp, orderTop_pow_of_eq hX₀ 2, ← WithTop.coe_add]
      exact WithTop.coe_lt_coe.mpr (by omega)
    have h3_ge : ((-(4 * (p : ℤ) + 2) : ℤ) : WithTop ℤ) < ((2 : LaurentSeries K) * Yp * Y₀).orderTop := by
      rw [mul_assoc, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, hYp, hY₀]
      have h2C : ((0 : ℤ) : WithTop ℤ) ≤ (2 : LaurentSeries K).orderTop := by
        simpa [map_ofNat] using orderTop_C_ge_zero (2 : K)
      calc ((-(4 * (p : ℤ) + 2) : ℤ) : WithTop ℤ)
          < ((-(3 * (p : ℤ) + 3) : ℤ) : WithTop ℤ) := WithTop.coe_lt_coe.mpr (by omega)
        _ = ((0 : ℤ) : WithTop ℤ) + ((-(3 * (p : ℤ)) : ℤ) + (-3 : ℤ)) := by
            rw [← WithTop.coe_add, ← WithTop.coe_add]; congr 1; ring
        _ ≤ (2 : LaurentSeries K).orderTop + ((-(3 * (p : ℤ)) : ℤ) + (-3 : ℤ)) :=
            add_le_add h2C le_rfl
    have h4_ge : ((-(4 * (p : ℤ) + 2) : ℤ) : WithTop ℤ) < (HahnSeries.C aK * (Xp + X₀)).orderTop := by
      rw [HahnSeries.orderTop_mul]
      have hsum_ge : ((-(2 * (p : ℤ)) : ℤ) : WithTop ℤ) ≤ (Xp + X₀).orderTop :=
        orderTop_add_ge (by rw [hXp]) (by rw [hX₀]; exact WithTop.coe_le_coe.mpr (by omega))
      calc ((-(4 * (p : ℤ) + 2) : ℤ) : WithTop ℤ)
          < ((0 : ℤ) : WithTop ℤ) + (-(2 * (p : ℤ)) : ℤ) := by
            rw [← WithTop.coe_add]; exact WithTop.coe_lt_coe.mpr (by omega)
        _ ≤ (HahnSeries.C aK : LaurentSeries K).orderTop + (Xp + X₀).orderTop :=
            add_le_add (orderTop_C_ge_zero aK) hsum_ge
    have h5_ge : ((-(4 * (p : ℤ) + 2) : ℤ) : WithTop ℤ) < (HahnSeries.C (2 * bK) : LaurentSeries K).orderTop :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) (orderTop_C_ge_zero _)
    exact orderTop_add_gt_of (orderTop_add_gt_of (orderTop_add_gt_of h2_ge h3_ge) h4_ge) h5_ge
  have hnum : ((Xp - X₀) ^ 2 * XL).orderTop = ((-(4 * (p : ℤ) + 2) : ℤ) : WithTop ℤ) := by
    rw [hid, HahnSeries.orderTop_add_eq_left (by rwa [ht1]), ht1]
  have hXL : XL.orderTop = ((-2 : ℤ) : WithTop ℤ) := by
    have hden2 : ((Xp - X₀) ^ 2).orderTop = ((-(4 * (p : ℤ)) : ℤ) : WithTop ℤ) := by
      rw [orderTop_pow_of_eq hden 2]; congr 1; ring
    have heq : XL = ((Xp - X₀) ^ 2 * XL) / (Xp - X₀) ^ 2 := by
      rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hsub_ne)]
    rw [heq, orderTop_div_of_eq hnum hden2]; congr 1; ring
  refine ⟨hne, hXL, fun hYL_eq => ?_⟩
  have hrhs : (XL ^ 3 + HahnSeries.C aK * XL + HahnSeries.C bK).orderTop = ((-6 : ℤ) : WithTop ℤ) := by
    have h3 : (XL ^ 3).orderTop = ((-6 : ℤ) : WithTop ℤ) := by rw [orderTop_pow_of_eq hXL 3]; rfl
    have ha : ((-6 : ℤ) : WithTop ℤ) < (HahnSeries.C aK * XL).orderTop := by
      rw [HahnSeries.orderTop_mul, hXL]
      calc ((-6 : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ) + (-2 : ℤ) := by decide
        _ ≤ _ := add_le_add (orderTop_C_ge_zero aK) le_rfl
    have hb : ((-6 : ℤ) : WithTop ℤ) < (HahnSeries.C bK : LaurentSeries K).orderTop :=
      lt_of_lt_of_le (by decide) (orderTop_C_ge_zero bK)
    rw [add_assoc, HahnSeries.orderTop_add_eq_left (by rw [h3]; exact orderTop_add_gt_of ha hb), h3]
  have hsq : (YL ^ 2).orderTop = ((-6 : ℤ) : WithTop ℤ) := hYL_eq ▸ hrhs
  rw [orderTop_pow] at hsq
  cases ho : YL.orderTop with
  | top => exact absurd (by simpa [ho] using hsq : (⊤ : WithTop ℤ) = ((-6 : ℤ) : WithTop ℤ)) WithTop.top_ne_coe
  | coe d =>
    rw [ho] at hsq
    have := WithTop.coe_injective hsq
    congr 1; omega

/-- Exact Laurent orders of adding a constant affine point `S = (xS, yS)` to any point `(X₀, Y₀)`
on `y^2 = x^3 + a x + b` with `orderTop X₀ = -2`, `orderTop Y₀ = -3`. -/
theorem add_const_laurent_orders {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {a b xS yS : K} (hS_eq : yS ^ 2 = xS ^ 3 + a * xS + b)
    (hS_ns : 3 * xS ^ 2 + a ≠ 0 ∨ 2 * yS ≠ 0)
    {X₀ Y₀ : LaurentSeries K}
    (h0_eq : Y₀ ^ 2 = X₀ ^ 3 + HahnSeries.C a * X₀ + HahnSeries.C b)
    (hX₀ : X₀.orderTop = ((-2 : ℤ) : WithTop ℤ)) (hY₀ : Y₀.orderTop = ((-3 : ℤ) : WithTop ℤ)) :
    let lam : LaurentSeries K := (Y₀ - HahnSeries.C yS) / (X₀ - HahnSeries.C xS)
    let X' : LaurentSeries K := lam ^ 2 - X₀ - HahnSeries.C xS
    let Y' : LaurentSeries K := -(lam * (X' - X₀) + Y₀)
    X₀ ≠ HahnSeries.C xS ∧
      (yS ≠ 0 → (X' - HahnSeries.C xS).orderTop = ((1 : ℤ) : WithTop ℤ)) ∧
      (yS = 0 → (X' - HahnSeries.C xS).orderTop = ((2 : ℤ) : WithTop ℤ)) ∧
      (((1 : ℤ) : WithTop ℤ) ≤ (Y' - HahnSeries.C yS).orderTop) ∧
      (yS = 0 → (Y' - HahnSeries.C yS).orderTop = ((1 : ℤ) : WithTop ℤ)) := by
  intro lam X' Y'
  have hden : (X₀ - HahnSeries.C xS).orderTop = ((-2 : ℤ) : WithTop ℤ) := by
    rw [orderTop_sub_eq_left (by rw [hX₀]; exact lt_of_lt_of_le (by decide) (orderTop_C_ge_zero xS)), hX₀]
  have hne : X₀ ≠ HahnSeries.C xS := fun h => by
    rw [h, sub_self, HahnSeries.orderTop_zero] at hden; cases hden
  have hsub_ne : X₀ - HahnSeries.C xS ≠ 0 := sub_ne_zero.mpr hne
  have hSC : (HahnSeries.C yS : LaurentSeries K) ^ 2 =
      (HahnSeries.C xS) ^ 3 + HahnSeries.C a * HahnSeries.C xS + HahnSeries.C b := by
    have := congrArg (HahnSeries.C (Γ := ℤ)) hS_eq
    simpa only [map_pow, map_add, map_mul] using this
  have hidX : (X₀ - HahnSeries.C xS) ^ 2 * (X' - HahnSeries.C xS) =
      HahnSeries.C (-(2 * yS)) * Y₀ +
      HahnSeries.C (3 * xS ^ 2 + a) * X₀ +
      HahnSeries.C (a * xS + 2 * b - xS ^ 3) := by
    dsimp only [X', lam]
    have h1 : (X₀ - HahnSeries.C xS) ^ 2 *
        (((Y₀ - HahnSeries.C yS) / (X₀ - HahnSeries.C xS)) ^ 2 - X₀ - HahnSeries.C xS - HahnSeries.C xS) =
        (Y₀ - HahnSeries.C yS) ^ 2 - (X₀ + 2 * HahnSeries.C xS) * (X₀ - HahnSeries.C xS) ^ 2 := by
      field_simp [hsub_ne]; ring
    rw [h1]
    simp only [map_neg, map_add, map_sub, map_mul, map_pow, map_ofNat]
    linear_combination h0_eq + hSC
  have hidY : (X₀ - HahnSeries.C xS) ^ 3 * (Y' - HahnSeries.C yS) =
      HahnSeries.C (-(3 * xS ^ 2 + a)) * (X₀ * Y₀) +
      HahnSeries.C (6 * xS * yS) * X₀ ^ 2 +
      HahnSeries.C (xS ^ 3 - a * xS - 2 * b - 2 * yS ^ 2) * Y₀ +
      HahnSeries.C (3 * a * yS - 3 * xS ^ 2 * yS) * X₀ +
      HahnSeries.C (2 * b * yS + xS ^ 3 * yS + a * xS * yS + 2 * b * yS) := by
    have hY_rew : (X₀ - HahnSeries.C xS) ^ 3 * (Y' - HahnSeries.C yS) =
        -2 * HahnSeries.C yS * (X₀ - HahnSeries.C xS) ^ 3 -
        (Y₀ - HahnSeries.C yS) * ((X₀ - HahnSeries.C xS) ^ 2 * (X' - HahnSeries.C xS)) := by
      dsimp only [Y', lam]
      field_simp [hsub_ne]; ring
    rw [hY_rew, hidX]
    simp only [map_neg, map_add, map_sub, map_mul, map_pow, map_ofNat]
    linear_combination 2 * HahnSeries.C yS * h0_eq
  have hden2 : ((X₀ - HahnSeries.C xS) ^ 2).orderTop = ((-4 : ℤ) : WithTop ℤ) := by
    rw [orderTop_pow_of_eq hden 2]; rfl
  have hden3 : ((X₀ - HahnSeries.C xS) ^ 3).orderTop = ((-6 : ℤ) : WithTop ℤ) := by
    rw [orderTop_pow_of_eq hden 3]; rfl
  refine ⟨hne, ?_, ?_, ?_, ?_⟩
  · intro hyS
    have hterm1 : (HahnSeries.C (-(2 * yS)) * Y₀).orderTop = ((-3 : ℤ) : WithTop ℤ) := by
      rw [HahnSeries.orderTop_mul, orderTop_C_of_ne (neg_ne_zero.mpr (mul_ne_zero h2 hyS)), hY₀]; rfl
    have hrest : ((-3 : ℤ) : WithTop ℤ) <
        (HahnSeries.C (3 * xS ^ 2 + a) * X₀ + HahnSeries.C (a * xS + 2 * b - xS ^ 3)).orderTop := by
      refine orderTop_add_gt_of ?_ (lt_of_lt_of_le (by decide) (orderTop_C_ge_zero _))
      rw [HahnSeries.orderTop_mul, hX₀]
      exact lt_of_lt_of_le (by decide : ((-3 : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ) + (-2 : ℤ))
        (add_le_add (orderTop_C_ge_zero _) le_rfl)
    have hnum : ((X₀ - HahnSeries.C xS) ^ 2 * (X' - HahnSeries.C xS)).orderTop = ((-3 : ℤ) : WithTop ℤ) := by
      rw [hidX, add_assoc, HahnSeries.orderTop_add_eq_left (by rwa [hterm1]), hterm1]
    have heq : X' - HahnSeries.C xS =
        ((X₀ - HahnSeries.C xS) ^ 2 * (X' - HahnSeries.C xS)) / (X₀ - HahnSeries.C xS) ^ 2 := by
      rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hsub_ne)]
    rw [heq, orderTop_div_of_eq hnum hden2]; rfl
  · intro hyS
    have hderiv : 3 * xS ^ 2 + a ≠ 0 := hS_ns.resolve_right (by rw [hyS, mul_zero]; exact not_not.mpr rfl)
    have hidX0 : (X₀ - HahnSeries.C xS) ^ 2 * (X' - HahnSeries.C xS) =
        HahnSeries.C (3 * xS ^ 2 + a) * X₀ + HahnSeries.C (a * xS + 2 * b - xS ^ 3) := by
      rw [hidX, hyS, mul_zero, neg_zero, map_zero, zero_mul, zero_add]
    have hterm2 : (HahnSeries.C (3 * xS ^ 2 + a) * X₀).orderTop = ((-2 : ℤ) : WithTop ℤ) := by
      rw [HahnSeries.orderTop_mul, orderTop_C_of_ne hderiv, hX₀]; rfl
    have hnum : ((X₀ - HahnSeries.C xS) ^ 2 * (X' - HahnSeries.C xS)).orderTop = ((-2 : ℤ) : WithTop ℤ) := by
      rw [hidX0, HahnSeries.orderTop_add_eq_left
        (by rw [hterm2]; exact lt_of_lt_of_le (by decide) (orderTop_C_ge_zero _)), hterm2]
    have heq : X' - HahnSeries.C xS =
        ((X₀ - HahnSeries.C xS) ^ 2 * (X' - HahnSeries.C xS)) / (X₀ - HahnSeries.C xS) ^ 2 := by
      rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hsub_ne)]
    rw [heq, orderTop_div_of_eq hnum hden2]; rfl
  · have hnum_ge : ((-5 : ℤ) : WithTop ℤ) ≤
        ((X₀ - HahnSeries.C xS) ^ 3 * (Y' - HahnSeries.C yS)).orderTop := by
      rw [hidY]
      have ht1 : ((-5 : ℤ) : WithTop ℤ) ≤ (HahnSeries.C (-(3 * xS ^ 2 + a)) * (X₀ * Y₀)).orderTop := by
        have hXY : (X₀ * Y₀).orderTop = ((-5 : ℤ) : WithTop ℤ) := by rw [HahnSeries.orderTop_mul, hX₀, hY₀]; rfl
        exact orderTop_mul_ge (dx := 0) (dy := -5) (orderTop_C_ge_zero _) (by rw [hXY])
      have ht2 : ((-5 : ℤ) : WithTop ℤ) ≤ (HahnSeries.C (6 * xS * yS) * X₀ ^ 2).orderTop := by
        have hX2 : (X₀ ^ 2).orderTop = ((-4 : ℤ) : WithTop ℤ) := by rw [orderTop_pow_of_eq hX₀ 2]; rfl
        have h := orderTop_mul_ge (dx := 0) (dy := -4) (orderTop_C_ge_zero (6 * xS * yS)) (by rw [hX2])
        exact le_trans (by decide : ((-5 : ℤ) : WithTop ℤ) ≤ ((0 + -4 : ℤ) : WithTop ℤ)) h
      have ht3 : ((-5 : ℤ) : WithTop ℤ) ≤ (HahnSeries.C (xS ^ 3 - a * xS - 2 * b - 2 * yS ^ 2) * Y₀).orderTop := by
        have h := orderTop_mul_ge (dx := 0) (dy := -3) (orderTop_C_ge_zero (xS ^ 3 - a * xS - 2 * b - 2 * yS ^ 2)) (by rw [hY₀])
        exact le_trans (by decide : ((-5 : ℤ) : WithTop ℤ) ≤ ((0 + -3 : ℤ) : WithTop ℤ)) h
      have ht4 : ((-5 : ℤ) : WithTop ℤ) ≤ (HahnSeries.C (3 * a * yS - 3 * xS ^ 2 * yS) * X₀).orderTop := by
        have h := orderTop_mul_ge (dx := 0) (dy := -2) (orderTop_C_ge_zero (3 * a * yS - 3 * xS ^ 2 * yS)) (by rw [hX₀])
        exact le_trans (by decide : ((-5 : ℤ) : WithTop ℤ) ≤ ((0 + -2 : ℤ) : WithTop ℤ)) h
      have ht5 : ((-5 : ℤ) : WithTop ℤ) ≤ (HahnSeries.C (2 * b * yS + xS ^ 3 * yS + a * xS * yS + 2 * b * yS) : LaurentSeries K).orderTop :=
        le_trans (by decide) (orderTop_C_ge_zero _)
      exact orderTop_add_ge (orderTop_add_ge (orderTop_add_ge (orderTop_add_ge ht1 ht2) ht3) ht4) ht5
    have heq : Y' - HahnSeries.C yS =
        ((X₀ - HahnSeries.C xS) ^ 3 * (Y' - HahnSeries.C yS)) / (X₀ - HahnSeries.C xS) ^ 3 := by
      rw [mul_div_cancel_left₀ _ (pow_ne_zero 3 hsub_ne)]
    rw [heq]
    exact orderTop_div_ge hnum_ge hden3
  · intro hyS
    have hderiv : 3 * xS ^ 2 + a ≠ 0 := hS_ns.resolve_right (by rw [hyS, mul_zero]; exact not_not.mpr rfl)
    have hidY0 : (X₀ - HahnSeries.C xS) ^ 3 * (Y' - HahnSeries.C yS) =
        HahnSeries.C (-(3 * xS ^ 2 + a)) * (X₀ * Y₀) +
        HahnSeries.C (xS ^ 3 - a * xS - 2 * b) * Y₀ := by
      rw [hidY, hyS]
      simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero, map_zero, zero_mul]
    have ht1 : (HahnSeries.C (-(3 * xS ^ 2 + a)) * (X₀ * Y₀)).orderTop = ((-5 : ℤ) : WithTop ℤ) := by
      rw [HahnSeries.orderTop_mul, orderTop_C_of_ne (neg_ne_zero.mpr hderiv),
        HahnSeries.orderTop_mul, hX₀, hY₀]; rfl
    have ht2 : ((-5 : ℤ) : WithTop ℤ) < (HahnSeries.C (xS ^ 3 - a * xS - 2 * b) * Y₀).orderTop := by
      rw [HahnSeries.orderTop_mul, hY₀]
      exact lt_of_lt_of_le (by decide : ((-5 : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ) + (-3 : ℤ))
        (add_le_add (orderTop_C_ge_zero _) le_rfl)
    have hnum : ((X₀ - HahnSeries.C xS) ^ 3 * (Y' - HahnSeries.C yS)).orderTop = ((-5 : ℤ) : WithTop ℤ) := by
      rw [hidY0, HahnSeries.orderTop_add_eq_left (by rwa [ht1]), ht1]
    have heq : Y' - HahnSeries.C yS =
        ((X₀ - HahnSeries.C xS) ^ 3 * (Y' - HahnSeries.C yS)) / (X₀ - HahnSeries.C xS) ^ 3 := by
      rw [mul_div_cancel_left₀ _ (pow_ne_zero 3 hsub_ne)]
    rw [heq, orderTop_div_of_eq hnum hden3]; rfl


/-! ### 6C-1. Artin–Schreier Ramified `MultiPoleVal`, Galois Automorphisms, Galois Norm, & RR Sum -/

section ArtinSchreierValuation

variable {p : ℕ} [hp : Fact p.Prime]
variable {L F : Type*} [Field L] [Field F] [Algebra L F]

/-- The monic Artin–Schreier polynomial `X^p - X - C α` over `F`. -/
noncomputable def asPoly (p : ℕ) (α : F) : F[X] :=
  X ^ p - X - C α

lemma asPoly_degree_lt (α : F) :
    (X + C α : F[X]).degree < (X ^ p : F[X]).degree := by
  have hp2 : 2 ≤ p := hp.out.two_le
  rw [Polynomial.degree_X_pow]
  have h1 : (X : F[X]).degree ≤ ((1 : ℕ) : WithBot ℕ) := by rw [Polynomial.degree_X]; rfl
  have h2 : (C α : F[X]).degree ≤ ((1 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (by omega))
  exact (Polynomial.degree_add_le _ _).trans_lt
    (lt_of_le_of_lt (max_le h1 h2) (WithBot.coe_lt_coe.mpr (show 1 < p by omega)))

lemma asPoly_monic (α : F) : (asPoly p α).Monic := by
  unfold asPoly; rw [sub_sub]
  exact (Polynomial.monic_X_pow p).sub_of_left (asPoly_degree_lt (p := p) α)

lemma asPoly_natDegree (α : F) : (asPoly p α).natDegree = p := by
  unfold asPoly; rw [sub_sub]
  have hlt := asPoly_degree_lt (p := p) α
  have hnat_lt : (X + C α : F[X]).natDegree < (X ^ p : F[X]).natDegree := by
    by_cases h0 : (X + C α : F[X]) = 0
    · rw [h0, Polynomial.natDegree_zero, Polynomial.natDegree_X_pow]; exact hp.out.pos
    · exact Polynomial.natDegree_lt_natDegree h0 hlt
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hnat_lt, Polynomial.natDegree_X_pow]

abbrev ASRing (p : ℕ) (α : F) : Type _ := AdjoinRoot (asPoly p α)

/-- Power basis `{1, t, ..., t^{p-1}}` of `ASRing p α` over `F`. -/
noncomputable def asPB (α : F) : PowerBasis F (ASRing p α) :=
  AdjoinRoot.powerBasis' (asPoly_monic (p := p) α)

lemma asPB_dim (α : F) : (asPB (p := p) α).dim = p := by
  unfold asPB; rw [AdjoinRoot.powerBasis'_dim, asPoly_natDegree]

lemma asPB_gen (α : F) : (asPB (p := p) α).gen = AdjoinRoot.root (asPoly p α) := by
  unfold asPB; exact AdjoinRoot.powerBasis'_gen _

/-- Extract the `r`-th `F`-coefficient (`0 ≤ r < p`) of `x ∈ ASRing p α`. -/
noncomputable def asCoeff (α : F) (x : ASRing p α) (r : Fin p) : F :=
  (asPB (p := p) α).basis.repr x (r.cast (asPB_dim (p := p) α).symm)

lemma asCoeff_sum (α : F) (x : ASRing p α) :
    ∑ r : Fin p, AdjoinRoot.of (asPoly p α) (asCoeff (p := p) α x r) *
      (AdjoinRoot.root (asPoly p α)) ^ r.1 = x := by
  have h := (asPB (p := p) α).basis.sum_repr x
  conv_rhs => rw [← h]
  refine Fintype.sum_equiv (finCongr (asPB_dim (p := p) α).symm) _ _ fun r => ?_
  change AdjoinRoot.of (asPoly p α) ((asPB (p := p) α).basis.repr x (r.cast (asPB_dim (p := p) α).symm)) *
      (AdjoinRoot.root (asPoly p α)) ^ r.1 =
    ((asPB (p := p) α).basis.repr x (r.cast (asPB_dim (p := p) α).symm)) •
      (asPB (p := p) α).basis (r.cast (asPB_dim (p := p) α).symm)
  rw [PowerBasis.coe_basis, asPB_gen, Algebra.smul_def]
  rfl

lemma asCoeff_add (α : F) (x y : ASRing p α) (r : Fin p) :
    asCoeff (p := p) α (x + y) r = asCoeff (p := p) α x r + asCoeff (p := p) α y r := by
  unfold asCoeff; rw [map_add, Finsupp.add_apply]

lemma asCoeff_sub (α : F) (x y : ASRing p α) (r : Fin p) :
    asCoeff (p := p) α (x - y) r = asCoeff (p := p) α x r - asCoeff (p := p) α y r := by
  unfold asCoeff; rw [map_sub, Finsupp.sub_apply]

lemma asCoeff_smul_F (α : F) (u : F) (x : ASRing p α) (r : Fin p) :
    asCoeff (p := p) α (u • x) r = u * asCoeff (p := p) α x r := by
  unfold asCoeff; rw [map_smul, Finsupp.smul_apply, smul_eq_mul]

lemma asCoeff_smul_L (α : F) (c : L) (x : ASRing p α) (r : Fin p) :
    asCoeff (p := p) α (c • x) r = c • asCoeff (p := p) α x r := by
  have h : c • x = (algebraMap L F c) • x := by
    rw [← algebraMap_smul F c x]
  rw [h, asCoeff_smul_F, Algebra.smul_def]

lemma asCoeff_of_mul_root_pow (α : F) (u : F) (k : Fin p) (r : Fin p) :
    asCoeff (p := p) α (AdjoinRoot.of (asPoly p α) u * (AdjoinRoot.root (asPoly p α)) ^ k.1) r =
      if r = k then u else 0 := by
  have heq : AdjoinRoot.of (asPoly p α) u * (AdjoinRoot.root (asPoly p α)) ^ k.1 =
      u • (asPB (p := p) α).basis (k.cast (asPB_dim (p := p) α).symm) := by
    rw [PowerBasis.coe_basis, asPB_gen, Algebra.smul_def]; rfl
  rw [heq, asCoeff_smul_F]
  unfold asCoeff
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : r = k
  · subst h; simp
  · have h' : k.cast (asPB_dim (p := p) α).symm ≠ r.cast (asPB_dim (p := p) α).symm :=
      fun e => h (Fin.ext (by simpa using congrArg Fin.val e.symm))
    rw [ite_eq_right h', ite_eq_right h, mul_zero]

lemma asCoeff_of (α : F) (u : F) (r : Fin p) :
    asCoeff (p := p) α (AdjoinRoot.of (asPoly p α) u) r = if r.1 = 0 then u else 0 := by
  have h := asCoeff_of_mul_root_pow (p := p) α u ⟨0, hp.out.pos⟩ r
  simp only [pow_zero, mul_one] at h
  rw [h]
  by_cases hr : r.1 = 0
  · rw [ite_eq_left (Fin.ext hr), ite_eq_left hr]
  · rw [ite_eq_right (fun e => hr (congrArg Fin.val e)), ite_eq_right hr]

lemma asCoeff_root_pow (α : F) (k : Fin p) (r : Fin p) :
    asCoeff (p := p) α ((AdjoinRoot.root (asPoly p α)) ^ k.1) r = if r = k then 1 else 0 := by
  have h := asCoeff_of_mul_root_pow (p := p) α 1 k r
  simpa using h

lemma asCoeff_zero (α : F) (r : Fin p) : asCoeff (p := p) α 0 r = 0 := by
  unfold asCoeff; simp

lemma asCoeff_eq_zero_iff (α : F) (x : ASRing p α) :
    (∀ r : Fin p, asCoeff (p := p) α x r = 0) ↔ x = 0 := by
  constructor
  · intro h
    rw [← asCoeff_sum (p := p) α x]
    exact Finset.sum_eq_zero fun r _ => by rw [h r, map_zero, zero_mul]
  · rintro rfl r; exact asCoeff_zero α r

omit hp in
lemma root_pow_p (α : F) :
    (AdjoinRoot.root (asPoly p α)) ^ p =
      AdjoinRoot.root (asPoly p α) + AdjoinRoot.of (asPoly p α) α := by
  have h : Polynomial.eval₂ (AdjoinRoot.of (asPoly p α)) (AdjoinRoot.root (asPoly p α))
      (X ^ p - X - C α) = 0 := AdjoinRoot.eval₂_root (asPoly p α)
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C] at h
  linear_combination h

/-! ### Ramified `MultiPoleVal` on `ASRing p α` from a Laurent embedding `ι : F →ₐ[L] LaurentSeries L` -/

/-- Term valuation `p * orderTop(ι u) - m * r`. -/
noncomputable def asTermVal (ι : F →ₐ[L] LaurentSeries L) (m : ℕ) (u : F) (r : Fin p) : WithTop ℤ :=
  match (ι u).orderTop with
  | ⊤ => ⊤
  | (d : ℤ) => (((p : ℤ) * d - (m : ℤ) * (r.1 : ℤ) : ℤ) : WithTop ℤ)

/-- Total valuation on `ASRing p α`: minimum over `r : Fin p` of `p * v_F(asCoeff x r) - m * r`. -/
noncomputable def asVal (ι : F →ₐ[L] LaurentSeries L) (m : ℕ) (α : F) (x : ASRing p α) : WithTop ℤ :=
  Finset.univ.inf fun r : Fin p => asTermVal (p := p) ι m (asCoeff (p := p) α x r) r

omit hp in
lemma asTermVal_eq_top_iff (ι : F →ₐ[L] LaurentSeries L) (m : ℕ) (u : F) (r : Fin p) :
    asTermVal (p := p) ι m u r = ⊤ ↔ u = 0 := by
  unfold asTermVal
  cases ho : (ι u).orderTop with
  | top =>
    have h0 : ι u = 0 := HahnSeries.orderTop_eq_top.mp ho
    have hu0 : u = 0 := ι.injective (h0.trans (map_zero ι).symm)
    simp [hu0]
  | coe d =>
    constructor
    · intro h; exact absurd h WithTop.coe_ne_top
    · intro hu; subst hu; rw [map_zero, HahnSeries.orderTop_zero] at ho; cases ho

omit hp in
lemma asTermVal_add_ge (ι : F →ₐ[L] LaurentSeries L) (m : ℕ) (u v : F) (r : Fin p) :
    min (asTermVal (p := p) ι m u r) (asTermVal (p := p) ι m v r) ≤
      asTermVal (p := p) ι m (u + v) r := by
  have hge : min (ι u).orderTop (ι v).orderTop ≤ (ι (u + v)).orderTop := by
    rw [map_add]; exact HahnSeries.min_orderTop_le_orderTop_add
  unfold asTermVal
  cases huv : (ι (u + v)).orderTop with
  | top => exact le_top
  | coe d =>
    rw [huv] at hge
    cases hu : (ι u).orderTop with
    | top =>
      cases hv : (ι v).orderTop with
      | top => rw [hu, hv] at hge; exact absurd hge (by simp)
      | coe dv =>
        rw [hu, hv, min_eq_right le_top] at hge
        have hle := WithTop.coe_le_coe.mp hge
        rw [min_eq_right le_top]
        exact WithTop.coe_le_coe.mpr (by nlinarith)
    | coe du =>
      cases hv : (ι v).orderTop with
      | top =>
        rw [hu, hv, min_eq_left le_top] at hge
        have hle := WithTop.coe_le_coe.mp hge
        rw [min_eq_left le_top]
        exact WithTop.coe_le_coe.mpr (by nlinarith)
      | coe dv =>
        rw [hu, hv, ← WithTop.coe_min] at hge
        have hle := WithTop.coe_le_coe.mp hge
        rw [← WithTop.coe_min]
        apply WithTop.coe_le_coe.mpr
        rcases le_total du dv with h | h
        · rw [min_eq_left h] at hle
          rw [min_eq_left (by nlinarith : (p : ℤ) * du - m * r.1 ≤ (p : ℤ) * dv - m * r.1)]
          nlinarith
        · rw [min_eq_right h] at hle
          rw [min_eq_right (by nlinarith : (p : ℤ) * dv - m * r.1 ≤ (p : ℤ) * du - m * r.1)]
          nlinarith

lemma laurent_smul_eq_C_mul (c : L) (f : LaurentSeries L) :
    c • f = HahnSeries.C c * f := by
  ext n
  rw [HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

lemma algebraMap_laurent_eq_C (c : L) :
    algebraMap L (LaurentSeries L) c = HahnSeries.C c := by
  exact HahnSeries.ofPowerSeries_C c

lemma laurent_orderTop_eq_order {f : LaurentSeries L} (hf : f ≠ 0) :
    f.orderTop = (f.order : ℤ) := by
  rw [HahnSeries.orderTop_of_ne_zero hf, HahnSeries.order, dite_eq_right hf]

omit hp in
lemma asTermVal_smul (ι : F →ₐ[L] LaurentSeries L) (m : ℕ) {c : L} (hc : c ≠ 0) (u : F) (r : Fin p) :
    asTermVal (p := p) ι m (c • u) r = asTermVal (p := p) ι m u r := by
  have heq : (ι (c • u)).orderTop = (ι u).orderTop := by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, algebraMap_laurent_eq_C,
      HahnSeries.orderTop_mul, HahnSeries.C_apply, HahnSeries.orderTop_single hc]
    cases (ι u).orderTop <;> simp
  unfold asTermVal; rw [heq]

lemma asVal_le_term (ι : F →ₐ[L] LaurentSeries L) (m : ℕ) (α : F) (x : ASRing p α) (r : Fin p) :
    asVal (p := p) ι m α x ≤ asTermVal (p := p) ι m (asCoeff (p := p) α x r) r :=
  Finset.inf_le (Finset.mem_univ r)

lemma asVal_add_ge (ι : F →ₐ[L] LaurentSeries L) (m : ℕ) (α : F) (x y : ASRing p α) :
    min (asVal (p := p) ι m α x) (asVal (p := p) ι m α y) ≤ asVal (p := p) ι m α (x + y) := by
  refine Finset.le_inf fun r _ => ?_
  rw [asCoeff_add]
  exact (min_le_min (asVal_le_term ι m α x r) (asVal_le_term ι m α y r)).trans (asTermVal_add_ge ι m _ _ r)

lemma asVal_of_mul_root_pow (ι : F →ₐ[L] LaurentSeries L) (m : ℕ) (α : F) (u : F) (k : Fin p) :
    asVal (p := p) ι m α (AdjoinRoot.of (asPoly p α) u * (AdjoinRoot.root (asPoly p α)) ^ k.1) =
      asTermVal (p := p) ι m u k := by
  apply le_antisymm
  · have h := asVal_le_term (p := p) ι m α (AdjoinRoot.of (asPoly p α) u * (AdjoinRoot.root (asPoly p α)) ^ k.1) k
    rwa [asCoeff_of_mul_root_pow, ite_eq_left rfl] at h
  · refine Finset.le_inf fun r _ => ?_
    rw [asCoeff_of_mul_root_pow]
    split_ifs with h
    · subst h; exact le_rfl
    · rw [(asTermVal_eq_top_iff ι m 0 r).mpr rfl]; exact le_top

lemma asTermVal_distinct_mod_p (ι : F →ₐ[L] LaurentSeries L) {m : ℕ} (hm_ndvd : ¬ p ∣ m)
    {u v : F} {r₁ r₂ : Fin p} {d : ℤ}
    (h1 : asTermVal (p := p) ι m u r₁ = (d : ℤ))
    (h2 : asTermVal (p := p) ι m v r₂ = (d : ℤ)) :
    r₁ = r₂ ∧ (ι u).orderTop = (ι v).orderTop := by
  unfold asTermVal at h1 h2
  cases hu : (ι u).orderTop with
  | top => rw [hu] at h1; exact absurd h1 WithTop.top_ne_coe
  | coe du =>
    cases hv : (ι v).orderTop with
    | top => rw [hv] at h2; exact absurd h2 WithTop.top_ne_coe
    | coe dv =>
      rw [hu] at h1; rw [hv] at h2
      have h1' : (p : ℤ) * du - (m : ℤ) * (r₁.1 : ℤ) = d := WithTop.coe_injective h1
      have h2' : (p : ℤ) * dv - (m : ℤ) * (r₂.1 : ℤ) = d := WithTop.coe_injective h2
      have hdvd : (p : ℤ) ∣ (m : ℤ) * ((r₁.1 : ℤ) - (r₂.1 : ℤ)) :=
        ⟨du - dv, by linarith⟩
      have hcop : IsCoprime (p : ℤ) (m : ℤ) := by
        rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
        exact (hp.out.coprime_iff_not_dvd).mpr hm_ndvd
      have hdvd_r : (p : ℤ) ∣ ((r₁.1 : ℤ) - (r₂.1 : ℤ)) := hcop.dvd_of_dvd_mul_left hdvd
      rcases hdvd_r with ⟨q, hq⟩
      have hq0 : q = 0 := by
        have hr1 := r₁.2; have hr2 := r₂.2
        by_contra hqne
        rcases lt_or_gt_of_ne hqne with hlt | hgt
        · nlinarith
        · nlinarith
      have hr : r₁ = r₂ := Fin.ext (by rw [hq0, mul_zero] at hq; omega)
      subst hr
      have hduv : du = dv := by
        have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
        nlinarith
      exact ⟨rfl, by rw [hduv]⟩

lemma asVal_unique_min (ι : F →ₐ[L] LaurentSeries L) {m : ℕ} (hm_ndvd : ¬ p ∣ m)
    (α : F) {x : ASRing p α} (hx : x ≠ 0) :
    ∃ r₀ : Fin p,
      asVal (p := p) ι m α x = asTermVal (p := p) ι m (asCoeff (p := p) α x r₀) r₀ ∧
      asCoeff (p := p) α x r₀ ≠ 0 ∧
      ∀ r : Fin p, r ≠ r₀ → asVal (p := p) ι m α x < asTermVal (p := p) ι m (asCoeff (p := p) α x r) r := by
  have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp.out.pos⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, _, hr₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin p))
    (fun r => asTermVal (p := p) ι m (asCoeff (p := p) α x r) r) hne
  have hval_eq : asVal (p := p) ι m α x = asTermVal (p := p) ι m (asCoeff (p := p) α x r₀) r₀ :=
    le_antisymm (asVal_le_term ι m α x r₀) (Finset.le_inf fun r hr => hr₀_min r hr)
  have hnt : asTermVal (p := p) ι m (asCoeff (p := p) α x r₀) r₀ ≠ ⊤ := by
    intro htop
    apply hx
    rw [← asCoeff_eq_zero_iff (p := p) α x]
    intro r
    have hge := hr₀_min r (Finset.mem_univ r)
    rw [htop] at hge
    exact (asTermVal_eq_top_iff ι m _ r).mp (top_unique hge)
  have hne0 : asCoeff (p := p) α x r₀ ≠ 0 := fun h0 => hnt ((asTermVal_eq_top_iff ι m _ r₀).mpr h0)
  cases hd : asTermVal (p := p) ι m (asCoeff (p := p) α x r₀) r₀ with
  | top => exact absurd hd hnt
  | coe d =>
    refine ⟨r₀, hval_eq, hne0, fun r hne_r => ?_⟩
    rw [hval_eq]
    have hle := hr₀_min r (Finset.mem_univ r)
    refine lt_of_le_of_ne hle fun heq => hne_r ?_
    exact (asTermVal_distinct_mod_p ι hm_ndvd hd (heq.symm.trans hd)).1.symm

lemma asVal_add_eq_left (ι : F →ₐ[L] LaurentSeries L) (m : ℕ) (α : F) {x y : ASRing p α}
    (h : asVal (p := p) ι m α x < asVal (p := p) ι m α y) :
    asVal (p := p) ι m α (x + y) = asVal (p := p) ι m α x := by
  have hneg : ∀ z : ASRing p α, asVal (p := p) ι m α (-z) = asVal (p := p) ι m α z := fun z => by
    have hz : -z = (-1 : L) • z := (neg_one_smul L z).symm
    rw [hz]
    unfold asVal
    congr 1; ext r
    rw [asCoeff_smul_L, asTermVal_smul ι m (neg_ne_zero.mpr one_ne_zero)]
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    have h1 := asVal_add_ge (p := p) ι m α (x + y) (-y)
    rw [add_neg_cancel_right, hneg] at h1
    exact not_le_of_gt (lt_min hgt h) h1
  · exact (min_eq_left h.le).symm ▸ asVal_add_ge ι m α x y

/-- Complete `MultiPoleVal L (ASRing p α)` instance for ANY `α ∈ F` with `orderTop (ι α) = -m`, `0 < m`, `¬ p ∣ m`! -/
noncomputable def asMultiPoleVal (ι : F →ₐ[L] LaurentSeries L) {m : ℕ}
    (hm_pos : 0 < m) (hm_ndvd : ¬ p ∣ m)
    {α : F} (hα : (ι α).orderTop = ((-(m : ℤ) : ℤ) : WithTop ℤ)) :
    MultiPoleVal L (ASRing p α) where
  val := asVal (p := p) ι m α
  val_zero := by
    unfold asVal
    rw [Finset.inf_eq_top_iff]
    intro r _; rw [asCoeff_zero, (asTermVal_eq_top_iff ι m 0 r).mpr rfl]
  val_one := by
    have h1 : (1 : ASRing p α) = AdjoinRoot.of (asPoly p α) 1 * (AdjoinRoot.root (asPoly p α)) ^ (0 : Fin p).1 := by
      simp
    rw [h1, asVal_of_mul_root_pow]
    unfold asTermVal
    rw [map_one, HahnSeries.orderTop_one]
    simp
  val_eq_top_iff x := by
    constructor
    · intro h
      rw [← asCoeff_eq_zero_iff (p := p) α x]
      intro r
      have hge : (⊤ : WithTop ℤ) ≤ asTermVal (p := p) ι m (asCoeff (p := p) α x r) r :=
        h ▸ asVal_le_term ι m α x r
      exact (asTermVal_eq_top_iff ι m _ r).mp (top_unique hge)
    · rintro rfl
      unfold asVal
      rw [Finset.inf_eq_top_iff]
      intro r _; rw [asCoeff_zero, (asTermVal_eq_top_iff ι m 0 r).mpr rfl]
  val_add_ge := asVal_add_ge ι m α
  val_smul {c} hc x := by
    unfold asVal; congr 1; ext r
    rw [asCoeff_smul_L, asTermVal_smul ι m hc]
  val_cancel x y d hx hy := by
    have hx0 : x ≠ 0 := fun h0 => by
      subst h0
      have hz : asVal (p := p) ι m α 0 = ⊤ := by
        unfold asVal; rw [Finset.inf_eq_top_iff]; intro r _
        rw [asCoeff_zero, (asTermVal_eq_top_iff ι m 0 r).mpr rfl]
      rw [hz] at hx; exact WithTop.top_ne_coe hx
    have hy0 : y ≠ 0 := fun h0 => by
      subst h0
      have hz : asVal (p := p) ι m α 0 = ⊤ := by
        unfold asVal; rw [Finset.inf_eq_top_iff]; intro r _
        rw [asCoeff_zero, (asTermVal_eq_top_iff ι m 0 r).mpr rfl]
      rw [hz] at hy; exact WithTop.top_ne_coe hy
    obtain ⟨rx, hrx_eq, hrx_ne, hrx_min⟩ := asVal_unique_min ι hm_ndvd α hx0
    obtain ⟨ry, hry_eq, hry_ne, hry_min⟩ := asVal_unique_min ι hm_ndvd α hy0
    have hrx_d : asTermVal (p := p) ι m (asCoeff (p := p) α x rx) rx = (d : ℤ) := hrx_eq.symm.trans hx
    have hry_d : asTermVal (p := p) ι m (asCoeff (p := p) α y ry) ry = (d : ℤ) := hry_eq.symm.trans hy
    obtain ⟨hr_eq, hord_eq⟩ := asTermVal_distinct_mod_p ι hm_ndvd hrx_d hry_d
    subst hr_eq
    set fx := ι (asCoeff (p := p) α x rx)
    set fy := ι (asCoeff (p := p) α y rx)
    have hfx_ne : fx ≠ 0 := fun h => hrx_ne (ι.injective (h.trans (map_zero ι).symm))
    have hfy_ne : fy ≠ 0 := fun h => hry_ne (ι.injective (h.trans (map_zero ι).symm))
    have hfy_lc : fy.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hfy_ne
    let c : L := fx.leadingCoeff / fy.leadingCoeff
    refine ⟨c, ?_⟩
    -- Show `d < asTermVal ι m (asCoeff (x - c • y) r) r` for EVERY `r : Fin p`!
    have hall : ∀ r : Fin p, ((d : ℤ) : WithTop ℤ) < asTermVal (p := p) ι m (asCoeff (p := p) α (x - c • y) r) r := by
      intro r
      rw [asCoeff_sub, asCoeff_smul_L]
      by_cases hrr : r = rx
      · subst hrr
        -- At `r = rx`: cancel leading coefficients in `LaurentSeries L`!
        have hfx_ord : fx.orderTop = (fx.order : ℤ) := laurent_orderTop_eq_order hfx_ne
        have hfy_ord : fy.orderTop = (fy.order : ℤ) := laurent_orderTop_eq_order hfy_ne
        have hord_int : fx.order = fy.order := WithTop.coe_injective (hfx_ord.symm.trans (hord_eq.trans hfy_ord))
        have hsub_gt : (fx.order : WithTop ℤ) < (fx - c • fy).orderTop := by
          have hge_min : (fx.order : WithTop ℤ) ≤ (fx - c • fy).orderTop := by
            rw [sub_eq_add_neg]
            refine le_trans ?_ HahnSeries.min_orderTop_le_orderTop_add
            rw [le_min_iff]
            refine ⟨by rw [hfx_ord], ?_⟩
            have hneg_ord : (-(c • fy)).orderTop = (c • fy).orderTop := by
              have h1 : -(c • fy) = HahnSeries.C (-1 : L) * (c • fy) := by rw [map_neg, map_one, neg_one_mul]
              rw [h1, HahnSeries.orderTop_mul, HahnSeries.C_apply,
                HahnSeries.orderTop_single (neg_ne_zero.mpr one_ne_zero)]
              cases (c • fy).orderTop <;> simp
            rw [hneg_ord]
            by_cases hc0 : c = 0
            · rw [hc0, zero_smul, HahnSeries.orderTop_zero]; exact le_top
            · have hc_ord : (c • fy).orderTop = fy.orderTop := by
                rw [laurent_smul_eq_C_mul, HahnSeries.orderTop_mul, HahnSeries.C_apply,
                  HahnSeries.orderTop_single hc0]
                cases fy.orderTop <;> simp
              rw [hc_ord, ← hord_eq, hfx_ord]
          refine lt_of_le_of_ne hge_min fun heq => ?_
          have hne_sub : fx - c • fy ≠ 0 := fun h0 => by
            rw [h0, HahnSeries.orderTop_zero] at heq; exact WithTop.coe_ne_top heq
          have hmem := Set.IsWF.min_mem (fx - c • fy).isPWO_support.isWF
            (HahnSeries.support_nonempty_iff.mpr hne_sub)
          have hmin_eq : (fx - c • fy).isPWO_support.isWF.min (HahnSeries.support_nonempty_iff.mpr hne_sub) = fx.order := by
            have h1 := HahnSeries.orderTop_of_ne_zero hne_sub
            exact WithTop.coe_injective (h1.symm.trans heq.symm)
          have hcoeff_ne : (fx - c • fy).coeff fx.order ≠ 0 := by rwa [← hmin_eq]
          apply hcoeff_ne
          rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul,
            ← HahnSeries.leadingCoeff_eq, hord_int, ← HahnSeries.leadingCoeff_eq]
          dsimp only [c]; rw [div_mul_cancel₀ _ hfy_lc, sub_self]
        have hι_eq : ι (asCoeff (p := p) α x r - c • asCoeff (p := p) α y r) = fx - c • fy := by
          rw [map_sub, Algebra.smul_def, map_mul, AlgHom.commutes, algebraMap_laurent_eq_C,
            laurent_smul_eq_C_mul]
        unfold asTermVal at hrx_d ⊢
        rw [hι_eq]
        rw [show ι (asCoeff (p := p) α x r) = fx from rfl, hfx_ord] at hrx_d
        dsimp only at hrx_d
        have hd_eq : (p : ℤ) * fx.order - (m : ℤ) * (r.1 : ℤ) = d := WithTop.coe_injective hrx_d
        cases ho : (fx - c • fy).orderTop with
        | top => exact WithTop.coe_lt_top d
        | coe dz =>
          rw [ho] at hsub_gt
          have hlt_z : fx.order < dz := WithTop.coe_lt_coe.mp hsub_gt
          have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
          exact WithTop.coe_lt_coe.mpr (by nlinarith)
      · -- At `r ≠ rx`: BOTH terms have `asTermVal > d`!
        have hx_gt : ((d : ℤ) : WithTop ℤ) < asTermVal (p := p) ι m (asCoeff (p := p) α x r) r :=
          hx ▸ hrx_min r hrr
        have hy_gt : ((d : ℤ) : WithTop ℤ) < asTermVal (p := p) ι m (-(c • asCoeff (p := p) α y r)) r := by
          by_cases hc0 : c = 0
          · rw [hc0, zero_smul, neg_zero, (asTermVal_eq_top_iff ι m 0 r).mpr rfl]
            exact WithTop.coe_lt_top d
          · have hneg : -(c • asCoeff (p := p) α y r) = (-c) • asCoeff (p := p) α y r := by rw [neg_smul]
            rw [hneg, asTermVal_smul ι m (neg_ne_zero.mpr hc0)]
            exact hy ▸ hry_min r hrr
        rw [sub_eq_add_neg]
        exact (lt_min hx_gt hy_gt).trans_le (asTermVal_add_ge ι m _ _ r)
    -- `Finset.inf` over finite nonempty `Fin p` of terms `> d` is `> d`!
    have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp.out.pos⟩, Finset.mem_univ _⟩
    obtain ⟨r₀, _, hr₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin p))
      (fun r => asTermVal (p := p) ι m (asCoeff (p := p) α (x - c • y) r) r) hne
    have heq : asVal (p := p) ι m α (x - c • y) =
        asTermVal (p := p) ι m (asCoeff (p := p) α (x - c • y) r₀) r₀ :=
      le_antisymm (asVal_le_term ι m α _ r₀) (Finset.le_inf fun r hr => hr₀_min r hr)
    rw [heq]; exact hall r₀
  val_mul x y := by
    by_cases hx0 : x = 0
    · subst hx0
      have hz : asVal (p := p) ι m α 0 = ⊤ := by
        unfold asVal; rw [Finset.inf_eq_top_iff]; intro r _
        rw [asCoeff_zero, (asTermVal_eq_top_iff ι m 0 r).mpr rfl]
      rw [zero_mul, hz, WithTop.top_add]
    by_cases hy0 : y = 0
    · subst hy0
      have hz : asVal (p := p) ι m α 0 = ⊤ := by
        unfold asVal; rw [Finset.inf_eq_top_iff]; intro r _
        rw [asCoeff_zero, (asTermVal_eq_top_iff ι m 0 r).mpr rfl]
      rw [mul_zero, hz, WithTop.add_top]
    -- Key monomial multiplication lemma: `asVal ((u * t^i) * (v * t^j)) = asTermVal u i + asTermVal v j`!
    have hmono : ∀ (u v : F) (i j : Fin p),
        asVal (p := p) ι m α ((AdjoinRoot.of (asPoly p α) u * (AdjoinRoot.root (asPoly p α)) ^ i.1) *
            (AdjoinRoot.of (asPoly p α) v * (AdjoinRoot.root (asPoly p α)) ^ j.1)) =
          asTermVal (p := p) ι m u i + asTermVal (p := p) ι m v j := fun u v i j => by
      by_cases hu0 : u = 0
      · subst hu0
        have hz : asVal (p := p) ι m α 0 = ⊤ := by
          unfold asVal; rw [Finset.inf_eq_top_iff]; intro r _
          rw [asCoeff_zero, (asTermVal_eq_top_iff ι m 0 r).mpr rfl]
        rw [map_zero, zero_mul, zero_mul, hz, (asTermVal_eq_top_iff ι m 0 i).mpr rfl, WithTop.top_add]
      by_cases hv0 : v = 0
      · subst hv0
        have hz : asVal (p := p) ι m α 0 = ⊤ := by
          unfold asVal; rw [Finset.inf_eq_top_iff]; intro r _
          rw [asCoeff_zero, (asTermVal_eq_top_iff ι m 0 r).mpr rfl]
        rw [map_zero, zero_mul, mul_zero, hz, (asTermVal_eq_top_iff ι m 0 j).mpr rfl, WithTop.add_top]
      have hfu_ne : ι u ≠ 0 := fun h => hu0 (ι.injective (h.trans (map_zero ι).symm))
      have hfv_ne : ι v ≠ 0 := fun h => hv0 (ι.injective (h.trans (map_zero ι).symm))
      have hdu : (ι u).orderTop = ((ι u).order : ℤ) := laurent_orderTop_eq_order hfu_ne
      have hdv : (ι v).orderTop = ((ι v).order : ℤ) := laurent_orderTop_eq_order hfv_ne
      have hduv : (ι (u * v)).orderTop = (((ι u).order + (ι v).order : ℤ) : WithTop ℤ) := by
        rw [map_mul, HahnSeries.orderTop_mul, hdu, hdv, ← WithTop.coe_add]
      have hmul_rew : (AdjoinRoot.of (asPoly p α) u * (AdjoinRoot.root (asPoly p α)) ^ i.1) *
            (AdjoinRoot.of (asPoly p α) v * (AdjoinRoot.root (asPoly p α)) ^ j.1) =
          AdjoinRoot.of (asPoly p α) (u * v) * (AdjoinRoot.root (asPoly p α)) ^ (i.1 + j.1) := by
        rw [map_mul, pow_add]; ring
      rw [hmul_rew]
      by_cases hij : i.1 + j.1 < p
      · have hval := asVal_of_mul_root_pow (p := p) ι m α (u * v) ⟨i.1 + j.1, hij⟩
        rw [hval]
        unfold asTermVal
        rw [hdu, hdv, hduv]
        dsimp only
        rw [← WithTop.coe_add]
        congr 1; push_cast; ring
      · -- `p ≤ i + j < 2p - 1`: set `s = i + j - p < p - 1`, use `t^p = t + α`!
        set s := i.1 + j.1 - p
        have hs_lt : s + 1 < p := by have := i.2; have := j.2; omega
        have hij_eq : i.1 + j.1 = p + s := by omega
        have hsplit : AdjoinRoot.of (asPoly p α) (u * v) * (AdjoinRoot.root (asPoly p α)) ^ (i.1 + j.1) =
            AdjoinRoot.of (asPoly p α) (u * v * α) * (AdjoinRoot.root (asPoly p α)) ^ s +
            AdjoinRoot.of (asPoly p α) (u * v) * (AdjoinRoot.root (asPoly p α)) ^ (s + 1) := by
          rw [hij_eq, pow_add, root_pow_p, map_mul (AdjoinRoot.of (asPoly p α)) (u * v) α, pow_succ]
          ring
        rw [hsplit]
        have h1 : asVal (p := p) ι m α
            (AdjoinRoot.of (asPoly p α) (u * v * α) * (AdjoinRoot.root (asPoly p α)) ^ s) =
            asTermVal (p := p) ι m (u * v * α) ⟨s, by omega⟩ :=
          asVal_of_mul_root_pow (p := p) ι m α (u * v * α) ⟨s, by omega⟩
        have h2 : asVal (p := p) ι m α
            (AdjoinRoot.of (asPoly p α) (u * v) * (AdjoinRoot.root (asPoly p α)) ^ (s + 1)) =
            asTermVal (p := p) ι m (u * v) ⟨s + 1, hs_lt⟩ :=
          asVal_of_mul_root_pow (p := p) ι m α (u * v) ⟨s + 1, hs_lt⟩
        have hduvα : (ι (u * v * α)).orderTop = (((ι u).order + (ι v).order - (m : ℤ) : ℤ) : WithTop ℤ) := by
          rw [map_mul, HahnSeries.orderTop_mul, hduv, hα, ← WithTop.coe_add]; rfl
        have hlt : asVal (p := p) ι m α
            (AdjoinRoot.of (asPoly p α) (u * v * α) * (AdjoinRoot.root (asPoly p α)) ^ s) <
            asVal (p := p) ι m α
            (AdjoinRoot.of (asPoly p α) (u * v) * (AdjoinRoot.root (asPoly p α)) ^ (s + 1)) := by
          rw [h1, h2]
          unfold asTermVal
          rw [hduvα, hduv]
          dsimp only
          apply WithTop.coe_lt_coe.mpr
          have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
          have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm_pos
          push_cast; nlinarith
        rw [asVal_add_eq_left ι m α hlt, h1]
        unfold asTermVal
        rw [hdu, hdv, hduvα]
        dsimp only
        rw [← WithTop.coe_add]
        congr 1
        have hs_z : (s : ℤ) = (i.1 : ℤ) + (j.1 : ℤ) - (p : ℤ) := by omega
        rw [hs_z]; ring
    -- Expand `x * y = main + rest` via `asVal_unique_min`!
    obtain ⟨rx, hrx_eq, _, hrx_min⟩ := asVal_unique_min ι hm_ndvd α hx0
    obtain ⟨ry, hry_eq, _, hry_min⟩ := asVal_unique_min ι hm_ndvd α hy0
    let term : Fin p × Fin p → ASRing p α := fun ij =>
      (AdjoinRoot.of (asPoly p α) (asCoeff (p := p) α x ij.1) * (AdjoinRoot.root (asPoly p α)) ^ ij.1.1) *
      (AdjoinRoot.of (asPoly p α) (asCoeff (p := p) α y ij.2) * (AdjoinRoot.root (asPoly p α)) ^ ij.2.1)
    have hxy_eq : x * y = term (rx, ry) + ∑ ij ∈ Finset.univ.erase (rx, ry), term ij := by
      rw [Finset.add_sum_erase Finset.univ term (Finset.mem_univ (rx, ry))]
      calc x * y = (∑ i : Fin p, AdjoinRoot.of (asPoly p α) (asCoeff (p := p) α x i) *
              (AdjoinRoot.root (asPoly p α)) ^ i.1) *
            (∑ j : Fin p, AdjoinRoot.of (asPoly p α) (asCoeff (p := p) α y j) *
              (AdjoinRoot.root (asPoly p α)) ^ j.1) := by rw [asCoeff_sum, asCoeff_sum]
        _ = ∑ i : Fin p, ∑ j : Fin p, term (i, j) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ = ∑ ij : Fin p × Fin p, term ij := (Fintype.sum_prod_type term).symm
    have hmain : asVal (p := p) ι m α (term (rx, ry)) = asVal (p := p) ι m α x + asVal (p := p) ι m α y := by
      rw [hmono, ← hrx_eq, ← hry_eq]
    have hrest_gt : asVal (p := p) ι m α (term (rx, ry)) <
        asVal (p := p) ι m α (∑ ij ∈ Finset.univ.erase (rx, ry), term ij) := by
      have hsub : ∀ S : Finset (Fin p × Fin p),
          (∀ ij ∈ S, asVal (p := p) ι m α (term (rx, ry)) < asVal (p := p) ι m α (term ij)) →
          asVal (p := p) ι m α (term (rx, ry)) < asVal (p := p) ι m α (∑ ij ∈ S, term ij) := fun S hS => by
        induction S using Finset.induction with
        | empty =>
          rw [Finset.sum_empty]
          have hz : asVal (p := p) ι m α 0 = ⊤ := by
            unfold asVal; rw [Finset.inf_eq_top_iff]; intro r _
            rw [asCoeff_zero, (asTermVal_eq_top_iff ι m 0 r).mpr rfl]
          rw [hz, hmain, hrx_eq, hry_eq]
          cases h1 : asTermVal (p := p) ι m (asCoeff (p := p) α x rx) rx with
          | top =>
            exfalso
            have hx_top : asVal (p := p) ι m α x = ⊤ := hrx_eq.trans h1
            have : x = 0 := by
              rw [← asCoeff_eq_zero_iff (p := p) α x]
              intro r; exact (asTermVal_eq_top_iff ι m _ r).mp (top_unique (hx_top ▸ asVal_le_term ι m α x r))
            exact hx0 this
          | coe d1 =>
            cases h2 : asTermVal (p := p) ι m (asCoeff (p := p) α y ry) ry with
            | top =>
              exfalso
              have hy_top : asVal (p := p) ι m α y = ⊤ := hry_eq.trans h2
              have : y = 0 := by
                rw [← asCoeff_eq_zero_iff (p := p) α y]
                intro r; exact (asTermVal_eq_top_iff ι m _ r).mp (top_unique (hy_top ▸ asVal_le_term ι m α y r))
              exact hy0 this
            | coe d2 =>
              rw [← WithTop.coe_add]; exact WithTop.coe_lt_top _
        | insert a s has ih =>
          rw [Finset.sum_insert has]
          exact (lt_min (hS a (Finset.mem_insert_self a s))
            (ih fun b hb => hS b (Finset.mem_insert_of_mem hb))).trans_le (asVal_add_ge ι m α _ _)
      refine hsub _ fun ij hij => ?_
      have hne : ij ≠ (rx, ry) := Finset.ne_of_mem_erase hij
      rw [hmain, hmono]
      have hle1 : asVal (p := p) ι m α x ≤ asTermVal (p := p) ι m (asCoeff (p := p) α x ij.1) ij.1 :=
        asVal_le_term ι m α x ij.1
      have hle2 : asVal (p := p) ι m α y ≤ asTermVal (p := p) ι m (asCoeff (p := p) α y ij.2) ij.2 :=
        asVal_le_term ι m α y ij.2
      -- Both `asVal x` and `asVal y` are finite (`≠ ⊤`):
      have hx_fin : ∃ dx : ℤ, asVal (p := p) ι m α x = (dx : ℤ) := by
        cases h : asVal (p := p) ι m α x with
        | top =>
          exfalso; apply hx0; rw [← asCoeff_eq_zero_iff (p := p) α x]
          intro r; exact (asTermVal_eq_top_iff ι m _ r).mp (top_unique (h ▸ asVal_le_term ι m α x r))
        | coe dx => exact ⟨dx, rfl⟩
      have hy_fin : ∃ dy : ℤ, asVal (p := p) ι m α y = (dy : ℤ) := by
        cases h : asVal (p := p) ι m α y with
        | top =>
          exfalso; apply hy0; rw [← asCoeff_eq_zero_iff (p := p) α y]
          intro r; exact (asTermVal_eq_top_iff ι m _ r).mp (top_unique (h ▸ asVal_le_term ι m α y r))
        | coe dy => exact ⟨dy, rfl⟩
      obtain ⟨dx, hdx⟩ := hx_fin
      obtain ⟨dy, hdy⟩ := hy_fin
      by_cases h1 : ij.1 ≠ rx
      · have hlt1 := hrx_min ij.1 h1
        rw [hdx] at hlt1 ⊢; rw [hdy] at hle2 ⊢
        cases hA : asTermVal (p := p) ι m (asCoeff (p := p) α x ij.1) ij.1 with
        | top => rw [WithTop.top_add, ← WithTop.coe_add]; exact WithTop.coe_lt_top _
        | coe a =>
          cases hB : asTermVal (p := p) ι m (asCoeff (p := p) α y ij.2) ij.2 with
          | top => rw [WithTop.add_top, ← WithTop.coe_add]; exact WithTop.coe_lt_top _
          | coe b =>
            rw [hA] at hlt1; rw [hB] at hle2
            rw [← WithTop.coe_add, ← WithTop.coe_add]
            exact WithTop.coe_lt_coe.mpr (add_lt_add_of_lt_of_le (WithTop.coe_lt_coe.mp hlt1) (WithTop.coe_le_coe.mp hle2))
      · push Not at h1
        have h2 : ij.2 ≠ ry := fun e => hne (Prod.ext h1 e)
        have hlt2 := hry_min ij.2 h2
        rw [hdx] at hle1 ⊢; rw [hdy] at hlt2 ⊢
        cases hA : asTermVal (p := p) ι m (asCoeff (p := p) α x ij.1) ij.1 with
        | top => rw [WithTop.top_add, ← WithTop.coe_add]; exact WithTop.coe_lt_top _
        | coe a =>
          cases hB : asTermVal (p := p) ι m (asCoeff (p := p) α y ij.2) ij.2 with
          | top => rw [WithTop.add_top, ← WithTop.coe_add]; exact WithTop.coe_lt_top _
          | coe b =>
            rw [hA] at hle1; rw [hB] at hlt2
            rw [← WithTop.coe_add, ← WithTop.coe_add]
            exact WithTop.coe_lt_coe.mpr (add_lt_add_of_le_of_lt (WithTop.coe_le_coe.mp hle1) (WithTop.coe_lt_coe.mp hlt2))
    rw [hxy_eq, asVal_add_eq_left ι m α hrest_gt, hmain]

/-! ### Artin–Schreier Galois Automorphisms `σ_j : t ↦ t + j` and Galois Norm `N(W) ∈ F` -/

/-- Artin–Schreier Galois automorphism `t ↦ t + j` on `ASRing p α`. -/
noncomputable def asAut [CharP F p] (α : F) (j : ZMod p) : ASRing p α →+* ASRing p α :=
  AdjoinRoot.lift (AdjoinRoot.of (asPoly p α))
    (AdjoinRoot.root (asPoly p α) + (j.val : ASRing p α))
    (by
      have hchar : CharP (ASRing p α) p := by
        have h : Function.Injective (algebraMap F (ASRing p α)) := by
          intro a b hab
          have := congrArg (fun x => asCoeff (p := p) α x ⟨0, hp.out.pos⟩) hab
          simpa [asCoeff_of] using this
        exact charP_of_injective_algebraMap h p
      change Polynomial.eval₂ (AdjoinRoot.of (asPoly p α))
          (AdjoinRoot.root (asPoly p α) + (j.val : ASRing p α)) (X ^ p - X - C α) = 0
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      rw [add_pow_char, root_pow_p]
      have hjp : ((j.val : ASRing p α)) ^ p = (j.val : ASRing p α) := by
        have hnat : ∀ n : ℕ, (n : ASRing p α) ^ p = (n : ASRing p α) := fun n => by
          induction n with
          | zero => simp [zero_pow hp.out.ne_zero]
          | succ n ih => rw [Nat.cast_succ, add_pow_char, ih, one_pow]
        exact hnat j.val
      rw [hjp]; ring)

lemma asAut_of [CharP F p] (α : F) (j : ZMod p) (u : F) :
    asAut (p := p) α j (AdjoinRoot.of (asPoly p α) u) = AdjoinRoot.of (asPoly p α) u :=
  AdjoinRoot.lift_of _

lemma asAut_root [CharP F p] (α : F) (j : ZMod p) :
    asAut (p := p) α j (AdjoinRoot.root (asPoly p α)) =
      AdjoinRoot.root (asPoly p α) + (j.val : ASRing p α) :=
  AdjoinRoot.lift_root _

lemma asAut_comp [CharP F p] (α : F) (j k : ZMod p) (x : ASRing p α) :
    asAut (p := p) α j (asAut (p := p) α k x) = asAut (p := p) α (j + k) x := by
  have hchar : CharP (ASRing p α) p := by
    have h : Function.Injective (algebraMap F (ASRing p α)) := by
      intro a b hab
      have := congrArg (fun x => asCoeff (p := p) α x ⟨0, hp.out.pos⟩) hab
      simpa [asCoeff_of] using this
    exact charP_of_injective_algebraMap h p
  rw [← asCoeff_sum (p := p) α x]
  simp only [map_sum, map_mul, map_pow, map_add, map_natCast, asAut_of, asAut_root]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1; congr 1
  have hjk : ((k.val : ASRing p α) + (j.val : ASRing p α)) = ((j + k).val : ASRing p α) := by
    have h1 : (((k.val + j.val : ℕ) : ZMod p)) = ((j + k).val : ZMod p) := by
      simp [add_comm]
    have h2 := congrArg (ZMod.castHom (dvd_refl p) (ASRing p α)) h1
    simpa [map_add, map_natCast] using h2
  rw [add_assoc, add_comm (j.val : ASRing p α), hjk]

lemma asAut_zero [CharP F p] (α : F) (x : ASRing p α) : asAut (p := p) α 0 x = x := by
  rw [← asCoeff_sum (p := p) α x]
  simp only [map_sum, map_mul, map_pow, asAut_of, asAut_root, ZMod.val_zero, Nat.cast_zero, add_zero]

lemma asAut_injective [CharP F p] (α : F) (j : ZMod p) : Function.Injective (asAut (p := p) α j) := by
  intro x y h
  have h1 := congrArg (asAut (p := p) α (-j)) h
  rwa [asAut_comp, asAut_comp, neg_add_cancel, asAut_zero, asAut_zero] at h1

/-- Fixed elements of `asAut 1` lie in `F` (i.e. `AdjoinRoot.of`). -/
theorem exists_of_asAut_one_fixed [CharP F p] (α : F) {x : ASRing p α}
    (hfix : asAut (p := p) α 1 x = x) :
    ∃ u : F, x = AdjoinRoot.of (asPoly p α) u := by
  refine ⟨asCoeff (p := p) α x ⟨0, hp.out.pos⟩, ?_⟩
  by_contra hne
  have hex : ∃ r : Fin p, 1 ≤ r.1 ∧ asCoeff (p := p) α x r ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne
    conv_lhs => rw [← asCoeff_sum (p := p) α x]
    rw [Finset.sum_eq_single ⟨0, hp.out.pos⟩]
    · simp
    · intro r _ hr
      have hpos : 1 ≤ r.1 := Nat.pos_of_ne_zero (fun h0 => hr (Fin.ext h0))
      rw [hall r hpos, map_zero, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  let S : Finset (Fin p) := Finset.univ.filter fun r => 1 ≤ r.1 ∧ asCoeff (p := p) α x r ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨r, hr1, hr2⟩ := hex; exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr1, hr2⟩⟩
  obtain ⟨d, hd_S, hd_max⟩ := Finset.exists_max_image S (fun r => r.1) hS
  have hd_pos : 1 ≤ d.1 := (Finset.mem_filter.mp hd_S).2.1
  have hd_ne : asCoeff (p := p) α x d ≠ 0 := (Finset.mem_filter.mp hd_S).2.2
  have hgt_zero : ∀ r : Fin p, d.1 < r.1 → asCoeff (p := p) α x r = 0 := fun r hr => by
    by_contra hr0
    have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega, hr0⟩
    have := hd_max r hrS; omega
  let dm1 : Fin p := ⟨d.1 - 1, by have := d.2; omega⟩
  have h1val : ((1 : ZMod p).val : ASRing p α) = 1 := by
    rw [ZMod.val_one]; exact Nat.cast_one
  have hdiff0 : asCoeff (p := p) α (asAut (p := p) α 1 x - x) dm1 = 0 := by
    rw [hfix, sub_self, asCoeff_zero]
  have hdiff_eq : asAut (p := p) α 1 x - x =
      ∑ r : Fin p, AdjoinRoot.of (asPoly p α) (asCoeff (p := p) α x r) *
        ((AdjoinRoot.root (asPoly p α) + 1) ^ r.1 - (AdjoinRoot.root (asPoly p α)) ^ r.1) := by
    conv_lhs => rw [← asCoeff_sum (p := p) α x]
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, asAut_of, asAut_root, h1val]; ring
  have hbinom : ∀ r : Fin p,
      asCoeff (p := p) α (AdjoinRoot.of (asPoly p α) (asCoeff (p := p) α x r) *
        ((AdjoinRoot.root (asPoly p α) + 1) ^ r.1 - (AdjoinRoot.root (asPoly p α)) ^ r.1)) dm1 =
      if r = d then (d.1 : F) * asCoeff (p := p) α x d else 0 := fun r => by
    have hexp : (AdjoinRoot.root (asPoly p α) + 1) ^ r.1 - (AdjoinRoot.root (asPoly p α)) ^ r.1 =
        ∑ k ∈ Finset.range r.1, AdjoinRoot.of (asPoly p α) ((r.1.choose k : ℕ) : F) *
          (AdjoinRoot.root (asPoly p α)) ^ k := by
      rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_pow, mul_one,
        mul_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun k _ => by simp [map_natCast, mul_comm]
    rw [hexp, Finset.mul_sum]
    have hlin : ∀ (s : Finset ℕ) (f : ℕ → ASRing p α),
        asCoeff (p := p) α (∑ k ∈ s, f k) dm1 = ∑ k ∈ s, asCoeff (p := p) α (f k) dm1 := fun s f => by
      induction s using Finset.induction with
      | empty => simp [asCoeff_zero]
      | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, asCoeff_add, ih]
    rw [hlin]
    by_cases hrd : r = d
    · subst hrd
      rw [ite_eq_left rfl]
      rw [Finset.sum_eq_single (r.1 - 1)]
      · rw [← mul_assoc, ← map_mul, asCoeff_of_mul_root_pow (k := dm1), ite_eq_left rfl]
        have hch : r.1.choose (r.1 - 1) = r.1 := by
          have := Nat.choose_symm hd_pos
          rw [this, Nat.choose_one_right]
        rw [hch, mul_comm]
      · intro k hk hkne
        have hlt : k < p := lt_trans (Finset.mem_range.mp hk) r.2
        rw [← mul_assoc, ← map_mul, asCoeff_of_mul_root_pow (k := ⟨k, hlt⟩)]
        exact ite_eq_right (fun he => hkne (congrArg Fin.val he).symm)
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right hrd]
      by_cases hgt : d.1 < r.1
      · refine Finset.sum_eq_zero fun k _ => ?_
        rw [hgt_zero r hgt, map_zero, zero_mul, asCoeff_zero]
      · refine Finset.sum_eq_zero fun k hk => ?_
        have hkr : k < r.1 := Finset.mem_range.mp hk
        have hlt : k < p := lt_trans hkr r.2
        have hk_ne : k ≠ d.1 - 1 := by
          have : r.1 < d.1 := lt_of_le_of_ne (not_lt.mp hgt) (fun e => hrd (Fin.ext e))
          omega
        rw [← mul_assoc, ← map_mul, asCoeff_of_mul_root_pow (k := ⟨k, hlt⟩)]
        exact ite_eq_right (fun he => hk_ne (congrArg Fin.val he).symm)
  have hsum_coeff : asCoeff (p := p) α (asAut (p := p) α 1 x - x) dm1 =
      (d.1 : F) * asCoeff (p := p) α x d := by
    rw [hdiff_eq]
    have hlin : ∀ (s : Finset (Fin p)) (f : Fin p → ASRing p α),
        asCoeff (p := p) α (∑ r ∈ s, f r) dm1 = ∑ r ∈ s, asCoeff (p := p) α (f r) dm1 := fun s f => by
      induction s using Finset.induction with
      | empty => simp [asCoeff_zero]
      | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, asCoeff_add, ih]
    rw [hlin]
    simp_rw [hbinom]
    simp
  rw [hsum_coeff] at hdiff0
  have hd_cast_ne : (d.1 : F) ≠ 0 := by
    intro h0
    have hdvd : p ∣ d.1 := (CharP.cast_eq_zero_iff F p d.1).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    have := d.2; omega
  exact mul_ne_zero hd_cast_ne hd_ne hdiff0

/-- Galois norm of `x ∈ ASRing p α` lies in `F` and satisfies `AdjoinRoot.of N = ∏ j, asAut j x`. -/
theorem exists_asNorm [CharP F p] (α : F) (x : ASRing p α) :
    ∃ N : F, AdjoinRoot.of (asPoly p α) N = ∏ j : ZMod p, asAut (p := p) α j x := by
  have hfix : asAut (p := p) α 1 (∏ j : ZMod p, asAut (p := p) α j x) =
      ∏ j : ZMod p, asAut (p := p) α j x := by
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.addLeft (1 : ZMod p)) _ _ fun j => ?_
    exact asAut_comp α 1 j x
  obtain ⟨N, hN⟩ := exists_of_asAut_one_fixed α hfix
  exact ⟨N, hN.symm⟩

/-- `asAut j` preserves `asVal` (in fact `asVal (asAut j x) = asVal x`). -/
lemma asVal_asAut [CharP F p] (ι : F →ₐ[L] LaurentSeries L) {m : ℕ}
    (hm_pos : 0 < m) (hm_ndvd : ¬ p ∣ m)
    {α : F} (hα : (ι α).orderTop = ((-(m : ℤ) : ℤ) : WithTop ℤ))
    (j : ZMod p) (x : ASRing p α) :
    asVal (p := p) ι m α (asAut (p := p) α j x) = asVal (p := p) ι m α x := by
  let V := asMultiPoleVal (p := p) ι hm_pos hm_ndvd hα
  have hle : ∀ k : ZMod p, ∀ y : ASRing p α,
      V.val y ≤ V.val (asAut (p := p) α k y) := fun k y => by
    have hval_t : V.val (AdjoinRoot.root (asPoly p α)) = ((-(m : ℤ) : ℤ) : WithTop ℤ) := by
      have hp2 : 1 < p := hp.out.one_lt
      have h := asVal_of_mul_root_pow (p := p) ι m α 1 ⟨1, hp2⟩
      simp only [map_one, pow_one, one_mul] at h
      change asVal (p := p) ι m α (AdjoinRoot.root (asPoly p α)) = _
      rw [h]; unfold asTermVal; rw [map_one, HahnSeries.orderTop_one]; simp
    have hval_tj : V.val (AdjoinRoot.root (asPoly p α) + (k.val : ASRing p α)) =
        ((-(m : ℤ) : ℤ) : WithTop ℤ) := by
      have h0 : ((0 : ℤ) : WithTop ℤ) ≤ V.val (k.val : ASRing p α) := by
        have hk : (k.val : ASRing p α) = AdjoinRoot.of (asPoly p α) (k.val : F) *
            (AdjoinRoot.root (asPoly p α)) ^ (0 : Fin p).1 := by
          rw [map_natCast, Fin.val_zero, pow_zero, mul_one]
        change ((0 : ℤ) : WithTop ℤ) ≤ asVal (p := p) ι m α (k.val : ASRing p α)
        rw [hk, asVal_of_mul_root_pow]
        unfold asTermVal
        by_cases hk0 : (k.val : F) = 0
        · rw [hk0, map_zero, HahnSeries.orderTop_zero]; exact le_top
        · have hord : (ι (k.val : F)).orderTop = ((0 : ℤ) : WithTop ℤ) := by
            have h1 : ι (k.val : F) = HahnSeries.C (k.val : L) := by
              rw [map_natCast, map_natCast]
            rw [h1, HahnSeries.C_apply, HahnSeries.orderTop_single]
            intro h0; apply hk0
            have h2 := congrArg (algebraMap L F) h0
            rwa [map_natCast, map_zero] at h2
          rw [hord]; simp
      have hlt : V.val (AdjoinRoot.root (asPoly p α)) < V.val (k.val : ASRing p α) := by
        rw [hval_t]; exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) h0
      rw [← hval_t]
      exact asVal_add_eq_left ι m α hlt
    have hval_pow : ∀ r : ℕ, V.val ((AdjoinRoot.root (asPoly p α) + (k.val : ASRing p α)) ^ r) =
        ((-(m : ℤ) * (r : ℤ) : ℤ) : WithTop ℤ) := fun r => by
      induction r with
      | zero => simp [V.val_one]
      | succ r ih =>
        rw [pow_succ, V.val_mul, ih, hval_tj, ← WithTop.coe_add]
        congr 1; push_cast; ring
    have hterm_ge : ∀ r : Fin p,
        V.val y ≤ V.val (AdjoinRoot.of (asPoly p α) (asCoeff (p := p) α y r) *
          (AdjoinRoot.root (asPoly p α) + (k.val : ASRing p α)) ^ r.1) := fun r => by
      rw [V.val_mul, hval_pow]
      have hof : V.val (AdjoinRoot.of (asPoly p α) (asCoeff (p := p) α y r)) =
          asTermVal (p := p) ι m (asCoeff (p := p) α y r) ⟨0, hp.out.pos⟩ := by
        have h := asVal_of_mul_root_pow (p := p) ι m α (asCoeff (p := p) α y r) ⟨0, hp.out.pos⟩
        change asVal (p := p) ι m α _ = _
        simpa using h
      rw [hof]
      have hcomb : asTermVal (p := p) ι m (asCoeff (p := p) α y r) ⟨0, hp.out.pos⟩ +
          ((-(m : ℤ) * (r.1 : ℤ) : ℤ) : WithTop ℤ) =
          asTermVal (p := p) ι m (asCoeff (p := p) α y r) r := by
        unfold asTermVal
        cases (ι (asCoeff (p := p) α y r)).orderTop with
        | top => simp
        | coe d => rw [← WithTop.coe_add]; congr 1; ring
      rw [hcomb]
      exact asVal_le_term ι m α y r
    have hsum_ge : ∀ s : Finset (Fin p),
        V.val y ≤ V.val (∑ r ∈ s, AdjoinRoot.of (asPoly p α) (asCoeff (p := p) α y r) *
          (AdjoinRoot.root (asPoly p α) + (k.val : ASRing p α)) ^ r.1) := fun s => by
      induction s using Finset.induction with
      | empty => rw [Finset.sum_empty, V.val_zero]; exact le_top
      | insert a t hat ih =>
        rw [Finset.sum_insert hat]
        exact (le_min (hterm_ge a) ih).trans (V.val_add_ge _ _)
    have hrew : asAut (p := p) α k y = ∑ r : Fin p,
        AdjoinRoot.of (asPoly p α) (asCoeff (p := p) α y r) *
          (AdjoinRoot.root (asPoly p α) + (k.val : ASRing p α)) ^ r.1 := by
      conv_lhs => rw [← asCoeff_sum (p := p) α y]
      simp only [map_sum, map_mul, map_pow, asAut_of, asAut_root]
    rw [hrew]; exact hsum_ge Finset.univ
  apply le_antisymm
  · have h2 := hle (-j) (asAut (p := p) α j x)
    rwa [asAut_comp, neg_add_cancel, asAut_zero] at h2
  · exact hle j x

end ArtinSchreierValuation

/-! ### Exact Artin–Schreier Riemann–Roch Direct-Sum Dimension Identity -/

/-- For odd prime `p`, `¬ p ∣ m`, and `M ≥ m * (p - 1) + p`,
`∑_{r < p} ⌊(M - m * r) / p⌋ = M - (m + 1) * ((p - 1) / 2)`. -/
theorem artinSchreier_rr_dim_sum {p m M : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hm_ndvd : ¬ p ∣ m) (hM : m * (p - 1) + p ≤ M) :
    ∑ r : Fin p, (M - m * r.1) / p = M - (m + 1) * ((p - 1) / 2) := by
  have hp_pos : 0 < p := hp.out.pos
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hp_even : 2 ∣ p - 1 := by obtain ⟨k, rfl⟩ := hp_odd; exact ⟨k, by omega⟩
  have h2div : 2 * ((p - 1) / 2) = p - 1 := Nat.mul_div_cancel' hp_even
  have hm_unit : IsUnit (m : ZMod p) := by
    rw [isUnit_iff_ne_zero]
    intro h0; exact hm_ndvd ((ZMod.natCast_eq_zero_iff m p).mp h0)
  -- Bijection `r ↦ (M - m * r) mod p` on `ZMod p`!
  let e : Fin p ≃ ZMod p :=
    { toFun := fun r => (r.1 : ZMod p)
      invFun := fun z => ⟨z.val, z.val_lt⟩
      left_inv := fun r => Fin.ext (ZMod.val_natCast_of_lt r.2)
      right_inv := fun z => ZMod.natCast_zmod_val z }
  let f : ZMod p ≃ ZMod p :=
    (Equiv.mulLeft₀ (-(m : ZMod p)) (neg_ne_zero.mpr hm_unit.ne_zero)).trans (Equiv.addLeft (M : ZMod p))
  have hmod_eq : ∀ r : Fin p, (M - m * r.1) % p = (f (r.1 : ZMod p)).val := fun r => by
    have hle : m * r.1 ≤ M := by
      have hr : r.1 ≤ p - 1 := by have := r.2; omega
      have : m * r.1 ≤ m * (p - 1) := Nat.mul_le_mul_left m hr
      omega
    have hcast : ((M - m * r.1 : ℕ) : ZMod p) = f (r.1 : ZMod p) := by
      rw [Nat.cast_sub hle, Nat.cast_mul]
      change (M : ZMod p) - (m : ZMod p) * (r.1 : ZMod p) = (M : ZMod p) + (-(m : ZMod p)) * (r.1 : ZMod p)
      ring
    rw [← hcast, ZMod.val_natCast]
  have hsum_mod : ∑ r : Fin p, (M - m * r.1) % p = p * ((p - 1) / 2) := by
    have h1 : ∑ r : Fin p, (M - m * r.1) % p = ∑ z : ZMod p, z.val := by
      calc ∑ r : Fin p, (M - m * r.1) % p
          = ∑ r : Fin p, (f (r.1 : ZMod p)).val := Finset.sum_congr rfl fun r _ => hmod_eq r
        _ = ∑ z : ZMod p, (f z).val := Fintype.sum_equiv e _ _ fun _ => rfl
        _ = ∑ z : ZMod p, z.val := Fintype.sum_equiv f _ _ fun _ => rfl
    rw [h1]
    have h2 : ∑ z : ZMod p, z.val = ∑ k ∈ Finset.range p, k := by
      calc ∑ z : ZMod p, z.val
          = ∑ r : Fin p, r.1 := Fintype.sum_equiv e.symm _ _ fun _ => rfl
        _ = ∑ k ∈ Finset.range p, k := Fin.sum_univ_eq_sum_range (fun k => k) p
    rw [h2]
    have hgauss := Finset.sum_range_id_mul_two p
    nlinarith
  have hsum_r : ∑ r : Fin p, r.1 = p * ((p - 1) / 2) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k) p]
    have hgauss := Finset.sum_range_id_mul_two p
    nlinarith
  have hsum_div : p * ∑ r : Fin p, (M - m * r.1) / p + ∑ r : Fin p, (M - m * r.1) % p =
      ∑ r : Fin p, (M - m * r.1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => Nat.div_add_mod _ _
  have hsum_sub : ∑ r : Fin p, (M - m * r.1) + m * ∑ r : Fin p, r.1 = p * M := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have : ∀ r : Fin p, (M - m * r.1) + m * r.1 = M := fun r => by
      have hr : r.1 ≤ p - 1 := by have := r.2; omega
      have : m * r.1 ≤ m * (p - 1) := Nat.mul_le_mul_left m hr
      omega
    simp_rw [this]
    simp
  rw [hsum_mod] at hsum_div
  rw [hsum_r] at hsum_sub
  have hle_M : (m + 1) * ((p - 1) / 2) ≤ M := by
    have h1 : (p - 1) / 2 ≤ p - 1 := Nat.div_le_self _ _
    have h2 : m * ((p - 1) / 2) ≤ m * (p - 1) := Nat.mul_le_mul_left m h1
    rw [add_mul, one_mul]; omega
  have hmul_eq : p * ∑ r : Fin p, (M - m * r.1) / p = p * (M - (m + 1) * ((p - 1) / 2)) := by
    have : p * (M - (m + 1) * ((p - 1) / 2)) + p * ((m + 1) * ((p - 1) / 2)) = p * M := by
      rw [← mul_add, Nat.sub_add_cancel hle_M]
    nlinarith
  exact Nat.eq_of_mul_eq_mul_left hp_pos hmul_eq



/-! ### 6B-2. Local Laurent Embeddings `ιRing P`, `ιField P`, Product Formula, Divisibility, & `frobQ` Descent -/

section LocalLaurentAndProductFormula

open Polynomial

local instance instIsDomainEllipticCoordRingOne {K : Type*} [Field K] {a b : K} :
    IsDomain (EllipticCoordRing K 1 a b) :=
  EllipticCoordRing.isDomain_of_ne_zero one_ne_zero

/-- Universal `K`-algebra hom `EllipticCoordRing K 1 a b →ₐ[K] R` sending `(X, Y) ↦ (x, y)`
for any `(x, y)` on `y^2 = x^3 + a x + b` in a `K`-algebra `R`. -/
noncomputable def ellLift {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {a b : K} {x y : R}
    (hxy : y ^ 2 = x ^ 3 + algebraMap K R a * x + algebraMap K R b) :
    EllipticCoordRing K 1 a b →ₐ[K] R where
  toFun u := Polynomial.aeval x u.fst + y * Polynomial.aeval x u.snd
  map_one' := by
    change Polynomial.aeval x (1 : K[X]) + y * Polynomial.aeval x (0 : K[X]) = 1
    simp
  map_mul' u v := by
    change Polynomial.aeval x (u.fst * v.fst + EllipticCoordRing.H 1 a b * u.snd * v.snd) +
        y * Polynomial.aeval x (u.fst * v.snd + u.snd * v.fst) =
      (Polynomial.aeval x u.fst + y * Polynomial.aeval x u.snd) *
      (Polynomial.aeval x v.fst + y * Polynomial.aeval x v.snd)
    have hH : Polynomial.aeval x (EllipticCoordRing.H 1 a b) = y ^ 2 := by
      unfold EllipticCoordRing.H
      simp only [map_one, one_mul, map_add, map_mul, map_pow, aeval_X, aeval_C]
      exact hxy.symm
    simp only [map_add, map_mul, hH]; ring
  map_zero' := by
    change Polynomial.aeval x (0 : K[X]) + y * Polynomial.aeval x (0 : K[X]) = 0
    simp
  map_add' u v := by
    change Polynomial.aeval x (u.fst + v.fst) + y * Polynomial.aeval x (u.snd + v.snd) =
      (Polynomial.aeval x u.fst + y * Polynomial.aeval x u.snd) +
      (Polynomial.aeval x v.fst + y * Polynomial.aeval x v.snd)
    simp only [map_add]; ring
  commutes' r := by
    change Polynomial.aeval x (C r) + y * Polynomial.aeval x (0 : K[X]) = algebraMap K R r
    simp

lemma ellLift_X {K R : Type*} [Field K] [CommRing R] [Algebra K R] {a b : K} {x y : R}
    (hxy : y ^ 2 = x ^ 3 + algebraMap K R a * x + algebraMap K R b) :
    ellLift hxy ⟨X, 0⟩ = x := by
  change Polynomial.aeval x (X : K[X]) + y * Polynomial.aeval x (0 : K[X]) = x; simp

lemma ellLift_Y {K R : Type*} [Field K] [CommRing R] [Algebra K R] {a b : K} {x y : R}
    (hxy : y ^ 2 = x ^ 3 + algebraMap K R a * x + algebraMap K R b) :
    ellLift hxy ⟨0, 1⟩ = y := by
  change Polynomial.aeval x (0 : K[X]) + y * Polynomial.aeval x (1 : K[X]) = y; simp

/-- The universal Laurent point `P_u = (xO, yO)` on `y^2 = x^3 + a x + b` over `LaurentSeries K`. -/
lemma ptO_nonsingular {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a b : K) :
    (shortWeierstrass (HahnSeries.C a : LaurentSeries K) (HahnSeries.C b)).toAffine.Nonsingular
      (xO a b) (yO a b) := by
  rw [shortWeierstrass_nonsingular_iff]
  refine ⟨yO_sq a b, Or.inr ?_⟩
  have h2_ne : (2 : LaurentSeries K) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : LaurentSeries K => f.coeff 0) h0
    have h2' : ((2 : LaurentSeries K)).coeff 0 = (2 : K) := by
      have hC2 : (2 : LaurentSeries K) = HahnSeries.C (2 : K) := (map_ofNat (HahnSeries.C (Γ := ℤ)) 2).symm
      rw [hC2, HahnSeries.C_apply, HahnSeries.coeff_single, ite_eq_left rfl]
    rw [h2', HahnSeries.coeff_zero] at h1
    exact h2 h1
  have hy_ne : yO a b ≠ 0 := fun h0 => by
    have := yO_orderTop a b
    rw [h0, HahnSeries.orderTop_zero] at this
    exact WithTop.top_ne_coe this
  exact mul_ne_zero h2_ne hy_ne

noncomputable def ptO {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a b : K) :
    (shortWeierstrass (HahnSeries.C a : LaurentSeries K) (HahnSeries.C b)).toAffine.Point :=
  WeierstrassCurve.Affine.Point.some (xO a b) (yO a b) (ptO_nonsingular h2 a b)

/-- Local Laurent point `P_u + P` in `E(K((u)))` for any `P ∈ E(K)`. -/
noncomputable def laurentPt {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) :
    (shortWeierstrass (HahnSeries.C a : LaurentSeries K) (HahnSeries.C b)).toAffine.Point :=
  ptO h2 a b + shortWeierstrassPointMap (HahnSeries.C : K →+* LaurentSeries K) a b P

lemma laurentPt_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a b : K) :
    laurentPt h2 (0 : (shortWeierstrass a b).toAffine.Point) = ptO h2 a b := by
  unfold laurentPt; rw [map_zero, add_zero]

lemma laurentPt_some_spec {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b xS yS : K}
    (hS : (shortWeierstrass a b).toAffine.Nonsingular xS yS) :
    ∃ (X' Y' : LaurentSeries K)
      (hns' : (shortWeierstrass (HahnSeries.C a : LaurentSeries K) (HahnSeries.C b)).toAffine.Nonsingular X' Y'),
      laurentPt h2 (WeierstrassCurve.Affine.Point.some xS yS hS) =
        WeierstrassCurve.Affine.Point.some X' Y' hns' ∧
      (yS ≠ 0 → (X' - HahnSeries.C xS).orderTop = ((1 : ℤ) : WithTop ℤ)) ∧
      (yS = 0 → (X' - HahnSeries.C xS).orderTop = ((2 : ℤ) : WithTop ℤ)) ∧
      (((1 : ℤ) : WithTop ℤ) ≤ (Y' - HahnSeries.C yS).orderTop) ∧
      (yS = 0 → (Y' - HahnSeries.C yS).orderTop = ((1 : ℤ) : WithTop ℤ)) := by
  have hS_iff := (shortWeierstrass_nonsingular_iff a b xS yS).mp hS
  obtain ⟨hne, hx1, hx2, hy1, hy2⟩ := add_const_laurent_orders h2 hS_iff.1 hS_iff.2
    (yO_sq a b) (xO_orderTop a b) (yO_orderTop a b)
  have hadd : laurentPt h2 (WeierstrassCurve.Affine.Point.some xS yS hS) =
      WeierstrassCurve.Affine.Point.some (xO a b) (yO a b) (ptO_nonsingular h2 a b) +
      WeierstrassCurve.Affine.Point.some (HahnSeries.C xS) (HahnSeries.C yS)
        ((shortWeierstrass_nonsingular_map_iff (HahnSeries.C : K →+* LaurentSeries K) a b xS yS).mpr hS) := rfl
  rw [hadd, WeierstrassCurve.Affine.Point.add_of_X_ne hne]
  have hsl : (shortWeierstrass (HahnSeries.C a : LaurentSeries K) (HahnSeries.C b)).toAffine.slope
      (xO a b) (HahnSeries.C xS) (yO a b) (HahnSeries.C yS) =
      (yO a b - HahnSeries.C yS) / (xO a b - HahnSeries.C xS) := by
    unfold WeierstrassCurve.Affine.slope; rw [ite_eq_right hne]
  refine ⟨_, _, _, rfl, ?_, ?_, ?_, ?_⟩
  · simpa only [shortWeierstrass_addX, hsl] using hx1
  · simpa only [shortWeierstrass_addX, hsl] using hx2
  · simpa only [shortWeierstrass_addY, shortWeierstrass_addX, hsl] using hy1
  · simpa only [shortWeierstrass_addY, shortWeierstrass_addX, hsl] using hy2

lemma laurentPt_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) :
    laurentPt h2 P ≠ 0 := by
  cases P with
  | zero =>
    change laurentPt h2 0 ≠ 0
    rw [laurentPt_zero]; exact WeierstrassCurve.Affine.Point.some_ne_zero _
  | some xS yS hS =>
    obtain ⟨X', Y', hns', hEq, _⟩ := laurentPt_some_spec h2 hS
    rw [hEq]; exact WeierstrassCurve.Affine.Point.some_ne_zero _

/-- Coordinates `(xP, yP)` of `laurentPt h2 P`. -/
noncomputable def laurentPtX {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) : LaurentSeries K :=
  match laurentPt h2 P with
  | 0 => 0
  | WeierstrassCurve.Affine.Point.some x _ _ => x

noncomputable def laurentPtY {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) : LaurentSeries K :=
  match laurentPt h2 P with
  | 0 => 0
  | WeierstrassCurve.Affine.Point.some _ y _ => y

lemma laurentPt_eq_some {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) :
    ∃ hns : (shortWeierstrass (HahnSeries.C a : LaurentSeries K) (HahnSeries.C b)).toAffine.Nonsingular
        (laurentPtX h2 P) (laurentPtY h2 P),
      laurentPt h2 P = WeierstrassCurve.Affine.Point.some (laurentPtX h2 P) (laurentPtY h2 P) hns := by
  have hne := laurentPt_ne_zero h2 P
  unfold laurentPtX laurentPtY
  cases h : laurentPt h2 P with
  | zero => exact absurd h hne
  | some x y hns => exact ⟨hns, rfl⟩

lemma laurentPt_zero_coords {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a b : K) :
    laurentPtX h2 (0 : (shortWeierstrass a b).toAffine.Point) = xO a b ∧
    laurentPtY h2 (0 : (shortWeierstrass a b).toAffine.Point) = yO a b := by
  unfold laurentPtX laurentPtY
  rw [laurentPt_zero]; exact ⟨rfl, rfl⟩

lemma laurentPt_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) :
    (laurentPtY h2 P) ^ 2 = (laurentPtX h2 P) ^ 3 +
      algebraMap K (LaurentSeries K) a * laurentPtX h2 P + algebraMap K (LaurentSeries K) b := by
  obtain ⟨hns, _⟩ := laurentPt_eq_some h2 P
  rw [algebraMap_laurent_eq_C, algebraMap_laurent_eq_C]
  exact (shortWeierstrass_equation_iff _ _ _ _).mp hns.1

/-- Local Laurent embedding on the coordinate ring: `ιRing h2 P : EllipticCoordRing K 1 a b →ₐ[K] LaurentSeries K`. -/
noncomputable def ιRing {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) :
    EllipticCoordRing K 1 a b →ₐ[K] LaurentSeries K :=
  ellLift (laurentPt_eq h2 P)

lemma ιRing_X {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) :
    ιRing h2 P ⟨X, 0⟩ = laurentPtX h2 P :=
  ellLift_X (laurentPt_eq h2 P)

lemma ιRing_Y {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) :
    ιRing h2 P ⟨0, 1⟩ = laurentPtY h2 P :=
  ellLift_Y (laurentPt_eq h2 P)

/-- At `P = 0` (`O`), `orderTop (ιRing 0 u) = -(degInf u)` for every nonzero `u ∈ E0`! -/
lemma ιRing_zero_orderTop {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    {u : EllipticCoordRing K 1 a b} (hu : u ≠ 0) :
    (ιRing h2 (0 : (shortWeierstrass a b).toAffine.Point) u).orderTop =
      (-((EllipticCoordRing.normPoly u).natDegree : ℤ) : WithTop ℤ) := by
  have hpoly : ∀ f : K[X], f ≠ 0 →
      (Polynomial.aeval (xO a b) f).orderTop = ((-(2 * (f.natDegree : ℤ)) : ℤ) : WithTop ℤ) := by
    intro f hf
    have hX := xO_orderTop a b
    have hsum_eq : Polynomial.aeval (xO a b) f =
        HahnSeries.C f.leadingCoeff * (xO a b) ^ f.natDegree +
        ∑ k ∈ f.support.erase f.natDegree, HahnSeries.C (f.coeff k) * (xO a b) ^ k := by
      conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow f]
      rw [map_sum]
      have hmem : f.natDegree ∈ f.support := Polynomial.natDegree_mem_support_of_ne_zero hf
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      · rw [map_mul, aeval_C, algebraMap_laurent_eq_C, map_pow, aeval_X, Polynomial.leadingCoeff]
      · refine Finset.sum_congr rfl fun k _ => by
          rw [map_mul, aeval_C, algebraMap_laurent_eq_C, map_pow, aeval_X]
    have hlead : (HahnSeries.C f.leadingCoeff * (xO a b) ^ f.natDegree).orderTop =
        ((-(2 * (f.natDegree : ℤ)) : ℤ) : WithTop ℤ) := by
      rw [HahnSeries.orderTop_mul, orderTop_C_of_ne (Polynomial.leadingCoeff_ne_zero.mpr hf),
        orderTop_pow_of_eq hX, ← WithTop.coe_add]
      congr 1; ring
    have hrest : ∀ S : Finset ℕ, (∀ k ∈ S, k < f.natDegree) →
        ((-(2 * (f.natDegree : ℤ)) : ℤ) : WithTop ℤ) <
          (∑ k ∈ S, HahnSeries.C (f.coeff k) * (xO a b) ^ k).orderTop := fun S hS => by
      induction S using Finset.induction with
      | empty => rw [Finset.sum_empty, HahnSeries.orderTop_zero]; exact WithTop.coe_lt_top _
      | insert k t hkt ih =>
        rw [Finset.sum_insert hkt]
        refine orderTop_add_gt_of ?_ (ih fun j hj => hS j (Finset.mem_insert_of_mem hj))
        have hk := hS k (Finset.mem_insert_self k t)
        rw [HahnSeries.orderTop_mul, orderTop_pow_of_eq hX]
        calc ((-(2 * (f.natDegree : ℤ)) : ℤ) : WithTop ℤ)
            < ((0 : ℤ) : WithTop ℤ) + ((k : ℤ) * (-2 : ℤ) : ℤ) := by
              rw [← WithTop.coe_add]; exact WithTop.coe_lt_coe.mpr (by omega)
          _ ≤ (HahnSeries.C (f.coeff k) : LaurentSeries K).orderTop + _ :=
              add_le_add (orderTop_C_ge_zero _) le_rfl
    have hlt_rest : (HahnSeries.C f.leadingCoeff * (xO a b) ^ f.natDegree).orderTop <
        (∑ k ∈ f.support.erase f.natDegree, HahnSeries.C (f.coeff k) * (xO a b) ^ k).orderTop := by
      rw [hlead]
      refine hrest _ fun k hk => ?_
      have hle := Polynomial.le_natDegree_of_mem_supp k (Finset.mem_of_mem_erase hk)
      exact lt_of_le_of_ne hle (Finset.ne_of_mem_erase hk)
    rw [hsum_eq, HahnSeries.orderTop_add_eq_left hlt_rest, hlead]
  have hval : ιRing h2 (0 : (shortWeierstrass a b).toAffine.Point) u =
      Polynomial.aeval (xO a b) u.fst + yO a b * Polynomial.aeval (xO a b) u.snd := by
    unfold ιRing ellLift
    change Polynomial.aeval (laurentPtX h2 0) u.fst + laurentPtY h2 0 * Polynomial.aeval (laurentPtX h2 0) u.snd = _
    rw [(laurentPt_zero_coords h2 a b).1, (laurentPt_zero_coords h2 a b).2]
  rw [hval]
  have hN_ne : EllipticCoordRing.normPoly u ≠ 0 :=
    mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero u).mp hu
  have hdeg := EllipticCoordRing.normPoly_degree_eq_max one_ne_zero u
  rw [Polynomial.degree_eq_natDegree hN_ne] at hdeg
  by_cases hf : u.fst = 0
  · by_cases hg : u.snd = 0
    · exfalso; exact hu (EllipticCoordRing.ext hf hg)
    · rw [hf, map_zero, zero_add, HahnSeries.orderTop_mul, yO_orderTop, hpoly u.snd hg, ← WithTop.coe_add]
      simp only [hf, hg, ↓reduceIte, bot_le, max_eq_right] at hdeg
      have hnd : (EllipticCoordRing.normPoly u).natDegree = 2 * u.snd.natDegree + 3 :=
        WithBot.coe_injective hdeg
      rw [hnd]; congr 1; push_cast; ring
  · by_cases hg : u.snd = 0
    · rw [hg, map_zero, mul_zero, add_zero, hpoly u.fst hf]
      simp only [hf, hg, ↓reduceIte, bot_le, max_eq_left] at hdeg
      have hnd : (EllipticCoordRing.normPoly u).natDegree = 2 * u.fst.natDegree :=
        WithBot.coe_injective hdeg
      rw [hnd]; push_cast; rfl
    · have hf_ord := hpoly u.fst hf
      have hg_ord : (yO a b * Polynomial.aeval (xO a b) u.snd).orderTop =
          ((-(2 * (u.snd.natDegree : ℤ) + 3) : ℤ) : WithTop ℤ) := by
        rw [HahnSeries.orderTop_mul, yO_orderTop, hpoly u.snd hg, ← WithTop.coe_add]
        congr 1; ring
      simp only [hf, hg, ↓reduceIte] at hdeg
      rcases lt_or_gt_of_ne (by omega : 2 * u.fst.natDegree ≠ 2 * u.snd.natDegree + 3) with hlt | hgt
      · have hnd : (EllipticCoordRing.normPoly u).natDegree = 2 * u.snd.natDegree + 3 :=
          WithBot.coe_injective (hdeg.trans (max_eq_right (WithBot.coe_le_coe.mpr hlt.le)))
        have hlt_ord : (yO a b * Polynomial.aeval (xO a b) u.snd).orderTop <
            (Polynomial.aeval (xO a b) u.fst).orderTop := by
          rw [hf_ord, hg_ord]; exact WithTop.coe_lt_coe.mpr (by omega)
        rw [add_comm, HahnSeries.orderTop_add_eq_left hlt_ord, hg_ord, hnd]
        push_cast; rfl
      · have hnd : (EllipticCoordRing.normPoly u).natDegree = 2 * u.fst.natDegree :=
          WithBot.coe_injective (hdeg.trans (max_eq_left (WithBot.coe_le_coe.mpr hgt.le)))
        have hlt_ord : (Polynomial.aeval (xO a b) u.fst).orderTop <
            (yO a b * Polynomial.aeval (xO a b) u.snd).orderTop := by
          rw [hf_ord, hg_ord]; exact WithTop.coe_lt_coe.mpr (by omega)
        rw [HahnSeries.orderTop_add_eq_left hlt_ord, hf_ord, hnd]
        push_cast; rfl

/-- `ιRing h2 P` is ALWAYS injective (for both `P = 0` and affine `P = (xS, yS)`). -/
lemma ιRing_injective {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) :
    Function.Injective (ιRing h2 P) := by
  rw [injective_iff_map_eq_zero]
  intro u hu0
  by_contra hu
  cases P with
  | zero =>
    change ιRing h2 0 u = 0 at hu0
    have hord := ιRing_zero_orderTop h2 hu
    rw [hu0, HahnSeries.orderTop_zero] at hord
    exact WithTop.top_ne_coe hord
  | some xS yS hS =>
    obtain ⟨X', Y', hns', hEq, hx1, hx2, _, _⟩ := laurentPt_some_spec h2 hS
    have hX' : laurentPtX h2 (WeierstrassCurve.Affine.Point.some xS yS hS) = X' := by
      unfold laurentPtX; rw [hEq]
    have hY' : laurentPtY h2 (WeierstrassCurve.Affine.Point.some xS yS hS) = Y' := by
      unfold laurentPtY; rw [hEq]
    have hnorm0 : Polynomial.aeval X' (EllipticCoordRing.normPoly u) = 0 := by
      have hH : Polynomial.aeval X' (EllipticCoordRing.H 1 a b) = Y' ^ 2 := by
        unfold EllipticCoordRing.H
        simp only [map_one, one_mul, map_add, map_mul, map_pow, aeval_X, aeval_C, algebraMap_laurent_eq_C]
        exact ((shortWeierstrass_equation_iff _ _ _ _).mp hns'.1).symm
      have h1 : Polynomial.aeval X' u.fst + Y' * Polynomial.aeval X' u.snd = 0 := by
        simpa [ιRing, ellLift, hX', hY'] using hu0
      unfold EllipticCoordRing.normPoly
      simp only [map_sub, map_pow, map_mul, hH]
      linear_combination (Polynomial.aeval X' u.fst - Y' * Polynomial.aeval X' u.snd) * h1
    have hN_ne : EllipticCoordRing.normPoly u ≠ 0 :=
      mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero u).mp hu
    let M : K[X] := (EllipticCoordRing.normPoly u).comp (X + C xS)
    have hM_ne : M ≠ 0 := by
      intro h0
      apply hN_ne
      have hcomp := congrArg (fun q : K[X] => q.comp (X - C xS)) h0
      rw [Polynomial.zero_comp, Polynomial.comp_assoc] at hcomp
      have hid : (X + C xS).comp (X - C xS) = X := by simp
      rw [hid, Polynomial.comp_X] at hcomp
      exact hcomp
    have hM_eval : Polynomial.aeval (X' - HahnSeries.C xS) M = 0 := by
      dsimp only [M]
      rw [Polynomial.aeval_comp, map_add, aeval_X, aeval_C, algebraMap_laurent_eq_C, sub_add_cancel]
      exact hnorm0
    have he_pos : ∃ e : ℤ, 0 < e ∧ (X' - HahnSeries.C xS).orderTop = ((e : ℤ) : WithTop ℤ) := by
      by_cases hy : yS = 0
      · exact ⟨2, by decide, hx2 hy⟩
      · exact ⟨1, by decide, hx1 hy⟩
    obtain ⟨e, he_pos, he_ord⟩ := he_pos
    have hsupp_ne : M.support.Nonempty := Polynomial.support_nonempty.mpr hM_ne
    obtain ⟨k₀, hk₀_supp, hk₀_min⟩ := Finset.exists_min_image M.support id hsupp_ne
    have hsum_eq : Polynomial.aeval (X' - HahnSeries.C xS) M =
        HahnSeries.C (M.coeff k₀) * (X' - HahnSeries.C xS) ^ k₀ +
        ∑ k ∈ M.support.erase k₀, HahnSeries.C (M.coeff k) * (X' - HahnSeries.C xS) ^ k := by
      conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow M]
      rw [map_sum, ← Finset.add_sum_erase _ _ hk₀_supp]
      congr 1
      · rw [map_mul, aeval_C, algebraMap_laurent_eq_C, map_pow, aeval_X]
      · refine Finset.sum_congr rfl fun k _ => by
          rw [map_mul, aeval_C, algebraMap_laurent_eq_C, map_pow, aeval_X]
    have hlead : (HahnSeries.C (M.coeff k₀) * (X' - HahnSeries.C xS) ^ k₀).orderTop =
        (((k₀ : ℤ) * e : ℤ) : WithTop ℤ) := by
      rw [HahnSeries.orderTop_mul, orderTop_C_of_ne (Polynomial.mem_support_iff.mp hk₀_supp),
        orderTop_pow_of_eq he_ord, ← WithTop.coe_add, zero_add]
    have hrest : ∀ S : Finset ℕ, (∀ k ∈ S, k₀ < k) →
        (((k₀ : ℤ) * e : ℤ) : WithTop ℤ) <
          (∑ k ∈ S, HahnSeries.C (M.coeff k) * (X' - HahnSeries.C xS) ^ k).orderTop := fun S hS => by
      induction S using Finset.induction with
      | empty => rw [Finset.sum_empty, HahnSeries.orderTop_zero]; exact WithTop.coe_lt_top _
      | insert k t hkt ih =>
        rw [Finset.sum_insert hkt]
        refine orderTop_add_gt_of ?_ (ih fun j hj => hS j (Finset.mem_insert_of_mem hj))
        have hk := hS k (Finset.mem_insert_self k t)
        rw [HahnSeries.orderTop_mul, orderTop_pow_of_eq he_ord]
        calc (((k₀ : ℤ) * e : ℤ) : WithTop ℤ)
            < ((0 : ℤ) : WithTop ℤ) + ((k : ℤ) * e : ℤ) := by
              rw [← WithTop.coe_add, zero_add]; exact WithTop.coe_lt_coe.mpr (by nlinarith)
          _ ≤ (HahnSeries.C (M.coeff k) : LaurentSeries K).orderTop + _ :=
              add_le_add (orderTop_C_ge_zero _) le_rfl
    have hlt_rest : (HahnSeries.C (M.coeff k₀) * (X' - HahnSeries.C xS) ^ k₀).orderTop <
        (∑ k ∈ M.support.erase k₀, HahnSeries.C (M.coeff k) * (X' - HahnSeries.C xS) ^ k).orderTop := by
      rw [hlead]
      refine hrest _ fun k hk =>
        lt_of_le_of_ne (hk₀_min k (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk).symm
    have hord_eq : (Polynomial.aeval (X' - HahnSeries.C xS) M).orderTop = (((k₀ : ℤ) * e : ℤ) : WithTop ℤ) := by
      rw [hsum_eq, HahnSeries.orderTop_add_eq_left hlt_rest, hlead]
    rw [hM_eval, HahnSeries.orderTop_zero] at hord_eq
    exact WithTop.top_ne_coe hord_eq

/-- Local Laurent embedding on the function field `FractionRing (EllipticCoordRing K 1 a b)`. -/
noncomputable def ιField {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) :
    FractionRing (EllipticCoordRing K 1 a b) →ₐ[K] LaurentSeries K :=
  IsFractionRing.liftAlgHom (ιRing_injective h2 P)

lemma ιField_algebraMap {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) (u : EllipticCoordRing K 1 a b) :
    ιField h2 P (algebraMap (EllipticCoordRing K 1 a b) _ u) = ιRing h2 P u := by
  simp [ιField, IsFractionRing.liftAlgHom]

/-- At any affine point `P = (xS, yS)`, `ιRing h2 P u` has `orderTop ≥ 0` and `coeff 0 = u(P)`. -/
lemma ιRing_affine_orderTop_and_coeff_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {a b xS yS : K} (hS : (shortWeierstrass a b).toAffine.Nonsingular xS yS)
    (u : EllipticCoordRing K 1 a b) :
    ((0 : ℤ) : WithTop ℤ) ≤ (ιRing h2 (WeierstrassCurve.Affine.Point.some xS yS hS) u).orderTop ∧
    (ιRing h2 (WeierstrassCurve.Affine.Point.some xS yS hS) u).coeff 0 =
      u.fst.eval xS + yS * u.snd.eval xS := by
  obtain ⟨X', Y', hns', hEq, hx1, hx2, hy1, _⟩ := laurentPt_some_spec h2 hS
  have hX' : laurentPtX h2 (WeierstrassCurve.Affine.Point.some xS yS hS) = X' := by
    unfold laurentPtX; rw [hEq]
  have hY' : laurentPtY h2 (WeierstrassCurve.Affine.Point.some xS yS hS) = Y' := by
    unfold laurentPtY; rw [hEq]
  have hdx : ((1 : ℤ) : WithTop ℤ) ≤ (X' - HahnSeries.C xS).orderTop := by
    by_cases hy : yS = 0
    · rw [hx2 hy]; decide
    · rw [hx1 hy]
  have hX_ge : ((0 : ℤ) : WithTop ℤ) ≤ X'.orderTop := by
    have h1 : X' = HahnSeries.C xS + (X' - HahnSeries.C xS) := by ring
    rw [h1]
    exact orderTop_add_ge (orderTop_C_ge_zero xS) (le_trans (by decide) hdx)
  have hY_ge : ((0 : ℤ) : WithTop ℤ) ≤ Y'.orderTop := by
    have h1 : Y' = HahnSeries.C yS + (Y' - HahnSeries.C yS) := by ring
    rw [h1]
    exact orderTop_add_ge (orderTop_C_ge_zero yS) (le_trans (by decide) hy1)
  have hX_c0 : X'.coeff 0 = xS := by
    have h1 : X' = HahnSeries.C xS + (X' - HahnSeries.C xS) := by ring
    have h0 : (X' - HahnSeries.C xS).coeff 0 = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by decide : ((0 : ℤ) : WithTop ℤ) < (1 : ℤ)) hdx)
    rw [h1, HahnSeries.coeff_add, h0, add_zero, HahnSeries.C_apply, HahnSeries.coeff_single, ite_eq_left rfl]
  have hY_c0 : Y'.coeff 0 = yS := by
    have h1 : Y' = HahnSeries.C yS + (Y' - HahnSeries.C yS) := by ring
    have h0 : (Y' - HahnSeries.C yS).coeff 0 = 0 :=
      HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by decide : ((0 : ℤ) : WithTop ℤ) < (1 : ℤ)) hy1)
    rw [h1, HahnSeries.coeff_add, h0, add_zero, HahnSeries.C_apply, HahnSeries.coeff_single, ite_eq_left rfl]
  have hmul_c0 : ∀ f g : LaurentSeries K,
      ((0 : ℤ) : WithTop ℤ) ≤ f.orderTop → ((0 : ℤ) : WithTop ℤ) ≤ g.orderTop →
      (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := fun f g hf hg => by
    rw [HahnSeries.coeff_mul]
    by_cases h00 : (0 : ℤ) ∈ f.support ∧ (0 : ℤ) ∈ g.support
    · rw [Finset.sum_eq_single ((0 : ℤ), (0 : ℤ))]
      · intro pq hpq hne
        have hmem := Finset.mem_antidiagonal.mp hpq
        have hsum : pq.1 + pq.2 = 0 := hmem.2.2
        have h1 : 0 ≤ pq.1 := by
          by_contra hlt
          exact hmem.1 (HahnSeries.coeff_eq_zero_of_lt_orderTop
            (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (not_le.mp hlt)) hf))
        have h2 : 0 ≤ pq.2 := by
          by_contra hlt
          exact hmem.2.1 (HahnSeries.coeff_eq_zero_of_lt_orderTop
            (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (not_le.mp hlt)) hg))
        exact absurd (Prod.ext (by omega) (by omega)) hne
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr ⟨h00.1, h00.2, by omega⟩) hnot
    · have hprod0 : f.coeff 0 * g.coeff 0 = 0 := by
        by_cases hf0 : f.coeff 0 = 0
        · rw [hf0, zero_mul]
        · have hg0 : g.coeff 0 = 0 := by
            by_contra hg0; exact h00 ⟨hf0, hg0⟩
          rw [hg0, mul_zero]
      rw [hprod0]
      refine Finset.sum_eq_zero fun pq hpq => ?_
      have hmem := Finset.mem_antidiagonal.mp hpq
      have h1 : 0 ≤ pq.1 := by
        by_contra hlt
        exact hmem.1 (HahnSeries.coeff_eq_zero_of_lt_orderTop
          (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (not_le.mp hlt)) hf))
      have h2 : 0 ≤ pq.2 := by
        by_contra hlt
        exact hmem.2.1 (HahnSeries.coeff_eq_zero_of_lt_orderTop
          (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (not_le.mp hlt)) hg))
      have hpq0 : pq.1 = 0 ∧ pq.2 = 0 := by omega
      rw [hpq0.1, hpq0.2] at hmem
      exact absurd ⟨hmem.1, hmem.2.1⟩ h00
  have haeval : ∀ f : K[X],
      ((0 : ℤ) : WithTop ℤ) ≤ (Polynomial.aeval X' f).orderTop ∧
      (Polynomial.aeval X' f).coeff 0 = f.eval xS := fun f => by
    induction f using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add, Polynomial.eval_add, HahnSeries.coeff_add]
      exact ⟨orderTop_add_ge ihp.1 ihq.1, by rw [ihp.2, ihq.2]⟩
    | monomial n c =>
      rw [Polynomial.aeval_monomial, algebraMap_laurent_eq_C, Polynomial.eval_monomial]
      have hpow : ∀ k : ℕ, ((0 : ℤ) : WithTop ℤ) ≤ (X' ^ k).orderTop ∧ (X' ^ k).coeff 0 = xS ^ k := fun k => by
        induction k with
        | zero =>
          refine ⟨by simp [HahnSeries.orderTop_one], ?_⟩
          rw [pow_zero, pow_zero, HahnSeries.coeff_one, ite_eq_left rfl]
        | succ k ih =>
          rw [pow_succ, pow_succ]
          refine ⟨by simpa using orderTop_mul_ge ih.1 hX_ge, ?_⟩
          rw [hmul_c0 _ _ ih.1 hX_ge, ih.2, hX_c0]
      refine ⟨by simpa using orderTop_mul_ge (orderTop_C_ge_zero c) (hpow n).1, ?_⟩
      rw [hmul_c0 _ _ (orderTop_C_ge_zero c) (hpow n).1, (hpow n).2,
        HahnSeries.C_apply, HahnSeries.coeff_single, ite_eq_left rfl]
  have hu_eq : ιRing h2 (WeierstrassCurve.Affine.Point.some xS yS hS) u =
      Polynomial.aeval X' u.fst + Y' * Polynomial.aeval X' u.snd := by
    change Polynomial.aeval (laurentPtX h2 _) u.fst + laurentPtY h2 _ * Polynomial.aeval (laurentPtX h2 _) u.snd = _
    rw [hX', hY']
  rw [hu_eq]
  have hf := haeval u.fst
  have hg := haeval u.snd
  have hYg_ge : ((0 : ℤ) : WithTop ℤ) ≤ (Y' * Polynomial.aeval X' u.snd).orderTop := by
    simpa using orderTop_mul_ge hY_ge hg.1
  refine ⟨orderTop_add_ge hf.1 hYg_ge, ?_⟩
  rw [HahnSeries.coeff_add, hmul_c0 Y' _ hY_ge hg.1, hf.2, hY_c0, hg.2]

/-- Exact local valuation of ideals `divIdeal D` via `ιRing`:
every `u ∈ divIdeal D` has `orderTop (ιRing P u) ≥ D.count P`, and some `u ∈ divIdeal D` realizes `=`. -/
lemma ιRing_divIdeal_val {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    (D : Multiset (AffPt a b)) (P : AffPt a b) :
    (∀ u : EllipticCoordRing K 1 a b,
      EllipticCoordRing.toCoordRing a b u ∈ AffPt.divIdeal D →
      ((D.count P : ℤ) : WithTop ℤ) ≤ (ιRing h2 P.1 u).orderTop) ∧
    (∃ u : EllipticCoordRing K 1 a b,
      EllipticCoordRing.toCoordRing a b u ∈ AffPt.divIdeal D ∧
      (ιRing h2 P.1 u).orderTop = ((D.count P : ℤ) : WithTop ℤ)) := by
  have hP_some : P.1 = WeierstrassCurve.Affine.Point.some P.x P.y P.ns := AffPt.pt_eq_some P
  have hge0 : ∀ u : EllipticCoordRing K 1 a b, ((0 : ℤ) : WithTop ℤ) ≤ (ιRing h2 P.1 u).orderTop := fun u => by
    rw [hP_some]; exact (ιRing_affine_orderTop_and_coeff_zero h2 P.ns u).1
  have hpt_lb : ∀ Q : AffPt a b, ∀ u : EllipticCoordRing K 1 a b,
      EllipticCoordRing.toCoordRing a b u ∈ AffPt.ptIdeal Q →
      (((if Q = P then 1 else 0 : ℕ) : ℤ) : WithTop ℤ) ≤ (ιRing h2 P.1 u).orderTop := by
    intro Q u hu
    by_cases hQP : Q = P
    · subst hQP
      rw [ite_eq_left rfl, Nat.cast_one]
      have hev0 : u.fst.eval Q.x + Q.y * u.snd.eval Q.x = 0 :=
        (EllipticCoordRing.toCoordRing_mem_XYIdeal_iff Q.ns.1 u).mp hu
      have h0 := ιRing_affine_orderTop_and_coeff_zero h2 Q.ns u
      rw [hP_some]
      refine orderTop_ge_of_coeff_zero_lt fun m hm => ?_
      by_cases hm0 : m = 0
      · subst hm0; exact h0.2.trans hev0
      · exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) h0.1)
    · rw [ite_eq_right hQP, Nat.cast_zero]; exact hge0 u
  have hpt_ex : ∀ Q : AffPt a b, ∃ u : EllipticCoordRing K 1 a b,
      EllipticCoordRing.toCoordRing a b u ∈ AffPt.ptIdeal Q ∧
      (ιRing h2 P.1 u).orderTop = (((if Q = P then 1 else 0 : ℕ) : ℤ) : WithTop ℤ) := by
    intro Q
    by_cases hQP : Q = P
    · subst hQP
      rw [ite_eq_left rfl, Nat.cast_one]
      obtain ⟨X', Y', hns', hEq, hx1, _, _, hy2⟩ := laurentPt_some_spec h2 Q.ns
      have hX' : laurentPtX h2 Q.1 = X' := by unfold laurentPtX; rw [hP_some, hEq]
      have hY' : laurentPtY h2 Q.1 = Y' := by unfold laurentPtY; rw [hP_some, hEq]
      by_cases hy0 : Q.y = 0
      · refine ⟨⟨0, 1⟩, ?_, ?_⟩
        · unfold AffPt.ptIdeal; rw [EllipticCoordRing.toCoordRing_mem_XYIdeal_iff Q.ns.1]; simp [hy0]
        · rw [ιRing_Y, hY']
          have h := hy2 hy0
          rwa [hy0, map_zero, sub_zero] at h
      · refine ⟨⟨X - C Q.x, 0⟩, ?_, ?_⟩
        · unfold AffPt.ptIdeal; rw [EllipticCoordRing.toCoordRing_mem_XYIdeal_iff Q.ns.1]; simp
        · have hrew : (⟨X - C Q.x, 0⟩ : EllipticCoordRing K 1 a b) =
              ⟨X, 0⟩ - algebraMap K _ Q.x := by
            apply EllipticCoordRing.ext
            · change X - C Q.x = X - C Q.x; rfl
            · change (0 : K[X]) = 0 - 0; simp
          rw [hrew, map_sub, ιRing_X, AlgHom.commutes, algebraMap_laurent_eq_C, hX']
          exact hx1 hy0
    · rw [ite_eq_right hQP, Nat.cast_zero]
      by_cases hx : Q.x ≠ P.x
      · refine ⟨⟨X - C Q.x, 0⟩, ?_, ?_⟩
        · unfold AffPt.ptIdeal; rw [EllipticCoordRing.toCoordRing_mem_XYIdeal_iff Q.ns.1]; simp
        · rw [hP_some]
          have h0 := ιRing_affine_orderTop_and_coeff_zero h2 P.ns ⟨X - C Q.x, 0⟩
          refine le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero ?_) h0.1
          rw [h0.2]; simp [sub_ne_zero.mpr hx.symm]
      · push Not at hx
        have hy : Q.y ≠ P.y := fun hy => hQP (Subtype.ext (by rw [AffPt.pt_eq_some Q, AffPt.pt_eq_some P]; congr 1))
        refine ⟨⟨-C Q.y, 1⟩, ?_, ?_⟩
        · unfold AffPt.ptIdeal; rw [EllipticCoordRing.toCoordRing_mem_XYIdeal_iff Q.ns.1]; simp
        · rw [hP_some]
          have h0 := ιRing_affine_orderTop_and_coeff_zero h2 P.ns ⟨-C Q.y, 1⟩
          refine le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero ?_) h0.1
          rw [h0.2]; simp only [eval_neg, eval_C, eval_one, mul_one]
          intro h0'; exact hy (by linear_combination -h0')
  induction D using Multiset.induction with
  | empty =>
    refine ⟨fun u _ => by simpa using hge0 u, ⟨1, by simp [AffPt.divIdeal_zero], by simp [HahnSeries.orderTop_one]⟩⟩
  | cons Q S ih =>
    have hcnt : (Q ::ₘ S).count P = (if Q = P then 1 else 0) + S.count P := by
      rw [Multiset.count_cons]
      by_cases h : Q = P
      · subst h; simp [add_comm]
      · have h' : P ≠ Q := Ne.symm h
        simp [h, h']
    refine ⟨fun u hu => ?_, ?_⟩
    · rw [AffPt.divIdeal_cons] at hu
      -- Induct over `Submodule.mul_induction_on` via `toCoordRing.symm`!
      have hind : ∀ z ∈ AffPt.ptIdeal Q * AffPt.divIdeal S,
          (((Q ::ₘ S).count P : ℤ) : WithTop ℤ) ≤
            (ιRing h2 P.1 ((EllipticCoordRing.toCoordRing a b).symm z)).orderTop := fun z hz => by
        refine Submodule.mul_induction_on hz (fun x hx y hy => ?_) (fun z₁ z₂ h₁ h₂ => ?_)
        · rw [map_mul, map_mul, HahnSeries.orderTop_mul]
          have h1 := hpt_lb Q ((EllipticCoordRing.toCoordRing a b).symm x) (by simpa using hx)
          have h2' := ih.1 ((EllipticCoordRing.toCoordRing a b).symm y) (by simpa using hy)
          rw [hcnt, Nat.cast_add, WithTop.coe_add]
          exact add_le_add h1 h2'
        · rw [map_add, map_add]
          exact orderTop_add_ge h₁ h₂
      simpa using hind (EllipticCoordRing.toCoordRing a b u) hu
    · obtain ⟨u₁, hu₁_mem, hu₁_ord⟩ := hpt_ex Q
      obtain ⟨u₂, hu₂_mem, hu₂_ord⟩ := ih.2
      refine ⟨u₁ * u₂, ?_, ?_⟩
      · rw [AffPt.divIdeal_cons, map_mul]
        exact Ideal.mul_mem_mul hu₁_mem hu₂_mem
      · rw [map_mul, HahnSeries.orderTop_mul, hu₁_ord, hu₂_ord, ← WithTop.coe_add, hcnt, Nat.cast_add]

/-- Exact affine valuation of any nonzero `g ∈ E0` with `span {g} = divIdeal D`:
`orderTop (ιRing P g) = D.count P`! -/
lemma ιRing_orderTop_eq_count {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {a b : K}
    {g : EllipticCoordRing K 1 a b} {D : Multiset (AffPt a b)}
    (hsp : Ideal.span ({EllipticCoordRing.toCoordRing a b g} : Set _) = AffPt.divIdeal D)
    (P : AffPt a b) :
    (ιRing h2 P.1 g).orderTop = ((D.count P : ℤ) : WithTop ℤ) := by
  obtain ⟨hlb, u, hu_mem, hu_ord⟩ := ιRing_divIdeal_val h2 D P
  apply le_antisymm
  · rw [← hsp, Ideal.mem_span_singleton] at hu_mem
    rcases hu_mem with ⟨r, hr⟩
    set r' := (EllipticCoordRing.toCoordRing a b).symm r
    have hu_eq : u = g * r' := (EllipticCoordRing.toCoordRing a b).injective (by simp [r', hr])
    rw [hu_eq, map_mul, HahnSeries.orderTop_mul] at hu_ord
    have hr_ge : ((0 : ℤ) : WithTop ℤ) ≤ (ιRing h2 P.1 r').orderTop := by
      rw [AffPt.pt_eq_some P]; exact (ιRing_affine_orderTop_and_coeff_zero h2 P.ns r').1
    rw [← hu_ord]
    calc (ιRing h2 P.1 g).orderTop = (ιRing h2 P.1 g).orderTop + ((0 : ℤ) : WithTop ℤ) := by
            cases (ιRing h2 P.1 g).orderTop <;> simp
      _ ≤ (ιRing h2 P.1 g).orderTop + (ιRing h2 P.1 r').orderTop := add_le_add le_rfl hr_ge
  · exact hlb g (hsp ▸ Ideal.subset_span (Set.mem_singleton _))

/-- `[BREAKTHROUGH]` **EXACT PRODUCT FORMULA ON SMOOTH ELLIPTIC CURVES OVER ALGEBRAICALLY CLOSED `L`:**
For any nonzero `z ∈ FractionRing (EllipticCoordRing L 1 a b)`, `∑_{P ∈ E(L)} v_P(z) = 0`,
immediately giving BOTH the multi-pole valuation upper bound AND the Bézout zero count! -/
theorem product_formula_elliptic {L : Type*} [Field L] [IsAlgClosed L] (h2 : (2 : L) ≠ 0)
    {a b : L} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    {z : FractionRing (EllipticCoordRing L 1 a b)} (hz : z ≠ 0) :
    ∃ S₀ : Finset (AffPt a b),
      (∀ P : AffPt a b, P ∉ S₀ → (ιField h2 P.1 z).order = 0) ∧
      ∀ S : Finset (AffPt a b), S₀ ⊆ S →
        (ιField h2 0 z).order + ∑ P ∈ S, (ιField h2 P.1 z).order = 0 := by
  obtain ⟨⟨A, ⟨B, hB_mem⟩⟩, hz_eq⟩ := IsLocalization.surj (nonZeroDivisors (EllipticCoordRing L 1 a b)) z
  have hB : B ≠ 0 := nonZeroDivisors.ne_zero hB_mem
  have hA : A ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hz_eq
    have hB_ne : algebraMap (EllipticCoordRing L 1 a b) (FractionRing (EllipticCoordRing L 1 a b)) B ≠ 0 :=
      fun h => hB (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
    exact hz ((mul_eq_zero.mp hz_eq).resolve_right hB_ne)
  obtain ⟨DA, hDA_sp, hDA_deg, _⟩ := AffPt.exists_divIdeal_eq_span h2 hΔ A hA
  obtain ⟨DB, hDB_sp, hDB_deg, _⟩ := AffPt.exists_divIdeal_eq_span h2 hΔ B hB
  have hord_z : ∀ P : (shortWeierstrass a b).toAffine.Point,
      (ιField h2 P z).order = (ιRing h2 P A).order - (ιRing h2 P B).order := fun P => by
    have hmul := congrArg (ιField h2 P) hz_eq
    rw [map_mul, ιField_algebraMap, ιField_algebraMap] at hmul
    have hzP : ιField h2 P z ≠ 0 := fun h => hz ((ιField h2 P).injective (h.trans (map_zero _).symm))
    have hAP : ιRing h2 P A ≠ 0 := fun h => hA (ιRing_injective h2 P (h.trans (map_zero _).symm))
    have hBP : ιRing h2 P B ≠ 0 := fun h => hB (ιRing_injective h2 P (h.trans (map_zero _).symm))
    have htop := congrArg HahnSeries.orderTop hmul
    rw [HahnSeries.orderTop_mul, laurent_orderTop_eq_order hzP, laurent_orderTop_eq_order hBP,
      laurent_orderTop_eq_order hAP, ← WithTop.coe_add] at htop
    have := WithTop.coe_injective htop; omega
  have hord_aff : ∀ P : AffPt a b,
      (ιField h2 P.1 z).order = (DA.count P : ℤ) - (DB.count P : ℤ) := fun P => by
    rw [hord_z P.1]
    have hAP : ιRing h2 P.1 A ≠ 0 := fun h => hA (ιRing_injective h2 P.1 (h.trans (map_zero _).symm))
    have hBP : ιRing h2 P.1 B ≠ 0 := fun h => hB (ιRing_injective h2 P.1 (h.trans (map_zero _).symm))
    have h1 := (laurent_orderTop_eq_order hAP).symm.trans (ιRing_orderTop_eq_count h2 hDA_sp P)
    have h2' := (laurent_orderTop_eq_order hBP).symm.trans (ιRing_orderTop_eq_count h2 hDB_sp P)
    rw [WithTop.coe_injective h1, WithTop.coe_injective h2']
  have hord_O : (ιField h2 0 z).order = (DB.card : ℤ) - (DA.card : ℤ) := by
    rw [hord_z 0]
    have hA0 : ιRing h2 0 A ≠ 0 := fun h => hA (ιRing_injective h2 0 (h.trans (map_zero _).symm))
    have hB0 : ιRing h2 0 B ≠ 0 := fun h => hB (ιRing_injective h2 0 (h.trans (map_zero _).symm))
    have hNA : (EllipticCoordRing.normPoly A).natDegree = DA.card := by
      have hne := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero A).mp hA
      rw [Polynomial.degree_eq_natDegree hne] at hDA_deg; exact WithBot.coe_injective hDA_deg
    have hNB : (EllipticCoordRing.normPoly B).natDegree = DB.card := by
      have hne := mt (EllipticCoordRing.normPoly_eq_zero_iff one_ne_zero B).mp hB
      rw [Polynomial.degree_eq_natDegree hne] at hDB_deg; exact WithBot.coe_injective hDB_deg
    have h1 := (laurent_orderTop_eq_order hA0).symm.trans (ιRing_zero_orderTop h2 hA)
    have h2' := (laurent_orderTop_eq_order hB0).symm.trans (ιRing_zero_orderTop h2 hB)
    rw [WithTop.coe_injective h1, WithTop.coe_injective h2', hNA, hNB]; ring
  refine ⟨DA.toFinset ∪ DB.toFinset, ?_, ?_⟩
  · intro P hP
    rw [hord_aff P]
    have hA0 : DA.count P = 0 := Multiset.count_eq_zero.mpr fun h =>
      hP (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr h))
    have hB0 : DB.count P = 0 := Multiset.count_eq_zero.mpr fun h =>
      hP (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr h))
    simp [hA0, hB0]
  · intro S hS
    have hsum_A : ∑ P ∈ S, (DA.count P : ℤ) = (DA.card : ℤ) := by
      have hsub : DA.toFinset ⊆ S := (Finset.subset_union_left).trans hS
      rw [← Finset.sum_subset hsub (fun P _ hP => by
        simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hP)])]
      exact_mod_cast Multiset.toFinset_sum_count_eq DA
    have hsum_B : ∑ P ∈ S, (DB.count P : ℤ) = (DB.card : ℤ) := by
      have hsub : DB.toFinset ⊆ S := (Finset.subset_union_right).trans hS
      rw [← Finset.sum_subset hsub (fun P _ hP => by
        simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hP)])]
      exact_mod_cast Multiset.toFinset_sum_count_eq DB
    rw [hord_O]
    have hrew : ∑ P ∈ S, (ιField h2 P.1 z).order = ∑ P ∈ S, ((DA.count P : ℤ) - (DB.count P : ℤ)) :=
      Finset.sum_congr rfl fun P _ => hord_aff P
    rw [hrew, Finset.sum_sub_distrib, hsum_A, hsum_B]; ring

/-- Dual corollary of `product_formula_elliptic`:
if `z ≠ 0` has poles ONLY in `S_poles` of order `≤ M` (i.e. `v_P(z) ≥ -M` on `S_poles`, `v_P(z) ≥ 0` outside),
then (1) at every `P₁ ∈ S_poles`, `v_{P₁}(z) ≤ (|S_poles| - 1) * M`, and
(2) for any finite set `T` of affine points disjoint from `S_poles`, `∑_{Q ∈ T} v_Q(z) ≤ |S_poles| * M`! -/
theorem product_formula_le_zero {L : Type*} [Field L] [IsAlgClosed L] (h2 : (2 : L) ≠ 0)
    {a b : L} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    {z : FractionRing (EllipticCoordRing L 1 a b)} (hz : z ≠ 0)
    (S_poles : Finset (shortWeierstrass a b).toAffine.Point) (M : ℤ)
    (hpoles : ∀ P ∈ S_poles, ((-M : ℤ) : WithTop ℤ) ≤ (ιField h2 P z).orderTop)
    (hreg : ∀ P ∉ S_poles, ((0 : ℤ) : WithTop ℤ) ≤ (ιField h2 P z).orderTop) :
    (∀ P₁ ∈ S_poles, (ιField h2 P₁ z).orderTop ≤ ((((S_poles.card - 1 : ℕ) : ℤ) * M : ℤ) : WithTop ℤ)) ∧
    (∀ T : Finset (AffPt a b), (∀ Q ∈ T, Q.1 ∉ S_poles) →
      ∑ Q ∈ T, (ιField h2 Q.1 z).order ≤ (S_poles.card : ℤ) * M) := by
  obtain ⟨S₀, hS₀_zero, hS₀_sum⟩ := product_formula_elliptic h2 hΔ hz
  have hord_pole : ∀ P ∈ S_poles, -M ≤ (ιField h2 P z).order := fun P hP => by
    have hne : ιField h2 P z ≠ 0 := fun h => hz ((ιField h2 P).injective (h.trans (map_zero _).symm))
    have h := hpoles P hP
    rw [laurent_orderTop_eq_order hne] at h
    exact WithTop.coe_le_coe.mp h
  have hord_reg : ∀ P ∉ S_poles, 0 ≤ (ιField h2 P z).order := fun P hP => by
    have hne : ιField h2 P z ≠ 0 := fun h => hz ((ιField h2 P).injective (h.trans (map_zero _).symm))
    have h := hreg P hP
    rw [laurent_orderTop_eq_order hne] at h
    exact WithTop.coe_le_coe.mp h
  -- Convert `S_poles` into affine part `S_poles_aff` + optional `0`!
  let S_poles_aff : Finset (AffPt a b) :=
    (S_poles.erase 0).attach.image fun P => ⟨P.1, Finset.ne_of_mem_erase P.2⟩
  have hmem_aff : ∀ Q : AffPt a b, Q ∈ S_poles_aff ↔ Q.1 ∈ S_poles := fun Q => by
    simp only [S_poles_aff, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨x, hx, hEq⟩; rw [← congrArg Subtype.val hEq]; exact Finset.mem_of_mem_erase hx
    · intro hQ; exact ⟨Q.1, Finset.mem_erase.mpr ⟨Q.2, hQ⟩, Subtype.ext rfl⟩
  have hsum_le : ∀ S : Finset (AffPt a b), S₀ ∪ S_poles_aff ⊆ S →
      ∑ P ∈ S_poles, (ιField h2 P z).order +
        ∑ Q ∈ S \ S_poles_aff, (ιField h2 Q.1 z).order ≤ 0 := fun S hS => by
    have htot := hS₀_sum S (Finset.subset_union_left.trans hS)
    have hsp_sub : S_poles_aff ⊆ S := Finset.subset_union_right.trans hS
    rw [← Finset.sum_sdiff hsp_sub] at htot
    have haff_sum : ∑ Q ∈ S_poles_aff, (ιField h2 Q.1 z).order =
        ∑ P ∈ S_poles.erase 0, (ιField h2 P z).order := by
      refine Finset.sum_bij (fun Q _ => Q.1) ?_ ?_ ?_ ?_
      · intro Q hQ; exact Finset.mem_erase.mpr ⟨Q.2, (hmem_aff Q).mp hQ⟩
      · intro Q₁ _ Q₂ _ h; exact Subtype.ext h
      · intro P hP; exact ⟨⟨P, Finset.ne_of_mem_erase hP⟩, (hmem_aff _).mpr (Finset.mem_of_mem_erase hP), rfl⟩
      · intro _ _; rfl
    by_cases h0 : (0 : (shortWeierstrass a b).toAffine.Point) ∈ S_poles
    · rw [← Finset.add_sum_erase S_poles _ h0, ← haff_sum]; linarith
    · have h0_ge : 0 ≤ (ιField h2 0 z).order := hord_reg 0 h0
      rw [Finset.erase_eq_of_notMem h0] at haff_sum; linarith
  refine ⟨fun P₁ hP₁ => ?_, fun T hT => ?_⟩
  · have hne1 : ιField h2 P₁ z ≠ 0 := fun h => hz ((ιField h2 P₁).injective (h.trans (map_zero _).symm))
    rw [laurent_orderTop_eq_order hne1]
    apply WithTop.coe_le_coe.mpr
    have h1 := hsum_le (S₀ ∪ S_poles_aff) le_rfl
    have hreg_sum : 0 ≤ ∑ Q ∈ (S₀ ∪ S_poles_aff) \ S_poles_aff, (ιField h2 Q.1 z).order :=
      Finset.sum_nonneg fun Q hQ => hord_reg Q.1 (mt (hmem_aff Q).mpr (Finset.mem_sdiff.mp hQ).2)
    have hpoles_le : ∑ P ∈ S_poles, (ιField h2 P z).order ≤ 0 := by linarith
    rw [← Finset.add_sum_erase S_poles _ hP₁] at hpoles_le
    have her_ge : -(((S_poles.card - 1 : ℕ) : ℤ) * M) ≤
        ∑ P ∈ S_poles.erase P₁, (ιField h2 P z).order := by
      calc -(((S_poles.card - 1 : ℕ) : ℤ) * M)
          = ∑ _P ∈ S_poles.erase P₁, (-M) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem hP₁, nsmul_eq_mul]; ring
        _ ≤ ∑ P ∈ S_poles.erase P₁, (ιField h2 P z).order :=
              Finset.sum_le_sum fun P hP => hord_pole P (Finset.mem_of_mem_erase hP)
    linarith
  · let S := S₀ ∪ S_poles_aff ∪ T
    have h1 := hsum_le S Finset.subset_union_left
    have hT_sub : T ⊆ S \ S_poles_aff := fun Q hQ =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hQ, mt (hmem_aff Q).mp (hT Q hQ)⟩
    have hT_le : ∑ Q ∈ T, (ιField h2 Q.1 z).order ≤
        ∑ Q ∈ S \ S_poles_aff, (ιField h2 Q.1 z).order :=
      Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun Q hQ _ =>
        hord_reg Q.1 (mt (hmem_aff Q).mpr (Finset.mem_sdiff.mp hQ).2)
    have hpoles_ge : -((S_poles.card : ℤ) * M) ≤ ∑ P ∈ S_poles, (ιField h2 P z).order := by
      calc -((S_poles.card : ℤ) * M) = ∑ _P ∈ S_poles, (-M) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ P ∈ S_poles, (ιField h2 P z).order := Finset.sum_le_sum hord_pole
    linarith

/-- Divisibility in `EllipticCoordRing L 1 a b` from affine valuations over algebraically closed `L`. -/
lemma dvd_of_forall_orderTop_le {L : Type*} [Field L] [IsAlgClosed L] (h2 : (2 : L) ≠ 0)
    {a b : L} (hΔ : (shortWeierstrass a b).Δ ≠ 0)
    {A B : EllipticCoordRing L 1 a b} (hB : B ≠ 0)
    (hle : ∀ P : AffPt a b, (ιRing h2 P.1 B).orderTop ≤ (ιRing h2 P.1 A).orderTop) :
    B ∣ A := by
  by_cases hA : A = 0
  · subst hA; exact dvd_zero B
  obtain ⟨DA, hDA_sp, _, _⟩ := AffPt.exists_divIdeal_eq_span h2 hΔ A hA
  obtain ⟨DB, hDB_sp, _, _⟩ := AffPt.exists_divIdeal_eq_span h2 hΔ B hB
  have hD_le : DB ≤ DA := by
    rw [Multiset.le_iff_count]
    intro P
    have h := hle P
    rw [ιRing_orderTop_eq_count h2 hDA_sp P, ιRing_orderTop_eq_count h2 hDB_sp P] at h
    exact Int.ofNat_le.mp (WithTop.coe_le_coe.mp h)
  obtain ⟨D', hD'⟩ := Multiset.le_iff_exists_add.mp hD_le
  have hid_le : AffPt.divIdeal DA ≤ AffPt.divIdeal DB := by
    rw [hD']
    unfold AffPt.divIdeal
    rw [Multiset.map_add, Multiset.prod_add]
    exact Ideal.mul_le_left (I := AffPt.divIdeal DB) (J := AffPt.divIdeal D')
  have hmem : EllipticCoordRing.toCoordRing a b A ∈
      Ideal.span ({EllipticCoordRing.toCoordRing a b B} : Set _) := by
    rw [hDB_sp]
    exact hid_le (hDA_sp ▸ Ideal.subset_span (Set.mem_singleton _))
  rw [Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨r, hr⟩
  refine ⟨(EllipticCoordRing.toCoordRing a b).symm r, ?_⟩
  apply (EllipticCoordRing.toCoordRing a b).injective
  rw [map_mul (EllipticCoordRing.toCoordRing a b), AlgEquiv.apply_symm_apply]
  exact hr

/-- Existence of a `K`-linear functional `ℓ : L →ₗ[K] K` sending any nonzero `c ∈ L` to `1`. -/
lemma exists_linear_retract {K L : Type*} [Field K] [Field L] [Algebra K L]
    {c : L} (hc : c ≠ 0) :
    ∃ ℓ : L →ₗ[K] K, ℓ c = 1 := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span K ({c} : Set L))
  let proj : L →ₗ[K] Submodule.span K ({c} : Set L) := Submodule.projectionOnto _ W hW
  let toK : Submodule.span K ({c} : Set L) ≃ₗ[K] K := (LinearEquiv.toSpanNonzeroSingleton K L c hc).symm
  refine ⟨toK.toLinearMap.comp proj, ?_⟩
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, proj, toK]
  have hc_mem : c ∈ Submodule.span K ({c} : Set L) := Submodule.subset_span (Set.mem_singleton c)
  have hp : Submodule.projectionOnto _ W hW c = ⟨c, hc_mem⟩ :=
    Submodule.projectionOnto_apply_left hW ⟨c, hc_mem⟩
  rw [hp]
  have h1 : LinearEquiv.toSpanNonzeroSingleton K L c hc (1 : K) = ⟨c, hc_mem⟩ := by
    apply Subtype.ext; simp [LinearEquiv.toSpanNonzeroSingleton]
  rw [← h1, LinearEquiv.symm_apply_apply]

/-- Coefficientwise application of a `K`-linear map `ℓ : L →ₗ[K] K` to polynomials in `L[X]`. -/
noncomputable def polyRetract {K L : Type*} [Field K] [Field L] [Algebra K L]
    (ℓ : L →ₗ[K] K) (f : L[X]) : K[X] :=
  ∑ n ∈ f.support, Polynomial.monomial n (ℓ (f.coeff n))

lemma coeff_polyRetract {K L : Type*} [Field K] [Field L] [Algebra K L]
    (ℓ : L →ₗ[K] K) (f : L[X]) (n : ℕ) :
    (polyRetract ℓ f).coeff n = ℓ (f.coeff n) := by
  unfold polyRetract
  change Polynomial.lcoeff K n (∑ k ∈ f.support, Polynomial.monomial k (ℓ (f.coeff k))) = _
  rw [map_sum]
  by_cases hn : n ∈ f.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k _ hkn; simp [hkn]
    · intro hnot; exact absurd hn hnot
  · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkn : k ≠ n := fun h => hn (h ▸ hk)
    simp [hkn]

lemma polyRetract_add {K L : Type*} [Field K] [Field L] [Algebra K L]
    (ℓ : L →ₗ[K] K) (f g : L[X]) :
    polyRetract ℓ (f + g) = polyRetract ℓ f + polyRetract ℓ g := by
  ext n; simp only [coeff_polyRetract, Polynomial.coeff_add, map_add]

lemma polyRetract_map_mul {K L : Type*} [Field K] [Field L] [Algebra K L]
    (ℓ : L →ₗ[K] K) (p : K[X]) (q : L[X]) :
    polyRetract ℓ (p.map (algebraMap K L) * q) = p * polyRetract ℓ q := by
  ext n
  rw [coeff_polyRetract, Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [Polynomial.coeff_map, coeff_polyRetract, ← Algebra.smul_def, map_smul, smul_eq_mul]

lemma polyRetract_map {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ℓ : L →ₗ[K] K} (hℓ1 : ℓ 1 = 1) (p : K[X]) :
    polyRetract ℓ (p.map (algebraMap K L)) = p := by
  ext n
  rw [coeff_polyRetract, Polynomial.coeff_map, Algebra.algebraMap_eq_smul_one, map_smul,
    hℓ1, smul_eq_mul, mul_one]

/-- Descent of divisibility in `EllipticCoordRing K 1 a b` from any field extension `L / K`
via a `K`-linear retraction `ℓ : L →ₗ[K] K` with `ℓ 1 = 1`! -/
lemma dvd_of_mapRingHom_dvd {K L : Type*} [Field K] [Field L] [Algebra K L]
    {a b : K} {A B : EllipticCoordRing K 1 a b}
    (hdvd : EllipticCoordRing.mapRingHom (algebraMap K L) a b B ∣
      EllipticCoordRing.mapRingHom (algebraMap K L) a b A) :
    B ∣ A := by
  obtain ⟨ℓ, hℓ1⟩ := exists_linear_retract (K := K) (L := L) (one_ne_zero : (1 : L) ≠ 0)
  rcases hdvd with ⟨C_L, hC_L⟩
  let C_K : EllipticCoordRing K 1 a b := ⟨polyRetract ℓ C_L.fst, polyRetract ℓ C_L.snd⟩
  refine ⟨C_K, ?_⟩
  have hfst := congrArg EllipticCoordRing.fst hC_L
  have hsnd := congrArg EllipticCoordRing.snd hC_L
  change A.fst.map (algebraMap K L) =
      B.fst.map (algebraMap K L) * C_L.fst +
      EllipticCoordRing.H 1 (algebraMap K L a) (algebraMap K L b) * B.snd.map (algebraMap K L) * C_L.snd at hfst
  change A.snd.map (algebraMap K L) =
      B.fst.map (algebraMap K L) * C_L.snd + B.snd.map (algebraMap K L) * C_L.fst at hsnd
  have hH_map : EllipticCoordRing.H 1 (algebraMap K L a) (algebraMap K L b) =
      (EllipticCoordRing.H 1 a b).map (algebraMap K L) := by
    unfold EllipticCoordRing.H; simp
  apply EllipticCoordRing.ext
  · have h1 := congrArg (polyRetract ℓ) hfst
    rw [polyRetract_map hℓ1, polyRetract_add, polyRetract_map_mul, hH_map, ← Polynomial.map_mul,
      polyRetract_map_mul] at h1
    exact h1
  · have h2 := congrArg (polyRetract ℓ) hsnd
    rw [polyRetract_map hℓ1, polyRetract_add, polyRetract_map_mul, polyRetract_map_mul] at h2
    exact h2

/-- `K`-linear independence in `EllipticCoordRing K 1 a b` transfers to `L`-linear independence
after `mapRingHom (algebraMap K L)`! -/
lemma linearIndependent_mapRingHom {K L : Type*} [Field K] [Field L] [Algebra K L]
    {a b : K} {ι : Type*} [Fintype ι] (u : ι → EllipticCoordRing K 1 a b)
    (hu : LinearIndependent K u) :
    LinearIndependent L (fun i => EllipticCoordRing.mapRingHom (algebraMap K L) a b (u i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hnot; push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  obtain ⟨ℓ, hℓ⟩ := exists_linear_retract (K := K) (L := L) hi₀
  have hsumK : ∑ i : ι, ℓ (c i) • u i = 0 := by
    have hcoeff : ∀ n : ℕ, EllipticCoordRing.coeffE (∑ i : ι, ℓ (c i) • u i) n = 0 := fun n => by
      have hL := congrArg (fun x => EllipticCoordRing.coeffE x n) hc
      rw [EllipticCoordRing.coeffE_zero] at hL
      have hlinL : ∀ (s : Finset ι) (f : ι → L) (v : ι → EllipticCoordRing L 1 (algebraMap K L a) (algebraMap K L b)),
          EllipticCoordRing.coeffE (∑ i ∈ s, f i • v i) n =
            ∑ i ∈ s, f i * EllipticCoordRing.coeffE (v i) n := fun s f v => by
        induction s using Finset.induction with
        | empty => simp [EllipticCoordRing.coeffE_zero]
        | insert x t hxt ih =>
          rw [Finset.sum_insert hxt, Finset.sum_insert hxt, EllipticCoordRing.coeffE_add,
            EllipticCoordRing.coeffE_smul, ih]
      have hlinK : ∀ (s : Finset ι) (f : ι → K) (v : ι → EllipticCoordRing K 1 a b),
          EllipticCoordRing.coeffE (∑ i ∈ s, f i • v i) n =
            ∑ i ∈ s, f i * EllipticCoordRing.coeffE (v i) n := fun s f v => by
        induction s using Finset.induction with
        | empty => simp [EllipticCoordRing.coeffE_zero]
        | insert x t hxt ih =>
          rw [Finset.sum_insert hxt, Finset.sum_insert hxt, EllipticCoordRing.coeffE_add,
            EllipticCoordRing.coeffE_smul, ih]
      rw [hlinL] at hL
      rw [hlinK]
      have hℓ0 := congrArg ℓ hL
      rw [map_zero, map_sum] at hℓ0
      rw [← hℓ0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [EllipticCoordRing.coeffE_mapRingHom, mul_comm (c i), ← Algebra.smul_def, map_smul,
        smul_eq_mul, mul_comm]
    apply EllipticCoordRing.ext_coeffE; intro n
    rw [hcoeff n, EllipticCoordRing.coeffE_zero]
  have hzero := Fintype.linearIndependent_iff.mp hu (fun i => ℓ (c i)) hsumK i₀
  exact one_ne_zero (hℓ.symm.trans hzero)

/-! ### `q`-Power Frobenius Descent over Finite Field `K` (`L = AlgebraicClosure K`) -/

/-- `q`-power Frobenius automorphism `z ↦ z ^ |K|` on `AlgebraicClosure K` for finite `K` of char `p`. -/
noncomputable def frobQAlgClos {p : ℕ} [hp : Fact p.Prime] (K : Type*) [Field K] [Fintype K] [CharP K p] :
    AlgebraicClosure K ≃+* AlgebraicClosure K := by
  have hchar : CharP (AlgebraicClosure K) p :=
    charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
  have hpow : ∀ x y : AlgebraicClosure K, (x + y) ^ Fintype.card K = x ^ Fintype.card K + y ^ Fintype.card K := by
    intro x y
    obtain ⟨m, _, hcard⟩ := FiniteField.card K p
    rw [hcard]; exact add_pow_char_pow (R := AlgebraicClosure K) (p := p) x y m
  have hcard_pos : 0 < Fintype.card K := Fintype.card_pos
  let hhom : AlgebraicClosure K →+* AlgebraicClosure K :=
    { toFun := fun z => z ^ Fintype.card K
      map_one' := one_pow _
      map_mul' := fun x y => mul_pow x y _
      map_zero' := zero_pow hcard_pos.ne'
      map_add' := hpow }
  have hsurj : Function.Surjective hhom := fun y => by
    have hdeg : (X ^ Fintype.card K - C y : (AlgebraicClosure K)[X]).degree ≠ 0 := by
      have hcard_ge2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
      have hlt : (C y : (AlgebraicClosure K)[X]).degree < (X ^ Fintype.card K : (AlgebraicClosure K)[X]).degree := by
        rw [Polynomial.degree_X_pow]
        exact Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr hcard_pos)
      rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]
      intro h0; exact hcard_pos.ne' (WithBot.coe_injective h0)
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (X ^ Fintype.card K - C y) hdeg
    refine ⟨x, ?_⟩
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at hx
    exact hx
  exact RingEquiv.ofBijective hhom ⟨hhom.injective, hsurj⟩

lemma frobQAlgClos_apply {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Fintype K] [CharP K p]
    (z : AlgebraicClosure K) :
    frobQAlgClos K z = z ^ Fintype.card K := rfl

lemma frobQAlgClos_algebraMap {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Fintype K] [CharP K p]
    (c : K) :
    frobQAlgClos K (algebraMap K (AlgebraicClosure K) c) = algebraMap K (AlgebraicClosure K) c := by
  rw [frobQAlgClos_apply, ← map_pow, FiniteField.pow_card]

lemma frobQAlgClos_fixed_iff {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Fintype K] [CharP K p]
    (z : AlgebraicClosure K) :
    frobQAlgClos K z = z ↔ ∃ c : K, algebraMap K (AlgebraicClosure K) c = z := by
  constructor
  · intro hfix
    let q := Fintype.card K
    let P : (AlgebraicClosure K)[X] := X ^ q - X
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    have hP_ne : P ≠ 0 := by
      intro h0
      have hlt : (X : (AlgebraicClosure K)[X]).degree < (X ^ q : (AlgebraicClosure K)[X]).degree := by
        rw [Polynomial.degree_X, Polynomial.degree_X_pow]
        exact WithBot.coe_lt_coe.mpr (show 1 < q by omega)
      have hdeg := Polynomial.degree_sub_eq_left_of_degree_lt hlt
      rw [show X ^ q - X = P from rfl, h0, Polynomial.degree_zero, Polynomial.degree_X_pow] at hdeg
      exact WithBot.bot_ne_coe hdeg
    have hP_deg : P.natDegree = q := by
      have hlt : (X : (AlgebraicClosure K)[X]).natDegree < (X ^ q : (AlgebraicClosure K)[X]).natDegree := by
        rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    let imgK : Finset (AlgebraicClosure K) := Finset.univ.image (algebraMap K (AlgebraicClosure K))
    have himg_sub : imgK ⊆ P.roots.toFinset := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨c, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow]
      dsimp only [q]
      rw [FiniteField.pow_card, sub_self]
    have hcard_img : imgK.card = q := by
      rw [Finset.card_image_of_injective _ (algebraMap K (AlgebraicClosure K)).injective, Finset.card_univ]
    have hcard_roots : P.roots.toFinset.card ≤ q :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans (le_of_eq hP_deg))
    have heq_fs : imgK = P.roots.toFinset :=
      Finset.eq_of_subset_of_card_le himg_sub (by omega)
    have hz_mem : z ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      exact hfix
    rw [← heq_fs] at hz_mem
    rcases Finset.mem_image.mp hz_mem with ⟨c, _, hc⟩
    exact ⟨c, hc⟩
  · rintro ⟨c, rfl⟩; exact frobQAlgClos_algebraMap K c

/-- `q`-power Frobenius descent of a monic generator `f ∈ E0_{AlgClos K}` to `E0_K`! -/
lemma frobQ_descent_monic {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Fintype K] [CharP K p]
    {a b : K}
    {M : Multiset (AffPt (algebraMap K (AlgebraicClosure K) a) (algebraMap K (AlgebraicClosure K) b))}
    {f : EllipticCoordRing (AlgebraicClosure K) 1
      (algebraMap K (AlgebraicClosure K) a) (algebraMap K (AlgebraicClosure K) b)}
    {D : ℕ} (hf : EllipticCoordRing.IsMonicDeg f D)
    (hsp : Ideal.span ({EllipticCoordRing.toCoordRing _ _ f} : Set _) = AffPt.divIdeal M)
    (hM : M.map (affPtAut (frobQAlgClos K) (frobQAlgClos_algebraMap K a) (frobQAlgClos_algebraMap K b)) = M) :
    ∃ f₀ : EllipticCoordRing K 1 a b,
      EllipticCoordRing.mapRingHom (algebraMap K (AlgebraicClosure K)) a b f₀ = f := by
  let σ := frobQAlgClos K
  have hσa := frobQAlgClos_algebraMap K a
  have hσb := frobQAlgClos_algebraMap K b
  let φC := EllipticCoordRing.autOfFixed σ hσa hσb
  let φW := wCoordAut σ hσa hσb
  have hsp_frob : Ideal.span ({EllipticCoordRing.toCoordRing _ _ (φC f)} : Set _) =
      Ideal.span ({EllipticCoordRing.toCoordRing _ _ f} : Set _) := by
    have hmap := congrArg (Ideal.map φW.toRingHom) hsp
    rw [Ideal.map_span, Set.image_singleton] at hmap
    change Ideal.span {φW (EllipticCoordRing.toCoordRing _ _ f)} = _ at hmap
    rw [wCoordAut_toCoordRing, map_divIdeal_wCoordAut, hM, ← hsp] at hmap
    exact hmap
  have hfix : φC f = f :=
    EllipticCoordRing.eq_of_isMonicDeg_of_span_eq
      (EllipticCoordRing.isMonicDeg_autOfFixed σ hσa hσb hf) hf hsp_frob
  have hcoeff_mem : ∀ n : ℕ, ∃ c : K, algebraMap K (AlgebraicClosure K) c = EllipticCoordRing.coeffE f n := fun n => by
    rw [← frobQAlgClos_fixed_iff K]
    have h1 := congrArg (fun u => EllipticCoordRing.coeffE u n) hfix
    rwa [EllipticCoordRing.coeffE_autOfFixed] at h1
  choose cK hcK using hcoeff_mem
  have hdeg_le : (EllipticCoordRing.normPoly f).degree ≤ (D : ℕ) := hf.2.1.le
  let f₀ : EllipticCoordRing K 1 a b :=
    ∑ n ∈ (Finset.range (D + 1)).erase 1, cK n • EllipticCoordRing.eBasis a b n
  refine ⟨f₀, ?_⟩
  apply EllipticCoordRing.ext_coeffE; intro n
  rw [EllipticCoordRing.coeffE_mapRingHom]
  have hmap_sum : EllipticCoordRing.mapRingHom (algebraMap K (AlgebraicClosure K)) a b f₀ =
      ∑ k ∈ (Finset.range (D + 1)).erase 1,
        algebraMap K (AlgebraicClosure K) (cK k) •
          EllipticCoordRing.eBasis (algebraMap K (AlgebraicClosure K) a) (algebraMap K (AlgebraicClosure K) b) k := by
    dsimp only [f₀]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : k ≠ 1 := Finset.ne_of_mem_erase hk
    rw [Algebra.smul_def, map_mul, Algebra.smul_def]
    congr 1
    · apply EllipticCoordRing.ext
      · change (C (cK k)).map (algebraMap K (AlgebraicClosure K)) = C (algebraMap K (AlgebraicClosure K) (cK k))
        simp
      · change (0 : K[X]).map (algebraMap K (AlgebraicClosure K)) = 0; simp
    · unfold EllipticCoordRing.eBasis
      rw [ite_eq_right hk1, ite_eq_right hk1]
      split_ifs <;> (apply EllipticCoordRing.ext <;> simp [EllipticCoordRing.mapRingHom])
  have hf_sum : f = ∑ k ∈ (Finset.range (D + 1)).erase 1,
      EllipticCoordRing.coeffE f k •
        EllipticCoordRing.eBasis (algebraMap K (AlgebraicClosure K) a) (algebraMap K (AlgebraicClosure K) b) k :=
    EllipticCoordRing.eq_sum_coeffE_of_degInf_le hdeg_le
  have hmap_eq : EllipticCoordRing.mapRingHom (algebraMap K (AlgebraicClosure K)) a b f₀ = f := by
    rw [hmap_sum, hf_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [hcK k]
  rw [← EllipticCoordRing.coeffE_mapRingHom (algebraMap K (AlgebraicClosure K)), hmap_eq]

end LocalLaurentAndProductFormula



/-! ### 6B-3. Base-Change Functoriality of `ιRing`/`ιField`, `f_{P_0}` Valuations, and Monic Denominator `H` & Numerator `N_{P_0}` -/

section LangFunctionAndDenominator

open Polynomial

local instance instIsDomainEllipticCoordRingOne' {K : Type*} [Field K] {a b : K} :
    IsDomain (EllipticCoordRing K 1 a b) :=
  EllipticCoordRing.isDomain_of_ne_zero one_ne_zero

/-- Ring homomorphism `LaurentSeries K →+* LaurentSeries K'` induced by any field hom `φ : K →+* K'`. -/
noncomputable def laurentMapHom {K K' : Type*} [Field K] [Field K'] (φ : K →+* K') :
    LaurentSeries K →+* LaurentSeries K' where
  toFun f := f.map φ
  map_zero' := by ext m; simp
  map_one' := by
    ext m
    change φ ((1 : LaurentSeries K).coeff m) = (1 : LaurentSeries K').coeff m
    rw [HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_add' f g := by ext m; simp [HahnSeries.coeff_add]
  map_mul' f g := by
    ext m
    change φ ((f * g).coeff m) = (f.map φ * g.map φ).coeff m
    rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul, map_sum]
    have hsf : (f.map φ).support = f.support := by
      ext k; change φ (f.coeff k) ≠ 0 ↔ f.coeff k ≠ 0; exact map_ne_zero_iff φ φ.injective
    have hsg : (g.map φ).support = g.support := by
      ext k; change φ (g.coeff k) ≠ 0 ↔ g.coeff k ≠ 0; exact map_ne_zero_iff φ φ.injective
    have hanti : Finset.antidiagonal f.isPWO_support g.isPWO_support m =
        Finset.antidiagonal (f.map φ).isPWO_support (g.map φ).isPWO_support m := by
      ext pq; simp only [Finset.mem_antidiagonal, hsf, hsg]
    rw [hanti]
    refine Finset.sum_congr rfl fun pq _ => by rw [map_mul]; rfl

lemma laurentMapHom_coeff {K K' : Type*} [Field K] [Field K'] (φ : K →+* K')
    (f : LaurentSeries K) (m : ℤ) :
    (laurentMapHom φ f).coeff m = φ (f.coeff m) := rfl

lemma laurentMapHom_C {K K' : Type*} [Field K] [Field K'] (φ : K →+* K') (c : K) :
    laurentMapHom φ (HahnSeries.C c) = HahnSeries.C (φ c) := by
  ext m
  rw [laurentMapHom_coeff, HahnSeries.C_apply, HahnSeries.C_apply,
    HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

lemma laurentMapHom_single {K K' : Type*} [Field K] [Field K'] (φ : K →+* K') (n : ℤ) (c : K) :
    laurentMapHom φ (HahnSeries.single n c) = HahnSeries.single n (φ c) := by
  ext m
  rw [laurentMapHom_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

lemma laurentMapHom_orderTop {K K' : Type*} [Field K] [Field K'] (φ : K →+* K')
    (f : LaurentSeries K) :
    (laurentMapHom φ f).orderTop = f.orderTop := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hne : laurentMapHom φ f ≠ 0 := fun h0 => hf (by
      ext m; exact φ.injective (by rw [HahnSeries.coeff_zero, map_zero, ← laurentMapHom_coeff φ f m, h0, HahnSeries.coeff_zero]))
    have hsupp : (laurentMapHom φ f).support = f.support := by
      ext m; change φ (f.coeff m) ≠ 0 ↔ f.coeff m ≠ 0; exact map_ne_zero_iff φ φ.injective
    apply le_antisymm
    · rw [HahnSeries.orderTop_of_ne_zero hf]
      have hmem := Set.IsWF.min_mem f.isPWO_support.isWF (HahnSeries.support_nonempty_iff.mpr hf)
      exact HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [laurentMapHom_coeff]; exact (map_ne_zero_iff φ φ.injective).mpr hmem)
    · rw [HahnSeries.orderTop_of_ne_zero hne]
      have hmem := Set.IsWF.min_mem (laurentMapHom φ f).isPWO_support.isWF (HahnSeries.support_nonempty_iff.mpr hne)
      have hmem' : (laurentMapHom φ f).isPWO_support.isWF.min (HahnSeries.support_nonempty_iff.mpr hne) ∈ f.support := by
        rw [← hsupp]; exact hmem
      exact HahnSeries.orderTop_le_of_coeff_ne_zero hmem'

lemma laurentMapHom_xO_yO {K K' : Type*} [Field K] [Field K'] (φ : K →+* K') (a b : K) :
    laurentMapHom φ (xO a b) = xO (φ a) (φ b) ∧
    laurentMapHom φ (yO a b) = yO (φ a) (φ b) := by
  have hW : laurentMapHom φ (ellWSq a b) = ellWSq (φ a) (φ b) := by
    ext m
    rw [laurentMapHom_coeff]
    by_cases heven : ∃ k : ℤ, 2 * k = m
    · rcases heven with ⟨k, rfl⟩
      unfold ellWSq
      rw [laurentSubstSq_coeff_even, laurentSubstSq_coeff_even]
      by_cases hk : 0 ≤ k
      · lift k to ℕ using hk
        rw [ofPowerSeries_coeff_nat, ofPowerSeries_coeff_nat]
        unfold ellW ellU
        rw [map_add, map_add, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ellUCoeff_map]
        cases k with
        | zero => simp
        | succ k => simp
      · rw [ofPowerSeries_coeff_neg _ (not_le.mp hk), ofPowerSeries_coeff_neg _ (not_le.mp hk), map_zero]
    · unfold ellWSq
      rw [laurentSubstSq_coeff_odd _ (fun k hk => heven ⟨k, hk⟩),
        laurentSubstSq_coeff_odd _ (fun k hk => heven ⟨k, hk⟩), map_zero]
  unfold xO yO
  rw [map_mul, map_mul, laurentMapHom_single, laurentMapHom_single, map_one, hW]
  exact ⟨rfl, rfl⟩

lemma laurentMapHom_laurentPt {K K' : Type*} [Field K] [Field K'] (φ : K →+* K')
    (h2 : (2 : K) ≠ 0) (h2' : (2 : K') ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) :
    castWeierstrassMap (laurentMapHom_C φ a) (laurentMapHom_C φ b)
      (shortWeierstrassPointMap (laurentMapHom φ) (HahnSeries.C a) (HahnSeries.C b))
      (laurentPt h2 P) =
    laurentPt h2' (shortWeierstrassPointMap φ a b P) := by
  unfold laurentPt
  rw [map_add]
  congr 1
  · unfold ptO
    have hxy := laurentMapHom_xO_yO φ a b
    have hns_map : (shortWeierstrass (HahnSeries.C (φ a) : LaurentSeries K')
        (HahnSeries.C (φ b))).toAffine.Nonsingular (laurentMapHom φ (xO a b)) (laurentMapHom φ (yO a b)) := by
      rw [hxy.1, hxy.2]; exact ptO_nonsingular h2' (φ a) (φ b)
    rw [castWeierstrassMap_some (laurentMapHom_C φ a) (laurentMapHom_C φ b) _ _ _ _ _ hns_map rfl]
    simp only [hxy.1, hxy.2]
  · cases P with
    | zero =>
      change castWeierstrassMap _ _ _ (shortWeierstrassPointMap _ _ _ 0) =
        shortWeierstrassPointMap _ _ _ (shortWeierstrassPointMap _ _ _ 0)
      rw [map_zero, map_zero, map_zero, map_zero]
    | some x y hns =>
      have hns1 : (shortWeierstrass (HahnSeries.C a : LaurentSeries K) (HahnSeries.C b)).toAffine.Nonsingular
          (HahnSeries.C x) (HahnSeries.C y) :=
        (shortWeierstrass_nonsingular_map_iff (HahnSeries.C : K →+* LaurentSeries K) a b x y).mpr hns
      have hns2 : (shortWeierstrass (HahnSeries.C (φ a) : LaurentSeries K') (HahnSeries.C (φ b))).toAffine.Nonsingular
          (laurentMapHom φ (HahnSeries.C x)) (laurentMapHom φ (HahnSeries.C y)) := by
        rw [laurentMapHom_C, laurentMapHom_C]
        exact (shortWeierstrass_nonsingular_map_iff (HahnSeries.C : K' →+* LaurentSeries K') (φ a) (φ b) (φ x) (φ y)).mpr
          ((shortWeierstrass_nonsingular_map_iff φ a b x y).mpr hns)
      change castWeierstrassMap (laurentMapHom_C φ a) (laurentMapHom_C φ b)
          (shortWeierstrassPointMap (laurentMapHom φ) (HahnSeries.C a) (HahnSeries.C b))
          (WeierstrassCurve.Affine.Point.some (HahnSeries.C x) (HahnSeries.C y) hns1) =
        WeierstrassCurve.Affine.Point.some (HahnSeries.C (φ x)) (HahnSeries.C (φ y)) _
      rw [castWeierstrassMap_some (laurentMapHom_C φ a) (laurentMapHom_C φ b) _ _ _ _ _ hns2 rfl]
      simp only [laurentMapHom_C]

lemma laurentMapHom_ιRing {K K' : Type*} [Field K] [Field K'] (φ : K →+* K')
    (h2 : (2 : K) ≠ 0) (h2' : (2 : K') ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point) (u : EllipticCoordRing K 1 a b) :
    laurentMapHom φ (ιRing h2 P u) =
      ιRing h2' (shortWeierstrassPointMap φ a b P) (EllipticCoordRing.mapRingHom φ a b u) := by
  have hpt := laurentMapHom_laurentPt φ h2 h2' P
  obtain ⟨hnsP, hP⟩ := laurentPt_eq_some h2 P
  obtain ⟨hnsP', hP'⟩ := laurentPt_eq_some h2' (shortWeierstrassPointMap φ a b P)
  have hns_map : (shortWeierstrass (HahnSeries.C (φ a) : LaurentSeries K')
      (HahnSeries.C (φ b))).toAffine.Nonsingular
      (laurentMapHom φ (laurentPtX h2 P)) (laurentMapHom φ (laurentPtY h2 P)) := by
    have h := (shortWeierstrass_nonsingular_map_iff (laurentMapHom φ) (HahnSeries.C a) (HahnSeries.C b)
      (laurentPtX h2 P) (laurentPtY h2 P)).mpr hnsP
    rwa [laurentMapHom_C, laurentMapHom_C] at h
  rw [hP, hP', castWeierstrassMap_some (laurentMapHom_C φ a) (laurentMapHom_C φ b) _ _ _ _ _ hns_map rfl] at hpt
  rcases WeierstrassCurve.Affine.Point.some.inj hpt with ⟨hXeq, hYeq⟩
  have hpoly : ∀ f : K[X],
      laurentMapHom φ (Polynomial.aeval (laurentPtX h2 P) f) =
        Polynomial.aeval (laurentPtX h2' (shortWeierstrassPointMap φ a b P)) (f.map φ) := fun f => by
    induction f using Polynomial.induction_on' with
    | add p q ihp ihq => rw [map_add, map_add, Polynomial.map_add, map_add, ihp, ihq]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, algebraMap_laurent_eq_C, map_mul, laurentMapHom_C, map_pow,
        hXeq, Polynomial.map_monomial, Polynomial.aeval_monomial, algebraMap_laurent_eq_C]
  change laurentMapHom φ (Polynomial.aeval (laurentPtX h2 P) u.fst +
      laurentPtY h2 P * Polynomial.aeval (laurentPtX h2 P) u.snd) =
    Polynomial.aeval (laurentPtX h2' (shortWeierstrassPointMap φ a b P)) (u.fst.map φ) +
      laurentPtY h2' (shortWeierstrassPointMap φ a b P) *
      Polynomial.aeval (laurentPtX h2' (shortWeierstrassPointMap φ a b P)) (u.snd.map φ)
  rw [map_add, map_mul, hYeq, hpoly u.fst, hpoly u.snd]

/-- Induced field homomorphism `FractionRing (EllipticCoordRing K 1 a b) →+* FractionRing (EllipticCoordRing K' 1 (φ a) (φ b))`. -/
noncomputable def mapFracHom {K K' : Type*} [Field K] [Field K'] (φ : K →+* K') (a b : K) :
    FractionRing (EllipticCoordRing K 1 a b) →+* FractionRing (EllipticCoordRing K' 1 (φ a) (φ b)) :=
  IsFractionRing.lift
    (show Function.Injective ((algebraMap (EllipticCoordRing K' 1 (φ a) (φ b))
        (FractionRing (EllipticCoordRing K' 1 (φ a) (φ b)))).comp (EllipticCoordRing.mapRingHom φ a b)) from
      (IsFractionRing.injective _ _).comp (EllipticCoordRing.mapRingHom_injective φ a b))

lemma mapFracHom_algebraMap {K K' : Type*} [Field K] [Field K'] (φ : K →+* K') (a b : K)
    (u : EllipticCoordRing K 1 a b) :
    mapFracHom φ a b (algebraMap (EllipticCoordRing K 1 a b) _ u) =
      algebraMap (EllipticCoordRing K' 1 (φ a) (φ b)) _ (EllipticCoordRing.mapRingHom φ a b u) :=
  IsFractionRing.lift_algebraMap _ u

lemma mapFracHom_algebraMap_base {K K' : Type*} [Field K] [Field K'] (φ : K →+* K') (a b : K) (c : K) :
    mapFracHom φ a b (algebraMap K (FractionRing (EllipticCoordRing K 1 a b)) c) =
      algebraMap K' (FractionRing (EllipticCoordRing K' 1 (φ a) (φ b))) (φ c) := by
  rw [IsScalarTower.algebraMap_apply K (EllipticCoordRing K 1 a b), mapFracHom_algebraMap,
    IsScalarTower.algebraMap_apply K' (EllipticCoordRing K' 1 (φ a) (φ b))]
  congr 1
  apply EllipticCoordRing.ext
  · change (C c).map φ = C (φ c); simp
  · change (0 : K[X]).map φ = 0; simp

lemma laurentMapHom_ιField {K K' : Type*} [Field K] [Field K'] (φ : K →+* K')
    (h2 : (2 : K) ≠ 0) (h2' : (2 : K') ≠ 0) {a b : K}
    (P : (shortWeierstrass a b).toAffine.Point)
    (z : FractionRing (EllipticCoordRing K 1 a b)) :
    laurentMapHom φ (ιField h2 P z) =
      ιField h2' (shortWeierstrassPointMap φ a b P) (mapFracHom φ a b z) := by
  obtain ⟨⟨A, ⟨B, hB_mem⟩⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (EllipticCoordRing K 1 a b)) z
  have hB : B ≠ 0 := nonZeroDivisors.ne_zero hB_mem
  have h1 := congrArg (fun w => laurentMapHom φ (ιField h2 P w)) hz
  have h2_eq := congrArg (fun w => ιField h2' (shortWeierstrassPointMap φ a b P) (mapFracHom φ a b w)) hz
  simp only [map_mul, ιField_algebraMap, mapFracHom_algebraMap] at h1 h2_eq
  rw [laurentMapHom_ιRing φ h2 h2' P B, laurentMapHom_ιRing φ h2 h2' P A] at h1
  have hB_ne : ιRing h2' (shortWeierstrassPointMap φ a b P) (EllipticCoordRing.mapRingHom φ a b B) ≠ 0 := by
    intro h0
    have h1 : EllipticCoordRing.mapRingHom φ a b B = 0 :=
      ιRing_injective h2' (shortWeierstrassPointMap φ a b P)
        (h0.trans (map_zero (ιRing h2' (shortWeierstrassPointMap φ a b P))).symm)
    exact hB (EllipticCoordRing.mapRingHom_injective φ a b (h1.trans (map_zero _).symm))
  exact mul_right_cancel₀ hB_ne (h1.trans h2_eq.symm)

/-! ### Generic Point, `f_{P_0} = ξ x(L(Q) + R₀) + η y(L(Q) + R₀) + c`, and Exact Local Valuations -/

section LangRationalFunction

variable {p : ℕ} [hp : Fact p.Prime]

/-- `shortWeierstrassPointMap` commutes with `frobPtK` for ANY field hom `φ : F₁ →+* F₂` between `ZMod p`-algebras! -/
lemma shortWeierstrassPointMap_frobPtK {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    [CharP F₁ p] [CharP F₂ p] [Algebra (ZMod p) F₁] [Algebra (ZMod p) F₂]
    (φ : F₁ →+* F₂) (hφ_zmod : ∀ c : ZMod p, φ (algebraMap (ZMod p) F₁ c) = algebraMap (ZMod p) F₂ c)
    {a b : ZMod p}
    (P : (shortWeierstrass (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b)).toAffine.Point) :
    castWeierstrassMap (hφ_zmod a) (hφ_zmod b)
      (shortWeierstrassPointMap φ (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b))
      (frobPtK F₁ P) =
    frobPtK F₂ (castWeierstrassMap (hφ_zmod a) (hφ_zmod b)
      (shortWeierstrassPointMap φ (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b)) P) := by
  cases P with
  | zero =>
    change castWeierstrassMap _ _ _ (frobPtK F₁ 0) = frobPtK F₂ (castWeierstrassMap _ _ _ 0)
    rw [map_zero, map_zero, map_zero]
  | some x y hns =>
    have hns1 : (shortWeierstrass (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b)).toAffine.Nonsingular
        (x ^ p) (y ^ p) := by
      have h := (shortWeierstrass_nonsingular_map_iff (frobRingHom p F₁)
        (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b) x y).mpr hns
      rwa [frobRingHom_algebraMap, frobRingHom_algebraMap, frobRingHom_apply, frobRingHom_apply] at h
    have hns2 : (shortWeierstrass (algebraMap (ZMod p) F₂ a) (algebraMap (ZMod p) F₂ b)).toAffine.Nonsingular
        (φ x) (φ y) := by
      have h := (shortWeierstrass_nonsingular_map_iff φ
        (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b) x y).mpr hns
      rwa [hφ_zmod a, hφ_zmod b] at h
    have hns3 : (shortWeierstrass (algebraMap (ZMod p) F₂ a) (algebraMap (ZMod p) F₂ b)).toAffine.Nonsingular
        ((φ x) ^ p) ((φ y) ^ p) := by
      have h := (shortWeierstrass_nonsingular_map_iff (frobRingHom p F₂)
        (algebraMap (ZMod p) F₂ a) (algebraMap (ZMod p) F₂ b) (φ x) (φ y)).mpr hns2
      rwa [frobRingHom_algebraMap, frobRingHom_algebraMap, frobRingHom_apply, frobRingHom_apply] at h
    have hns3' : (shortWeierstrass (algebraMap (ZMod p) F₂ a) (algebraMap (ZMod p) F₂ b)).toAffine.Nonsingular
        (φ (x ^ p)) (φ (y ^ p)) := by rwa [map_pow, map_pow]
    rw [frobPtK_some F₁ hns hns1,
      castWeierstrassMap_some (hφ_zmod a) (hφ_zmod b) _ _ _ _ _ hns3' rfl,
      castWeierstrassMap_some (hφ_zmod a) (hφ_zmod b) _ _ _ _ _ hns2 rfl,
      frobPtK_some F₂ hns2 hns3]
    simp only [map_pow]

lemma shortWeierstrassPointMap_langPtK {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    [CharP F₁ p] [CharP F₂ p] [Algebra (ZMod p) F₁] [Algebra (ZMod p) F₂]
    (φ : F₁ →+* F₂) (hφ_zmod : ∀ c : ZMod p, φ (algebraMap (ZMod p) F₁ c) = algebraMap (ZMod p) F₂ c)
    {a b : ZMod p}
    (P : (shortWeierstrass (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b)).toAffine.Point) :
    castWeierstrassMap (hφ_zmod a) (hφ_zmod b)
      (shortWeierstrassPointMap φ (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b))
      (langPtK F₁ P) =
    langPtK F₂ (castWeierstrassMap (hφ_zmod a) (hφ_zmod b)
      (shortWeierstrassPointMap φ (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b)) P) := by
  change castWeierstrassMap _ _ _ (frobPtK F₁ P - P) = frobPtK F₂ _ - _
  rw [map_sub, shortWeierstrassPointMap_frobPtK φ hφ_zmod P]; rfl

lemma map_lang_add_pt {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    [CharP F₁ p] [CharP F₂ p] [Algebra (ZMod p) F₁] [Algebra (ZMod p) F₂]
    (φ : F₁ →+* F₂) (hφ_zmod : ∀ r : ZMod p, φ (algebraMap (ZMod p) F₁ r) = algebraMap (ZMod p) F₂ r)
    {a b : ZMod p} (P R : (shortWeierstrass (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b)).toAffine.Point) :
    castWeierstrassMap (hφ_zmod a) (hφ_zmod b)
        (shortWeierstrassPointMap φ (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b))
        (langPtK F₁ P + R) =
      langPtK F₂ (castWeierstrassMap (hφ_zmod a) (hφ_zmod b)
        (shortWeierstrassPointMap φ (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b)) P) +
      castWeierstrassMap (hφ_zmod a) (hφ_zmod b)
        (shortWeierstrassPointMap φ (algebraMap (ZMod p) F₁ a) (algebraMap (ZMod p) F₁ b)) R := by
  rw [map_add, shortWeierstrassPointMap_langPtK φ hφ_zmod P]

lemma castWeierstrassMap_injective {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    [DecidableEq K₁] [DecidableEq K₂] {a₀ b₀ : K₁} {a₁ b₁ a₂ b₂ : K₂}
    (ha : a₁ = a₂) (hb : b₁ = b₂)
    {f : (shortWeierstrass a₀ b₀).toAffine.Point →+ (shortWeierstrass a₁ b₁).toAffine.Point}
    (hf : Function.Injective f) :
    Function.Injective (castWeierstrassMap ha hb f) := by
  subst ha; subst hb; exact hf

lemma zmod_algebraMap_laurent {K : Type*} [Field K] [CharP K p] [Algebra (ZMod p) K]
    [CharP (LaurentSeries K) p] (r : ZMod p) :
    HahnSeries.C (algebraMap (ZMod p) K r) = algebraMap (ZMod p) (LaurentSeries K) r := by
  rw [← ZMod.natCast_zmod_val r, map_natCast, map_natCast, map_natCast]

lemma algebraMap_laurent_zmod {K : Type*} [Field K] [CharP K p] [Algebra (ZMod p) K]
    [CharP (LaurentSeries K) p] (r : ZMod p) :
    algebraMap K (LaurentSeries K) (algebraMap (ZMod p) K r) =
      algebraMap (ZMod p) (LaurentSeries K) r := by
  rw [algebraMap_laurent_eq_C, zmod_algebraMap_laurent]

/-- Exact `langPtK` of `ptO` in `LaurentSeries K`: `L(ptO) = Point.some XL YL hL` with
`XL.orderTop = -2` and `YL.orderTop = -3`! -/
lemma langPtK_ptO_spec (hp5 : 5 ≤ p) {K : Type*} [Field K] [CharP K p] [Algebra (ZMod p) K]
    [CharP (LaurentSeries K) p]
    (h2 : (2 : K) ≠ 0) (a b : ZMod p) :
    let aK := algebraMap (ZMod p) K a
    let bK := algebraMap (ZMod p) K b
    let ptO' : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries K) a)
        (algebraMap (ZMod p) (LaurentSeries K) b)).toAffine.Point :=
      WeierstrassCurve.Affine.Point.some (xO aK bK) (yO aK bK)
        (by
          rw [← zmod_algebraMap_laurent (K := K) a, ← zmod_algebraMap_laurent (K := K) b]
          exact ptO_nonsingular h2 aK bK)
    ∃ (XL YL : LaurentSeries K)
      (hnsL : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries K) a)
        (algebraMap (ZMod p) (LaurentSeries K) b)).toAffine.Nonsingular XL YL),
      langPtK (LaurentSeries K) ptO' = WeierstrassCurve.Affine.Point.some XL YL hnsL ∧
      XL.orderTop = ((-2 : ℤ) : WithTop ℤ) ∧
      YL.orderTop = ((-3 : ℤ) : WithTop ℤ) := by
  intro aK bK ptO'
  have hCa : (HahnSeries.C aK : LaurentSeries K) = algebraMap (ZMod p) (LaurentSeries K) a :=
    zmod_algebraMap_laurent (K := K) a
  have hCb : (HahnSeries.C bK : LaurentSeries K) = algebraMap (ZMod p) (LaurentSeries K) b :=
    zmod_algebraMap_laurent (K := K) b
  obtain ⟨hne, hXL_ord, hYL_of_eq⟩ := lang_laurent_orders hp5 (K := K) a b
  have hns0 : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries K) a)
      (algebraMap (ZMod p) (LaurentSeries K) b)).toAffine.Nonsingular (xO aK bK) (yO aK bK) := by
    rw [← hCa, ← hCb]; exact ptO_nonsingular h2 aK bK
  have hns0_neg : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries K) a)
      (algebraMap (ZMod p) (LaurentSeries K) b)).toAffine.Nonsingular (xO aK bK) (-(yO aK bK)) := by
    rw [shortWeierstrass_nonsingular_iff] at hns0 ⊢
    refine ⟨by rw [neg_sq]; exact hns0.1, ?_⟩
    rcases hns0.2 with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [mul_neg, neg_ne_zero]; exact h)
  have hns_p : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries K) a)
      (algebraMap (ZMod p) (LaurentSeries K) b)).toAffine.Nonsingular ((xO aK bK) ^ p) ((yO aK bK) ^ p) := by
    have h := (shortWeierstrass_nonsingular_map_iff (frobRingHom p (LaurentSeries K))
      (algebraMap (ZMod p) (LaurentSeries K) a) (algebraMap (ZMod p) (LaurentSeries K) b)
      (xO aK bK) (yO aK bK)).mpr hns0
    rwa [frobRingHom_algebraMap, frobRingHom_algebraMap, frobRingHom_apply, frobRingHom_apply] at h
  have hlang_eq : langPtK (LaurentSeries K) ptO' =
      WeierstrassCurve.Affine.Point.some ((xO aK bK) ^ p) ((yO aK bK) ^ p) hns_p +
      (-WeierstrassCurve.Affine.Point.some (xO aK bK) (yO aK bK) hns0) := by
    change frobPtK (LaurentSeries K) ptO' - ptO' = _
    rw [sub_eq_add_neg, frobPtK_some (LaurentSeries K) hns0 hns_p]
  have hneg : -WeierstrassCurve.Affine.Point.some (xO aK bK) (yO aK bK) hns0 =
      WeierstrassCurve.Affine.Point.some (xO aK bK) (-(yO aK bK)) hns0_neg := by
    rw [WeierstrassCurve.Affine.Point.neg_some]
    simp only [shortWeierstrass_negY]
  rw [hneg, WeierstrassCurve.Affine.Point.add_of_X_ne hne] at hlang_eq
  have hsl : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries K) a)
      (algebraMap (ZMod p) (LaurentSeries K) b)).toAffine.slope
      ((xO aK bK) ^ p) (xO aK bK) ((yO aK bK) ^ p) (-(yO aK bK)) =
      ((yO aK bK) ^ p + yO aK bK) / ((xO aK bK) ^ p - xO aK bK) := by
    unfold WeierstrassCurve.Affine.slope; rw [ite_eq_right hne, sub_neg_eq_add]
  refine ⟨_, _, _, hlang_eq, ?_, ?_⟩
  · rw [shortWeierstrass_addX, hsl]; exact hXL_ord
  · rw [shortWeierstrass_addY, hsl]
    apply hYL_of_eq
    have hEq := (shortWeierstrass_equation_iff _ _ _ _).mp
      (WeierstrassCurve.Affine.nonsingular_add hns_p hns0_neg (fun h => hne h.1)).1
    rw [shortWeierstrass_addY, shortWeierstrass_addX, hsl, ← hCa, ← hCb] at hEq
    exact hEq

/-- Abstract polymorphic helper: for ANY field `FE` of char `p` containing `K` with a generic point
`(Xgen, Ygen)` and Laurent evaluations `eval P : FE →+* LaurentSeries L`, constructs `(Xphi, Yphi)`
of `Φ = L(Pgen) + R₀_FE`! Keeping `FE` abstract ensures `FractionRing (EllipticCoordRing ...)` is
never unfolded by `whnf` or the kernel. -/
private lemma exists_langPhi_of_generic (hp5 : 5 ≤ p)
    {K FE : Type*} [Field K] [CharP K p] [Algebra (ZMod p) K]
    [Field FE] [CharP FE p] [Algebra (ZMod p) FE]
    (a b : ZMod p)
    (R₀ : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point)
    (ιK : K →+* FE)
    (hιK_zmod : ∀ r : ZMod p, ιK (algebraMap (ZMod p) K r) = algebraMap (ZMod p) FE r)
    (Xgen Ygen : FE)
    (hgen_ns : (shortWeierstrass (algebraMap (ZMod p) FE a) (algebraMap (ZMod p) FE b)).toAffine.Nonsingular Xgen Ygen)
    [CharP (AlgebraicClosure K) p] [CharP (LaurentSeries (AlgebraicClosure K)) p]
    (h2L : (2 : AlgebraicClosure K) ≠ 0)
    (eval : (shortWeierstrass (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K a))
        (algebraMap K (AlgebraicClosure K) (algebraMap (ZMod p) K b))).toAffine.Point →
      (FE →+* LaurentSeries (AlgebraicClosure K)))
    (heval_K : ∀ P r, eval P (ιK r) =
      algebraMap (AlgebraicClosure K) (LaurentSeries (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K) r))
    (heval_X : ∀ P, eval P Xgen = laurentPtX h2L P)
    (heval_Y : ∀ P, eval P Ygen = laurentPtY h2L P) :
    let aK := algebraMap (ZMod p) K a
    let bK := algebraMap (ZMod p) K b
    let L := AlgebraicClosure K
    let aL := algebraMap K L aK
    let bL := algebraMap K L bK
    let ptO_zmod : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries L) a)
        (algebraMap (ZMod p) (LaurentSeries L) b)).toAffine.Point :=
      WeierstrassCurve.Affine.Point.some
        (xO (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b))
        (yO (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b))
        (by
          rw [← zmod_algebraMap_laurent (K := L) a, ← zmod_algebraMap_laurent (K := L) b]
          exact ptO_nonsingular h2L _ _)
    ∃ Xphi Yphi : FE,
      ∀ P : (shortWeierstrass aL bL).toAffine.Point,
        let P_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm (AddMonoidHom.id _) P
        let R₀_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm
            (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀
        ∃ hns : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries L) a)
            (algebraMap (ZMod p) (LaurentSeries L) b)).toAffine.Nonsingular
            (eval P Xphi) (eval P Yphi),
          WeierstrassCurve.Affine.Point.some (eval P Xphi) (eval P Yphi) hns =
            langPtK (LaurentSeries L) ptO_zmod +
              castWeierstrassMap (algebraMap_laurent_zmod (K := L) a) (algebraMap_laurent_zmod (K := L) b)
                (shortWeierstrassPointMap (algebraMap L (LaurentSeries L)) _ _)
                (langPtK L P_zmod + R₀_zmod) := by
  intro aK bK L aL bL ptO_zmod
  let Pgen : (shortWeierstrass (algebraMap (ZMod p) FE a) (algebraMap (ZMod p) FE b)).toAffine.Point :=
    WeierstrassCurve.Affine.Point.some Xgen Ygen hgen_ns
  let R₀_FE : (shortWeierstrass (algebraMap (ZMod p) FE a) (algebraMap (ZMod p) FE b)).toAffine.Point :=
    castWeierstrassMap (hιK_zmod a) (hιK_zmod b)
      (shortWeierstrassPointMap ιK aK bK) R₀
  let Φ : (shortWeierstrass (algebraMap (ZMod p) FE a) (algebraMap (ZMod p) FE b)).toAffine.Point :=
    langPtK FE Pgen + R₀_FE
  have hL_zmod : ∀ r : ZMod p,
      algebraMap L (LaurentSeries L) (algebraMap (ZMod p) L r) =
        algebraMap (ZMod p) (LaurentSeries L) r :=
    algebraMap_laurent_zmod (K := L)
  have hCa : (HahnSeries.C aL : LaurentSeries L) = algebraMap (ZMod p) (LaurentSeries L) a := by
    change HahnSeries.C (algebraMap K L (algebraMap (ZMod p) K a)) = _
    rw [← IsScalarTower.algebraMap_apply (ZMod p) K L, zmod_algebraMap_laurent (K := L)]
  have hCb : (HahnSeries.C bL : LaurentSeries L) = algebraMap (ZMod p) (LaurentSeries L) b := by
    change HahnSeries.C (algebraMap K L (algebraMap (ZMod p) K b)) = _
    rw [← IsScalarTower.algebraMap_apply (ZMod p) K L, zmod_algebraMap_laurent (K := L)]
  have hptO_img : castWeierstrassMap hCa hCb (AddMonoidHom.id _) (ptO h2L aL bL) = ptO_zmod := by
    unfold ptO
    rw [castWeierstrassMap_some hCa hCb _ _ _ _ _ (by rw [← hCa, ← hCb]; exact ptO_nonsingular h2L aL bL) rfl]
    dsimp only [ptO_zmod]
    congr 1
  have heval_zmod : ∀ P (r : ZMod p), eval P (algebraMap (ZMod p) FE r) = algebraMap (ZMod p) (LaurentSeries L) r :=
    fun P r => by
      rw [← hιK_zmod r, heval_K P, ← IsScalarTower.algebraMap_apply (ZMod p) K L, hL_zmod r]
  have hmap_Φ : ∀ P : (shortWeierstrass aL bL).toAffine.Point,
      let P_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
        castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
          (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm (AddMonoidHom.id _) P
      let R₀_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
        castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
          (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm
          (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀
      castWeierstrassMap (heval_zmod P a) (heval_zmod P b)
        (shortWeierstrassPointMap (eval P) (algebraMap (ZMod p) FE a) (algebraMap (ZMod p) FE b)) Φ =
      langPtK (LaurentSeries L) ptO_zmod +
        castWeierstrassMap (hL_zmod a) (hL_zmod b)
          (shortWeierstrassPointMap (algebraMap L (LaurentSeries L)) _ _)
          (langPtK L P_zmod + R₀_zmod) := by
    intro P P_zmod R₀_zmod
    have hPgen_img : castWeierstrassMap (heval_zmod P a) (heval_zmod P b)
        (shortWeierstrassPointMap (eval P) (algebraMap (ZMod p) FE a) (algebraMap (ZMod p) FE b)) Pgen =
        ptO_zmod + castWeierstrassMap (hL_zmod a) (hL_zmod b)
          (shortWeierstrassPointMap (algebraMap L (LaurentSeries L)) _ _) P_zmod := by
      obtain ⟨hnsP, hP_eq⟩ := laurentPt_eq_some h2L P
      have hns_z : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries L) a)
          (algebraMap (ZMod p) (LaurentSeries L) b)).toAffine.Nonsingular (eval P Xgen) (eval P Ygen) := by
        rw [heval_X P, heval_Y P, ← hCa, ← hCb]; exact hnsP
      have hlhs : castWeierstrassMap (heval_zmod P a) (heval_zmod P b)
          (shortWeierstrassPointMap (eval P) (algebraMap (ZMod p) FE a) (algebraMap (ZMod p) FE b)) Pgen =
          castWeierstrassMap hCa hCb (AddMonoidHom.id _) (laurentPt h2L P) := by
        rw [hP_eq,
          castWeierstrassMap_some (heval_zmod P a) (heval_zmod P b) _ _ _ _ _ hns_z rfl,
          castWeierstrassMap_some hCa hCb _ _ _ _ _ (by rw [← heval_X P, ← heval_Y P]; exact hns_z) rfl]
        simp only [heval_X P, heval_Y P]
      rw [hlhs]
      unfold laurentPt
      rw [map_add]
      have h2_part : castWeierstrassMap hCa hCb (AddMonoidHom.id _)
            (shortWeierstrassPointMap (HahnSeries.C : L →+* LaurentSeries L) aL bL P) =
          castWeierstrassMap (hL_zmod a) (hL_zmod b)
            (shortWeierstrassPointMap (algebraMap L (LaurentSeries L)) _ _) P_zmod := by
        cases P with
        | zero =>
          dsimp only [P_zmod]
          rw [show (WeierstrassCurve.Affine.Point.zero : (shortWeierstrass aL bL).toAffine.Point) = 0 from rfl,
            map_zero, map_zero, map_zero, map_zero]
        | some x y hns =>
          have hns_zP : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular x y := by
            have hns' : (shortWeierstrass (algebraMap K L (algebraMap (ZMod p) K a))
                (algebraMap K L (algebraMap (ZMod p) K b))).toAffine.Nonsingular x y := hns
            rwa [← IsScalarTower.algebraMap_apply (ZMod p) K L a,
              ← IsScalarTower.algebraMap_apply (ZMod p) K L b] at hns'
          have hns_LL : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries L) a)
              (algebraMap (ZMod p) (LaurentSeries L) b)).toAffine.Nonsingular
              (HahnSeries.C x) (HahnSeries.C y) := by
            rw [← hCa, ← hCb]
            exact (shortWeierstrass_nonsingular_map_iff (HahnSeries.C : L →+* LaurentSeries L) aL bL x y).mpr hns
          have hP_z : P_zmod = WeierstrassCurve.Affine.Point.some x y hns_zP :=
            castWeierstrassMap_some (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
              (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm _ _ _ _ _ hns_zP rfl
          rw [hP_z]
          change castWeierstrassMap hCa hCb (AddMonoidHom.id _)
              (WeierstrassCurve.Affine.Point.some (HahnSeries.C x) (HahnSeries.C y) _) =
            castWeierstrassMap (hL_zmod a) (hL_zmod b)
              (shortWeierstrassPointMap (algebraMap L (LaurentSeries L)) _ _)
              (WeierstrassCurve.Affine.Point.some x y hns_zP)
          rw [castWeierstrassMap_some hCa hCb _ _ _ _ _ hns_LL rfl,
            castWeierstrassMap_some (hL_zmod a) (hL_zmod b) _ _ _ _ _
              (by simpa only [algebraMap_laurent_eq_C] using hns_LL) rfl]
          simp only [algebraMap_laurent_eq_C]
      exact congrArg₂ (· + ·) hptO_img h2_part
    have hR₀_img : castWeierstrassMap (heval_zmod P a) (heval_zmod P b)
        (shortWeierstrassPointMap (eval P) (algebraMap (ZMod p) FE a) (algebraMap (ZMod p) FE b)) R₀_FE =
        castWeierstrassMap (hL_zmod a) (hL_zmod b)
          (shortWeierstrassPointMap (algebraMap L (LaurentSeries L)) _ _) R₀_zmod := by
      cases R₀ with
      | zero =>
        dsimp only [R₀_FE, R₀_zmod]
        rw [show (WeierstrassCurve.Affine.Point.zero : (shortWeierstrass aK bK).toAffine.Point) = 0 from rfl,
          map_zero, map_zero, map_zero, map_zero]
      | some x y hns =>
        have hns_FE : (shortWeierstrass (algebraMap (ZMod p) FE a) (algebraMap (ZMod p) FE b)).toAffine.Nonsingular
            (ιK x) (ιK y) := by
          have h := (shortWeierstrass_nonsingular_map_iff ιK aK bK x y).mpr hns
          rwa [hιK_zmod a, hιK_zmod b] at h
        have hns_L : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Nonsingular
            (algebraMap K L x) (algebraMap K L y) := by
          have h := (shortWeierstrass_nonsingular_map_iff (algebraMap K L) aK bK x y).mpr hns
          rwa [← IsScalarTower.algebraMap_apply (ZMod p) K L a,
            ← IsScalarTower.algebraMap_apply (ZMod p) K L b] at h
        have hns_LL : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries L) a)
            (algebraMap (ZMod p) (LaurentSeries L) b)).toAffine.Nonsingular
            (algebraMap L (LaurentSeries L) (algebraMap K L x))
            (algebraMap L (LaurentSeries L) (algebraMap K L y)) := by
          have h := (shortWeierstrass_nonsingular_map_iff (algebraMap L (LaurentSeries L)) _ _ _ _).mpr hns_L
          rwa [hL_zmod a, hL_zmod b] at h
        have hR1 : R₀_FE = WeierstrassCurve.Affine.Point.some (ιK x) (ιK y) hns_FE :=
          castWeierstrassMap_some (hιK_zmod a) (hιK_zmod b) _ _ _ _ _ hns_FE rfl
        have hR2 : R₀_zmod = WeierstrassCurve.Affine.Point.some (algebraMap K L x) (algebraMap K L y) hns_L :=
          castWeierstrassMap_some (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm _ _ _ _ _ hns_L rfl
        have heval_K' : ∀ r : K, eval P (ιK r) = algebraMap L (LaurentSeries L) (algebraMap K L r) := heval_K P
        rw [hR1, hR2,
          castWeierstrassMap_some (heval_zmod P a) (heval_zmod P b) _ _ _ _ _
            (by rw [heval_K' x, heval_K' y]; exact hns_LL) rfl,
          castWeierstrassMap_some (hL_zmod a) (hL_zmod b) _ _ _ _ _ hns_LL rfl]
        simp only [heval_K']
    dsimp only [Φ]
    rw [map_add, shortWeierstrassPointMap_langPtK (eval P) (heval_zmod P) Pgen,
      hPgen_img, hR₀_img, map_add (langPtK (LaurentSeries L)),
      ← shortWeierstrassPointMap_langPtK (algebraMap L (LaurentSeries L)) hL_zmod P_zmod,
      add_assoc, ← map_add]
  have hΦ_ne0 : Φ ≠ 0 := by
    intro h0
    have hm := hmap_Φ 0
    dsimp only at hm
    rw [h0, map_zero] at hm
    obtain ⟨XL, YL, hnsL, hL_eq, hXL_ord, _⟩ := langPtK_ptO_spec hp5 (K := L) h2L a b
    set S₀ := langPtK L (castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
        (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm (AddMonoidHom.id _)
        (0 : (shortWeierstrass aL bL).toAffine.Point)) +
      castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
        (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm
        (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀
    rw [hL_eq] at hm
    cases hS₀ : S₀ with
    | zero =>
      rw [hS₀, show (WeierstrassCurve.Affine.Point.zero : (shortWeierstrass (algebraMap (ZMod p) L a)
        (algebraMap (ZMod p) L b)).toAffine.Point) = 0 from rfl, map_zero, add_zero] at hm
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ hm.symm
    | some xS yS hS =>
      rw [hS₀] at hm
      have hnsS : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries L) a)
          (algebraMap (ZMod p) (LaurentSeries L) b)).toAffine.Nonsingular
          (algebraMap L (LaurentSeries L) xS) (algebraMap L (LaurentSeries L) yS) := by
        have h := (shortWeierstrass_nonsingular_map_iff (algebraMap L (LaurentSeries L)) _ _ _ _).mpr hS
        rwa [hL_zmod a, hL_zmod b] at h
      rw [castWeierstrassMap_some (hL_zmod a) (hL_zmod b) _ _ _ _ _ hnsS rfl] at hm
      have hne_X : XL ≠ algebraMap L (LaurentSeries L) xS := by
        intro heq
        rw [heq, algebraMap_laurent_eq_C] at hXL_ord
        have hge := orderTop_C_ge_zero xS
        rw [hXL_ord] at hge
        exact absurd hge (by decide)
      rw [WeierstrassCurve.Affine.Point.add_of_X_ne hne_X] at hm
      exact WeierstrassCurve.Affine.Point.some_ne_zero _ hm.symm
  rcases hΦ_some : Φ with _ | ⟨Xphi, Yphi, hnsPhi⟩
  · exact absurd hΦ_some hΦ_ne0
  refine ⟨Xphi, Yphi, fun P => ?_⟩
  have hns_φPhi : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries L) a)
      (algebraMap (ZMod p) (LaurentSeries L) b)).toAffine.Nonsingular (eval P Xphi) (eval P Yphi) := by
    have h := (shortWeierstrass_nonsingular_map_iff (eval P) _ _ _ _).mpr hnsPhi
    rwa [heval_zmod P a, heval_zmod P b] at h
  refine ⟨hns_φPhi, ?_⟩
  have hm := hmap_Φ P
  rw [hΦ_some, castWeierstrassMap_some (heval_zmod P a) (heval_zmod P b) _ _ _ _ _ hns_φPhi rfl] at hm
  exact hm

/-- Helper for `exists_langRatFn_spec`: instantiates `exists_langPhi_of_generic` on the concrete
function field `FE = FractionRing (EllipticCoordRing K 1 aK bK)`. -/
private lemma exists_langPhi_coords (hp5 : 5 ≤ p)
    {K : Type*} [Field K] [CharP K p] [Algebra (ZMod p) K]
    (a b : ZMod p)
    (R₀ : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point) :
    let aK := algebraMap (ZMod p) K a
    let bK := algebraMap (ZMod p) K b
    let L := AlgebraicClosure K
    let aL := algebraMap K L aK
    let bL := algebraMap K L bK
    have hcharL : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    have hcharLL : CharP (LaurentSeries L) p :=
      charP_of_injective_algebraMap (algebraMap L (LaurentSeries L)).injective p
    have h2L : (2 : L) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff L p 2).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hdvd; omega
    let ptO_zmod : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries L) a)
        (algebraMap (ZMod p) (LaurentSeries L) b)).toAffine.Point :=
      WeierstrassCurve.Affine.Point.some
        (xO (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b))
        (yO (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b))
        (by
          rw [← zmod_algebraMap_laurent (K := L) a, ← zmod_algebraMap_laurent (K := L) b]
          exact ptO_nonsingular h2L _ _)
    ∃ Xphi Yphi : FractionRing (EllipticCoordRing K 1 aK bK),
      ∀ P : (shortWeierstrass aL bL).toAffine.Point,
        let P_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm (AddMonoidHom.id _) P
        let R₀_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm
            (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀
        ∃ hns : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries L) a)
            (algebraMap (ZMod p) (LaurentSeries L) b)).toAffine.Nonsingular
            (ιField h2L P (mapFracHom (algebraMap K L) aK bK Xphi))
            (ιField h2L P (mapFracHom (algebraMap K L) aK bK Yphi)),
          WeierstrassCurve.Affine.Point.some
              (ιField h2L P (mapFracHom (algebraMap K L) aK bK Xphi))
              (ιField h2L P (mapFracHom (algebraMap K L) aK bK Yphi)) hns =
            langPtK (LaurentSeries L) ptO_zmod +
              castWeierstrassMap (algebraMap_laurent_zmod (K := L) a) (algebraMap_laurent_zmod (K := L) b)
                (shortWeierstrassPointMap (algebraMap L (LaurentSeries L)) _ _)
                (langPtK L P_zmod + R₀_zmod) := by
  intro aK bK L aL bL hcharL hcharLL h2L ptO_zmod
  have h2K : (2 : K) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd; omega
  let FE := FractionRing (EllipticCoordRing K 1 aK bK)
  have hcharFE : CharP FE p := charP_of_injective_algebraMap (algebraMap K FE).injective p
  let _ : Algebra (ZMod p) FE := ZMod.algebra FE p
  have hFE_zmod : ∀ r : ZMod p, algebraMap K FE (algebraMap (ZMod p) K r) = algebraMap (ZMod p) FE r := fun r => by
    rw [← ZMod.natCast_zmod_val r, map_natCast, map_natCast, map_natCast]
  let Xgen : FE := algebraMap (EllipticCoordRing K 1 aK bK) FE ⟨X, 0⟩
  let Ygen : FE := algebraMap (EllipticCoordRing K 1 aK bK) FE ⟨0, 1⟩
  have hgen_eq : Ygen ^ 2 = Xgen ^ 3 + algebraMap (ZMod p) FE a * Xgen + algebraMap (ZMod p) FE b := by
    rw [← hFE_zmod a, ← hFE_zmod b,
      IsScalarTower.algebraMap_apply K (EllipticCoordRing K 1 aK bK) FE,
      IsScalarTower.algebraMap_apply K (EllipticCoordRing K 1 aK bK) FE]
    dsimp only [Xgen, Ygen]
    rw [← map_pow, ← map_pow, ← map_mul, ← map_add, ← map_add]
    congr 1
    have hX2 : (⟨X, 0⟩ : EllipticCoordRing K 1 aK bK) ^ 2 = ⟨X ^ 2, 0⟩ := by
      rw [pow_two]; apply EllipticCoordRing.ext
      · change X * X + EllipticCoordRing.H 1 aK bK * 0 * 0 = X ^ 2; ring
      · change X * 0 + 0 * X = 0; ring
    have hX3 : (⟨X, 0⟩ : EllipticCoordRing K 1 aK bK) ^ 3 = ⟨X ^ 3, 0⟩ := by
      rw [pow_succ, hX2]; apply EllipticCoordRing.ext
      · change X ^ 2 * X + EllipticCoordRing.H 1 aK bK * 0 * 0 = X ^ 3; ring
      · change X ^ 2 * 0 + 0 * X = 0; ring
    have hY2 : (⟨0, 1⟩ : EllipticCoordRing K 1 aK bK) ^ 2 = ⟨X ^ 3 + C aK * X + C bK, 0⟩ := by
      rw [pow_two]; apply EllipticCoordRing.ext
      · change (0 : K[X]) * 0 + EllipticCoordRing.H 1 aK bK * 1 * 1 = X ^ 3 + C aK * X + C bK
        unfold EllipticCoordRing.H; simp
      · change (0 : K[X]) * 1 + 1 * 0 = 0; ring
    rw [hY2, hX3]
    apply EllipticCoordRing.ext
    · change X ^ 3 + C aK * X + C bK = (X ^ 3 + (C aK * X + EllipticCoordRing.H 1 aK bK * 0 * 0)) + C bK
      ring
    · change (0 : K[X]) = (0 + (C aK * 0 + 0 * X)) + 0
      ring
  have hgen_ns : (shortWeierstrass (algebraMap (ZMod p) FE a) (algebraMap (ZMod p) FE b)).toAffine.Nonsingular
      Xgen Ygen := by
    rw [shortWeierstrass_nonsingular_iff]
    refine ⟨hgen_eq, Or.inr ?_⟩
    have h2FE : (2 : FE) ≠ 0 := by
      have : (2 : FE) = algebraMap K FE 2 := (map_ofNat (algebraMap K FE) 2).symm
      rw [this]; exact (map_ne_zero_iff _ (algebraMap K FE).injective).mpr h2K
    have hY_ne : Ygen ≠ 0 := by
      intro h0
      have h1 : (⟨0, 1⟩ : EllipticCoordRing K 1 aK bK) = 0 :=
        IsFractionRing.injective _ _ (h0.trans (map_zero _).symm)
      have h2' := congrArg EllipticCoordRing.snd h1
      exact one_ne_zero h2'
    exact mul_ne_zero h2FE hY_ne
  let eval : (shortWeierstrass aL bL).toAffine.Point → (FE →+* LaurentSeries L) := fun P =>
    (ιField h2L P).toRingHom.comp (mapFracHom (algebraMap K L) aK bK)
  have heval_K : ∀ P r, eval P (algebraMap K FE r) = algebraMap L (LaurentSeries L) (algebraMap K L r) := fun P r => by
    dsimp only [eval]
    rw [RingHom.comp_apply, mapFracHom_algebraMap_base, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  have heval_X : ∀ P, eval P Xgen = laurentPtX h2L P := fun P => by
    dsimp only [eval, Xgen]
    rw [RingHom.comp_apply, mapFracHom_algebraMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ιField_algebraMap]
    have hmapX : EllipticCoordRing.mapRingHom (algebraMap K L) aK bK ⟨X, 0⟩ = ⟨X, 0⟩ := by
      apply EllipticCoordRing.ext <;> simp [EllipticCoordRing.mapRingHom]
    rw [hmapX, ιRing_X]
  have heval_Y : ∀ P, eval P Ygen = laurentPtY h2L P := fun P => by
    dsimp only [eval, Ygen]
    rw [RingHom.comp_apply, mapFracHom_algebraMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ιField_algebraMap]
    have hmapY : EllipticCoordRing.mapRingHom (algebraMap K L) aK bK ⟨0, 1⟩ = ⟨0, 1⟩ := by
      apply EllipticCoordRing.ext <;> simp [EllipticCoordRing.mapRingHom]
    rw [hmapY, ιRing_Y]
  exact exists_langPhi_of_generic hp5 a b R₀ (algebraMap K FE) hFE_zmod Xgen Ygen hgen_ns h2L eval heval_K heval_X heval_Y

/-- Existence & exact local valuations of the Lang rational function `fP0_c = ξ x(L(Q) + R₀) + η y(L(Q) + R₀) + c`
in `FractionRing (EllipticCoordRing K 1 aK bK)`! -/
theorem exists_langRatFn_spec (hp5 : 5 ≤ p)
    {K : Type*} [Field K] [CharP K p] [Algebra (ZMod p) K]
    (a b : ZMod p)
    (R₀ : (shortWeierstrass (algebraMap (ZMod p) K a) (algebraMap (ZMod p) K b)).toAffine.Point)
    (ξ η : ZMod p) (hξη : ξ ≠ 0 ∨ η ≠ 0) (c : K) :
    let aK := algebraMap (ZMod p) K a
    let bK := algebraMap (ZMod p) K b
    let L := AlgebraicClosure K
    let aL := algebraMap K L aK
    let bL := algebraMap K L bK
    let mInf : ℕ := if η ≠ 0 then 3 else 2
    have h2L : (2 : L) ≠ 0 := by
      have hcharL : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
      intro h0
      have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff L p 2).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hdvd; omega
    ∃ fP0_c : FractionRing (EllipticCoordRing K 1 aK bK),
      (∀ P : (shortWeierstrass aL bL).toAffine.Point,
        let P_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm (AddMonoidHom.id _) P
        let R₀_zmod : (shortWeierstrass (algebraMap (ZMod p) L a) (algebraMap (ZMod p) L b)).toAffine.Point :=
          castWeierstrassMap (IsScalarTower.algebraMap_apply (ZMod p) K L a).symm
            (IsScalarTower.algebraMap_apply (ZMod p) K L b).symm
            (shortWeierstrassPointMap (algebraMap K L) aK bK) R₀
        let S := langPtK L P_zmod + R₀_zmod
        (S = 0 → (ιField h2L P (mapFracHom (algebraMap K L) aK bK fP0_c)).orderTop =
          ((-(mInf : ℤ) : ℤ) : WithTop ℤ)) ∧
        (∀ xS yS hS, S = WeierstrassCurve.Affine.Point.some xS yS hS →
          ((0 : ℤ) : WithTop ℤ) ≤ (ιField h2L P (mapFracHom (algebraMap K L) aK bK fP0_c)).orderTop ∧
          (ιField h2L P (mapFracHom (algebraMap K L) aK bK fP0_c)).coeff 0 =
            algebraMap (ZMod p) L ξ * xS + algebraMap (ZMod p) L η * yS + algebraMap K L c)) := by
  intro aK bK L aL bL mInf h2L
  let FE := FractionRing (EllipticCoordRing K 1 aK bK)
  have hcharL : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hcharLL : CharP (LaurentSeries L) p :=
    charP_of_injective_algebraMap (algebraMap L (LaurentSeries L)).injective p
  have hL_zmod : ∀ r : ZMod p,
      algebraMap L (LaurentSeries L) (algebraMap (ZMod p) L r) =
        algebraMap (ZMod p) (LaurentSeries L) r :=
    algebraMap_laurent_zmod (K := L)
  obtain ⟨Xphi, Yphi, hPhi_spec⟩ := exists_langPhi_coords hp5 a b R₀
  let fP0_c : FE := algebraMap K FE (algebraMap (ZMod p) K ξ) * Xphi +
      algebraMap K FE (algebraMap (ZMod p) K η) * Yphi + algebraMap K FE c
  refine ⟨fP0_c, fun P => ?_⟩
  intro P_zmod R₀_zmod S
  let φ : FE →+* LaurentSeries L :=
    (ιField h2L P).toRingHom.comp (mapFracHom (algebraMap K L) aK bK)
  have hφ_K : ∀ r : K, φ (algebraMap K FE r) = HahnSeries.C (algebraMap K L r) := fun r => by
    dsimp only [φ]
    rw [RingHom.comp_apply, mapFracHom_algebraMap_base, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, AlgHom.commutes, algebraMap_laurent_eq_C]
  let Ximg : LaurentSeries L := ιField h2L P (mapFracHom (algebraMap K L) aK bK Xphi)
  let Yimg : LaurentSeries L := ιField h2L P (mapFracHom (algebraMap K L) aK bK Yphi)
  have hφ_f : ιField h2L P (mapFracHom (algebraMap K L) aK bK fP0_c) =
      HahnSeries.C (algebraMap (ZMod p) L ξ) * Ximg +
      HahnSeries.C (algebraMap (ZMod p) L η) * Yimg +
      HahnSeries.C (algebraMap K L c) := by
    change φ fP0_c = _
    dsimp only [fP0_c]
    rw [map_add, map_add, map_mul, map_mul, hφ_K, hφ_K, hφ_K,
      ← IsScalarTower.algebraMap_apply (ZMod p) K L ξ,
      ← IsScalarTower.algebraMap_apply (ZMod p) K L η]
    rfl
  obtain ⟨hns_φPhi, hm⟩ := hPhi_spec P
  obtain ⟨XL, YL, hnsL, hL_eq, hXL_ord, hYL_ord⟩ := langPtK_ptO_spec hp5 (K := L) h2L a b
  rw [hL_eq] at hm
  constructor
  · -- Case 1: `S = 0` (`P ∈ SInf`): `orderTop = -mInf`!
    intro hS0
    have hS0' : langPtK L P_zmod + R₀_zmod = 0 := hS0
    rw [hS0', map_zero, add_zero] at hm
    rcases WeierstrassCurve.Affine.Point.some.inj hm with ⟨hXeq, hYeq⟩
    rw [hφ_f]
    dsimp only [Ximg, Yimg]
    rw [hXeq, hYeq]
    by_cases hη : η ≠ 0
    · have hmInf : mInf = 3 := ite_eq_left hη
      rw [hmInf]
      have hηL : algebraMap (ZMod p) L η ≠ 0 := (map_ne_zero_iff _ (algebraMap (ZMod p) L).injective).mpr hη
      have htY : (HahnSeries.C (algebraMap (ZMod p) L η) * YL).orderTop = ((-3 : ℤ) : WithTop ℤ) := by
        rw [HahnSeries.orderTop_mul, orderTop_C_of_ne hηL, hYL_ord]; rfl
      have htX : ((-3 : ℤ) : WithTop ℤ) < (HahnSeries.C (algebraMap (ZMod p) L ξ) * XL).orderTop := by
        rw [HahnSeries.orderTop_mul, hXL_ord]
        exact lt_of_lt_of_le (by decide : ((-3 : ℤ) : WithTop ℤ) < ((0 : ℤ) : WithTop ℤ) + (-2 : ℤ))
          (add_le_add (orderTop_C_ge_zero _) le_rfl)
      have htC : ((-3 : ℤ) : WithTop ℤ) < (HahnSeries.C (algebraMap K L c) : LaurentSeries L).orderTop :=
        lt_of_lt_of_le (by decide) (orderTop_C_ge_zero _)
      have hrew : HahnSeries.C (algebraMap (ZMod p) L ξ) * XL +
            HahnSeries.C (algebraMap (ZMod p) L η) * YL + HahnSeries.C (algebraMap K L c) =
          HahnSeries.C (algebraMap (ZMod p) L η) * YL +
            (HahnSeries.C (algebraMap (ZMod p) L ξ) * XL + HahnSeries.C (algebraMap K L c)) := by ring
      rw [hrew, HahnSeries.orderTop_add_eq_left (by rw [htY]; exact orderTop_add_gt_of htX htC), htY]
      rfl
    · push Not at hη
      have hmInf : mInf = 2 := ite_eq_right (not_not.mpr hη)
      have hξ : ξ ≠ 0 := hξη.resolve_right (not_not.mpr hη)
      have hξL : algebraMap (ZMod p) L ξ ≠ 0 := (map_ne_zero_iff _ (algebraMap (ZMod p) L).injective).mpr hξ
      rw [hmInf, hη, map_zero, map_zero, zero_mul, add_zero]
      have htX : (HahnSeries.C (algebraMap (ZMod p) L ξ) * XL).orderTop = ((-2 : ℤ) : WithTop ℤ) := by
        rw [HahnSeries.orderTop_mul, orderTop_C_of_ne hξL, hXL_ord]; rfl
      have htC : ((-2 : ℤ) : WithTop ℤ) < (HahnSeries.C (algebraMap K L c) : LaurentSeries L).orderTop :=
        lt_of_lt_of_le (by decide) (orderTop_C_ge_zero _)
      rw [HahnSeries.orderTop_add_eq_left (by rwa [htX]), htX]; rfl
  · -- Case 2: `S = Point.some xS yS hS` (`P ∉ SInf`): `orderTop ≥ 0` and `coeff 0 = ξ xS + η yS + c`!
    intro xS yS hS hSeq
    have hSeq' : langPtK L P_zmod + R₀_zmod = WeierstrassCurve.Affine.Point.some xS yS hS := hSeq
    rw [hSeq'] at hm
    have hnsS : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries L) a)
        (algebraMap (ZMod p) (LaurentSeries L) b)).toAffine.Nonsingular
        (HahnSeries.C xS) (HahnSeries.C yS) := by
      have h := (shortWeierstrass_nonsingular_map_iff (algebraMap L (LaurentSeries L)) _ _ _ _).mpr hS
      rwa [hL_zmod a, hL_zmod b, algebraMap_laurent_eq_C, algebraMap_laurent_eq_C] at h
    rw [castWeierstrassMap_some (hL_zmod a) (hL_zmod b) _ _ _ _ _
      (by simpa only [algebraMap_laurent_eq_C] using hnsS) rfl] at hm
    simp only [algebraMap_laurent_eq_C] at hm
    have hS_iff := (shortWeierstrass_nonsingular_iff _ _ xS yS).mp hS
    have hL_eq_C : YL ^ 2 = XL ^ 3 + HahnSeries.C (algebraMap (ZMod p) L a) * XL +
        HahnSeries.C (algebraMap (ZMod p) L b) := by
      have h := (shortWeierstrass_equation_iff _ _ _ _).mp hnsL.1
      rwa [← hL_zmod a, ← hL_zmod b, algebraMap_laurent_eq_C, algebraMap_laurent_eq_C] at h
    obtain ⟨hneX, hx1, hx2, hy1, _⟩ := add_const_laurent_orders h2L hS_iff.1 hS_iff.2 hL_eq_C hXL_ord hYL_ord
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne hneX] at hm
    rcases WeierstrassCurve.Affine.Point.some.inj hm with ⟨hXeq, hYeq⟩
    have hsl : (shortWeierstrass (algebraMap (ZMod p) (LaurentSeries L) a)
        (algebraMap (ZMod p) (LaurentSeries L) b)).toAffine.slope XL (HahnSeries.C xS) YL (HahnSeries.C yS) =
        (YL - HahnSeries.C yS) / (XL - HahnSeries.C xS) := by
      unfold WeierstrassCurve.Affine.slope; rw [ite_eq_right hneX]
    have hdx : ((1 : ℤ) : WithTop ℤ) ≤ (Ximg - HahnSeries.C xS).orderTop := by
      change ((1 : ℤ) : WithTop ℤ) ≤ (ιField h2L P (mapFracHom (algebraMap K L) aK bK Xphi) - HahnSeries.C xS).orderTop
      rw [hXeq, shortWeierstrass_addX, hsl]
      by_cases hy : yS = 0
      · rw [hx2 hy]; decide
      · rw [hx1 hy]
    have hdy : ((1 : ℤ) : WithTop ℤ) ≤ (Yimg - HahnSeries.C yS).orderTop := by
      change ((1 : ℤ) : WithTop ℤ) ≤ (ιField h2L P (mapFracHom (algebraMap K L) aK bK Yphi) - HahnSeries.C yS).orderTop
      rw [hYeq, shortWeierstrass_addY, hsl]; exact hy1
    have hdiff : ιField h2L P (mapFracHom (algebraMap K L) aK bK fP0_c) -
        HahnSeries.C (algebraMap (ZMod p) L ξ * xS + algebraMap (ZMod p) L η * yS + algebraMap K L c) =
        HahnSeries.C (algebraMap (ZMod p) L ξ) * (Ximg - HahnSeries.C xS) +
        HahnSeries.C (algebraMap (ZMod p) L η) * (Yimg - HahnSeries.C yS) := by
      rw [hφ_f]; simp only [map_add, map_mul]; ring
    have hdiff_ge1 : ((1 : ℤ) : WithTop ℤ) ≤
        (ιField h2L P (mapFracHom (algebraMap K L) aK bK fP0_c) -
          HahnSeries.C (algebraMap (ZMod p) L ξ * xS + algebraMap (ZMod p) L η * yS + algebraMap K L c)).orderTop := by
      rw [hdiff]
      exact orderTop_add_ge
        (by simpa only [zero_add] using orderTop_mul_ge (dx := 0) (dy := 1) (orderTop_C_ge_zero (algebraMap (ZMod p) L ξ)) hdx)
        (by simpa only [zero_add] using orderTop_mul_ge (dx := 0) (dy := 1) (orderTop_C_ge_zero (algebraMap (ZMod p) L η)) hdy)
    have hrew : ιField h2L P (mapFracHom (algebraMap K L) aK bK fP0_c) =
        HahnSeries.C (algebraMap (ZMod p) L ξ * xS + algebraMap (ZMod p) L η * yS + algebraMap K L c) +
        (ιField h2L P (mapFracHom (algebraMap K L) aK bK fP0_c) -
          HahnSeries.C (algebraMap (ZMod p) L ξ * xS + algebraMap (ZMod p) L η * yS + algebraMap K L c)) := by ring
    refine ⟨?_, ?_⟩
    · rw [hrew]
      exact orderTop_add_ge (orderTop_C_ge_zero _) (le_trans (by decide) hdiff_ge1)
    · have h0 : (ιField h2L P (mapFracHom (algebraMap K L) aK bK fP0_c) -
          HahnSeries.C (algebraMap (ZMod p) L ξ * xS + algebraMap (ZMod p) L η * yS + algebraMap K L c)).coeff 0 = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by decide : ((0 : ℤ) : WithTop ℤ) < (1 : ℤ)) hdiff_ge1)
      rw [hrew, HahnSeries.coeff_add, h0, add_zero, HahnSeries.C_apply, HahnSeries.coeff_single, ite_eq_left rfl]

end LangRationalFunction

end LangFunctionAndDenominator



end Section6MultiPoleEngine

end RieszWeilMC
