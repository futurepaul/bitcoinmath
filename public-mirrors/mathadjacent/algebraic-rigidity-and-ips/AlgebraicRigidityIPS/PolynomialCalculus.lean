module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Interval
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic.NormNum.Prime
public import AlgebraicRigidityIPS.Statements.PolynomialCalculus

@[expose] public section

namespace AlgebraicRigidityIPS.PolynomialCalculus

private theorem totalDegree_C_mul_le {K : Type*} [Field K] {σ : Type*}
    (a : K) (p : MvPolynomial σ K) :
    (MvPolynomial.C a * p).totalDegree ≤ p.totalDegree := by
  calc (MvPolynomial.C a * p).totalDegree
      ≤ (MvPolynomial.C a : MvPolynomial σ K).totalDegree + p.totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ = p.totalDegree := by simp

private theorem totalDegree_X_mul_le {K : Type*} [Field K] {σ : Type*}
    (v : σ) (p : MvPolynomial σ K) :
    (MvPolynomial.X v * p).totalDegree ≤ p.totalDegree + 1 := by
  calc (MvPolynomial.X v * p).totalDegree
      ≤ (MvPolynomial.X v : MvPolynomial σ K).totalDegree + p.totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 1 + p.totalDegree := by
        have hX : (MvPolynomial.X v : MvPolynomial σ K).totalDegree ≤ 1 := by
          rw [MvPolynomial.totalDegree_X]
        omega
    _ = p.totalDegree + 1 := Nat.add_comm _ _

private theorem finsupp_sum_add_deg {σ : Type*} (a b : σ →₀ ℕ) :
    (a + b).sum (fun _ e => e) = a.sum (fun _ e => e) + b.sum (fun _ e => e) :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private theorem finsupp_card_le_sum_deg {σ : Type*} (a : σ →₀ ℕ) :
    a.support.card ≤ a.sum (fun _ e => e) := by
  rw [Finsupp.sum]
  calc a.support.card
      = ∑ _v ∈ a.support, 1 := by simp
    _ ≤ ∑ v ∈ a.support, a v := Finset.sum_le_sum fun v hv =>
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)

private noncomputable def topHomog {K : Type*} [Field K] {σ : Type*}
    (p : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ a ∈ p.support.filter (fun a => a.sum (fun _ e => e) = p.totalDegree),
    MvPolynomial.monomial a (p.coeff a)

private theorem coeff_topHomog {K : Type*} [Field K] {σ : Type*}
    (p : MvPolynomial σ K) (a : σ →₀ ℕ) :
    (topHomog p).coeff a = if a.sum (fun _ e => e) = p.totalDegree then p.coeff a else 0 := by
  classical
  unfold topHomog
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases ha : a.sum (fun _ e => e) = p.totalDegree
  · simp only [ha, ↓reduceIte]
    by_cases hmem : a ∈ p.support
    · rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨hmem, ha⟩)
    · have hc0 : p.coeff a = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [hc0]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hba : b ≠ a := fun h => hmem (h ▸ (Finset.mem_filter.mp hb).1)
      simp [hba]
  · simp only [ha, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hba : b ≠ a := fun h => ha (h ▸ (Finset.mem_filter.mp hb).2)
    simp [hba]

private theorem topHomog_ne_zero {K : Type*} [Field K] {σ : Type*}
    {p : MvPolynomial σ K} (hp : p ≠ 0) : topHomog p ≠ 0 := by
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_max_image p.support (fun s => s.sum fun _ e => e) hne
  have hdeg : a.sum (fun _ e => e) = p.totalDegree := by
    apply le_antisymm
    · exact MvPolynomial.le_totalDegree ha_mem
    · unfold MvPolynomial.totalDegree
      exact Finset.sup_le ha_max
  intro h0
  have hc := congrArg (fun q => q.coeff a) h0
  simp [coeff_topHomog, hdeg] at hc
  exact MvPolynomial.mem_support_iff.mp ha_mem hc

/-- Over any field `K`, the total degree of a product of two nonzero multivariate polynomials
equals the sum of their total degrees. -/
theorem totalDegree_mul_of_ne_zero {K : Type*} [Field K] {σ : Type*}
    {p q : MvPolynomial σ K} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  classical
  apply le_antisymm (MvPolynomial.totalDegree_mul p q)
  have hP : topHomog p ≠ 0 := topHomog_ne_zero hp
  have hQ : topHomog q ≠ 0 := topHomog_ne_zero hq
  have hPQ : topHomog p * topHomog q ≠ 0 := mul_ne_zero hP hQ
  obtain ⟨c, hc⟩ := MvPolynomial.support_nonempty.mpr hPQ
  have hc_ne : (topHomog p * topHomog q).coeff c ≠ 0 := MvPolynomial.mem_support_iff.mp hc
  have hc_deg : c.sum (fun _ e => e) = p.totalDegree + q.totalDegree := by
    rw [MvPolynomial.coeff_mul] at hc_ne
    obtain ⟨ab, hab_mem, hab_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc_ne
    have hsum_eq : ab.1 + ab.2 = c := Finset.mem_antidiagonal.mp hab_mem
    have ha_ne : (topHomog p).coeff ab.1 ≠ 0 := left_ne_zero_of_mul hab_ne
    have hb_ne : (topHomog q).coeff ab.2 ≠ 0 := right_ne_zero_of_mul hab_ne
    rw [coeff_topHomog] at ha_ne hb_ne
    have ha_d : ab.1.sum (fun _ e => e) = p.totalDegree := by
      by_contra h; simp [h] at ha_ne
    have hb_d : ab.2.sum (fun _ e => e) = q.totalDegree := by
      by_contra h; simp [h] at hb_ne
    rw [← hsum_eq, finsupp_sum_add_deg, ha_d, hb_d]
  have hcoeff_eq : (p * q).coeff c = (topHomog p * topHomog q).coeff c := by
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hsum_eq : ab.1 + ab.2 = c := Finset.mem_antidiagonal.mp hab
    rw [coeff_topHomog, coeff_topHomog]
    by_cases ha : ab.1 ∈ p.support
    · by_cases hb : ab.2 ∈ q.support
      · have hda : ab.1.sum (fun _ e => e) ≤ p.totalDegree := MvPolynomial.le_totalDegree ha
        have hdb : ab.2.sum (fun _ e => e) ≤ q.totalDegree := MvPolynomial.le_totalDegree hb
        have htot : ab.1.sum (fun _ e => e) + ab.2.sum (fun _ e => e) =
            p.totalDegree + q.totalDegree := by
          rw [← finsupp_sum_add_deg, hsum_eq, hc_deg]
        have heqa : ab.1.sum (fun _ e => e) = p.totalDegree := by omega
        have heqb : ab.2.sum (fun _ e => e) = q.totalDegree := by omega
        simp [heqa, heqb]
      · have hqb : q.coeff ab.2 = 0 := MvPolynomial.notMem_support_iff.mp hb
        simp [hqb]
    · have hpa : p.coeff ab.1 = 0 := MvPolynomial.notMem_support_iff.mp ha
      simp [hpa]
  have hc_pq : c ∈ (p * q).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff_eq]
    exact hc_ne
  rw [← hc_deg]
  exact MvPolynomial.le_totalDegree hc_pq

theorem NSProof.term_totalDegree_le {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : NSProof K m axioms) (i : Fin r) :
    (pf.cofactors i * axioms i).totalDegree ≤ pf.degree :=
  Finset.le_sup (f := fun j => (pf.cofactors j * axioms j).totalDegree) (Finset.mem_univ i)

/-- Maximum `totalDegree` across all lines of a list of polynomials. -/
noncomputable def listMaxTotalDegree {K : Type*} [Field K] {m : ℕ} :
    List (MvPolynomial (Fin m) K) → ℕ
  | [] => 0
  | p :: ps => max p.totalDegree (listMaxTotalDegree ps)

private theorem le_listMaxTotalDegree {K : Type*} [Field K] {m : ℕ} :
    ∀ {l : List (MvPolynomial (Fin m) K)} {p : MvPolynomial (Fin m) K},
      p ∈ l → p.totalDegree ≤ listMaxTotalDegree l
  | [], _, hp => nomatch hp
  | q :: qs, p, hp => by
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (le_listMaxTotalDegree hmem) (le_max_right _ _)

private theorem listMaxTotalDegree_le {K : Type*} [Field K] {m : ℕ} :
    ∀ {l : List (MvPolynomial (Fin m) K)} {d : ℕ},
      (∀ p ∈ l, p.totalDegree ≤ d) → listMaxTotalDegree l ≤ d
  | [], _, _ => Nat.zero_le _
  | q :: _qs, _d, h =>
    max_le (h q (List.mem_cons_self ..))
      (listMaxTotalDegree_le fun p hp => h p (List.mem_cons_of_mem _ hp))

/-- **Polynomial Calculus Degree**: maximum `totalDegree` across all lines in `pf`. -/
noncomputable def PCProof.degree {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : PCProof K m axioms) : ℕ :=
  listMaxTotalDegree pf.lines

theorem PCProof.line_totalDegree_le {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : PCProof K m axioms)
    {p : MvPolynomial (Fin m) K} (hp : p ∈ pf.lines) :
    p.totalDegree ≤ pf.degree :=
  le_listMaxTotalDegree hp

theorem polyVarDegree_le_totalDegree {K : Type*} [Field K] {m : ℕ}
    (p : MvPolynomial (Fin m) K) :
    polyVarDegree p ≤ p.totalDegree := by
  unfold polyVarDegree MvPolynomial.totalDegree
  exact Finset.sup_mono_fun fun μ _ => finsupp_card_le_sum_deg μ

private theorem le_foldr_varDegree {K : Type*} [Field K] {m : ℕ} :
    ∀ {l : List (MvPolynomial (Fin m) K)} {p : MvPolynomial (Fin m) K},
      p ∈ l → polyVarDegree p ≤ l.foldr (fun q acc => max (polyVarDegree q) acc) 0
  | [], _, hp => nomatch hp
  | q :: qs, p, hp => by
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (le_foldr_varDegree hmem) (le_max_right _ _)

private theorem foldr_varDegree_le {K : Type*} [Field K] {m : ℕ} :
    ∀ {l : List (MvPolynomial (Fin m) K)} {d : ℕ},
      (∀ p ∈ l, polyVarDegree p ≤ d) →
      l.foldr (fun q acc => max (polyVarDegree q) acc) 0 ≤ d
  | [], _, _ => Nat.zero_le _
  | q :: _qs, _d, h =>
    max_le (h q (List.mem_cons_self ..))
      (foldr_varDegree_le fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem PCProof.line_varDegree_le {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : PCProof K m axioms)
    {p : MvPolynomial (Fin m) K} (hp : p ∈ pf.lines) :
    polyVarDegree p ≤ pf.varDegree :=
  le_foldr_varDegree hp

theorem PCProof.varDegree_le_degree {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : PCProof K m axioms) :
    pf.varDegree ≤ pf.degree :=
  foldr_varDegree_le fun p hp =>
    le_trans (polyVarDegree_le_totalDegree p) (pf.line_totalDegree_le hp)

/-- The `Finset` of all distinct monomials appearing anywhere in `pf.lines`. -/
noncomputable def PCProof.allMonomials {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : PCProof K m axioms) :
    Finset (Fin m →₀ ℕ) :=
  pf.lines.foldr (fun p acc => p.support ∪ acc) ∅

private theorem mem_foldr_support {K : Type*} [Field K] {m : ℕ} :
    ∀ {l : List (MvPolynomial (Fin m) K)} {μ : Fin m →₀ ℕ},
      μ ∈ l.foldr (fun p acc => p.support ∪ acc) ∅ ↔ ∃ p ∈ l, μ ∈ p.support
  | [], _ => by simp
  | q :: qs, μ => by
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, mem_foldr_support]
    constructor
    · rintro (hq | ⟨p, hp, hμ⟩)
      · exact ⟨q, Or.inl rfl, hq⟩
      · exact ⟨p, Or.inr hp, hμ⟩
    · rintro ⟨p, rfl | hp, hμ⟩
      · exact Or.inl hμ
      · exact Or.inr ⟨p, hp, hμ⟩

theorem PCProof.mem_allMonomials_iff {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : PCProof K m axioms) (μ : Fin m →₀ ℕ) :
    μ ∈ pf.allMonomials ↔ ∃ p ∈ pf.lines, μ ∈ p.support :=
  mem_foldr_support

private theorem card_foldr_support_le_sum {K : Type*} [Field K] {m : ℕ} :
    ∀ (l : List (MvPolynomial (Fin m) K)),
      (l.foldr (fun (p : MvPolynomial (Fin m) K) acc => p.support ∪ acc) ∅).card ≤
        (l.map fun p => p.support.card).sum
  | [] => by simp
  | q :: qs => by
    simp only [List.map_cons, List.sum_cons]
    exact le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add_left (card_foldr_support_le_sum qs) _)

theorem PCProof.allMonomials_card_le_monomialSize {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : PCProof K m axioms) :
    pf.allMonomials.card ≤ pf.monomialSize :=
  card_foldr_support_le_sum pf.lines

theorem PCProof.one_mem_lines {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K} (pf : PCProof K m axioms) :
    (1 : MvPolynomial (Fin m) K) ∈ pf.lines :=
  List.mem_of_getLast? pf.refutes

/-- `PCDerivable axioms d p` holds when `p` is the final line of a valid degree-`≤ d` Polynomial
Calculus derivation from `axioms`. -/
def PCDerivable {K : Type*} [Field K] {m r : ℕ}
    (axioms : Fin r → MvPolynomial (Fin m) K) (d : ℕ) (p : MvPolynomial (Fin m) K) : Prop :=
  ∃ lines : List (MvPolynomial (Fin m) K),
    IsPCValid axioms lines ∧ (∀ q ∈ lines, q.totalDegree ≤ d) ∧ lines.getLast? = some p

private theorem pcStep_append_right {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    {l₁ l₂ : List (MvPolynomial (Fin m) K)} {idx : ℕ} {p : MvPolynomial (Fin m) K}
    (hstep : PCStep K m r axioms l₁ idx p) :
    PCStep K m r axioms (l₁ ++ l₂) idx p := by
  rcases hstep with
    ⟨i, hp⟩ | ⟨a, b, j, k, hj, hk, hj_lt, hk_lt, hp⟩ | ⟨v, j, hj, hj_lt, hp⟩
  · exact .axiom_ i hp
  · refine .linComb a b j k hj hk
      (Nat.lt_of_lt_of_le hj_lt (by simp))
      (Nat.lt_of_lt_of_le hk_lt (by simp)) ?_
    rw [List.getElem_append_left hj_lt, List.getElem_append_left hk_lt]
    exact hp
  · refine .varMul v j hj (Nat.lt_of_lt_of_le hj_lt (by simp)) ?_
    rw [List.getElem_append_left hj_lt]
    exact hp

private theorem pcStep_append_left {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    {l₁ l₂ : List (MvPolynomial (Fin m) K)} {idx : ℕ} {p : MvPolynomial (Fin m) K}
    (hstep : PCStep K m r axioms l₂ idx p) :
    PCStep K m r axioms (l₁ ++ l₂) (l₁.length + idx) p := by
  rcases hstep with
    ⟨i, hp⟩ | ⟨a, b, j, k, hj, hk, hj_lt, hk_lt, hp⟩ | ⟨v, j, hj, hj_lt, hp⟩
  · exact .axiom_ i hp
  · refine .linComb a b (l₁.length + j) (l₁.length + k) (by omega) (by omega)
      (by simp; omega) (by simp; omega) ?_
    rw [List.getElem_append_right (Nat.le_add_right _ _),
      List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    exact hp
  · refine .varMul v (l₁.length + j) (by omega) (by simp; omega) ?_
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    exact hp

private theorem isPCValid_append {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    {l₁ l₂ : List (MvPolynomial (Fin m) K)}
    (h₁ : IsPCValid axioms l₁) (h₂ : IsPCValid axioms l₂) :
    IsPCValid axioms (l₁ ++ l₂) := by
  intro idx hidx
  by_cases hlt : idx < l₁.length
  · rw [List.getElem_append_left hlt]
    exact pcStep_append_right (h₁ idx hlt)
  · have hge : l₁.length ≤ idx := Nat.le_of_not_lt hlt
    have hidx₂ : idx - l₁.length < l₂.length := by
      simp only [List.length_append] at hidx; omega
    have hstep := pcStep_append_left (l₁ := l₁) (h₂ (idx - l₁.length) hidx₂)
    have hadd : l₁.length + (idx - l₁.length) = idx := Nat.add_sub_cancel' hge
    rw [List.getElem_append_right hge]
    rwa [hadd] at hstep

private theorem list_getLast?_eq_some_getElem {α : Type*} {l : List α} {x : α}
    (h : l.getLast? = some x) :
    ∃ (hlt : l.length - 1 < l.length), l[l.length - 1] = x := by
  cases l with
  | nil => simp at h
  | cons a t =>
    have hne : (a :: t) ≠ [] := List.cons_ne_nil a t
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at h
    refine ⟨by simp, ?_⟩
    rw [← h, List.getLast_eq_getElem]

private theorem pcDerivable_axiom {K : Type*} [Field K] {m r d : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (i : Fin r) (hdeg : (axioms i).totalDegree ≤ d) :
    PCDerivable axioms d (axioms i) := by
  refine ⟨[axioms i], ?_, ?_, by simp⟩
  · intro idx hidx
    have h0 : idx = 0 := by simp at hidx; omega
    subst h0
    exact .axiom_ i rfl
  · intro q hq
    simp only [List.mem_singleton] at hq
    rw [hq]; exact hdeg

private theorem pcDerivable_varMul {K : Type*} [Field K] {m r d : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    {p : MvPolynomial (Fin m) K} (v : Fin m)
    (hp : PCDerivable axioms d p)
    (hdeg : (MvPolynomial.X v * p).totalDegree ≤ d) :
    PCDerivable axioms d (MvPolynomial.X v * p) := by
  rcases hp with ⟨l, hval, hdeg_l, hlast⟩
  obtain ⟨hpos, hget⟩ := list_getLast?_eq_some_getElem hlast
  refine ⟨l ++ [MvPolynomial.X v * p], ?_, ?_, by simp⟩
  · intro idx hidx
    by_cases hlt : idx < l.length
    · rw [List.getElem_append_left hlt]
      exact pcStep_append_right (hval idx hlt)
    · have heq : idx = l.length := by simp at hidx; omega
      subst heq
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
      refine .varMul v (l.length - 1) hpos (Nat.lt_of_lt_of_le hpos (by simp)) ?_
      rw [List.getElem_append_left hpos, hget]
  · intro q hq
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · exact hdeg_l q hq
    · exact hdeg

private theorem pcDerivable_linComb {K : Type*} [Field K] {m r d : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    {p₁ p₂ : MvPolynomial (Fin m) K} (a b : K)
    (h₁ : PCDerivable axioms d p₁) (h₂ : PCDerivable axioms d p₂) :
    PCDerivable axioms d (MvPolynomial.C a * p₁ + MvPolynomial.C b * p₂) := by
  rcases h₁ with ⟨l₁, hval₁, hdeg₁, hlast₁⟩
  rcases h₂ with ⟨l₂, hval₂, hdeg₂, hlast₂⟩
  obtain ⟨hpos₁, hget₁⟩ := list_getLast?_eq_some_getElem hlast₁
  obtain ⟨hpos₂, hget₂⟩ := list_getLast?_eq_some_getElem hlast₂
  let l := l₁ ++ l₂
  have hl_val : IsPCValid axioms l := isPCValid_append hval₁ hval₂
  have hj₁ : l₁.length - 1 < l.length := Nat.lt_of_lt_of_le hpos₁ (by simp [l])
  have hj₂ : l₁.length + (l₂.length - 1) < l.length := by simp [l]; omega
  have hdeg_new : (MvPolynomial.C a * p₁ + MvPolynomial.C b * p₂).totalDegree ≤ d := by
    have hp₁_deg : p₁.totalDegree ≤ d := hdeg₁ p₁ (List.mem_of_getLast? hlast₁)
    have hp₂_deg : p₂.totalDegree ≤ d := hdeg₂ p₂ (List.mem_of_getLast? hlast₂)
    exact le_trans (MvPolynomial.totalDegree_add _ _)
      (max_le (le_trans (totalDegree_C_mul_le a p₁) hp₁_deg)
              (le_trans (totalDegree_C_mul_le b p₂) hp₂_deg))
  refine ⟨l ++ [MvPolynomial.C a * p₁ + MvPolynomial.C b * p₂], ?_, ?_, by simp⟩
  · intro idx hidx
    by_cases hlt : idx < l.length
    · rw [List.getElem_append_left hlt]
      exact pcStep_append_right (hl_val idx hlt)
    · have heq : idx = l.length := by simp at hidx; omega
      subst heq
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
      refine .linComb a b (l₁.length - 1) (l₁.length + (l₂.length - 1))
        hj₁ hj₂
        (Nat.lt_of_lt_of_le hj₁ (by simp))
        (Nat.lt_of_lt_of_le hj₂ (by simp)) ?_
      rw [List.getElem_append_left hj₁, List.getElem_append_left hj₂]
      simp only [l]
      rw [List.getElem_append_left hpos₁, hget₁,
        List.getElem_append_right (Nat.le_add_right _ _)]
      have hget₂' : l₂[l₁.length + (l₂.length - 1) - l₁.length] = p₂ := by
        simpa only [Nat.add_sub_cancel_left] using hget₂
      rw [hget₂']
  · intro q hq
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · simp only [l, List.mem_append] at hq
      rcases hq with hq₁ | hq₂
      · exact hdeg₁ q hq₁
      · exact hdeg₂ q hq₂
    · exact hdeg_new

private theorem pcDerivable_add {K : Type*} [Field K] {m r d : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    {p₁ p₂ : MvPolynomial (Fin m) K}
    (h₁ : PCDerivable axioms d p₁) (h₂ : PCDerivable axioms d p₂) :
    PCDerivable axioms d (p₁ + p₂) := by
  simpa using pcDerivable_linComb (1 : K) (1 : K) h₁ h₂

private theorem pcDerivable_C_mul {K : Type*} [Field K] {m r d : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    {p : MvPolynomial (Fin m) K} (a : K)
    (hp : PCDerivable axioms d p) :
    PCDerivable axioms d (MvPolynomial.C a * p) := by
  simpa using pcDerivable_linComb a (0 : K) hp hp

private theorem pcDerivable_X_pow_mul {K : Type*} [Field K] {m r d : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (v : Fin m) (e : ℕ) {p : MvPolynomial (Fin m) K}
    (hp : PCDerivable axioms d p) (hdeg : p.totalDegree + e ≤ d) :
    PCDerivable axioms d (MvPolynomial.X v ^ e * p) := by
  induction e generalizing p with
  | zero => simpa using hp
  | succ e ih =>
    have hstep : PCDerivable axioms d (MvPolynomial.X v * p) :=
      pcDerivable_varMul v hp (le_trans (totalDegree_X_mul_le v p) (by omega))
    have hdeg' : (MvPolynomial.X v * p).totalDegree + e ≤ d := by
      have := totalDegree_X_mul_le v p; omega
    have hres := ih hstep hdeg'
    rwa [← mul_assoc, ← pow_succ] at hres

private theorem pcDerivable_monomial_mul {K : Type*} [Field K] {m r d : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (μ : Fin m →₀ ℕ) {p : MvPolynomial (Fin m) K}
    (hp : PCDerivable axioms d p) (hdeg : p.totalDegree + μ.sum (fun _ e => e) ≤ d) :
    PCDerivable axioms d (MvPolynomial.monomial μ (1 : K) * p) := by
  induction μ using Finsupp.induction generalizing p with
  | zero =>
    simpa [MvPolynomial.monomial_zero'] using hp
  | single_add v e μ' _ _ ih =>
    have hsum_deg : (Finsupp.single v e + μ').sum (fun _ a => a) =
        e + μ'.sum (fun _ a => a) := by
      rw [finsupp_sum_add_deg, Finsupp.sum_single_index rfl]
    rw [hsum_deg] at hdeg
    have h1 := pcDerivable_X_pow_mul v e hp (by omega)
    have hdeg1 : (MvPolynomial.X v ^ e * p).totalDegree + μ'.sum (fun _ a => a) ≤ d := by
      have hXp : (MvPolynomial.X v ^ e * p).totalDegree ≤ e + p.totalDegree := by
        calc (MvPolynomial.X v ^ e * p).totalDegree
            ≤ (MvPolynomial.X v ^ e : MvPolynomial (Fin m) K).totalDegree + p.totalDegree :=
              MvPolynomial.totalDegree_mul _ _
          _ ≤ e + p.totalDegree := by
              have : (MvPolynomial.X v ^ e : MvPolynomial (Fin m) K).totalDegree ≤ e := by
                rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.totalDegree_monomial _ one_ne_zero,
                  Finsupp.sum_single_index rfl]
              omega
      omega
    have h2 := ih h1 hdeg1
    rwa [MvPolynomial.X_pow_eq_monomial, ← mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul,
      add_comm μ' (Finsupp.single v e)] at h2

private theorem pcDerivable_finset_sum {K : Type*} [Field K] {m r d : ℕ} {ι : Type*}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → MvPolynomial (Fin m) K)
    (hf : ∀ i ∈ s, PCDerivable axioms d (f i)) :
    PCDerivable axioms d (∑ i ∈ s, f i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    rw [Finset.sum_cons]
    exact pcDerivable_add (hf a (Finset.mem_cons_self a t))
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

private theorem pcDerivable_mul_axiom {K : Type*} [Field K] {m r d : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (i : Fin r) (g : MvPolynomial (Fin m) K) (hg : g ≠ 0) (hf : axioms i ≠ 0)
    (hdeg : (g * axioms i).totalDegree ≤ d) :
    PCDerivable axioms d (g * axioms i) := by
  have hsum_deg : g.totalDegree + (axioms i).totalDegree ≤ d := by
    rw [← totalDegree_mul_of_ne_zero hg hf]; exact hdeg
  have hg_sum : g * axioms i =
      ∑ μ ∈ g.support, MvPolynomial.C (g.coeff μ) * (MvPolynomial.monomial μ (1 : K) * axioms i) := by
    conv_lhs => rw [MvPolynomial.as_sum g]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← mul_assoc, MvPolynomial.C_mul_monomial, mul_one]
  rw [hg_sum]
  refine pcDerivable_finset_sum g.support (MvPolynomial.support_nonempty.mpr hg) _ fun μ hμ => ?_
  apply pcDerivable_C_mul
  have hμ_deg : (axioms i).totalDegree + μ.sum (fun _ e => e) ≤ d := by
    have := MvPolynomial.le_totalDegree hμ; omega
  exact pcDerivable_monomial_mul μ (pcDerivable_axiom i (by omega)) hμ_deg

/-- **Degree-Preserving Simulation of Nullstellensatz by Polynomial Calculus (`ns_to_pc`):**
Every Nullstellensatz refutation `pf : NSProof K m axioms` yields a Polynomial Calculus refutation
`pc : PCProof K m axioms` with `pc.degree ≤ pf.degree`. -/
theorem ns_to_pc {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (pf : NSProof K m axioms) :
    ∃ pc : PCProof K m axioms, pc.degree ≤ pf.degree := by
  classical
  let active : Finset (Fin r) :=
    Finset.univ.filter fun i => pf.cofactors i ≠ 0 ∧ axioms i ≠ 0
  have hsum_active : ∑ i ∈ active, pf.cofactors i * axioms i = 1 := by
    rw [← pf.cert]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hi
    rcases hi with h0 | h0 <;> simp [h0]
  have hne : active.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsum_active
    exact zero_ne_one hsum_active
  have hderiv : PCDerivable axioms pf.degree 1 := by
    rw [← hsum_active]
    refine pcDerivable_finset_sum active hne _ fun i hi => ?_
    have hi' := (Finset.mem_filter.mp hi).2
    exact pcDerivable_mul_axiom i (pf.cofactors i) hi'.1 hi'.2 (pf.term_totalDegree_le i)
  rcases hderiv with ⟨lines, hval, hdeg, hlast⟩
  exact ⟨⟨lines, hval, hlast⟩, listMaxTotalDegree_le hdeg⟩

/-- All distinct monomials in `pf` touching strictly more than `d_low` distinct variables. -/
noncomputable def wideMonomials {K : Type*} [Field K] {m r : ℕ}
    {axioms : Fin r → MvPolynomial (Fin m) K}
    (d_low : ℕ) (pf : PCProof K m axioms) : Finset (Fin m →₀ ℕ) :=
  pf.allMonomials.filter fun μ => d_low < μ.support.card

private theorem bernoulli_add_one_pow (N : ℕ) :
    ∀ r : ℕ, 1 ≤ r → N ^ r + r * N ^ (r - 1) ≤ (N + 1) ^ r
  | 0, h => by omega
  | 1, _ => by simp
  | r + 2, _ => by
    have ih := bernoulli_add_one_pow N (r + 1) (by omega)
    simp only [Nat.add_sub_cancel] at ih ⊢
    calc N ^ (r + 2) + (r + 2) * N ^ (r + 1)
        ≤ (N ^ (r + 1) + (r + 1) * N ^ r) * (N + 1) := by
            have hstep : (N ^ (r + 1) + (r + 1) * N ^ r) * (N + 1) =
                N ^ (r + 2) + (r + 2) * N ^ (r + 1) + (r + 1) * N ^ r := by
              rw [pow_succ N (r + 1), pow_succ N r]; ring
            omega
      _ ≤ (N + 1) ^ (r + 1) * (N + 1) := Nat.mul_le_mul_right _ ih
      _ = (N + 1) ^ (r + 2) := (pow_succ (N + 1) (r + 1)).symm

private theorem two_mul_pow_le_add_one_pow (N : ℕ) :
    2 * N ^ (N + 1) ≤ (N + 1) ^ (N + 1) := by
  cases N with
  | zero => simp
  | succ n =>
    have hb := bernoulli_add_one_pow (n + 1) (n + 1) (by omega)
    have h2 : 2 * (n + 1) ^ (n + 1) ≤ (n + 2) ^ (n + 1) := by
      have hpow : (n + 1) * (n + 1) ^ n = (n + 1) ^ (n + 1) := (pow_succ' (n + 1) n).symm
      rw [Nat.add_sub_cancel, hpow] at hb
      have hb' : (n + 1) ^ (n + 1) + (n + 1) ^ (n + 1) ≤ (n + 2) ^ (n + 1) := hb
      omega
    calc 2 * (n + 1) ^ (n + 2)
        = (n + 1) * (2 * (n + 1) ^ (n + 1)) := by rw [pow_succ']; ring
      _ ≤ (n + 2) * (n + 2) ^ (n + 1) := Nat.mul_le_mul (by omega) h2
      _ = (n + 2) ^ (n + 2) := (pow_succ' (n + 2) (n + 1)).symm

private theorem two_pow_mul_pow_le_add_pow (a d : ℕ) :
    2 ^ d * a ^ (a + d) ≤ (a + d) ^ (a + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc 2 ^ (d + 1) * a ^ (a + (d + 1))
        = (2 * a) * (2 ^ d * a ^ (a + d)) := by rw [pow_succ, ← Nat.add_assoc, pow_succ]; ring
      _ ≤ (2 * a) * (a + d) ^ (a + d) := Nat.mul_le_mul_left _ ih
      _ ≤ (2 * (a + d)) * (a + d) ^ (a + d) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_add_right a d))
      _ = 2 * (a + d) ^ (a + d + 1) := by rw [pow_succ]; ring
      _ ≤ (a + d + 1) ^ (a + d + 1) := two_mul_pow_le_add_one_pow (a + d)

/-- Pure-`ℕ` exponential Bernoulli bound: for all `0 < m`, `d ≤ m`, and `m * t ≤ k * d`,
`2 ^ t * (m - d) ^ k ≤ m ^ k`. -/
theorem two_pow_mul_sub_pow_le_pow {m d k t : ℕ} (hm : 0 < m) (hd : d ≤ m) (hmt : m * t ≤ k * d) :
    2 ^ t * (m - d) ^ k ≤ m ^ k := by
  set a := m - d
  have had : a + d = m := Nat.sub_add_cancel hd
  have hbase : 2 ^ d * a ^ m ≤ m ^ m := by
    simpa only [had] using two_pow_mul_pow_le_add_pow a d
  have hpowk : (2 ^ d * a ^ m) ^ k ≤ (m ^ m) ^ k := Nat.pow_le_pow_left hbase k
  have hlhs : (2 ^ t * a ^ k) ^ m ≤ (m ^ k) ^ m := by
    calc (2 ^ t * a ^ k) ^ m
        = 2 ^ (t * m) * a ^ (k * m) := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ 2 ^ (d * k) * a ^ (m * k) := by
          rw [mul_comm t m, mul_comm d k, mul_comm m k]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hmt)
      _ = (2 ^ d * a ^ m) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ (m ^ m) ^ k := hpowk
      _ = (m ^ k) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
  exact (Nat.pow_le_pow_iff_left (Nat.pos_iff_ne_zero.mp hm)).mp hlhs

end AlgebraicRigidityIPS.PolynomialCalculus
