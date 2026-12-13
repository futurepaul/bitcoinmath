module

public import RhoFloor.ExpanderSpectralFloor
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Sum-of-squares degree for expander Tseitin

The degree parameter is half the certificate degree. The lower bound uses the
signed-cut moment construction for Tseitin, following Grigoriev (2001).
-/

@[expose] public section

namespace RhoFloor.SumOfSquaresFloor

open MvPolynomial BigOperators Finset
open scoped symmDiff
open ExpanderSpectralFloor

noncomputable section

variable {m : ℕ}

abbrev Poly (m : ℕ) := MvPolynomial (Fin m) ℝ

def boolAxiom (e : Fin m) : Poly m := X e ^ 2 - 1

/-- An equality Positivstellensatz certificate of degree at most `2 * d`. -/
structure SoSRefutation (axioms : List (Poly m)) (d : ℕ) where
  squares : List (Poly m)
  squares_degree : ∀ q ∈ squares, q.totalDegree ≤ d
  boolMults : Fin m → Poly m
  bool_degree : ∀ e, (boolMults e * boolAxiom e).totalDegree ≤ 2 * d
  axMults : List (Poly m × Poly m)
  ax_degree : ∀ p ∈ axMults, p.2 ∈ axioms ∧ (p.1 * p.2).totalDegree ≤ 2 * d
  identity : (squares.map fun q => q ^ 2).sum + (∑ e, boolMults e * boolAxiom e) +
    (axMults.map fun p => p.1 * p.2).sum = -1

private theorem list_sum_nonneg {α : Type*} (l : List α) (f : α → ℝ)
    (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    exact add_nonneg (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem sosRefutation_sound {axioms : List (Poly m)} {d : ℕ}
    (p : SoSRefutation axioms d) (y : Fin m → ℝ) (hy : ∀ e, y e = 1 ∨ y e = -1)
    (ha : ∀ f ∈ axioms, eval y f = 0) : False := by
  have hb (e : Fin m) : eval y (boolAxiom e) = 0 := by
    rcases hy e with he | he <;> norm_num [boolAxiom, he]
  have h := congrArg (eval y) p.identity
  simp only [map_add, map_neg, map_one, map_sum, map_list_sum, List.map_map,
    map_mul, hb, mul_zero, Finset.sum_const_zero, add_zero] at h
  simp only [Function.comp_def, map_mul, map_pow] at h
  have hz : (p.axMults.map fun x => eval y x.1 * eval y x.2).sum = 0 := by
    apply List.sum_eq_zero
    intro a ha'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha'
    rw [ha _ (p.ax_degree x hx).1, mul_zero]
  rw [hz, add_zero] at h
  linarith [list_sum_nonneg p.squares (fun q => eval y q ^ 2) fun q _ => sq_nonneg _]

structure PseudoExpectation (axioms : List (Poly m)) (d : ℕ) where
  E : Poly m →ₗ[ℝ] ℝ
  normalized : E 1 = 1
  boolean : ∀ e h, (h * boolAxiom e).totalDegree ≤ 2 * d → E (h * boolAxiom e) = 0
  eq_zero : ∀ f ∈ axioms, ∀ h, (h * f).totalDegree ≤ 2 * d → E (h * f) = 0
  positive : ∀ q, q.totalDegree ≤ d → 0 ≤ E (q ^ 2)

theorem pseudoExpectation_refutes_sos {axioms : List (Poly m)} {d : ℕ}
    (E : PseudoExpectation axioms d) : IsEmpty (SoSRefutation axioms d) := by
  refine ⟨fun p => ?_⟩
  have hb := Finset.sum_eq_zero (s := Finset.univ)
    (fun e _ => E.boolean e _ (p.bool_degree e))
  have ha : (p.axMults.map fun x => E.E (x.1 * x.2)).sum = 0 := by
    apply List.sum_eq_zero
    intro a ha'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha'
    exact E.eq_zero _ (p.ax_degree x hx).1 _ (p.ax_degree x hx).2
  have h := congrArg E.E p.identity
  simp only [map_add, map_neg, E.normalized, map_sum, map_list_sum, List.map_map,
    hb, add_zero] at h
  simp only [Function.comp_def, ha, add_zero] at h
  linarith [list_sum_nonneg p.squares (fun q => E.E (q ^ 2))
    fun q hq => E.positive q (p.squares_degree q hq)]

theorem pseudoExpectation_degree_lower {axioms : List (Poly m)} {d D : ℕ}
    (E : PseudoExpectation axioms d) (p : SoSRefutation axioms D) : d + 1 ≤ D := by
  by_contra! h
  have h' : D ≤ d := by omega
  exact (pseudoExpectation_refutes_sos E).false
    { p with
      squares_degree := fun q hq => (p.squares_degree q hq).trans h'
      bool_degree := fun e => (p.bool_degree e).trans (Nat.mul_le_mul_left 2 h')
      ax_degree := fun x hx => ⟨(p.ax_degree x hx).1,
        (p.ax_degree x hx).2.trans (Nat.mul_le_mul_left 2 h')⟩ }

def monomialS (S : Finset (Fin m)) : Poly m := ∏ e ∈ S, X e

private def exponents (S : Finset (Fin m)) : Fin m →₀ ℕ :=
  Finsupp.indicator S fun _ _ => 1

private theorem exponents_apply (S : Finset (Fin m)) (e : Fin m) :
    exponents S e = if e ∈ S then 1 else 0 := by
  simp [exponents, Finsupp.indicator_apply]

private theorem monomialS_eq (S : Finset (Fin m)) : monomialS S = monomial (exponents S) 1 := by
  rw [monomialS]
  simpa [exponents] using
    (prod_X_pow (R := ℝ) (fun _ : Fin m => 1) S)

def oddSupport (a : Fin m →₀ ℕ) : Finset (Fin m) :=
  univ.filter fun e => a e % 2 = 1

private theorem oddSupport_exponents (S : Finset (Fin m)) : oddSupport (exponents S) = S := by
  ext e
  by_cases h : e ∈ S <;> simp [oddSupport, exponents_apply, h]

private theorem oddSupport_zero : oddSupport (0 : Fin m →₀ ℕ) = ∅ := by
  ext e
  simp [oddSupport]

private theorem oddSupport_add (a b : Fin m →₀ ℕ) :
    oddSupport (a + b) = oddSupport a ∆ oddSupport b := by
  ext e
  simp only [mem_symmDiff]
  simp only [oddSupport, mem_filter, mem_univ, true_and]
  rw [Finsupp.add_apply]
  omega

private theorem oddSupport_single_two (e : Fin m) : oddSupport (Finsupp.single e 2) = ∅ := by
  ext i
  by_cases hi : e = i <;> simp [oddSupport, Finsupp.single_apply, hi]

private theorem oddSupport_card (a : Fin m →₀ ℕ) :
    (oddSupport a).card ≤ a.sum fun _ n => n := by
  rw [Finsupp.sum]
  calc
    (oddSupport a).card = ∑ _e ∈ oddSupport a, (1 : ℕ) := by simp
    _ ≤ ∑ e ∈ oddSupport a, a e := by
      apply Finset.sum_le_sum
      intro e he
      have := (Finset.mem_filter.mp he).2
      omega
    _ ≤ ∑ e ∈ a.support, a e := by
      apply Finset.sum_le_sum_of_subset
      intro e he
      have := (Finset.mem_filter.mp he).2
      exact Finsupp.mem_support_iff.mpr (by omega)

/-- Extend a table of squarefree moments by reducing each exponent modulo two. -/
def multilinLift (g : Finset (Fin m) → ℝ) : Poly m →ₗ[ℝ] ℝ :=
  (Finsupp.lsum ℝ fun a => LinearMap.toSpanSingleton ℝ ℝ (g (oddSupport a))).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

/-- Reduce every exponent of every monomial modulo two. -/
def multilinReduce : Poly m →ₗ[ℝ] Poly m :=
  (Finsupp.lsum ℝ fun a => LinearMap.toSpanSingleton ℝ (Poly m) (monomialS (oddSupport a))).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

private theorem multilinLift_monomial (g : Finset (Fin m) → ℝ) (a : Fin m →₀ ℕ) (c : ℝ) :
    multilinLift g (monomial a c) = c * g (oddSupport a) := by
  change (Finsupp.lsum ℝ (fun b => LinearMap.toSpanSingleton ℝ ℝ (g (oddSupport b))))
    (Finsupp.single a c) = _
  rw [Finsupp.lsum_single]
  rfl

theorem multilinReduce_monomial (a : Fin m →₀ ℕ) (c : ℝ) :
    multilinReduce (monomial a c) = c • monomialS (oddSupport a) := by
  change (Finsupp.lsum ℝ (fun b => LinearMap.toSpanSingleton ℝ (Poly m) (monomialS (oddSupport b))))
    (Finsupp.single a c) = _
  rw [Finsupp.lsum_single]
  rfl

theorem multilinLift_monomialS (g : Finset (Fin m) → ℝ) (S : Finset (Fin m)) :
    multilinLift g (monomialS S) = g S := by
  rw [monomialS_eq, multilinLift_monomial, oddSupport_exponents, one_mul]

theorem multilinReduce_mul_monomialS (A B : Finset (Fin m)) :
    multilinReduce (monomialS A * monomialS B) = monomialS (A ∆ B) := by
  rw [monomialS_eq A, monomialS_eq B, monomial_mul_monomial, one_mul,
    multilinReduce_monomial, one_smul, oddSupport_add, oddSupport_exponents, oddSupport_exponents]

theorem multilinLift_boolAxiom_zero (g : Finset (Fin m) → ℝ) (e : Fin m) (h : Poly m) :
    multilinLift g (h * boolAxiom e) = 0 := by
  rw [h.as_sum, sum_mul, map_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [boolAxiom, mul_sub, mul_one, map_sub, X_pow_eq_monomial, monomial_mul_monomial,
    mul_one, multilinLift_monomial, multilinLift_monomial, oddSupport_add]
  rw [oddSupport_single_two, show (∅ : Finset (Fin m)) = ⊥ from rfl, symmDiff_bot, sub_self]

theorem multilinLift_eq_comp (E : Poly m →ₗ[ℝ] ℝ) :
    multilinLift (fun S => E (monomialS S)) = E.comp multilinReduce := by
  apply LinearMap.ext
  intro p
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, LinearMap.comp_apply, multilinLift_monomial, multilinReduce_monomial,
    map_smul, smul_eq_mul]

private theorem comp_multilinReduce_of_boolean {M : Type*} [AddCommGroup M] [Module ℝ M]
    (E : Poly m →ₗ[ℝ] M) (hB : ∀ e h, E (h * boolAxiom e) = 0) :
    E.comp multilinReduce = E := by
  have hm (a : Fin m →₀ ℕ) : E (monomial a 1) = E (monomialS (oddSupport a)) := by
    generalize hn : a.sum (fun _ n => n) = n
    induction n using Nat.strong_induction_on generalizing a with
    | ind n ih =>
      by_cases hlarge : ∃ e, 2 ≤ a e
      · obtain ⟨e, he⟩ := hlarge
        let b := a - Finsupp.single e 2
        have hs : Finsupp.single e 2 ≤ a := by
          intro j
          by_cases hj : e = j
          · subst j
            simpa only [Finsupp.single_eq_same] using he
          · rw [Finsupp.single_eq_of_ne (Ne.symm hj)]
            exact Nat.zero_le _
        have hab : b + Finsupp.single e 2 = a := tsub_add_cancel_of_le hs
        have hw : b.sum (fun _ x => x) < n := by
          have h := congrArg (fun c : Fin m →₀ ℕ => c.sum fun _ x => x) hab
          change (b + Finsupp.single e 2).sum (fun _ x => x) = _ at h
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            Finsupp.sum_single_index (by rfl), hn] at h
          omega
        have hb := hB e (monomial b 1)
        rw [boolAxiom, mul_sub, mul_one, map_sub, X_pow_eq_monomial, monomial_mul_monomial,
          one_mul, hab, sub_eq_zero] at hb
        have hodd := congrArg oddSupport hab
        rw [oddSupport_add, oddSupport_single_two] at hodd
        change oddSupport b ∆ ⊥ = _ at hodd
        rw [symmDiff_bot] at hodd
        rw [hb, ih _ hw b rfl, hodd]
      · have h : exponents (oddSupport a) = a := by
          ext e
          have he : a e < 2 := Nat.lt_of_not_ge fun he => hlarge ⟨e, he⟩
          rw [exponents_apply]
          have hx : e ∈ oddSupport a ↔ a e = 1 := by
            simp only [oddSupport, mem_filter, mem_univ, true_and]
            omega
          split_ifs with hmem
          · exact (hx.mp hmem).symm
          · have hn1 : a e ≠ 1 := fun h => hmem (hx.mpr h)
            omega
        rw [monomialS_eq, h]
  apply LinearMap.ext
  intro p
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, LinearMap.comp_apply, multilinReduce_monomial, map_smul]
  apply Finset.sum_congr rfl
  intro a _
  rw [show monomial a (p.coeff a) = p.coeff a • monomial a 1 by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, hm]

/-- The Boolean relations uniquely determine the extension from squarefree moments. -/
theorem multilinLift_unique (g : Finset (Fin m) → ℝ) (E : Poly m →ₗ[ℝ] ℝ)
    (hS : ∀ S, E (monomialS S) = g S)
    (hB : ∀ e h, E (h * boolAxiom e) = 0) : E = multilinLift g := by
  calc
    E = E.comp multilinReduce := (comp_multilinReduce_of_boolean E hB).symm
    _ = multilinLift g := by rw [← multilinLift_eq_comp, funext hS]

/-- Multilinear reduction preserves the polynomial's class in the Boolean quotient. -/
theorem sub_multilinReduce_mem (p : Poly m) :
    p - multilinReduce p ∈ Ideal.span (Set.range (boolAxiom (m := m))) := by
  let I := Ideal.span (Set.range (boolAxiom (m := m)))
  let Q := Ideal.Quotient.mkₐ ℝ I
  have hB (e : Fin m) (h : Poly m) : Q (h * boolAxiom e) = 0 := by
    have he : Q (boolAxiom e) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨e, rfl⟩)
    rw [map_mul, he, mul_zero]
  have h := LinearMap.congr_fun (comp_multilinReduce_of_boolean Q.toLinearMap hB) p
  change Q (multilinReduce p) = Q p at h
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change Q (p - multilinReduce p) = 0
  rw [map_sub, h, sub_self]

section Tseitin

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-- The edge variables at a vertex, using the expander module's indexing. -/
def incident (G : RegGraph V d) (v : V) : Finset (Fin (edgeCount G)) :=
  (tseitinExpanderParity G v).incident v

private theorem incident_mem (G : RegGraph V d) (e : Fin (edgeCount G)) (v : V) :
    e ∈ incident G v ↔ v ∈ ((edgeEquiv G).symm e).1 :=
  mem_expander_incident G v v e

private theorem parity_incident (G : RegGraph V d) (v₀ v : V) :
    (tseitinExpanderParity G v₀).incident v = incident G v := by
  ext e
  rw [mem_expander_incident, incident_mem]

private theorem edge_endpoints (G : RegGraph V d) (e : Fin (edgeCount G)) :
    ∃ u w : V, u ≠ w ∧ ∀ v, e ∈ incident G v ↔ v = u ∨ v = w := by
  rcases he : (edgeEquiv G).symm e with ⟨p, hp⟩
  induction p using Sym2.ind with
  | _ u w =>
    refine ⟨u, w, G.ne_of_adj ((mem_edgeFinset_mk G u w).mp hp), fun v => ?_⟩
    rw [incident_mem, he]
    exact Sym2.mem_iff

/-- The indexed edges with exactly one endpoint in the vertex set. -/
def cutEdgeSet (G : RegGraph V d) (S : Finset V) : Finset (Fin (edgeCount G)) := by
  classical
  exact univ.filter fun e => ∃ v ∈ S, e ∈ incident G v ∧
    ∀ u ∈ S, e ∈ incident G u → u = v

theorem cutEdgeSet_card (G : RegGraph V d) (S : Finset V) :
    (cutEdgeSet G S).card = cutEdges G S Sᶜ := by
  by_cases hS : S.Nonempty
  · obtain ⟨v, _⟩ := hS
    have h : cutEdgeSet G S = ResolutionProofFloor.boundary (tseitinExpanderParity G v) S := by
      classical
      ext e
      simp only [cutEdgeSet, ResolutionProofFloor.boundary, mem_filter, mem_univ, true_and,
        parity_incident]
    rw [h, expander_boundary_card_eq_cutEdges]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS, cutEdgeSet, cutEdges]

private theorem cut_mem_iff {G : RegGraph V d} {e : Fin (edgeCount G)} {u w : V}
    (huv : u ≠ w) (he : ∀ v, e ∈ incident G v ↔ v = u ∨ v = w) (S : Finset V) :
    e ∈ cutEdgeSet G S ↔ (u ∈ S ∧ w ∉ S) ∨ (w ∈ S ∧ u ∉ S) := by
  classical
  simp only [cutEdgeSet, mem_filter, mem_univ, true_and, he]
  constructor
  · rintro ⟨v, hv, rfl | rfl, h⟩
    · exact Or.inl ⟨hv, fun hw => huv (h w hw (Or.inr rfl)).symm⟩
    · exact Or.inr ⟨hv, fun hu => huv (h u hu (Or.inl rfl))⟩
  · rintro (⟨hu, hw⟩ | ⟨hw, hu⟩)
    · exact ⟨u, hu, Or.inl rfl, fun v hv hv' => hv'.resolve_right fun h => hw (h ▸ hv)⟩
    · exact ⟨w, hw, Or.inr rfl, fun v hv hv' => hv'.resolve_left fun h => hu (h ▸ hv)⟩

@[simp] theorem cutEdgeSet_empty (G : RegGraph V d) : cutEdgeSet G ∅ = ∅ := by
  classical
  ext e
  simp [cutEdgeSet]

theorem cutEdgeSet_singleton (G : RegGraph V d) (v : V) : cutEdgeSet G {v} = incident G v := by
  classical
  ext e
  simp [cutEdgeSet]

theorem cutEdgeSet_symmDiff (G : RegGraph V d) (S T : Finset V) :
    cutEdgeSet G (S ∆ T) = cutEdgeSet G S ∆ cutEdgeSet G T := by
  ext e
  obtain ⟨u, w, hne, he⟩ := edge_endpoints G e
  simp only [Finset.mem_symmDiff (s := cutEdgeSet G S), cut_mem_iff hne he, Finset.mem_symmDiff]
  tauto

theorem cutEdgeSet_compl (G : RegGraph V d) (S : Finset V) :
    cutEdgeSet G Sᶜ = cutEdgeSet G S := by
  ext e
  obtain ⟨u, w, hne, he⟩ := edge_endpoints G e
  simp only [cut_mem_iff hne he, Finset.mem_compl]
  tauto

/-- The sign character of the two-element additive charge group. -/
def chargeSign (a : ZMod 2) : ℝ := if a = 1 then -1 else 1

@[simp] theorem chargeSign_zero : chargeSign 0 = 1 := by norm_num [chargeSign]
@[simp] theorem chargeSign_one : chargeSign 1 = -1 := by simp [chargeSign]

private theorem charge_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  exact (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a

theorem chargeSign_add (a b : ZMod 2) : chargeSign (a + b) = chargeSign a * chargeSign b := by
  rcases charge_cases a with rfl | rfl <;> rcases charge_cases b with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide]

private theorem chargeSign_injective : Function.Injective chargeSign := by
  intro a b h
  rcases charge_cases a with rfl | rfl <;> rcases charge_cases b with rfl | rfl <;> norm_num at h <;> rfl

private theorem chargeSign_sum {ι : Type*} (S : Finset ι) (x : ι → ZMod 2) :
    chargeSign (∑ v ∈ S, x v) = ∏ v ∈ S, chargeSign (x v) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert v S hv ih => simp [hv, chargeSign_add, ih]

private theorem charge_sum_symmDiff (charge : V → ZMod 2) (S T : Finset V) :
    (∑ v ∈ S ∆ T, charge v) = (∑ v ∈ S, charge v) + (∑ v ∈ T, charge v) := by
  have unfold_sum (U : Finset V) :
      ∑ v ∈ U, charge v = ∑ v : V, if v ∈ U then charge v else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [unfold_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hs : v ∈ S <;> by_cases ht : v ∈ T <;>
    simp [Finset.mem_symmDiff, hs, ht, ← two_mul, show (2 : ZMod 2) = 0 by decide]

def tseitinVertexAxiom (G : RegGraph V d) (charge : V → ZMod 2) (v : V) :
    Poly (edgeCount G) :=
  monomialS (incident G v) - C (chargeSign (charge v))

/-- One signed parity equation for each vertex. -/
def tseitinPolyAxioms (G : RegGraph V d) (charge : V → ZMod 2) : List (Poly (edgeCount G)) :=
  (univ : Finset V).toList.map (tseitinVertexAxiom G charge)

private theorem eval_tseitinVertexAxiom_iff (G : RegGraph V d) (charge : V → ZMod 2)
    (x : Fin (edgeCount G) → ZMod 2) (v : V) :
    eval (fun e => chargeSign (x e)) (tseitinVertexAxiom G charge v) = 0 ↔
      ∑ e ∈ incident G v, x e = charge v := by
  simp only [tseitinVertexAxiom, monomialS, map_sub, map_prod, eval_X, eval_C,
    sub_eq_zero, ← chargeSign_sum]
  exact chargeSign_injective.eq_iff

theorem tseitinPolyAxioms_unsat (G : RegGraph V d) (charge : V → ZMod 2)
    (hodd : ∑ v, charge v = 1) (y : Fin (edgeCount G) → ℝ)
    (hy : ∀ e, y e = 1 ∨ y e = -1)
    (ha : ∀ f ∈ tseitinPolyAxioms G charge, eval y f = 0) : False := by
  let x : Fin (edgeCount G) → ZMod 2 := fun e => if y e = 1 then 0 else 1
  have hx : (fun e => chargeSign (x e)) = y := by
    funext e
    rcases hy e with he | he <;> norm_num [x, he]
  have hl (v : V) : (∑ e ∈ incident G v, x e) = charge v := by
    apply (eval_tseitinVertexAxiom_iff G charge x v).mp
    rw [hx]
    exact ha _ (List.mem_map.mpr ⟨v, by simp, rfl⟩)
  have hs (v : V) : (∑ e ∈ incident G v, x e) =
      ∑ e, if e ∈ incident G v then x e else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have he (e : Fin (edgeCount G)) :
      (∑ v, if e ∈ incident G v then x e else 0) = 0 := by
    obtain ⟨u, w, hne, hends⟩ := edge_endpoints G e
    have h (v : V) : (if e ∈ incident G v then x e else 0) =
        (if v = u then x e else 0) + (if v = w then x e else 0) := by
      by_cases hu : v = u <;> by_cases hw : v = w
      · exact (hne (hu.symm.trans hw)).elim
      all_goals simp [hends, hu, hw, hne, Ne.symm hne]
    simp [h, Finset.sum_add_distrib, ← two_mul, show (2 : ZMod 2) = 0 by decide]
  have h := Finset.sum_congr (s₁ := (univ : Finset V)) rfl fun v _ => hl v
  simp only [hs] at h
  rw [Finset.sum_comm] at h
  simp only [he, Finset.sum_const_zero, hodd] at h
  exact zero_ne_one h

private theorem exponents_weight (S : Finset (Fin m)) :
    (exponents S).sum (fun _ n => n) = S.card := by
  have hs : (exponents S).support = S := by
    ext e
    by_cases h : e ∈ S <;> simp [Finsupp.mem_support_iff, exponents_apply, h]
  simp only [Finsupp.sum, hs]
  calc
    _ = ∑ _e ∈ S, (1 : ℕ) := Finset.sum_congr rfl fun e he => by simp [exponents_apply, he]
    _ = _ := by simp

private theorem degree_mul_binomial {h : Poly m} (hh : h ≠ 0)
    (S : Finset (Fin m)) (hs : 0 < S.card) (c : ℝ) :
    h.totalDegree + S.card ≤ (h * (monomialS S - C c)).totalDegree := by
  obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup h.support
    (MvPolynomial.support_nonempty.mpr hh) (fun a => a.sum fun _ n => n)
  change h.totalDegree = _ at hmax
  have hw : (a + exponents S).sum (fun _ n => n) = h.totalDegree + S.card := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), exponents_weight, ← hmax]
  have hc : h.coeff (a + exponents S) = 0 :=
    coeff_eq_zero_of_totalDegree_lt (by change h.totalDegree < (a + exponents S).sum (fun _ n => n); rw [hw]; omega)
  have hm : a + exponents S ∈ (h * (monomialS S - C c)).support := by
    rw [mem_support_iff, mul_sub]
    change coeffAddMonoidHom (a + exponents S) (h * monomialS S - h * C c) ≠ 0
    rw [map_sub]
    change (h * monomialS S).coeff (a + exponents S) - (h * C c).coeff (a + exponents S) ≠ 0
    rw [monomialS_eq, coeff_mul_monomial,
      mul_comm h (C c), coeff_C_mul, hc, mul_one, mul_zero, sub_zero]
    exact mem_support_iff.mp ha
  simpa only [hw] using le_totalDegree hm

theorem tseitinVertexAxiom_degree (G : RegGraph V d) (charge : V → ZMod 2) (v : V) :
    (tseitinVertexAxiom G charge v).totalDegree = d := by
  have hc : (incident G v).card = d := expander_incident_card G v v
  have hm : (monomialS (incident G v)).totalDegree = d := by
    rw [monomialS_eq, totalDegree_monomial _ one_ne_zero, exponents_weight, hc]
  apply le_antisymm
  · rw [tseitinVertexAxiom, sub_eq_add_neg]
    exact (totalDegree_add _ _).trans (by simp [hm, ← map_neg])
  · by_cases hd : d = 0
    · simp [hd]
    · simpa [tseitinVertexAxiom, hc] using
        degree_mul_binomial (h := (1 : Poly (edgeCount G))) one_ne_zero
          (incident G v) (by omega) (chargeSign (charge v))

private theorem card_symmDiff_le {ι : Type*} [DecidableEq ι] (A B : Finset ι) :
    (A ∆ B).card ≤ A.card + B.card :=
  (Finset.card_le_card Finset.symmDiff_subset_union).trans (Finset.card_union_le A B)

private theorem cut_empty_of_small {G : RegGraph V d} {α : ℝ} (hα : 0 < α)
    (hexp : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      α * (S.card : ℝ) ≤ (cutEdges G S Sᶜ : ℝ))
    {S : Finset V} (hs : S.card < Fintype.card V) (hcut : cutEdgeSet G S = ∅) : S = ∅ := by
  have small_empty (T : Finset V) (ht : 2 * T.card ≤ Fintype.card V)
      (hc : cutEdgeSet G T = ∅) : T = ∅ := by
    have hh := hexp T ht
    rw [← cutEdgeSet_card, hc, card_empty, Nat.cast_zero] at hh
    have hz : (T.card : ℝ) ≤ 0 := nonpos_of_mul_nonpos_right hh hα
    exact Finset.card_eq_zero.mp (by exact_mod_cast (show (T.card : ℝ) = 0 by linarith [Nat.cast_nonneg (α := ℝ) T.card]))
  by_cases hb : 2 * S.card ≤ Fintype.card V
  · exact small_empty S hb hcut
  · have he := Finset.card_compl S
    have hc := small_empty Sᶜ (by omega) ((cutEdgeSet_compl G S).trans hcut)
    rw [hc, Finset.card_empty] at he
    omega

private structure CutBudget (G : RegGraph V d) (D : ℕ) where
  α : ℝ
  positive : 0 < α
  expansion : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
    α * (S.card : ℝ) ≤ (cutEdges G S Sᶜ : ℝ)
  threshold : 12 * (D : ℝ) < α * (Fintype.card V : ℝ)

private def CutBudget.radius {G : RegGraph V d} {D : ℕ} (b : CutBudget G D) : ℝ :=
  (2 * (D : ℝ)) / b.α

private theorem CutBudget.radius_nonneg {G : RegGraph V d} {D : ℕ} (b : CutBudget G D) :
    0 ≤ b.radius := div_nonneg (by positivity) b.positive.le

private theorem CutBudget.radius_lt {G : RegGraph V d} {D : ℕ} (b : CutBudget G D) :
    6 * b.radius < (Fintype.card V : ℝ) := by
  rw [CutBudget.radius, ← mul_div_assoc, div_lt_iff₀ b.positive]
  linarith [b.threshold]

private def CutBudget.Witness {G : RegGraph V d} {D : ℕ} (b : CutBudget G D)
    (A : Finset (Fin (edgeCount G))) (S : Finset V) : Prop :=
  (S.card : ℝ) ≤ 2 * b.radius ∧ cutEdgeSet G S = A

private theorem CutBudget.witness_card {G : RegGraph V d} {D : ℕ} (b : CutBudget G D)
    {A : Finset (Fin (edgeCount G))} {S : Finset V} (h : b.Witness A S)
    (hA : A.card ≤ 2 * D) : (S.card : ℝ) ≤ b.radius := by
  have hsmall : 2 * S.card ≤ Fintype.card V := by
    have hS := h.1
    have hnonneg := b.radius_nonneg
    have hlt := b.radius_lt
    exact_mod_cast (show 2 * (S.card : ℝ) ≤ (Fintype.card V : ℝ) by linarith)
  have hcut := b.expansion S hsmall
  rw [← cutEdgeSet_card, h.2] at hcut
  have hA' : (A.card : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hA
  exact (le_div_iff₀ b.positive).mpr (by rw [mul_comm]; exact hcut.trans hA')

private theorem CutBudget.witness_unique {G : RegGraph V d} {D : ℕ} (b : CutBudget G D)
    {A : Finset (Fin (edgeCount G))} {S T : Finset V}
    (hs : b.Witness A S) (ht : b.Witness A T) : S = T := by
  have hcut : cutEdgeSet G (S ∆ T) = ∅ := by
    rw [cutEdgeSet_symmDiff, hs.2, ht.2, Finset.symmDiff_eq_empty]
  have hc : ((S ∆ T).card : ℝ) ≤ (S.card : ℝ) + (T.card : ℝ) := by
    exact_mod_cast card_symmDiff_le S T
  have hlt : (S ∆ T).card < Fintype.card V := by
    have hS := hs.1
    have hT := ht.1
    have hnonneg := b.radius_nonneg
    have hr := b.radius_lt
    exact_mod_cast (show ((S ∆ T).card : ℝ) < (Fintype.card V : ℝ) by linarith)
  exact Finset.symmDiff_eq_empty.mp (cut_empty_of_small b.positive b.expansion hlt hcut)

private def cutMoment {G : RegGraph V d} {D : ℕ} (b : CutBudget G D) (charge : V → ZMod 2)
    (A : Finset (Fin (edgeCount G))) : ℝ := by
  classical
  exact if h : ∃ S, b.Witness A S then chargeSign (∑ v ∈ h.choose, charge v) else 0

private theorem cutMoment_of_witness {G : RegGraph V d} {D : ℕ} (b : CutBudget G D)
    (charge : V → ZMod 2) {A : Finset (Fin (edgeCount G))} {S : Finset V}
    (hS : b.Witness A S) : cutMoment b charge A = chargeSign (∑ v ∈ S, charge v) := by
  classical
  have h : ∃ T, b.Witness A T := ⟨S, hS⟩
  rw [cutMoment, dite_eq_left h, b.witness_unique h.choose_spec hS]

private theorem cutMoment_empty {G : RegGraph V d} {D : ℕ} (b : CutBudget G D)
    (charge : V → ZMod 2) : cutMoment b charge ∅ = 1 := by
  have h : b.Witness ∅ ∅ := ⟨by simp [b.radius_nonneg], cutEdgeSet_empty G⟩
  rw [cutMoment_of_witness b charge h, Finset.sum_empty, chargeSign_zero]

private theorem cutMoment_toggle {G : RegGraph V d} {D : ℕ} (b : CutBudget G D)
    (charge : V → ZMod 2) (v : V) (A : Finset (Fin (edgeCount G)))
    (hA : A.card + d ≤ 2 * D) (hd : 0 < d) :
    cutMoment b charge (A ∆ incident G v) = cutMoment b charge A * chargeSign (charge v) := by
  classical
  let I := incident G v
  have hI : I.card = d := expander_incident_card G v v
  have hr : 1 ≤ b.radius := by
    have hN : d < Fintype.card V := by
      have hcard := G.card_neighborFinset v
      have hsub : G.neighborFinset v ⊆ univ.erase v := by
        intro u hu
        have hadj := (G.mem_neighborFinset).mp hu
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, mem_univ _⟩
      have hh := Finset.card_le_card hsub
      rw [hcard, Finset.card_erase_of_mem (mem_univ v), Finset.card_univ] at hh
      have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
      omega
    have hex := b.expansion {v} (by simp; omega)
    rw [← cutEdgeSet_card, cutEdgeSet_singleton] at hex
    change _ ≤ (I.card : ℝ) at hex
    rw [hI, Finset.card_singleton, Nat.cast_one, mul_one] at hex
    have hh : (d : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast (show d ≤ 2 * D by omega)
    exact (le_div_iff₀ b.positive).mpr (by simpa using hex.trans hh)
  have hB : (A ∆ I).card ≤ 2 * D := by
    have := card_symmDiff_le A I
    omega
  have step (B : Finset (Fin (edgeCount G))) (hB : B.card ≤ 2 * D)
      {S : Finset V} (hS : b.Witness B S) : b.Witness (B ∆ I) (S ∆ {v}) := by
    refine ⟨?_, by rw [cutEdgeSet_symmDiff, hS.2, cutEdgeSet_singleton]⟩
    have hc : ((S ∆ {v}).card : ℝ) ≤ (S.card : ℝ) + 1 := by
      exact_mod_cast (by simpa using card_symmDiff_le S {v})
    linarith [b.witness_card hS hB]
  change cutMoment b charge (A ∆ I) = _
  by_cases h : ∃ S, b.Witness A S
  · obtain ⟨S, hs⟩ := h
    rw [cutMoment_of_witness b charge (step A (by omega) hs),
      cutMoment_of_witness b charge hs, charge_sum_symmDiff, Finset.sum_singleton, chargeSign_add]
  · have h' : ¬ ∃ S, b.Witness (A ∆ I) S := by
      rintro ⟨S, hs⟩
      have ht := step (A ∆ I) hB hs
      rw [symmDiff_symmDiff_cancel_right] at ht
      exact h ⟨_, ht⟩
    simp only [cutMoment, h', h, dite_false, zero_mul]

private abbrev SmallEdges (G : RegGraph V d) (D : ℕ) :=
  { A : Finset (Fin (edgeCount G)) // A.card ≤ D }

private theorem CutBudget.combine {G : RegGraph V d} {D : ℕ} (b : CutBudget G D)
    {A B : Finset (Fin (edgeCount G))} {S T : Finset V}
    (hS : b.Witness A S) (hT : b.Witness B T)
    (hA : A.card ≤ 2 * D) (hB : B.card ≤ 2 * D) : b.Witness (A ∆ B) (S ∆ T) := by
  refine ⟨?_, by rw [cutEdgeSet_symmDiff, hS.2, hT.2]⟩
  have h : ((S ∆ T).card : ℝ) ≤ (S.card : ℝ) + (T.card : ℝ) := by
    exact_mod_cast card_symmDiff_le S T
  linarith [b.witness_card hS hA, b.witness_card hT hB]

private theorem small_diff_card {G : RegGraph V d} {D : ℕ} (A B : SmallEdges G D) :
    (A.1 ∆ B.1).card ≤ 2 * D := by
  have := card_symmDiff_le A.1 B.1
  have := A.2
  have := B.2
  omega

private def cutSetoid {G : RegGraph V d} {D : ℕ} (b : CutBudget G D) :
    Setoid (SmallEdges G D) where
  r A B := ∃ S, b.Witness (A.1 ∆ B.1) S
  iseqv := ⟨fun A => by
    refine ⟨∅, ?_, (cutEdgeSet_empty G).trans (Finset.symmDiff_eq_empty.mpr rfl).symm⟩
    simp [b.radius_nonneg], by
    intro A B h
    rwa [symmDiff_comm], by
    rintro A B C ⟨S, hs⟩ ⟨T, ht⟩
    refine ⟨S ∆ T, ?_⟩
    have hc := b.combine hs ht (small_diff_card A B) (small_diff_card B C)
    rwa [symmDiff_assoc, symmDiff_symmDiff_cancel_left] at hc⟩

private def classSign {G : RegGraph V d} {D : ℕ} (b : CutBudget G D) (charge : V → ZMod 2)
    (A : SmallEdges G D) : ℝ :=
  cutMoment b charge (A.1 ∆ (Quotient.mk (cutSetoid b) A).out.1)

open Classical in
private theorem cutMoment_factor {G : RegGraph V d} {D : ℕ} (b : CutBudget G D)
    (charge : V → ZMod 2) (A B : SmallEdges G D) :
    cutMoment b charge (A.1 ∆ B.1) =
      if Quotient.mk (cutSetoid b) A = Quotient.mk (cutSetoid b) B then
        classSign b charge A * classSign b charge B else 0 := by
  classical
  split_ifs with heq
  · let R := (Quotient.mk (cutSetoid b) A).out
    have hA : ∃ S, b.Witness (A.1 ∆ R.1) S :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (cutSetoid b) A)).symm
    have hB : ∃ S, b.Witness (B.1 ∆ R.1) S :=
      Quotient.exact (heq.symm.trans (Quotient.out_eq (Quotient.mk (cutSetoid b) A)).symm)
    obtain ⟨S, hs⟩ := hA
    obtain ⟨T, ht⟩ := hB
    have hc := b.combine hs ht (small_diff_card A R) (small_diff_card B R)
    rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, symmDiff_bot] at hc
    unfold classSign
    rw [← heq]
    change _ = cutMoment b charge (A.1 ∆ R.1) * cutMoment b charge (B.1 ∆ R.1)
    rw [cutMoment_of_witness b charge hc, cutMoment_of_witness b charge hs,
      cutMoment_of_witness b charge ht, charge_sum_symmDiff, chargeSign_add]
  · have hn : ¬ ∃ S, b.Witness (A.1 ∆ B.1) S := fun h => heq (Quotient.sound h)
    simp [cutMoment, hn]

private theorem gram_nonneg {ι κ : Type*} [DecidableEq κ] (s : Finset ι)
    (r : ι → κ) (a : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, if r i = r j then a i * a j else 0 := by
  classical
  calc
    0 ≤ ∑ k ∈ s.image r, (∑ i ∈ s, if r i = k then a i else 0) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    _ = ∑ i ∈ s, ∑ j ∈ s, if r i = r j then a i * a j else 0 := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h (k : κ) :
          (if r i = k then a i else 0) * (if r j = k then a j else 0) =
            if r i = k then (if r i = r j then a i * a j else 0) else 0 := by
        by_cases hk : r i = k
        · by_cases hij : r i = r j
          · have hji : r j = k := hij.symm.trans hk
            simp only [hk, hji, ite_true]
          · have hn : r j ≠ k := fun h => hij (hk.trans h.symm)
            simp only [hk, hn, Ne.symm hn, ite_true, ite_false, mul_zero]
        · simp [hk]
      calc
        _ = ∑ k ∈ s.image r, if r i = k then (if r i = r j then a i * a j else 0) else 0 :=
          Finset.sum_congr rfl fun k _ => (mul_comm _ _).trans (h k)
        _ = _ := by rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem r hi)]

private theorem cutMoment_positive {G : RegGraph V d} {D : ℕ} (b : CutBudget G D)
    (charge : V → ZMod 2) (q : Poly (edgeCount G)) (hq : q.totalDegree ≤ D) :
    0 ≤ multilinLift (cutMoment b charge) (q ^ 2) := by
  classical
  let A (a : Fin (edgeCount G) →₀ ℕ) : SmallEdges G D :=
    if h : a ∈ q.support then ⟨oddSupport a, (oddSupport_card a).trans ((le_totalDegree h).trans hq)⟩
    else ⟨∅, Nat.zero_le D⟩
  have hA (a) (ha : a ∈ q.support) : (A a).1 = oddSupport a := by simp only [A, dite_eq_left ha]
  have hx : q ^ 2 =
      (∑ a ∈ q.support, monomial a (q.coeff a)) *
        (∑ a ∈ q.support, monomial a (q.coeff a)) :=
    (pow_two q).trans (congrArg₂ (· * ·) q.as_sum q.as_sum)
  rw [hx]
  calc
    0 ≤ ∑ a ∈ q.support, ∑ c ∈ q.support,
        if Quotient.mk (cutSetoid b) (A a) = Quotient.mk (cutSetoid b) (A c) then
          (q.coeff a * classSign b charge (A a)) * (q.coeff c * classSign b charge (A c)) else 0 :=
      gram_nonneg q.support (fun a => Quotient.mk (cutSetoid b) (A a)) _
    _ = _ := by
      rw [Finset.sum_mul, map_sum]
      simp only [Finset.mul_sum, map_sum, monomial_mul_monomial,
        multilinLift_monomial, oddSupport_add]
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc => ?_
      rw [← hA a ha, ← hA c hc, cutMoment_factor]
      split_ifs <;> ring

/-- The signed-cut pseudo-expectation exists below `α |V| / 12` in half-degree. -/
@[no_expose] def grigorievPseudoExpectation (G : RegGraph V d) (charge : V → ZMod 2) (D : ℕ)
    (hd : 0 < d) {α : ℝ} (hα : 0 < α)
    (hexp : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      α * (S.card : ℝ) ≤ (cutEdges G S Sᶜ : ℝ))
    (hD : 12 * (D : ℝ) < α * (Fintype.card V : ℝ)) :
    PseudoExpectation (tseitinPolyAxioms G charge) D := by
  classical
  let b : CutBudget G D := ⟨α, hα, hexp, hD⟩
  refine
    { E := multilinLift (cutMoment b charge)
      normalized := ?_
      boolean := fun e h _ => multilinLift_boolAxiom_zero _ e h
      eq_zero := ?_
      positive := cutMoment_positive b charge }
  · rw [MvPolynomial.one_def, multilinLift_monomial, one_mul, oddSupport_zero,
      cutMoment_empty]
  · intro f hf h hh
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
    by_cases hz : h = 0
    · simp [hz]
    have hc : (incident G v).card = d := expander_incident_card G v v
    have hbound : h.totalDegree + d ≤ 2 * D := by
      have hb := degree_mul_binomial hz (incident G v) (by omega) (chargeSign (charge v))
      rw [hc] at hb
      exact hb.trans hh
    conv_lhs => rw [h.as_sum]
    rw [sum_mul, map_sum]
    apply Finset.sum_eq_zero
    intro a ha
    have hA : (oddSupport a).card + d ≤ 2 * D := by
      have := (oddSupport_card a).trans (le_totalDegree ha)
      omega
    rw [tseitinVertexAxiom, mul_sub, map_sub, monomialS_eq, monomial_mul_monomial,
      mul_one, show C (chargeSign (charge v)) = monomial 0 (chargeSign (charge v)) from rfl,
      monomial_mul_monomial, add_zero, multilinLift_monomial, multilinLift_monomial,
      oddSupport_add, oddSupport_exponents, cutMoment_toggle b charge v _ hA hd]
    ring

/-- The half-degree floor for arbitrary odd charges on a regular spectral expander. -/
theorem grigoriev_expander_tseitin_sos_degree_lower {G : RegGraph V d} {lam : ℝ}
    (hG : IsSpectralExpander G lam) (hd : 0 < d) (hlam : lam < 1)
    (charge : V → ZMod 2) (_hodd : ∑ v, charge v = 1) {D : ℕ}
    (p : SoSRefutation (tseitinPolyAxioms G charge) D) :
    ((1 - lam) * (d : ℝ) / 24) * (Fintype.card V : ℝ) ≤ (D : ℝ) := by
  by_contra! h
  let α := (1 - lam) * (d : ℝ) / 2
  have hα : 0 < α := div_pos (mul_pos (sub_pos.mpr hlam) (Nat.cast_pos.mpr hd)) (by norm_num)
  have hb : 12 * (D : ℝ) < α * (Fintype.card V : ℝ) := by
    unfold α
    linarith
  have hN : 0 < Fintype.card V := by
    by_contra! hz
    have hz' : Fintype.card V = 0 := by omega
    rw [hz', Nat.cast_zero, mul_zero] at hb
    exact (not_lt_of_ge (by positivity)) hb
  exact (pseudoExpectation_refutes_sos
    (grigorievPseudoExpectation G charge D hd hα (cheeger_edge_expansion_lower hG hN) hb)).false p

/-- The signed polynomial encoding of the distinguished-charge point-sum checks. -/
def expanderCurvePolyAxioms (G : RegGraph V d) (v₀ : V) : List (Poly (edgeCount G)) :=
  tseitinPolyAxioms G (tseitinExpanderParity G v₀).charge

theorem expanderCurveChecks_iff_eval (G : RegGraph V d) (v₀ : V) (hdn : d + 1 < Secp256k1.n)
    (x : Fin (edgeCount G) → ZMod 2) (v : V) :
    expanderCurveChecks G v₀ x v ↔
      eval (fun e => chargeSign (x e)) (tseitinVertexAxiom G (tseitinExpanderParity G v₀).charge v)
        = 0 := by
  rw [expanderCurveChecks_iff G v₀ hdn, eval_tseitinVertexAxiom_iff]
  simp [ResolutionProofFloor.Checks, parity_incident]

private theorem distinguished_charge_odd (G : RegGraph V d) (v₀ : V) :
    ∑ v, (tseitinExpanderParity G v₀).charge v = 1 := by
  simp [tseitinExpanderParity]

theorem secp256k1_expander_curve_sos_degree_lower {G : RegGraph V d} {lam : ℝ}
    (hG : IsSpectralExpander G lam) (hd : 0 < d) (hlam : lam < 1)
    (v₀ : V) {D : ℕ} (p : SoSRefutation (expanderCurvePolyAxioms G v₀) D) :
    ((1 - lam) * (d : ℝ) / 24) * (Fintype.card V : ℝ) ≤ (D : ℝ) :=
  grigoriev_expander_tseitin_sos_degree_lower hG hd hlam _
    (distinguished_charge_odd G v₀) p

private theorem paley_quadratic_bound {q : ℕ} (hq : 17 ≤ q) (hq4 : q % 4 = 1) :
    (q : ℝ) ^ 2 / 384 ≤
      ((1 - paleyLambda q) * (((q - 1) / 2 : ℕ) : ℝ) / 24) * (q : ℝ) := by
  have hqR : (17 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hsqrt : Real.sqrt (q : ℝ) ≤ (q : ℝ) / 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith
  have hlam : paleyLambda q ≤ 3 / 4 := by
    unfold paleyLambda
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hdNat : q ≤ 4 * ((q - 1) / 2) := by omega
  have hd : (q : ℝ) / 4 ≤ (((q - 1) / 2 : ℕ) : ℝ) := by
    have h : (q : ℝ) ≤ 4 * (((q - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hdNat
    linarith
  have hm := mul_le_mul (show (1 / 4 : ℝ) ≤ 1 - paleyLambda q by linarith)
    hd (by positivity) (by linarith)
  have hn := mul_le_mul_of_nonneg_right hm hq0
  nlinarith

/-- An explicit quadratic half-degree floor for prime-order Paley Tseitin. -/
theorem paley_tseitin_sos_degree_lower (q : ℕ) [Fact q.Prime] (hq4 : q % 4 = 1)
    (hq17 : 17 ≤ q) (charge : ZMod q → ZMod 2) (hodd : ∑ v, charge v = 1)
    {D : ℕ} (p : SoSRefutation (tseitinPolyAxioms (paleyGraph q hq4) charge) D) :
    (q : ℝ) ^ 2 / 384 ≤ (D : ℝ) := by
  have h := grigoriev_expander_tseitin_sos_degree_lower (paleyGraph_isSpectralExpander q hq4)
    (by omega) (paleyLambda_lt_one hq4) charge hodd p
  rw [ZMod.card] at h
  exact (paley_quadratic_bound hq17 hq4).trans h

/-- The quadratic floor also holds for the Paley family labeled by curve points. -/
theorem secp256k1_labeled_paley_sos_degree_lower (q : ℕ) [Fact q.Prime] (hq4 : q % 4 = 1)
    (hq17 : 17 ≤ q) (hqn : q ≤ Secp256k1.n)
    (v₀ : { P : Secp256k1.Subgroup // P ∈ secp256k1VertexSet q }) {D : ℕ}
    (p : SoSRefutation (expanderCurvePolyAxioms (secp256k1LabeledPaley q hq4 hqn) v₀) D) :
    (q : ℝ) ^ 2 / 384 ≤ (D : ℝ) := by
  have h := secp256k1_expander_curve_sos_degree_lower
    (secp256k1LabeledPaley_isSpectralExpander q hq4 hqn) (by omega) (paleyLambda_lt_one hq4) v₀ p
  rw [Fintype.card_congr (secp256k1VertexEquiv q hqn).symm, ZMod.card] at h
  exact (paley_quadratic_bound hq17 hq4).trans h

/-- The full subgroup Cayley instance uses the unconditional spectral gap `1 - 2⁻¹²⁷`. -/
theorem secp256k1_paley_cayley_tseitin_sos_degree_lower (v₀ : Secp256k1.Subgroup) {D : ℕ}
    (p : SoSRefutation (expanderCurvePolyAxioms secp256k1PaleyCayley v₀) D) :
    ((1 - (1 : ℝ) / 2 ^ 127) * (((Secp256k1.n - 1) / 2 : ℕ) : ℝ) / 24) *
      (Secp256k1.n : ℝ) ≤ (D : ℝ) := by
  have hn : 17 ≤ Secp256k1.n :=
    le_trans (by norm_num : 17 ≤ 2 ^ 255) Secp256k1.n_bit_bounds.1
  have hlam : paleyLambda Secp256k1.n < 1 :=
    secp256k1PaleyCayley_lam_lt.trans (by norm_num)
  have h := secp256k1_expander_curve_sos_degree_lower secp256k1PaleyCayley_isSpectralExpander
    (by omega) hlam v₀ p
  rw [Secp256k1.card_subgroup] at h
  refine le_trans ?_ h
  gcongr
  exact secp256k1PaleyCayley_lam_lt.le

end Tseitin
end
end RhoFloor.SumOfSquaresFloor
