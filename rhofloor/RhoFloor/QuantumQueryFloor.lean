module

public import RhoFloor.MAJ3HigherOrderPush
public import RhoFloor.PTFSensitivityFloor
public import RhoFloor.AC0ECBridge
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Quantum Query Complexity: BBCMW Polynomial Method, Ambainis Adversary & `secp256k1` Instantiations

Formalizes quantum query lower bounds in the finite phase-oracle model (`QuantumQueryAlgo n T`)
over `ℂ`, where an extra dummy coordinate `n` acts as the identity (supporting controlled/partial
queries), input-independent state preparation is absorbed into the normalized `initial` state,
and each oracle call is followed by an input-independent unitary `U t`:

1. **BBCMW Polynomial Method (`quantum_state_poly_deg_le_T`, `quantum_acceptProb_poly_deg_le_two_T`):**
   Amplitude polynomials have degree `≤ T` and acceptance probability is a real multivariate
   polynomial of degree `≤ 2 * T`, yielding zero-Grover-speedup linear query floors (`m ≤ 2 * T`)
   for `Parity` and `m`-point `secp256k1` summation (`secp256k1_compressed_iterAdd_quantum_query_lower`)
   for every error `ε < 1/2`.
2. **Ambainis Unweighted Quantum Adversary (`ambainis_adversary_lower_bound`):**
   Tight phase-oracle adversary bound `(1 - 2 * √(ε * (1 - ε))) * √(m * m' / (l * l')) ≤ 2 * T`.
3. **Grover Optimality & Shor/QFT Scope (`secp256k1_unstructured_search_quantum_lower`):**
   Black-box unstructured 256-bit search requires `T > 2^122` at error `1/3` and `T ≥ 2^127` exact.
   *Honest scope:* applies strictly to unstructured black-box query models and does not contradict
   Shor's algorithm, which exploits the Abelian group law `(ZMod n, +)` via QFT outside this model.
4. **Concrete `isValidSecpXBool` Floors:**
   Approximate real degree `≥ 6` for every `ε < 1/2`, `3 ≤ T` for every `ε < 1/2`, and via the
   172 certified neighbors at `x = 10144602`, `7 ≤ T` exact (`3 ≤ T` at error `1/10`).
-/

@[expose] public section

namespace RhoFloor.QuantumQueryFloor

open scoped BigOperators ComplexConjugate Matrix
open MvPolynomial
open RhoFloor.AC0Floor RhoFloor.AC0ECBridge RhoFloor.CircuitDefs
open RhoFloor.PTFFloor RhoFloor.PTFSensitivityFloor RhoFloor.AlgebraicFloor

def bit {R : Type*} [Zero R] [One R] (b : Bool) : R := if b then 1 else 0

def boolToComplex {n : ℕ} (x : Fin n → Bool) (i : Fin n) : ℂ := bit (x i)

def boolToReal {n : ℕ} (x : Fin n → Bool) (i : Fin n) : ℝ := bit (x i)

abbrev QueryBasis (n w : ℕ) := Fin (n + 1) × Fin w

structure QuantumQueryAlgo (n T : ℕ) where
  width : ℕ
  initial : QueryBasis n width → ℂ
  initial_normalized : ∑ s, ‖initial s‖ ^ 2 = 1
  U : Fin T → Matrix (QueryBasis n width) (QueryBasis n width) ℂ
  unitary : ∀ t, (U t)ᴴ * U t = 1
  accept : Finset (QueryBasis n width)

def phase {n : ℕ} (x : Fin n → Bool) (i : Fin (n + 1)) : ℂ :=
  if hi : i.val < n then (if x ⟨i.val, hi⟩ then -1 else 1) else 1

noncomputable def QuantumQueryAlgo.state {n T : ℕ} (A : QuantumQueryAlgo n T)
    (x : Fin n → Bool) : (t : ℕ) → t ≤ T → QueryBasis n A.width → ℂ
  | 0, _ => A.initial
  | t + 1, ht => (A.U ⟨t, by omega⟩).mulVec
      (fun s => phase x s.1 * A.state x t (by omega) s)

noncomputable def acceptProb {n T : ℕ} (A : QuantumQueryAlgo n T) (x : Fin n → Bool) : ℝ :=
  ∑ s ∈ A.accept, ‖A.state x T le_rfl s‖ ^ 2

def Computes {n T : ℕ} (A : QuantumQueryAlgo n T) (ε : ℝ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x, |acceptProb A x - bit (f x)| ≤ ε

noncomputable def phasePoly {n : ℕ} (i : Fin (n + 1)) : MvPolynomial (Fin n) ℂ :=
  if hi : i.val < n then 1 - C 2 * X ⟨i.val, hi⟩ else 1

private theorem eval_phasePoly {n : ℕ} (x : Fin n → Bool) (i : Fin (n + 1)) :
    eval (boolToComplex x) (phasePoly i) = phase x i := by
  by_cases hi : i.val < n
  · cases hx : x ⟨i.val, hi⟩ <;>
      norm_num [phasePoly, phase, hi, boolToComplex, bit, hx]
  · simp [phasePoly, phase, hi]

private theorem phasePoly_degree {n : ℕ} (i : Fin (n + 1)) :
    (phasePoly i).totalDegree ≤ 1 := by
  unfold phasePoly
  split
  · refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    exact (totalDegree_mul _ _).trans (by simp)
  · simp

noncomputable def ampPoly {n T : ℕ} (A : QuantumQueryAlgo n T) :
    (t : ℕ) → t ≤ T → QueryBasis n A.width → MvPolynomial (Fin n) ℂ
  | 0, _, s => C (A.initial s)
  | t + 1, ht, s => ∑ j, C (A.U ⟨t, by omega⟩ s j) *
      (phasePoly j.1 * ampPoly A t (by omega) j)

/-- Each amplitude after `t` queries is a polynomial of degree at most `t`. -/
theorem quantum_state_poly_deg_le_T {n T : ℕ} (A : QuantumQueryAlgo n T)
    (t : ℕ) (ht : t ≤ T) (s : QueryBasis n A.width) :
    (ampPoly A t ht s).totalDegree ≤ t ∧
      ∀ x, eval (boolToComplex x) (ampPoly A t ht s) = A.state x t ht s := by
  induction t generalizing s with
  | zero => simp [ampPoly, QuantumQueryAlgo.state]
  | succ t ih =>
    have h : t ≤ T := by omega
    constructor
    · rw [ampPoly]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
      intro j _
      exact (totalDegree_mul _ _).trans (by
        rw [totalDegree_C, zero_add]
        exact (totalDegree_mul _ _).trans (by
          have hp := phasePoly_degree j.1
          have ha := (ih h j).1
          omega))
    · intro x
      simp [ampPoly, QuantumQueryAlgo.state, Matrix.mulVec, dotProduct, eval_phasePoly,
        fun j => (ih h j).2 x]

private theorem degree_sum_monomials {R S : Type*} [CommSemiring R] [CommSemiring S]
    {n : ℕ} (P : MvPolynomial (Fin n) R) (c : (Fin n →₀ ℕ) → S) :
    (∑ d ∈ P.support, monomial d (c d)).totalDegree ≤ P.totalDegree :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le fun _d hd =>
    (totalDegree_monomial_le _ _).trans (le_totalDegree hd))

private noncomputable def realPartPoly {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin n) ℝ := ∑ d ∈ P.support, monomial d (P.coeff d).re

private theorem eval_realPartPoly {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (x : Fin n → Bool) :
    eval (boolToReal x) (realPartPoly P) = (eval (boolToComplex x) P).re := by
  conv_rhs => rw [← support_sum_monomial_coeff P]
  simp only [realPartPoly, map_sum, eval_monomial]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro d _
  have hc : (d.prod fun i a => boolToComplex x i ^ a) =
      ((d.prod fun i a => boolToReal x i ^ a : ℝ) : ℂ) := by
    simp only [Finsupp.prod, Complex.ofReal_prod, Complex.ofReal_pow]
    congr 1
    funext i
    cases hx : x i <;> simp [boolToComplex, boolToReal, bit, hx]
  rw [hc]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- The BBCMW polynomial method for acceptance probabilities. -/
theorem quantum_acceptProb_poly_deg_le_two_T {n T : ℕ} (A : QuantumQueryAlgo n T) :
    ∃ P : MvPolynomial (Fin n) ℝ, P.totalDegree ≤ 2 * T ∧
      ∀ x, eval (boolToReal x) P = acceptProb A x := by
  let Q := ampPoly A T le_rfl
  let conjPoly := MvPolynomial.map (σ := Fin n) (starRingEnd ℂ)
  have hc (x : Fin n → Bool) : starRingEnd ℂ ∘ boolToComplex x = boolToComplex x := by
    funext i
    cases x i <;> simp [boolToComplex, bit, *]
  refine ⟨∑ s ∈ A.accept, realPartPoly (Q s * conjPoly (Q s)), ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
    intro s _
    have h₁ : (Q s).totalDegree ≤ T := (quantum_state_poly_deg_le_T A T le_rfl s).1
    have h₂ : (conjPoly (Q s)).totalDegree ≤ (Q s).totalDegree :=
      totalDegree_le_of_support_subset (support_map_subset _ _)
    exact (degree_sum_monomials _ _).trans
      ((totalDegree_mul _ _).trans (by omega))
  · intro x
    simp only [map_sum, acceptProb, eval_realPartPoly, map_mul]
    apply Finset.sum_congr rfl
    intro s _
    have he := (quantum_state_poly_deg_le_T A T le_rfl s).2 x
    have hconj : eval (boolToComplex x) (conjPoly (Q s)) =
        starRingEnd ℂ (eval (boolToComplex x) (Q s)) := by
      rw [MvPolynomial.map_eval, hc]
    change (eval (boolToComplex x) (Q s) * eval (boolToComplex x) (conjPoly (Q s))).re = _
    rw [hconj, show eval (boolToComplex x) (Q s) = _ from he, Complex.mul_conj']
    rw [← Complex.ofReal_pow, Complex.ofReal_re]

def ExactRealPolyRep {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x, eval (boolToReal x) P = bit (f x)

def ApproxRealPolyRep {n : ℕ} (ε : ℝ) (P : MvPolynomial (Fin n) ℝ)
    (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x, |eval (boolToReal x) P - bit (f x)| ≤ ε

theorem ExactRealPolyRep.approx {n : ℕ} {P : MvPolynomial (Fin n) ℝ}
    {f : (Fin n → Bool) → Bool} (h : ExactRealPolyRep P f) : ApproxRealPolyRep 0 P f := by
  intro x
  rw [h x, sub_self, abs_zero]
private theorem parityFn_flip_bit {n : ℕ} (x : Cube n) (v : Fin n) :
    parityFn n (PTFSensitivityFloor.flip v x) = !(parityFn n x) := by
  unfold parityFn
  have hflip_acc : ∀ (l : List (Fin n)) (u : Bool),
      l.foldl (fun b i => xor b (x i)) (!u) = !(l.foldl (fun b i => xor b (x i)) u) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons z zs ihz =>
        intro u
        simp only [List.foldl_cons]
        have hx : xor (!u) (x z) = !(xor u (x z)) := by cases u <;> cases x z <;> rfl
        rw [hx, ihz]
  have hgo : ∀ (l : List (Fin n)) (acc : Bool), l.Nodup →
      l.foldl (fun a i => xor a (PTFSensitivityFloor.flip v x i)) acc =
        if v ∈ l then !(l.foldl (fun a i => xor a (x i)) acc)
        else l.foldl (fun a i => xor a (x i)) acc := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a rest ih =>
        intro acc hnod
        have hnc := List.nodup_cons.mp hnod
        simp only [List.foldl_cons, List.mem_cons]
        by_cases hav : a = v
        · subst hav
          rw [flip_apply_same, ite_eq_left (Or.inl rfl), ih _ hnc.2, ite_eq_right hnc.1]
          have hx0 : xor acc (!(x a)) = !(xor acc (x a)) := by cases acc <;> cases x a <;> rfl
          rw [hx0, hflip_acc]
        · have hva : v ≠ a := Ne.symm hav
          rw [flip_apply_ne v x a hav]
          simp only [hva, false_or]
          exact ih _ hnc.2
  rw [hgo (List.finRange n) false (List.nodup_finRange n)]
  simp only [List.mem_finRange, ↓reduceIte]

private theorem parityFn_eq_countP_mod_two' {m : ℕ} (x : Cube m) :
    parityFn m x = decide (((List.finRange m).countP fun i => x i) % 2 = 1) := by
  unfold parityFn
  have hgo : ∀ (l : List (Fin m)) (acc : Bool),
      l.foldl (fun a i => xor a (x i)) acc =
        decide (((l.countP fun i => x i) + if acc then 1 else 0) % 2 = 1) := by
    intro l
    induction l with
    | nil => intro acc; cases acc <;> simp
    | cons a rest ih =>
        intro acc
        simp only [List.foldl_cons, ih, List.countP_cons]
        have hmod := Nat.mod_two_eq_zero_or_one (rest.countP fun i => x i)
        cases acc <;> cases hx : x a <;> rcases hmod with hm | hm <;>
          simp [hm, Nat.add_mod]
  simpa using hgo (List.finRange m) false

private theorem flip_involutive {n : ℕ} (i : Fin n) : Function.Involutive (PTFSensitivityFloor.flip i) := by
    intro x
    funext j
    by_cases h : j = i
    · subst j
      simp only [flip_apply_same, Bool.not_not]
    · rw [flip_apply_ne _ _ _ h, flip_apply_ne _ _ _ h]

private def flipEquiv {n : ℕ} (i : Fin n) : Cube n ≃ Cube n :=
  ⟨PTFSensitivityFloor.flip i, PTFSensitivityFloor.flip i, flip_involutive i, flip_involutive i⟩

private theorem parity_monomial_orthogonal {n : ℕ} (d : Fin n →₀ ℕ)
    (hd : d.sum (fun _ e => e) < n) (r : ℝ) :
    ∑ x : Cube n, boolSign (parityFn n x) *
      eval (boolToReal x) (monomial d r) = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, i ∉ d.support := by
    by_contra! h
    have hu : d.support = Finset.univ := Finset.eq_univ_of_forall h
    have hcard : d.support.card ≤ d.sum (fun _ e => e) := by
      simp only [Finsupp.sum, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun j hj => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
    rw [hu, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  let g (x : Cube n) := boolSign (parityFn n x) * eval (boolToReal x) (monomial d r)
  have hg (x : Cube n) : g (PTFSensitivityFloor.flip i x) = -g x := by
    have he : eval (boolToReal (PTFSensitivityFloor.flip i x)) (monomial d r) =
        eval (boolToReal x) (monomial d r) := by
      simp only [eval_monomial, Finsupp.prod]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      rw [boolToReal, flip_apply_ne _ _ _ (by rintro rfl; exact hi hj)]
      rfl
    dsimp [g]
    rw [he, parityFn_flip_bit]
    cases parityFn n x <;> simp [boolSign]
  change ∑ x, g x = 0
  have hs := (flipEquiv i).sum_comp g
  change ∑ x, g (PTFSensitivityFloor.flip i x) = ∑ x, g x at hs
  simp only [hg, Finset.sum_neg_distrib] at hs
  linarith

/-- A polynomial with a strict margin at the parity threshold has full degree. -/
theorem parity_approx_real_deg_ge_n {n : ℕ} {ε : ℝ} (hε : ε < 1 / 2)
    (P : MvPolynomial (Fin n) ℝ) (hP : ApproxRealPolyRep ε P (parityFn n)) :
    n ≤ P.totalDegree := by
  classical
  by_contra! h
  let Q := P - C (1 / 2)
  have hQ : Q.totalDegree < n := (totalDegree_sub_C_le _ _).trans_lt h
  have hz : ∑ x : Cube n, boolSign (parityFn n x) * eval (boolToReal x) Q = 0 := by
    conv_lhs => rw [← support_sum_monomial_coeff Q]
    simp only [map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun d hd =>
      parity_monomial_orthogonal d ((le_totalDegree hd).trans_lt hQ) (Q.coeff d)
  have hp (x : Cube n) : 0 < boolSign (parityFn n x) * eval (boolToReal x) Q := by
    have hx := abs_le.mp (hP x)
    cases hb : parityFn n x <;> simp [Q, boolSign] <;>
      simp [bit, hb] at hx <;> linarith
  exact (ne_of_gt (Finset.sum_pos (fun x _ => hp x) Finset.univ_nonempty)) hz

theorem parity_exact_real_deg_ge_n {n : ℕ}
    (P : MvPolynomial (Fin n) ℝ) (hP : ExactRealPolyRep P (parityFn n)) : n ≤ P.totalDegree :=
  parity_approx_real_deg_ge_n (by norm_num) P hP.approx

theorem parity_quantum_query_lower {n T : ℕ} {ε : ℝ} (hε : ε < 1 / 2)
    (A : QuantumQueryAlgo n T) (hA : Computes A ε (parityFn n)) : n ≤ 2 * T := by
  obtain ⟨P, hd, he⟩ := quantum_acceptProb_poly_deg_le_two_T A
  exact (parity_approx_real_deg_ge_n hε P (fun x => he x ▸ hA x)).trans hd

private theorem sum_bit_dlog_parity {m : ℕ} (hm : m < Secp256k1.n) (x : Cube m) :
    decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 2 = 1) = parityFn m x := by
  rw [secpIterAdd_bitToSecp, parityFn_eq_countP_mod_two', secpDlog_nsmul_gen]
  exact lt_of_le_of_lt (le_trans List.countP_le_length (by simp)) hm

/-- The restriction to inputs in `{0,G}^m` already requires linearly many queries. -/
theorem secp256k1_iterAdd_quantum_query_lower {m T : ℕ} {ε : ℝ} (hm : m < Secp256k1.n)
    (hε : ε < 1 / 2) (A : QuantumQueryAlgo m T)
    (hA : Computes A ε (fun x => decide
      (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 2 = 1))) : m ≤ 2 * T :=
  parity_quantum_query_lower hε A (fun x => sum_bit_dlog_parity hm x ▸ hA x)

private theorem iterAdd_encoded_quantum_query_lower {m w T : ℕ} {ε : ℝ}
    (hm : m < Secp256k1.n) (hε : ε < 1 / 2)
    (enc : Secp256k1.Subgroup → Fin w → Bool) (index : Fin (m * w) → Fin m)
    (coord : Fin (m * w) → Fin w) (A : QuantumQueryAlgo (m * w) T)
    (hA : ∀ Ps : Fin m → Secp256k1.Subgroup,
      |acceptProb A (fun j => enc (Ps (index j)) (coord j)) -
        bit (decide (secpDlog (secpIterAdd m Ps) % 2 = 1))| ≤ ε) : m ≤ 2 * T := by
  obtain ⟨P, hd, he⟩ := quantum_acceptProb_poly_deg_le_two_T A
  let sub (j : Fin (m * w)) : MvPolynomial (Fin m) ℝ :=
    match enc 0 (coord j), enc Secp256k1.gen (coord j) with
    | false, false => 0
    | true, true => 1
    | false, true => X (index j)
    | true, false => 1 - X (index j)
  have hsub (j) : (sub j).totalDegree ≤ 1 := by
    cases h₀ : enc 0 (coord j) <;> cases h₁ : enc Secp256k1.gen (coord j) <;> simp [sub, h₀, h₁]
    exact (totalDegree_sub _ _).trans (by simp)
  let Q := eval₂ C sub P
  have hQ : Q.totalDegree ≤ P.totalDegree := by
    simpa [Q] using totalDegree_eval₂_le_of_deg_le_one (RingHom.id ℝ) sub hsub P
  refine (parity_approx_real_deg_ge_n hε Q ?_).trans (hQ.trans hd)
  intro x
  let Ps := fun i => bitToSecp (x i)
  have hv (j) : eval (boolToReal x) (sub j) =
      boolToReal (fun j => enc (Ps (index j)) (coord j)) j := by
    cases h₀ : enc 0 (coord j) <;> cases h₁ : enc Secp256k1.gen (coord j) <;>
      cases hx : x (index j) <;> norm_num [sub, Ps, h₀, h₁, hx, bitToSecp, boolToReal, bit]
  have hid : (eval (boolToReal x)).comp C = RingHom.id ℝ := by ext a; simp
  simp only [Q, eval_eval₂, hid, hv, ← sum_bit_dlog_parity hm x]
  change |eval (boolToReal (fun j => enc (Ps (index j)) (coord j))) P - _| ≤ _
  rw [he]
  exact hA Ps

/-- The linear query floor also holds for bit queries to uncompressed point encodings. -/
theorem secp256k1_affine_iterAdd_quantum_query_lower {m T : ℕ} {ε : ℝ}
    (hm : m < Secp256k1.n) (hε : ε < 1 / 2) (A : QuantumQueryAlgo (m * 513) T)
    (hA : ∀ Ps : Fin m → Secp256k1.Subgroup,
      |acceptProb A (fun j => encodeSecpPoint
        (Ps ⟨j.val / 513, Nat.div_lt_of_lt_mul (by omega)⟩)
        ⟨j.val % 513, Nat.mod_lt _ (by decide)⟩) -
        bit (decide (secpDlog (secpIterAdd m Ps) % 2 = 1))| ≤ ε) : m ≤ 2 * T :=
  iterAdd_encoded_quantum_query_lower hm hε encodeSecpPoint
    (fun j => ⟨j.val / 513, Nat.div_lt_of_lt_mul (by omega)⟩)
    (fun j => ⟨j.val % 513, Nat.mod_lt _ (by decide)⟩) A hA

theorem secp256k1_compressed_iterAdd_quantum_query_lower {m T : ℕ} {ε : ℝ}
    (hm : m < Secp256k1.n) (hε : ε < 1 / 2) (A : QuantumQueryAlgo (m * 257) T)
    (hA : ∀ Ps : Fin m → Secp256k1.Subgroup,
      |acceptProb A (encodeCompressedSecpTuple Ps) -
        bit (decide (secpDlog (secpIterAdd m Ps) % 2 = 1))| ≤ ε) : m ≤ 2 * T :=
  iterAdd_encoded_quantum_query_lower hm hε encodeCompressedSecpPoint
    (fun j => ⟨j.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩)
    (fun j => ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩) A hA

noncomputable def overlap {S : Type*} [Fintype S] (u v : S → ℂ) : ℂ :=
  dotProduct (star u) v

private theorem overlap_unitary {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℂ) (hU : Uᴴ * U = 1) (u v : S → ℂ) :
    overlap (U.mulVec u) (U.mulVec v) = overlap u v := by
  simp only [overlap, Matrix.star_mulVec]
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

private theorem overlap_self {S : Type*} [Fintype S] (u : S → ℂ) :
    overlap u u = ((∑ s, ‖u s‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Complex.ofReal_pow]
  exact Complex.conj_mul' (u s)

private theorem phase_norm {n : ℕ} (x : Cube n) (i : Fin (n + 1)) :
    ‖phase x i‖ = 1 := by
  unfold phase
  split
  · split <;> simp
  · simp

/-- All intermediate states have squared norm one. -/
theorem QuantumQueryAlgo.state_normalized {n T : ℕ} (A : QuantumQueryAlgo n T)
    (x : Cube n) (t : ℕ) (ht : t ≤ T) : ∑ s, ‖A.state x t ht s‖ ^ 2 = 1 := by
  induction t with
  | zero => exact A.initial_normalized
  | succ t ih =>
    have h : t ≤ T := by omega
    have hu := overlap_unitary _ (A.unitary ⟨t, by omega⟩)
      (fun s => phase x s.1 * A.state x t h s) (fun s => phase x s.1 * A.state x t h s)
    rw [overlap_self, overlap_self] at hu
    unfold QuantumQueryAlgo.state
    apply Complex.ofReal_injective
    simpa only [norm_mul, phase_norm, one_mul, ih h, Complex.ofReal_one] using hu

private theorem overlap_finset_bound {S : Type*} (F : Finset S) (u v : S → ℂ) :
    ‖∑ s ∈ F, conj (u s) * v s‖ ≤
      Real.sqrt (∑ s ∈ F, ‖u s‖ ^ 2) * Real.sqrt (∑ s ∈ F, ‖v s‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_mul, Complex.norm_conj] using
    Real.sum_mul_le_sqrt_mul_sqrt F (fun s => ‖u s‖) (fun s => ‖v s‖)

private theorem sqrt_acceptance_bound {a b ε : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (haε : a ≤ ε) (hbε : 1 - ε ≤ b) (hε : ε < 1 / 2) :
    Real.sqrt a * Real.sqrt b + Real.sqrt (1 - a) * Real.sqrt (1 - b) ≤
      2 * Real.sqrt (ε * (1 - ε)) := by
  have e₀ : 0 ≤ ε := ha.trans haε
  have e₁ : 0 ≤ 1 - ε := by linarith
  have hb₀ : 0 ≤ b := e₁.trans hbε
  have ha₁ : 0 ≤ 1 - a := by linarith
  have hb₁ : 0 ≤ 1 - b := by linarith
  let c := Real.sqrt a * Real.sqrt b + Real.sqrt (1 - a) * Real.sqrt (1 - b)
  let d := Real.sqrt (1 - a) * Real.sqrt b - Real.sqrt a * Real.sqrt (1 - b)
  have hunit : c ^ 2 + d ^ 2 = 1 := by
    calc
      c ^ 2 + d ^ 2 =
          ((Real.sqrt a)^2 + (Real.sqrt (1-a))^2) *
          ((Real.sqrt b)^2 + (Real.sqrt (1-b))^2) := by dsimp [c, d]; ring
      _ = 1 := by rw [Real.sq_sqrt ha, Real.sq_sqrt ha₁, Real.sq_sqrt hb₀, Real.sq_sqrt hb₁]; ring
  have hpos : 1 - ε ≤ Real.sqrt (1 - a) * Real.sqrt b := by
    calc
      1 - ε = Real.sqrt (1 - ε) * Real.sqrt (1 - ε) := (Real.mul_self_sqrt e₁).symm
      _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt hbε)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hneg : Real.sqrt a * Real.sqrt (1 - b) ≤ ε := by
    calc
      _ ≤ Real.sqrt ε * Real.sqrt ε := mul_le_mul (Real.sqrt_le_sqrt haε)
        (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = ε := Real.mul_self_sqrt e₀
  have hd : 1 - 2 * ε ≤ d := by dsimp [d]; linarith
  have hj : (1 - 2 * ε)^2 ≤ d^2 := by
    exact pow_le_pow_left₀ (by linarith) hd _
  change c ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (mul_nonneg e₀ e₁)]
  nlinarith only [hunit, hj]

private theorem final_overlap_bound {n T : ℕ} (A : QuantumQueryAlgo n T)
    {ε : ℝ} {f : Cube n → Bool} (hε : ε < 1 / 2) (hA : Computes A ε f)
    (x y : Cube n) (hx : f x = false) (hy : f y = true) :
    ‖overlap (A.state x T le_rfl) (A.state y T le_rfl)‖ ≤
      2 * Real.sqrt (ε * (1 - ε)) := by
  classical
  let u := A.state x T le_rfl
  let v := A.state y T le_rfl
  let F := A.accept
  let G := Finset.univ \ F
  have hsum {K : Type} [AddCommMonoid K] (g : QueryBasis n A.width → K) : (∑ s ∈ F, g s) + (∑ s ∈ G, g s) = ∑ s, g s := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ F)]
  have hxG : ∑ s ∈ G, ‖u s‖ ^ 2 = 1 - acceptProb A x := by
    have h := hsum (fun s => ‖u s‖ ^ 2)
    rw [A.state_normalized] at h
    change acceptProb A x + _ = _ at h
    linarith
  have hyG : ∑ s ∈ G, ‖v s‖ ^ 2 = 1 - acceptProb A y := by
    have h := hsum (fun s => ‖v s‖ ^ 2)
    rw [A.state_normalized] at h
    change acceptProb A y + _ = _ at h
    linarith
  have ha : 0 ≤ acceptProb A x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : acceptProb A y ≤ 1 := by
    linarith [Finset.sum_nonneg (s := G) (fun s _ => sq_nonneg ‖v s‖)]
  have he₁ := (abs_le.mp (hA x)).2
  have he₂ := (abs_le.mp (hA y)).1
  simp only [hx, bit, Bool.false_eq_true, ↓reduceIte, sub_zero] at he₁
  simp only [hy, bit, ↓reduceIte] at he₂
  change ‖∑ s, conj (u s) * v s‖ ≤ _
  rw [← hsum (fun s => conj (u s) * v s)]
  refine (norm_add_le _ _).trans ((add_le_add (overlap_finset_bound F u v)
    (overlap_finset_bound G u v)).trans ?_)
  rw [hxG, hyG]
  change Real.sqrt (acceptProb A x) * Real.sqrt (acceptProb A y) + _ ≤ _
  exact sqrt_acceptance_bound ha hb he₁ (by linarith) hε

/-- A dummy-slot query never distinguishes two inputs. -/
def differs {n : ℕ} (x y : Cube n) (i : Fin (n + 1)) : Prop :=
  ∃ hi : i.val < n, x ⟨i.val, hi⟩ ≠ y ⟨i.val, hi⟩

instance {n : ℕ} (x y : Cube n) (i : Fin (n + 1)) : Decidable (differs x y i) :=
  if hi : i.val < n then
    decidable_of_iff (x ⟨i.val, hi⟩ ≠ y ⟨i.val, hi⟩) ⟨fun h => ⟨hi, h⟩, fun ⟨_, h⟩ => h⟩
  else isFalse (fun ⟨h, _⟩ => hi h)

private theorem phase_factor {n : ℕ} (x y : Cube n) (i : Fin (n + 1)) :
    1 - conj (phase x i) * phase y i = if differs x y i then 2 else 0 := by
  by_cases h : i.val < n
  · cases hx : x ⟨i.val, h⟩ <;> cases hy : y ⟨i.val, h⟩ <;>
      norm_num [phase, differs, h, hx, hy]
  · simp [phase, differs, h]

private theorem overlap_query_change {n w : ℕ} (x y : Cube n)
    (u v : QueryBasis n w → ℂ) :
    ‖overlap u v‖ - ‖overlap (fun s => phase x s.1 * u s) (fun s => phase y s.1 * v s)‖
      ≤ 2 * ∑ s : QueryBasis n w, if differs x y s.1 then ‖u s‖ * ‖v s‖ else 0 := by
  refine (norm_sub_norm_le _ _).trans ?_
  have he :
      overlap u v - overlap (fun s => phase x s.1 * u s) (fun s => phase y s.1 * v s) =
      ∑ s : QueryBasis n w, (1 - conj (phase x s.1) * phase y s.1) * (conj (u s) * v s) := by
    simp only [overlap, dotProduct, Pi.star_apply, ← Finset.sum_sub_distrib, star_mul]
    apply Finset.sum_congr rfl
    intro s _
    change conj (u s) * v s - (conj (u s) * conj (phase x s.1)) *
      (phase y s.1 * v s) = _
    ring
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [phase_factor]
  split
  · simp
  · simp

/-- Sum of absolute inner products over the adversary relation at time `t`. -/
noncomputable def adversaryProgress {n T : ℕ} (A : QuantumQueryAlgo n T)
    (R : Finset (Cube n × Cube n)) (t : ℕ) (ht : t ≤ T) : ℝ :=
  ∑ p ∈ R, ‖overlap (A.state p.1 t ht) (A.state p.2 t ht)‖

/-- The edge bounds are stated using the two coordinate projections of the relation. -/
structure AdversaryRelation (n : ℕ) (f : Cube n → Bool) (m m' l l' : ℕ) where
  left : Finset (Cube n)
  right : Finset (Cube n)
  edges : Finset (Cube n × Cube n)
  nonempty : edges.Nonempty
  endpoints : ∀ p ∈ edges, p.1 ∈ left ∧ p.2 ∈ right
  left_false : ∀ x ∈ left, f x = false
  right_true : ∀ y ∈ right, f y = true
  left_degree : ∀ x ∈ left, m ≤ (edges.filter fun p => p.1 = x).card
  right_degree : ∀ y ∈ right, m' ≤ (edges.filter fun p => p.2 = y).card
  left_load : ∀ x ∈ left, ∀ i : Fin n,
    (edges.filter fun p => p.1 = x ∧ p.1 i ≠ p.2 i).card ≤ l
  right_load : ∀ y ∈ right, ∀ i : Fin n,
    (edges.filter fun p => p.2 = y ∧ p.1 i ≠ p.2 i).card ≤ l'

private theorem projection_mass {E B S : Type*} [Fintype S] [DecidableEq B]
    (R : Finset E) (X : Finset B) (q : E → B)
    (hq : ∀ e ∈ R, q e ∈ X) (D : E → S → Prop) [∀ e s, Decidable (D e s)]
    {m l : ℕ} (hm : 0 < m)
    (hdeg : ∀ x ∈ X, m ≤ (R.filter fun e => q e = x).card)
    (hload : ∀ x ∈ X, ∀ s,
      ((R.filter fun e => D e s).filter fun e => q e = x).card ≤ l)
    (g : B → S → ℂ) (hg : ∀ x ∈ X, ∑ s, ‖g x s‖ ^ 2 = 1) :
    ∑ a ∈ R.product Finset.univ, (if D a.1 a.2 then ‖g (q a.1) a.2‖ else 0) ^ 2
      ≤ (l : ℝ) * R.card / m := by
  classical
  have hcard : X.card * m ≤ R.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := q) (s := R) (t := X) hq]
    calc
      X.card * m = ∑ _ ∈ X, m := by simp
      _ ≤ _ := Finset.sum_le_sum hdeg
  have hcardR : (X.card : ℝ) * m ≤ R.card := by exact_mod_cast hcard
  calc
    _ = ∑ s, ∑ e ∈ R.filter (fun e => D e s), ‖g (q e) s‖ ^ 2 := by
      calc
        _ = ∑ e ∈ R, ∑ s, (if D e s then ‖g (q e) s‖ else 0) ^ 2 :=
          Finset.sum_product _ _ _
        _ = _ := ?_
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro e _
      split <;> simp
    _ = ∑ s, ∑ x ∈ X, (((R.filter fun e => D e s).filter fun e => q e = x).card : ℝ) *
          ‖g x s‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.sum_fiberwise_of_maps_to (g := q) (t := X)
        (fun e he => hq e (Finset.mem_filter.mp he).1)]
      apply Finset.sum_congr rfl
      intro x _
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
    _ ≤ ∑ s, ∑ x ∈ X, (l : ℝ) * ‖g x s‖ ^ 2 :=
      Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast hload x hx s) (sq_nonneg _)
    _ = (l : ℝ) * X.card := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      congr 1
      calc
        _ = ∑ _ ∈ X, (1 : ℝ) := Finset.sum_congr rfl (fun x hx => hg x hx)
        _ = _ := by simp
    _ ≤ _ := (le_div_iff₀ (by exact_mod_cast hm)).2 (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hcardR (Nat.cast_nonneg _))

/-- A single query changes the progress by at most the adversary load bound. -/
theorem adversaryProgress_step_le {n T m m' l l' : ℕ} {f : Cube n → Bool}
    (A : QuantumQueryAlgo n T) (R : AdversaryRelation n f m m' l l')
    (hm : 0 < m) (hm' : 0 < m') (t : ℕ) (ht : t + 1 ≤ T) :
    adversaryProgress A R.edges t (by omega) - adversaryProgress A R.edges (t + 1) ht ≤
      2 * Real.sqrt ((l : ℝ) * l' / (m * m')) * R.edges.card := by
  classical
  let u (x : Cube n) := A.state x t (by omega)
  let D (p : Cube n × Cube n) (s : QueryBasis n A.width) := differs p.1 p.2 s.1
  let F := R.edges.product (Finset.univ : Finset (QueryBasis n A.width))
  let L (a : (Cube n × Cube n) × QueryBasis n A.width) :=
    if D a.1 a.2 then ‖u a.1.1 a.2‖ else 0
  let K (a : (Cube n × Cube n) × QueryBasis n A.width) :=
    if D a.1 a.2 then ‖u a.1.2 a.2‖ else 0
  have hload (q : Cube n × Cube n → Cube n) (X : Finset (Cube n)) (k : ℕ)
      (hl : ∀ x ∈ X, ∀ i : Fin n,
        (R.edges.filter fun p => q p = x ∧ p.1 i ≠ p.2 i).card ≤ k)
      (x : Cube n) (hx : x ∈ X) (s : QueryBasis n A.width) :
      ((R.edges.filter fun p => D p s).filter fun p => q p = x).card ≤ k := by
    by_cases hi : s.1.val < n
    · refine (Finset.card_le_card ?_).trans (hl x hx ⟨s.1.val, hi⟩)
      intro e he
      obtain ⟨he, hq⟩ := Finset.mem_filter.mp he
      obtain ⟨he, hd⟩ := Finset.mem_filter.mp he
      obtain ⟨_, hd⟩ := hd
      exact Finset.mem_filter.mpr ⟨he, hq, hd⟩
    · have hz : (R.edges.filter fun p => D p s) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        exact hi ((Finset.mem_filter.mp he).2.choose)
      simp [hz]
  have hL : ∑ a ∈ F, L a ^ 2 ≤ (l : ℝ) * R.edges.card / m :=
    projection_mass R.edges R.left Prod.fst (fun e he => (R.endpoints e he).1)
      D hm R.left_degree (hload _ _ _ R.left_load) u (fun x _ => A.state_normalized x t _)
  have hK : ∑ a ∈ F, K a ^ 2 ≤ (l' : ℝ) * R.edges.card / m' :=
    projection_mass R.edges R.right Prod.snd (fun e he => (R.endpoints e he).2)
      D hm' R.right_degree (hload _ _ _ R.right_load) u (fun x _ => A.state_normalized x t _)
  have hs : ∑ a ∈ F, L a * K a ≤ Real.sqrt ((l : ℝ) * l' / (m * m')) * R.edges.card := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt F L K).trans ?_
    refine (mul_le_mul (Real.sqrt_le_sqrt hL) (Real.sqrt_le_sqrt hK)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [← Real.sqrt_mul (by positivity)]
    rw [show ((l : ℝ) * R.edges.card / m) * ((l' : ℝ) * R.edges.card / m') =
      ((l : ℝ) * l' / (m * m')) * ((R.edges.card : ℝ) * R.edges.card) by ring,
      Real.sqrt_mul (by positivity : 0 ≤ (l : ℝ) * l' / (m * m')),
      Real.sqrt_mul_self (Nat.cast_nonneg _)]
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : 0 ≤ (2 : ℝ)))
  unfold adversaryProgress
  rw [← Finset.sum_sub_distrib]
  rw [show (∑ a ∈ F, L a * K a) = ∑ p ∈ R.edges, ∑ s, L (p, s) * K (p, s) from
    Finset.sum_product _ _ _, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [QuantumQueryAlgo.state, QuantumQueryAlgo.state, overlap_unitary _ (A.unitary _)]
  refine (overlap_query_change p.1 p.2 _ _).trans_eq ?_
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  simp only [L, K, D]
  by_cases h : differs p.1 p.2 s.1 <;> simp [h, u]

theorem adversaryProgress_zero {n T : ℕ} (A : QuantumQueryAlgo n T)
    (R : Finset (Cube n × Cube n)) :
    adversaryProgress A R 0 (Nat.zero_le _) = R.card := by
  simp [adversaryProgress, QuantumQueryAlgo.state, overlap_self, A.initial_normalized]

theorem adversaryProgress_final_le {n T m m' l l' : ℕ} {f : Cube n → Bool} {ε : ℝ}
    (hε : ε < 1 / 2) (A : QuantumQueryAlgo n T) (hA : Computes A ε f)
    (R : AdversaryRelation n f m m' l l') :
    adversaryProgress A R.edges T le_rfl ≤ 2 * Real.sqrt (ε * (1 - ε)) * R.edges.card := by
  unfold adversaryProgress
  rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun p hp => final_overlap_bound A hε hA _ _
    (R.left_false _ (R.endpoints p hp).1) (R.right_true _ (R.endpoints p hp).2)

/-- Ambainis's unweighted adversary bound for the finite phase-oracle model. -/
theorem ambainis_adversary_lower_bound {n T m m' l l' : ℕ} {f : Cube n → Bool}
    {ε : ℝ} (hε : ε < 1 / 2) (A : QuantumQueryAlgo n T) (hA : Computes A ε f)
    (R : AdversaryRelation n f m m' l l')
    (hm : 0 < m) (hm' : 0 < m') (hl : 0 < l) (hl' : 0 < l') :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * Real.sqrt ((m : ℝ) * m' / (l * l')) ≤ 2 * T := by
  let c := 2 * Real.sqrt (ε * (1 - ε))
  let r : ℝ := R.edges.card
  let d := Real.sqrt ((l : ℝ) * l' / (m * m'))
  have hzero := adversaryProgress_zero A R.edges
  have hfinal : adversaryProgress A R.edges T le_rfl ≤ c * r :=
    adversaryProgress_final_le hε A hA R
  have hprogress (t : ℕ) (ht : t ≤ T) :
      r - adversaryProgress A R.edges t ht ≤ (t : ℝ) * (2 * d * r) := by
    induction t with
    | zero => rw [hzero]; simp [r]
    | succ t ih =>
      have h := adversaryProgress_step_le A R hm hm' t ht
      change _ - _ ≤ 2 * d * r at h
      push_cast
      linarith [ih (by omega)]
  have hr : 0 < r := Nat.cast_pos.mpr R.nonempty.card_pos
  have hmain : 1 - c ≤ (2 * T : ℝ) * d := by
    apply le_of_mul_le_mul_right _ hr
    have h := hprogress T le_rfl
    linarith only [h, hfinal]
  have hrec : d * Real.sqrt ((m : ℝ) * m' / (l * l')) = 1 := by
    have hp : 0 < (m : ℝ) := by exact_mod_cast hm
    have hp' : 0 < (m' : ℝ) := by exact_mod_cast hm'
    have hq : 0 < (l : ℝ) := by exact_mod_cast hl
    have hq' : 0 < (l' : ℝ) := by exact_mod_cast hl'
    dsimp [d]
    rw [← Real.sqrt_mul (by positivity), div_mul_div_comm, mul_comm ((m : ℝ) * m') _,
      div_self (by positivity), Real.sqrt_one]
  calc
    _ ≤ (2 * T : ℝ) * d * Real.sqrt ((m : ℝ) * m' / (l * l')) :=
      mul_le_mul_of_nonneg_right hmain (Real.sqrt_nonneg _)
    _ = _ := by rw [mul_assoc, hrec, mul_one]

private theorem flip_ne_coord_iff {n : ℕ} (x : Cube n) (i j : Fin n) :
    PTFSensitivityFloor.flip i x j ≠ x j ↔ j = i := by
  by_cases h : j = i
  · subst j
    rw [flip_apply_same]
    cases x i <;> simp
  · simp [flip_apply_ne _ _ _ h, h]

private theorem flip_injective_coord {n : ℕ} (x : Cube n) :
    Function.Injective (fun i : Fin n => PTFSensitivityFloor.flip i x) := by
  intro i j h
  change PTFSensitivityFloor.flip i x = PTFSensitivityFloor.flip j x at h
  have hi := (flip_ne_coord_iff x i i).2 rfl
  rw [h, flip_ne_coord_iff] at hi
  exact hi

private noncomputable def starRelation {n : ℕ} {f : Cube n → Bool} (x : Cube n)
    (I : Finset (Fin n)) (hI : I.Nonempty) (hx : f x = true)
    (hf : ∀ i ∈ I, f (PTFSensitivityFloor.flip i x) = false) :
    AdversaryRelation n f 1 I.card 1 1 := by
  classical
  let e (i : Fin n) : Cube n × Cube n := (PTFSensitivityFloor.flip i x, x)
  have he : Function.Injective e := fun _ _ h => flip_injective_coord x (congrArg Prod.fst h)
  refine ⟨I.image (fun i => PTFSensitivityFloor.flip i x), {x}, I.image e, hI.image e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨Finset.mem_image_of_mem _ hi, by simp [e]⟩
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact hf i hi
  · intro y hy
    rwa [Finset.mem_singleton.mp hy]
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.card_pos.mpr ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hi, rfl⟩⟩
  · intro y hy
    rw [Finset.mem_singleton.mp hy]
    have hfilt : (I.image e).filter (fun p => p.2 = x) = I.image e := by
      apply Finset.filter_eq_self.mpr
      intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      rfl
    rw [hfilt, Finset.card_image_of_injective _ he]
  · intro y _ j
    apply Finset.card_le_one_iff.mpr
    intro a b ha hb
    obtain ⟨ha, hay, _⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hby, _⟩ := Finset.mem_filter.mp hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
    exact Prod.ext (hay.trans hby.symm) rfl
  · intro y _ j
    apply Finset.card_le_one_iff.mpr
    intro a b ha hb
    obtain ⟨ha, _, haj⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, _, hbj⟩ := Finset.mem_filter.mp hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
    exact congrArg e (((flip_ne_coord_iff x i j).mp haj).symm.trans
      ((flip_ne_coord_iff x k j).mp hbj))

private theorem star_query_lower {n T : ℕ} {f : Cube n → Bool} {ε : ℝ}
    (hε : ε < 1 / 2) (A : QuantumQueryAlgo n T) (hA : Computes A ε f)
    (x : Cube n) (I : Finset (Fin n)) (hx : f x = true)
    (hf : ∀ i ∈ I, f (PTFSensitivityFloor.flip i x) = false) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * Real.sqrt (I.card : ℝ) ≤ 2 * T := by
  by_cases hI : I.Nonempty
  · simpa using ambainis_adversary_lower_bound hε A hA (starRelation x I hI hx hf)
      (by decide) hI.card_pos (by decide) (by decide)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hI]

private noncomputable def rejectAlgo {n T : ℕ} (A : QuantumQueryAlgo n T) : QuantumQueryAlgo n T :=
  { A with accept := Finset.univ \ A.accept }

private theorem reject_computes {n T : ℕ} {ε : ℝ} {f : Cube n → Bool}
    (A : QuantumQueryAlgo n T) (hA : Computes A ε f) :
    Computes (rejectAlgo A) ε (fun x => !f x) := by
  intro x
  have hs (t : ℕ) (ht : t ≤ T) : (rejectAlgo A).state x t ht = A.state x t ht := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [QuantumQueryAlgo.state, QuantumQueryAlgo.state]
      rw [ih (by omega)]
      rfl
  have he : acceptProb (rejectAlgo A) x = 1 - acceptProb A x := by
    unfold acceptProb
    rw [hs]
    change ∑ s ∈ Finset.univ \ A.accept, ‖A.state x T le_rfl s‖ ^ 2 = _
    rw [eq_sub_iff_add_eq, Finset.sum_sdiff (Finset.subset_univ A.accept), A.state_normalized]
  have h := hA x
  rw [he]
  cases hf : f x <;> simp [hf, bit] at h ⊢
  · exact h
  · rw [← abs_neg, neg_sub]
    exact h

/-- The black-box OR problem over `N` positions. -/
def queryOR (N : ℕ) (x : Cube N) : Bool := decide (∃ i, x i = true)

/-- Grover's square-root query dependence is optimal for black-box OR. -/
theorem grover_or_quantum_query_lower {N T : ℕ} {ε : ℝ} (hε : ε < 1 / 2)
    (A : QuantumQueryAlgo N T) (hA : Computes A ε (queryOR N)) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * Real.sqrt (N : ℝ) ≤ 2 * T := by
  let z : Cube N := fun _ => false
  have hz : (!queryOR N z) = true := by simp [queryOR, z]
  have hflip (i : Fin N) : (!queryOR N (PTFSensitivityFloor.flip i z)) = false := by
    have hi : queryOR N (PTFSensitivityFloor.flip i z) = true :=
      decide_eq_true ⟨i, by simp [flip_apply_same, z]⟩
    rw [hi]
    rfl
  simpa using star_query_lower hε (rejectAlgo A) (reject_computes A hA)
    z Finset.univ hz (fun i _ => hflip i)

theorem grover_or_third_error_quantum_query_lower {N T : ℕ}
    (A : QuantumQueryAlgo N T) (hA : Computes A (1 / 3) (queryOR N)) :
    Real.sqrt (N : ℝ) / 36 ≤ (T : ℝ) := by
  have h := grover_or_quantum_query_lower (by norm_num : (1 : ℝ) / 3 < 1 / 2) A hA
  have hs : Real.sqrt ((1 / 3 : ℝ) * (1 - 1 / 3)) ≤ 17 / 36 := by
    apply Real.sqrt_le_iff.2
    norm_num
  have hc : (1 : ℝ) / 18 ≤ 1 - 2 * Real.sqrt ((1 / 3 : ℝ) * (1 - 1 / 3)) := by linarith
  have hb := (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg (N : ℝ))).trans h
  linarith only [hb]

private theorem sqrt_two_pow_256 : Real.sqrt ((2 ^ 256 : ℕ) : ℝ) = (2 : ℝ)^128 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, show 256 = 128 * 2 by norm_num, pow_mul]
  exact Real.sqrt_sq (by positivity)

/-- Searching a black-box marked-key predicate over all 256-bit strings requires more
than `2^122` queries at error `1/3`. This is the unstructured OR model. Shor's algorithm
for discrete logarithms uses the additive Abelian structure of `ZMod Secp256k1.n`
and quantum Fourier transforms, which the marked-key oracle does not provide. -/
theorem secp256k1_unstructured_search_quantum_lower {T : ℕ}
    (A : QuantumQueryAlgo (2 ^ 256) T) (hA : Computes A (1 / 3) (queryOR (2 ^ 256))) :
    2 ^ 122 < T := by
  have h := grover_or_quantum_query_lower (by norm_num : (1 : ℝ) / 3 < 1 / 2) A hA
  rw [sqrt_two_pow_256] at h
  have hs : Real.sqrt ((1 / 3 : ℝ) * (1 - 1 / 3)) < 31 / 64 := by
    apply (Real.sqrt_lt' (by norm_num)).mpr
    norm_num
  have hc : (1 : ℝ) / 32 < 1 - 2 * Real.sqrt ((1 / 3 : ℝ) * (1 - 1 / 3)) := by linarith
  have hlt := (mul_lt_mul_of_pos_right hc (by positivity : (0 : ℝ) < 2^128)).trans_le h
  have hr : (2 : ℝ)^123 < (2 : ℝ) * (T : ℝ) := by
    convert hlt using 1; norm_num
  have hn : 2^123 < 2 * T := by exact_mod_cast hr
  norm_num at hn ⊢
  omega

theorem secp256k1_unstructured_search_exact_quantum_lower {T : ℕ}
    (A : QuantumQueryAlgo (2 ^ 256) T) (hA : Computes A 0 (queryOR (2 ^ 256))) :
    2 ^ 127 ≤ T := by
  have h := grover_or_quantum_query_lower (by norm_num : (0 : ℝ) < 1 / 2) A hA
  rw [sqrt_two_pow_256] at h
  have hr : (2 : ℝ)^128 ≤ (2 : ℝ) * (T : ℝ) := by
    simpa only [zero_mul, Real.sqrt_zero, mul_zero, sub_zero, one_mul] using h
  have hn : 2^128 ≤ 2 * T := by exact_mod_cast hr
  norm_num at hn ⊢
  omega

open RhoFloor.MAJ3SpectralPush (isValidSecpXBool)

/-- Rescaling and rounding the finitely many coefficients preserves a uniform strict
threshold margin on the Boolean cube. -/
private theorem approx_to_integer_ptf {n : ℕ} {ε : ℝ} (hε : ε < 1 / 2)
    (P : MvPolynomial (Fin n) ℝ) {f : Cube n → Bool} (hP : ApproxRealPolyRep ε P f) :
    ∃ Q : MvPolynomial (Fin n) ℤ, Q.totalDegree ≤ P.totalDegree ∧
      ∀ x, evalPTF Q 0 x = f x := by
  classical
  let S := P - C (1 / 2)
  let δ : ℝ := 1 / 2 - ε
  have hδ : 0 < δ := sub_pos.mpr hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((S.support.card : ℝ) / δ)
  let D : ℝ := N
  have hscale : (S.support.card : ℝ) < D * δ := (div_lt_iff₀ hδ).mp hN
  have hD : 0 < D := by
    by_contra! hn
    have h := mul_nonpos_of_nonpos_of_nonneg hn hδ.le
    linarith [Nat.cast_nonneg (α := ℝ) S.support.card]
  let c (d : Fin n →₀ ℕ) := ⌊D * S.coeff d⌋
  let Q : MvPolynomial (Fin n) ℤ := ∑ d ∈ S.support, monomial d (c d)
  refine ⟨Q, (degree_sum_monomials S c).trans (totalDegree_sub_C_le _ _), ?_⟩
  intro x
  let w (d : Fin n →₀ ℕ) := d.prod fun i a => boolToReal x i ^ a
  have hw (d) : 0 ≤ w d ∧ w d ≤ 1 := by
    have hb (i : Fin n) : 0 ≤ boolToReal x i ∧ boolToReal x i ≤ 1 := by
      cases hi : x i <;> norm_num [boolToReal, bit, hi]
    exact ⟨Finset.prod_nonneg fun i _ => pow_nonneg (hb i).1 _,
      Finset.prod_le_one₀ (fun i _ => pow_nonneg (hb i).1 _)
        (fun i _ => pow_le_one₀ (hb i).1 (hb i).2)⟩
  let qx : ℝ := (eval (fun i => boolToInt (x i)) Q : ℤ)
  have hq : qx = ∑ d ∈ S.support, (c d : ℝ) * w d := by
    simp only [qx, Q, map_sum, eval_monomial, Int.cast_sum, Int.cast_mul]
    apply Finset.sum_congr rfl
    intro d _
    congr 1
    simp only [w, Finsupp.prod, Int.cast_prod, Int.cast_pow]
    apply Finset.prod_congr rfl
    intro i _
    cases hi : x i <;> simp [boolToInt, boolToReal, bit, hi]
  have hS : eval (boolToReal x) S = ∑ d ∈ S.support, S.coeff d * w d := by
    conv_lhs => rw [← support_sum_monomial_coeff S]
    simp only [map_sum, eval_monomial, w]
  have hdiff : D * eval (boolToReal x) S - qx =
      ∑ d ∈ S.support, (D * S.coeff d - (c d : ℝ)) * w d := by
    simp only [hq, hS, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, mul_assoc]
  have he (d) : 0 ≤ (D * S.coeff d - (c d : ℝ)) * w d ∧
      (D * S.coeff d - (c d : ℝ)) * w d ≤ 1 := by
    have ha : 0 ≤ D * S.coeff d - (c d : ℝ) := sub_nonneg.mpr (Int.floor_le _)
    have hb : D * S.coeff d - (c d : ℝ) ≤ 1 := by
      have := Int.lt_floor_add_one (D * S.coeff d)
      change D * S.coeff d < (c d : ℝ) + 1 at this
      linarith
    exact ⟨mul_nonneg ha (hw d).1,
      (mul_le_mul hb (hw d).2 (hw d).1 zero_le_one).trans_eq (one_mul _)⟩
  have hlo : 0 ≤ D * eval (boolToReal x) S - qx := by
    rw [hdiff]
    exact Finset.sum_nonneg fun d _ => (he d).1
  have hhi : D * eval (boolToReal x) S - qx ≤ (S.support.card : ℝ) := by
    rw [hdiff]
    calc
      _ ≤ ∑ _ ∈ S.support, (1 : ℝ) := Finset.sum_le_sum fun d _ => (he d).2
      _ = _ := by simp
  have hmargin := abs_le.mp (hP x)
  have hev : eval (boolToReal x) S = eval (boolToReal x) P - 1 / 2 := by simp [S]
  cases hf : f x with
  | false =>
    have hs : eval (boolToReal x) S ≤ -δ := by
      simp [bit, hf] at hmargin
      dsimp [δ]
      linarith only [hev, hmargin.2]
    have hn : qx < 0 := by
      have hh := mul_le_mul_of_nonneg_left hs hD.le
      rw [mul_neg] at hh
      linarith
    unfold evalPTF
    apply decide_eq_false
    intro h
    exact (not_le_of_gt hn) (Int.cast_nonneg h)
  | true =>
    have hs : δ ≤ eval (boolToReal x) S := by
      simp [bit, hf] at hmargin
      dsimp [δ]
      linarith only [hev, hmargin.1]
    have hp : 0 ≤ qx := by linarith [mul_le_mul_of_nonneg_left hs hD.le]
    unfold evalPTF
    apply decide_eq_true
    dsimp [qx] at hp
    exact_mod_cast hp

/-- The integer threshold certificate applies to real polynomials with error below one half. -/
theorem secp256k1_isValidSecpX_approx_real_deg_ge_6 {ε : ℝ} (hε : ε < 1 / 2)
    (P : MvPolynomial (Fin 256) ℝ) (hP : ApproxRealPolyRep ε P isValidSecpXBool) :
    6 ≤ P.totalDegree := by
  obtain ⟨Q, hd, hQ⟩ := approx_to_integer_ptf hε P hP
  exact (RhoFloor.MAJ3HigherOrderPush.secp256k1_isValidSecpX_ptf_degree_ge_6 Q 0 hQ).trans hd

theorem secp256k1_isValidSecpX_exact_real_deg_ge_6
    (P : MvPolynomial (Fin 256) ℝ) (hP : ExactRealPolyRep P isValidSecpXBool) :
    6 ≤ P.totalDegree :=
  secp256k1_isValidSecpX_approx_real_deg_ge_6 (by norm_num) P hP.approx

theorem secp256k1_isValidSecpX_quantum_query_lower {T : ℕ} {ε : ℝ} (hε : ε < 1 / 2)
    (A : QuantumQueryAlgo 256 T) (hA : Computes A ε isValidSecpXBool) : 3 ≤ T := by
  obtain ⟨P, hd, he⟩ := quantum_acceptProb_poly_deg_le_two_T A
  have h := (secp256k1_isValidSecpX_approx_real_deg_ge_6 hε P (fun x => he x ▸ hA x)).trans hd
  omega

/-- The 172 certified invalid neighbors of a valid coordinate give an adversary star. -/
theorem secp256k1_isValidSecpX_ambainis_quantum_query_lower {T : ℕ} {ε : ℝ}
    (hε : ε < 1 / 2) (A : QuantumQueryAlgo 256 T) (hA : Computes A ε isValidSecpXBool) :
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * Real.sqrt 172 ≤ 2 * T := by
  classical
  let x := encodeNat 256 10144602
  let I := Finset.univ.filter fun j : Fin 256 =>
    decodeNat (PTFSensitivityFloor.flip j x) < Secp256k1.p ∧
    isValidSecpXBool (PTFSensitivityFloor.flip j x) ≠ isValidSecpXBool x
  have hc := RhoFloor.MAJ3HigherOrderPush.secp256k1_isValidSecpX_point_sensitivity_ge_172
  have hx : isValidSecpXBool x = true := hc.2.1
  have hI : 172 ≤ I.card := hc.2.2
  have h := star_query_lower hε A hA x I hx (fun i hi => by
    have hn := (Finset.mem_filter.mp hi).2.2
    rw [hx] at hn
    exact Bool.eq_false_of_not_eq_true hn)
  have hs : Real.sqrt (ε * (1 - ε)) ≤ 1 / 2 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    nlinarith only [sq_nonneg (ε - 1 / 2)]
  have hcard : (172 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hI
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcard)
    (by linarith only [hs])).trans h

theorem secp256k1_isValidSecpX_exact_quantum_query_lower {T : ℕ}
    (A : QuantumQueryAlgo 256 T) (hA : Computes A 0 isValidSecpXBool) : 7 ≤ T := by
  have h := secp256k1_isValidSecpX_ambainis_quantum_query_lower
    (by norm_num : (0 : ℝ) < 1 / 2) A hA
  norm_num at h
  have hs : (12 : ℝ) < Real.sqrt 172 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have ht : (6 : ℝ) < (T : ℝ) := by linarith
  exact_mod_cast ht

theorem secp256k1_isValidSecpX_tenth_error_quantum_query_lower {T : ℕ}
    (A : QuantumQueryAlgo 256 T) (hA : Computes A (1 / 10) isValidSecpXBool) : 3 ≤ T := by
  have h := secp256k1_isValidSecpX_ambainis_quantum_query_lower
    (by norm_num : (1 : ℝ) / 10 < 1 / 2) A hA
  have hs : Real.sqrt ((1 / 10 : ℝ) * (1 - 1 / 10)) = 3 / 10 := by
    rw [show (1 / 10 : ℝ) * (1 - 1 / 10) = (3 / 10) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [hs] at h
  have hs' : (10 : ℝ) < Real.sqrt 172 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have ht : (2 : ℝ) < (T : ℝ) := by linarith
  exact_mod_cast ht

end RhoFloor.QuantumQueryFloor
