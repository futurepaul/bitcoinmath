module

public import RhoFloor.GoldreichLevin
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Cslib.Computability.Circuit.Boolean.Synthesis
public import Cslib.Computability.Circuit.Composition

/-!
# Hardness and pseudorandomness

Polynomial evaluation graphs give explicit Nisan–Wigderson designs. A hybrid
argument converts an acceptance gap into a next-bit predictor, and a minterm
circuit on each block intersection implements the predictor on a fresh input.
The sequential stretching theorem uses a fresh uniform prefix at each hybrid.

For secp256k1 the comparison keeps the point and the mask in both experiments.
All key probabilities are over the scalar field of order `Secp256k1.n`.
-/

@[expose] public section

namespace RhoFloor.HardnessRandomnessFloor

open CircuitDefs Cslib.Circuits Polynomial Finset
open scoped BigOperators

abbrev Bits (n : ℕ) := Fin n → Bool

/-! ## Polynomial designs -/

/-- Ordered blocks of distinct coordinates with bounded pairwise intersections. -/
structure NWDesign (m d ℓ a : ℕ) where
  S : Fin m → Fin ℓ → Fin d
  inj : ∀ i, Function.Injective (S i)
  overlap : ∀ i j, i ≠ j → ((univ.image (S i)) ∩ (univ.image (S j))).card ≤ a

def polyGraph {q : ℕ} [Fact q.Prime] (P : Polynomial (ZMod q)) (u : Fin q) : Fin (q*q) :=
  finProdFinEquiv (u, (ZMod.finEquiv q).symm (P.eval (ZMod.finEquiv q u)))

theorem polyGraph_injective {q : ℕ} [Fact q.Prime] (P : Polynomial (ZMod q)) :
    Function.Injective (polyGraph P) := fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)

theorem polyNWDesign_overlap_le {q k : ℕ} [Fact q.Prime] {P Q : Polynomial (ZMod q)}
    (hne : P ≠ Q) (hp : P.natDegree ≤ k) (hq : Q.natDegree ≤ k) :
    ((univ.image (polyGraph P)) ∩ (univ.image (polyGraph Q))).card ≤ k := by
  classical
  let roots := (P-Q).roots.toFinset
  have hsub : (univ.image (polyGraph P)) ∩ (univ.image (polyGraph Q)) ⊆
      roots.image (fun z => polyGraph P ((ZMod.finEquiv q).symm z)) := by
    intro t ht
    obtain ⟨hu,hv⟩ := mem_inter.mp ht
    obtain ⟨u,_,rfl⟩ := mem_image.mp hu
    obtain ⟨v,_,he⟩ := mem_image.mp hv
    have he' := finProdFinEquiv.injective he
    have huv : v = u := congrArg Prod.fst he'
    subst v
    have hy := (ZMod.finEquiv q).symm.injective (congrArg Prod.snd he')
    refine mem_image.mpr ⟨ZMod.finEquiv q u, ?_, by simp⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots (sub_ne_zero.mpr hne)).mpr
      (by simp [IsRoot, hy]))
  exact (card_le_card hsub).trans <| card_image_le.trans <|
    (Multiset.toFinset_card_le _).trans <| (card_roots' _).trans <|
    (natDegree_sub_le _ _).trans (max_le hp hq)

noncomputable def polyIndex (q k : ℕ) [Fact q.Prime] :
    Fin (q^(k+1)) ≃ degreeLT (ZMod q) (k+1) :=
  finFunctionFinEquiv.symm.trans <|
    (Equiv.piCongrRight (fun _ => (ZMod.finEquiv q).toEquiv)).trans
      (degreeLTEquiv (ZMod q) (k+1)).symm.toEquiv

noncomputable def polyNWDesign (q k : ℕ) [Fact q.Prime] (_hk : k < q) :
    NWDesign (q^(k+1)) (q*q) q k where
  S i := polyGraph (polyIndex q k i).val
  inj i := polyGraph_injective _
  overlap i j h := by
    have hd (t : Fin (q^(k+1))) : (polyIndex q k t).val.natDegree ≤ k := by
      by_cases hz : (polyIndex q k t).val = 0
      · simp [hz]
      exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr
        (mem_degreeLT.mp (polyIndex q k t).property))
    exact polyNWDesign_overlap_le (fun he => h ((polyIndex q k).injective (Subtype.ext he)))
      (hd i) (hd j)

/-- 2401 blocks of seven points in a universe of 49, with overlap at most three. -/
noncomputable def sevenPointDesign : NWDesign 2401 49 7 3 := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact polyNWDesign 7 3 (by decide)

theorem polyNWDesign_block_card {q k : ℕ} [Fact q.Prime] (hk : k < q)
    (i : Fin (q^(k+1))) : (univ.image ((polyNWDesign q k hk).S i)).card = q := by
  rw [card_image_of_injective _ ((polyNWDesign q k hk).inj i)]
  simp

/-- Taking all degrees below q yields q^q blocks on q² coordinates. -/
noncomputable def fullPolyNWDesign (q : ℕ) [Fact q.Prime] :
    NWDesign (q^q) (q*q) q (q-1) := by
  have hq : 0 < q := (Fact.out : Nat.Prime q).pos
  simpa only [Nat.sub_add_cancel hq] using polyNWDesign q (q-1) (by omega)

theorem fullPolyNWDesign_stretches {q : ℕ} (hq : 2 < q) : q*q < q^q := by
  rw [← sq]
  exact Nat.pow_lt_pow_right (by omega) hq

/-! ## Hybrid distributions and next-bit prediction -/

def nwPRG {m d ℓ a : ℕ} (D : NWDesign m d ℓ a) (f : Bits ℓ → Bool)
    (seed : Bits d) : Bits m := fun i => f (fun j => seed (D.S i j))

def indicator (b : Bool) : ℝ := if b then 1 else 0

noncomputable def distAdv {m s : ℕ} (G : Bits s → Bits m) (T : Bits m → Bool) : ℝ :=
  |(𝔼 x, indicator (T (G x))) - (𝔼 u, indicator (T u))|

def hybrid {m : ℕ} (j : ℕ) (v u : Bits m) : Bits m :=
  fun t => if t.val < j then v t else u t

noncomputable def hybridAcceptance {s m : ℕ} (G : Bits s → Bits m) (T : Bits m → Bool)
    (j : ℕ) : ℝ := 𝔼 u, 𝔼 x, indicator (T (hybrid j (G x) u))

private theorem largeStep {m : ℕ} (hm : 0 < m) (p : ℕ → ℝ) :
    ∃ i : Fin m, |p m - p 0| / m ≤ |p (i+1) - p i| := by
  by_contra! h
  have hs := Finset.sum_lt_sum_of_nonempty (s := univ) (Finset.univ_nonempty_iff.mpr
    ⟨(⟨0, hm⟩ : Fin m)⟩) (fun i _ => h i)
  have ht : (∑ i : Fin m, (p (i.val+1) - p i.val)) = p m - p 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => p (i+1) - p i)]
    exact Finset.sum_range_sub p m
  have ha := Finset.abs_sum_le_sum_abs (fun i : Fin m => p (i.val+1) - p i.val) univ
  rw [ht] at ha
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hm' : (m : ℝ) ≠ 0 := by positivity
  field_simp at hs
  nlinarith

theorem hybrid_distinguisher_exists_step {s m : ℕ} (hm : 0 < m)
    (G : Bits s → Bits m) (T : Bits m → Bool) :
    ∃ i : Fin m, distAdv G T / m ≤
      |hybridAcceptance G T (i.val+1) - hybridAcceptance G T i.val| := by
  have h0 (v u : Bits m) : hybrid 0 v u = u := by funext t; simp [hybrid]
  have hm₁ (v u : Bits m) : hybrid m v u = v := by funext t; simp [hybrid, t.isLt]
  simpa only [distAdv, hybridAcceptance, hm₁, h0, Fintype.expect_const] using
    largeStep hm (hybridAcceptance G T)

/-- The signed change in acceptance when the independent fair bit is replaced
by the target bit. The other inputs may depend arbitrarily on the sample. -/
noncomputable def bitGap {X : Type*} [Fintype X] (A : X → Bool) (T : X → Bool → Bool) :=
  𝔼 x, (indicator (T x (A x)) - (indicator (T x false) + indicator (T x true))/2)

def orient (neg v : Bool) : Bool := if neg then !v else v

private theorem coinPredict {X : Type*} [Fintype X] [Nonempty X]
    (A : X → Bool) (T : X → Bool → Bool) :
    ∃ b neg : Bool, 1/2 + |bitGap A T| ≤
      𝔼 x, indicator (decide (orient neg (T x b) = A x)) := by
  let score (b neg : Bool) := 𝔼 x, indicator (decide (orient neg (T x b) = A x))
  have hp (neg : Bool) : score false (!neg) + score true neg =
      1 + (if neg then -2 else 2) * bitGap A T := by
    rw [show (1:ℝ) = 𝔼 _ : X, (1:ℝ) from (Fintype.expect_const _).symm,
      bitGap, Finset.mul_expect, ← Finset.expect_add_distrib]
    rw [← Finset.expect_add_distrib]
    apply Finset.expect_congr rfl
    intro x _
    cases neg <;> cases A x <;> cases T x false <;> cases T x true <;> norm_num [orient, indicator]
  by_cases h : 0 ≤ bitGap A T
  · rw [abs_of_nonneg h]
    have hv := hp false
    by_cases hl : 1/2 + bitGap A T ≤ score false true
    · exact ⟨false,true,hl⟩
    · exact ⟨true,false,by change _ ≤ score true false; simp only [Bool.not_false, Bool.false_eq_true,
          ite_false] at hv; linarith⟩
  · rw [abs_of_neg (lt_of_not_ge h)]
    have hv := hp true
    by_cases hl : 1/2 + -bitGap A T ≤ score false false
    · exact ⟨false,false,hl⟩
    · exact ⟨true,true,by change _ ≤ score true true; simp only [Bool.not_true, ite_true] at hv; linarith⟩

private theorem expectSplit {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    (e : X ≃ A × B) (f : X → ℝ) :
    (𝔼 x, f x) = 𝔼 a, 𝔼 b, f (e.symm (a,b)) := by
  rw [Fintype.expect_equiv e f (fun y => f (e.symm y)) (by simp)]
  rw [← univ_product_univ, expect_product]

private theorem expectCoin (f : Bool → ℝ) : (𝔼 b, f b) = (f false + f true)/2 := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  simp [add_comm]

abbrev Rest {m : ℕ} (i : Fin m) := {j : Fin m // j ≠ i} → Bool

/-- Earlier coordinates come from the observed prefix. Only the coordinates
strictly after i are read from r. -/
def withGuess {m : ℕ} (i : Fin m) (r : Rest i) (v : Bits m) (b : Bool) : Bits m :=
  fun j => if h : j = i then b else if j < i then v j else r ⟨j,h⟩

theorem yao_distinguisher_to_next_bit {s m : ℕ} (G : Bits s → Bits m)
    (T : Bits m → Bool) (i : Fin m) :
    ∃ (r : Rest i) (b neg : Bool),
      1/2 + |hybridAcceptance G T (i.val+1) - hybridAcceptance G T i.val| ≤
        𝔼 x, indicator (decide (orient neg (T (withGuess i r (G x) b)) = G x i)) := by
  let gap (r : Rest i) := bitGap (fun x => G x i) (fun x b => T (withGuess i r (G x) b))
  let e := (Equiv.funSplitAt i Bool).trans (Equiv.prodComm _ _)
  have hnext (r : Rest i) (b : Bool) (x : Bits s) :
      hybrid (i.val+1) (G x) (e.symm (r,b)) = withGuess i r (G x) (G x i) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [hybrid, withGuess]
    · have he : (e.symm (r,b)) j = r ⟨j,hj⟩ := by simp [e, hj]
      simp only [hybrid, withGuess, hj, dite_false, he]
      by_cases hlt : j < i
      · simp [hlt, show j.val < i.val+1 by omega]
      · simp [hlt, show ¬ j.val < i.val+1 by have := Fin.val_ne_of_ne hj; omega]
  have hprev (r : Rest i) (b : Bool) (x : Bits s) :
      hybrid i.val (G x) (e.symm (r,b)) = withGuess i r (G x) b := by
    funext j
    by_cases hj : j = i
    · subst j; simp [hybrid, withGuess, e]
    · simp [hybrid, withGuess, e, hj]
  have heq : hybridAcceptance G T (i.val+1) - hybridAcceptance G T i.val = 𝔼 r, gap r := by
    unfold hybridAcceptance
    rw [expectSplit e, expectSplit e (fun u => 𝔼 x, indicator (T (hybrid i.val (G x) u)))]
    simp only [hnext, hprev, Fintype.expect_const]
    simp_rw [Finset.expect_comm (univ : Finset Bool) (univ : Finset (Bits s)), expectCoin]
    simp only [gap, bitGap, Finset.expect_sub_distrib]
  rw [heq]
  obtain ⟨r,_,hr⟩ := Finset.exists_le_of_le_expect univ_nonempty (Finset.abs_expect_le univ gap)
  obtain ⟨b,n,h⟩ := coinPredict (fun x => G x i) (fun x b => T (withGuess i r (G x) b))
  exact ⟨r,b,n,(add_le_add_right hr _).trans h⟩

/-! ## Circuit synthesis and the NW reduction -/

def constantCircuit (n : ℕ) (b : Bool) : BoolCircuit n 1 :=
  ⟨.gate .empty ⟨.const b, Fin.elim0⟩, fun _ => .gate 0⟩

def polarityCircuit : Bool → BoolCircuit 1 1
  | false => Circuit.id _ 1
  | true => ⟨.gate .empty ⟨.not, fun _ => .input 0⟩, fun _ => .gate 0⟩

private theorem orientCircuit (neg : Bool) : ∃ c : BoolCircuit 1 1,
    c.Computes Boolean.interpretation (single (fun x => orient neg (x 0))) ∧ c.size ≤ 1 := by
  refine ⟨polarityCircuit neg, ?_, ?_⟩
  · intro x; funext j; fin_cases j; cases neg <;> rfl
  · cases neg <;> decide

/-- Append a fixed input bit and optionally invert the output. -/
def hardwireLast {n : ℕ} (T : BoolCircuit (n+1) 1) (b neg : Bool) : BoolCircuit n 1 :=
  (polarityCircuit neg).comp (T.comp ((Circuit.id _ n).append (constantCircuit n b)))

theorem hardwireLast_spec {n : ℕ} (T : BoolCircuit (n+1) 1) (b neg : Bool) :
    (hardwireLast T b neg).size ≤ T.size + 2 ∧
      ∀ x, evalBool (hardwireLast T b neg) x 0 =
        orient neg (evalBool T (Fin.append x (fun _ => b)) 0) := by
  constructor
  · cases neg <;> simp [hardwireLast,polarityCircuit,constantCircuit] <;> omega
  · intro x
    simp only [hardwireLast, evalBool, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring,
      Function.comp_id]
    cases neg <;> rfl

def lookupTableSizeBound (a : ℕ) : ℕ := 2^a * (2*a+2) + 1

/-- Synthesize the disjunction of the accepting minterms on a tuple of wires.
Coordinates outside that tuple need only satisfy the stated independence condition. -/
theorem lookupTable {n k a : ℕ} (hk : k ≤ a) (w : Fin k → Fin n) (f : Bits n → Bool)
    (dep : ∀ x y, (∀ j, x (w j) = y (w j)) → f x = f y) :
    Synthesis Boolean.interpretation (inputs n) {f} (lookupTableSizeBound a) := by
  classical
  let rows := univ.filter (fun v : Bits k => ∃ y, (fun j => y (w j)) = v ∧ f y = true)
  have h := Synthesis.exists_mem rows (fun v x => decide ((fun j => x (w j)) = v))
    (fun _ => 2*k+1) (fun v _ => Boolean.synthesis_minterm w v)
  have he : (fun x => decide (∃ v ∈ rows, decide ((fun j => x (w j)) = v) = true)) = f := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, rows, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_,⟨y,hy,hf⟩,rfl⟩
      exact (dep x y (fun j => (congrFun hy j).symm)).trans hf
    · intro hx
      exact ⟨_,⟨x,rfl,hx⟩,rfl⟩
  rw [he] at h
  apply h.mono Set.Subset.rfl Set.Subset.rfl
  have hc : rows.card ≤ 2^a := calc
    _ ≤ Fintype.card (Bits k) := card_le_univ _
    _ = 2^k := by simp [Bits]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hk
  simp only [sum_const, nsmul_eq_mul, lookupTableSizeBound]
  exact Nat.add_le_add_right (Nat.mul_le_mul hc (by omega)) 1

theorem exists_lookupTableCircuit {k : ℕ} (f : Bits k → Bool) :
    ∃ C : BoolCircuit k 1, C.Computes Boolean.interpretation (single f) ∧
      C.size ≤ lookupTableSizeBound k :=
  (lookupTable (le_refl k) id f (fun _ _ h => congrArg f (funext h))).exists_circuit

private noncomputable def blockSplit {d ℓ : ℕ} (w : Fin ℓ → Fin d) (hw : Function.Injective w) :
    Bits d ≃ ({j : Fin d // j ∉ Set.range w} → Bool) × Bits ℓ := by
  classical
  exact {
    toFun := fun x => (fun j => x j, fun j => x (w j))
    invFun := fun (z,x) j => if h : j ∈ Set.range w then x h.choose else z ⟨j,h⟩
    left_inv := by intro x; funext j; dsimp only; split <;> rename_i h
                   · exact congrArg x h.choose_spec
                   · rfl
    right_inv := by
      rintro ⟨z,x⟩
      apply Prod.ext
      · funext j; simp [j.property]
      · funext j
        have h : w j ∈ Set.range w := ⟨j,rfl⟩
        simp [h, hw h.choose_spec] }

private theorem earlierLookup {m d ℓ a : ℕ} (D : NWDesign m d ℓ a) (f : Bits ℓ → Bool)
    {i j : Fin m} (hj : j ≠ i) (z : {t : Fin d // t ∉ Set.range (D.S i)} → Bool) :
    Synthesis Boolean.interpretation (inputs ℓ)
      {fun x => nwPRG D f ((blockSplit (D.S i) (D.inj i)).symm (z,x)) j}
      (lookupTableSizeBound a) := by
  classical
  let W := (univ.image (D.S i)) ∩ (univ.image (D.S j))
  let e := Fintype.equivFin W
  have inside (t : W) : t.val ∈ Set.range (D.S i) := by
    obtain ⟨u,_,hu⟩ := mem_image.mp (mem_inter.mp t.property).1
    exact ⟨u,hu⟩
  apply lookupTable (k := Fintype.card W) (by rw [Fintype.card_coe]; exact D.overlap i j hj.symm)
    (fun n => (inside (e.symm n)).choose)
  intro x y he
  apply congrArg f
  funext t
  by_cases h : D.S j t ∈ Set.range (D.S i)
  · let v : W := ⟨D.S j t, mem_inter.mpr ⟨by simpa using h, mem_image_of_mem _ (mem_univ t)⟩⟩
    have eqv : (inside v).choose = h.choose :=
      D.inj i ((inside v).choose_spec.trans h.choose_spec.symm)
    change (if hh : D.S j t ∈ Set.range (D.S i) then x hh.choose else _) =
      (if hh : D.S j t ∈ Set.range (D.S i) then y hh.choose else _)
    simp only [dite_eq_left h]
    simpa only [Equiv.symm_apply_apply,eqv] using he (e v)
  · change (if hh : D.S j t ∈ Set.range (D.S i) then x hh.choose else _) =
      (if hh : D.S j t ∈ Set.range (D.S i) then y hh.choose else _)
    simp only [dite_eq_right h]

/-- A distinguisher of advantage ε gives a circuit for the hard predicate with
agreement at least 1/2 + ε/m. Each earlier output uses only the intersection
of its block with the challenge block after the other seed wires are fixed. -/
theorem nw_prg_security_circuit {m d ℓ a : ℕ} (hm : 0 < m) (D : NWDesign m d ℓ a)
    (f : Bits ℓ → Bool) (T : BoolCircuit m 1) {ε : ℝ}
    (hε : ε ≤ distAdv (nwPRG D f) (fun v => evalBool T v 0)) :
    ∃ P : BoolCircuit ℓ 1, P.size ≤ T.size + m*lookupTableSizeBound a + 1 ∧
      1/2 + ε/m ≤ 𝔼 x, indicator (decide (evalBool P x 0 = f x)) := by
  classical
  let G := nwPRG D f
  let test := fun v => evalBool T v 0
  obtain ⟨i,hi⟩ := hybrid_distinguisher_exists_step hm G test
  obtain ⟨r,b,neg,hy⟩ := yao_distinguisher_to_next_bit G test i
  have h := (add_le_add_right ((div_le_div_of_nonneg_right hε (by positivity)).trans hi) _).trans hy
  let e := blockSplit (D.S i) (D.inj i)
  rw [expectSplit e] at h
  obtain ⟨z,_,hz⟩ := Finset.exists_le_of_le_expect univ_nonempty h
  let V (j : Fin m) (x : Bits ℓ) := withGuess i r (G (e.symm (z,x))) b j
  have hc (j : Fin m) : Synthesis Boolean.interpretation (inputs ℓ) {V j}
      (lookupTableSizeBound a) := by
    by_cases hj : j = i
    · subst j
      simpa [V, withGuess] using (Synthesis.const (s := inputs ℓ) b).mono
        Set.Subset.rfl Set.Subset.rfl (by unfold lookupTableSizeBound; omega : 1 ≤ lookupTableSizeBound a)
    · by_cases hlt : j < i
      · simpa [V,withGuess,hj,hlt,G,e] using earlierLookup D f hj z
      · simpa [V,withGuess,hj,hlt] using (Synthesis.const (s := inputs ℓ) (r ⟨j,hj⟩)).mono
          Set.Subset.rfl Set.Subset.rfl (by unfold lookupTableSizeBound; omega : 1 ≤ lookupTableSizeBound a)
  obtain ⟨c,hev,hsize⟩ := (Synthesis.family V _ hc).exists_circuit_outputs
  obtain ⟨o,ho,hos⟩ := orientCircuit neg
  refine ⟨o.comp (T.comp c), ?_, ?_⟩
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsize
    change c.size ≤ m * lookupTableSizeBound a at hsize
    simp only [Circuit.size_comp]; omega
  · have hid (x : Bits ℓ) : G (e.symm (z,x)) i = f x :=
      congrArg f (congrArg Prod.snd (e.apply_symm_apply (z,x)))
    simp only [hid] at hz
    simp only [evalBool, Circuit.eval_comp, ho _, hev _, single]
    exact hz

/-- The budget premise ensures that natural subtraction reserves the full
reduction overhead even when a distinguisher has zero gates. -/
theorem nw_prg_pseudorandom_of_hard_fn {m d ℓ a S : ℕ} (hm : 0 < m)
    (D : NWDesign m d ℓ a) (f : Bits ℓ → Bool) {ε : ℝ}
    (hS : m*lookupTableSizeBound a + 1 ≤ S)
    (hard : ∀ P : BoolCircuit ℓ 1, P.size ≤ S →
      (𝔼 x, indicator (decide (evalBool P x 0 = f x))) < 1/2 + ε/m)
    (T : BoolCircuit m 1) (hT : T.size ≤ S - m*lookupTableSizeBound a - 1) :
    distAdv (nwPRG D f) (fun v => evalBool T v 0) < ε := by
  by_contra! h
  obtain ⟨P,hp,ha⟩ := nw_prg_security_circuit hm D f T h
  exact (hard P (by omega)).not_ge ha

/-! ## Blum–Micali sequential stretching -/

def bmStretch {s : ℕ} (g : Bits s → Bits s × Bool) (L : ℕ) (x : Bits s) : Bits L :=
  fun i => (g ((fun y => (g y).1)^[i.val] x)).2

/-- A challenge is encoded with its emitted bit first, followed by the next seed. -/
def bmStepWord {s L : ℕ} (g : Bits s → Bits s × Bool) (i : Fin L) (r : Rest i)
    (v : Bits (s+1)) : Bits L :=
  fun j => if h : j = i then v 0 else if j < i then r ⟨j,h⟩ else
    (g ((fun x => (g x).1)^[j.val-(i.val+1)] (fun t => v t.succ))).2

private def bmHybrid {s L : ℕ} (g : Bits s → Bits s × Bool) (k : ℕ)
    (r : Bits L) (x : Bits s) : Bits L := fun j => if j.val < k then r j else
      (g ((fun y => (g y).1)^[j.val-k] x)).2

theorem bmStretch_distAdv_le {s L : ℕ} (hL : 0 < L) (g : Bits s → Bits s × Bool)
    (T : Bits L → Bool) :
    ∃ (i : Fin L) (r : Rest i), distAdv (bmStretch g L) T / L ≤
      distAdv (fun x => Fin.cons (g x).2 (g x).1) (fun v => T (bmStepWord g i r v)) := by
  let p k := 𝔼 r : Bits L, 𝔼 x, indicator (T (bmHybrid g k r x))
  have hzero (r : Bits L) (x : Bits s) : bmHybrid g 0 r x = bmStretch g L x := by
    funext j; simp [bmHybrid,bmStretch]
  have hlast (r : Bits L) (x : Bits s) : bmHybrid g L r x = r := by
    funext j; simp [bmHybrid,j.isLt]
  obtain ⟨i,hi⟩ := largeStep hL p
  have he : |p L - p 0| = distAdv (bmStretch g L) T := by
    simp only [p,hlast,hzero,Fintype.expect_const,distAdv,abs_sub_comm]
  rw [he,abs_sub_comm] at hi
  let e := (Equiv.funSplitAt i Bool).trans (Equiv.prodComm _ _)
  have realW (r : Rest i) (b : Bool) (x : Bits s) :
      bmHybrid g i.val (e.symm (r,b)) x =
        bmStepWord g i r (Fin.cons (g x).2 (g x).1) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [bmHybrid,bmStepWord]
    · by_cases hlt : j < i
      · simp [bmHybrid,bmStepWord,hj,hlt,e]
      · have hj' : j.val - i.val = (j.val - (i.val+1))+1 := by
          have := Fin.val_ne_of_ne hj; omega
        simp [bmHybrid,bmStepWord,hj,hlt,hj',Function.iterate_succ_apply]
  have idealW (r : Rest i) (b : Bool) (x : Bits s) :
      bmHybrid g (i.val+1) (e.symm (r,b)) x = bmStepWord g i r (Fin.cons b x) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [bmHybrid,bmStepWord,e]
    · by_cases hlt : j < i
      · simp [bmHybrid,bmStepWord,hj,hlt,e,show j.val < i.val+1 by omega]
      · simp [bmHybrid,bmStepWord,hj,hlt,show ¬ j.val < i.val+1 by
          have := Fin.val_ne_of_ne hj; omega]
  let diff (r : Rest i) := (𝔼 x, indicator (T (bmStepWord g i r (Fin.cons (g x).2 (g x).1)))) -
      𝔼 v, indicator (T (bmStepWord g i r v))
  have hdiff : p i.val - p (i.val+1) = 𝔼 r, diff r := by
    unfold p
    rw [expectSplit e, expectSplit e (fun r => 𝔼 x, indicator (T (bmHybrid g (i.val+1) r x)))]
    simp only [realW,idealW,Fintype.expect_const,diff,Finset.expect_sub_distrib]
    congr 1
    apply Finset.expect_congr rfl
    intro r _
    exact (expectSplit (Fin.consEquiv (fun _ : Fin (s+1) => Bool)).symm
      (fun v => indicator (T (bmStepWord g i r v)))).symm
  rw [hdiff] at hi
  obtain ⟨r,_,hr⟩ := Finset.exists_le_of_le_expect univ_nonempty (Finset.abs_expect_le univ diff)
  exact ⟨i,r,hi.trans hr⟩

private theorem gatherCircuit {n : ℕ} (m cost : ℕ) (f : Fin m → Bits n → Bool)
    (hf : ∀ j, ∃ c : BoolCircuit n 1, c.size ≤ cost ∧ ∀ x, evalBool c x 0 = f j x) :
    ∃ c : BoolCircuit n m, c.size ≤ m*cost ∧ ∀ x j, evalBool c x j = f j x := by
  induction m with
  | zero => exact ⟨Circuit.wiring _ Fin.elim0,by simp,fun _ j => j.elim0⟩
  | succ m ih =>
    obtain ⟨c,hc,he⟩ := ih (fun j => f j.castSucc) (fun j => hf j.castSucc)
    obtain ⟨b,hb,hv⟩ := hf (Fin.last m)
    refine ⟨c.append b,by simp only [Circuit.size_append,Nat.succ_mul]; omega,?_⟩
    intro x j
    induction j using Fin.lastCases with
    | last =>
      simpa [evalBool, Circuit.eval_append, Fin.append_right_eq_snoc] using hv x
    | cast j =>
      simpa [evalBool, Circuit.eval_append, Fin.append_right_eq_snoc] using he x j

private theorem iterState {s : ℕ} (g : Bits s → Bits s × Bool) (C : BoolCircuit s (s+1))
    (hc : ∀ x, evalBool C x = Fin.cons (g x).2 (g x).1) (n : ℕ) :
    ∃ c : BoolCircuit (s+1) s, c.size ≤ n*C.size ∧
      ∀ v, evalBool c v = (fun y => (g y).1)^[n] (fun t => v t.succ) := by
  induction n with
  | zero => exact ⟨Circuit.wiring _ Fin.succ,by simp,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨c,hsize,he⟩ := ih
    refine ⟨(C.comp c).comapOutputs Fin.succ,?_,?_⟩
    · simp [Nat.succ_mul]; omega
    · intro v
      funext j
      change evalBool (C.comp c) v j.succ = _
      rw [show evalBool (C.comp c) v = evalBool C (evalBool c v) from Circuit.eval_comp ..,
        hc,Fin.cons_succ,he,Function.iterate_succ_apply']

/-- Concrete circuit version. Independent copies of the transition circuit
compute the required suffix wires. The prefix and the step are fixed advice. -/
theorem bmStretch_distAdv_le_circuit {s L : ℕ} (hL : 0 < L) (g : Bits s → Bits s × Bool)
    (C : BoolCircuit s (s+1)) (hc : ∀ x, evalBool C x = Fin.cons (g x).2 (g x).1)
    (T : BoolCircuit L 1) :
    ∃ (i : Fin L) (r : Rest i) (D : BoolCircuit (s+1) 1),
      D.size ≤ T.size + L*(L*C.size+1) ∧
      (∀ v, evalBool D v 0 = evalBool T (bmStepWord g i r v) 0) ∧
      distAdv (bmStretch g L) (fun x => evalBool T x 0) / L ≤
        distAdv (fun x => Fin.cons (g x).2 (g x).1) (fun v => evalBool D v 0) := by
  obtain ⟨i,r,ha⟩ := bmStretch_distAdv_le hL g (fun x => evalBool T x 0)
  obtain ⟨c,hs,he⟩ := gatherCircuit L (L*C.size+1) (fun j v => bmStepWord g i r v j) (by
    intro j
    by_cases hij : j = i
    · exact ⟨Circuit.wiring _ (fun _ => 0),by simp,fun v => by simp [bmStepWord,hij,evalBool]⟩
    · by_cases hji : j < i
      · obtain ⟨b,hb,hsize⟩ := (Synthesis.const (s := inputs (s+1)) (r ⟨j,hij⟩)).exists_circuit
        exact ⟨b,by omega,fun v => by simp only [bmStepWord,dite_eq_right hij,ite_eq_left hji]; exact congrFun (hb v) 0⟩
      · obtain ⟨c,hs,he⟩ := iterState g C hc (j.val-(i.val+1))
        refine ⟨(C.comp c).comapOutputs (fun _ => 0),?_,?_⟩
        · have hn : j.val-(i.val+1)+1 ≤ L := by omega
          have := Nat.mul_le_mul_right C.size hn
          simp only [Nat.add_mul,one_mul] at this
          simp; omega
        · intro v
          change evalBool (C.comp c) v 0 = _
          rw [show evalBool (C.comp c) v = evalBool C (evalBool c v) from Circuit.eval_comp ..,
            hc,Fin.cons_zero,he]
          simp [bmStepWord,hij,hji])
  have hev (v) : evalBool (T.comp c) v 0 = evalBool T (bmStepWord g i r v) 0 := by
    rw [show evalBool (T.comp c) v = evalBool T (evalBool c v) from Circuit.eval_comp ..,
      funext (he v)]
  exact ⟨i,r,T.comp c,by simp; omega,hev,by simpa only [hev] using ha⟩

/-! ## Structured secp256k1 hardcore-bit experiment -/

/-- The seed has n·2^256 possibilities in a 512-bit representation. The 770-bit
output retains the encoded public point and mask. Its ideal experiment replaces
only the final bit by an independent fair coin. -/
def secp256k1GLPRG (x : ZMod Secp256k1.n × Bits 256) : Bits 513 × Bits 256 × Bool :=
  (encodeSecpPoint (x.1 • Secp256k1.gen), x.2,
    GoldreichLevin.innerProdMod2 (encodeNat 256 x.1.val) x.2)

def secpTest (T : BoolCircuit (513+256+1) 1) (k : ZMod Secp256k1.n)
    (r : Bits 256) (b : Bool) : Bool :=
  evalBool T (Fin.append (Fin.append (encodeSecpPoint (k • Secp256k1.gen)) r) (fun _ => b)) 0

noncomputable def secpKeyGap (T : BoolCircuit (513+256+1) 1) (k : ZMod Secp256k1.n) : ℝ :=
  bitGap (fun r => (secp256k1GLPRG (k,r)).2.2) (secpTest T k)

/-- Advantage against the structured ideal experiment, with a uniform scalar modulo n. -/
noncomputable def secpGLAdv (T : BoolCircuit (513+256+1) 1) : ℝ := |𝔼 k, secpKeyGap T k|

def flattenSecpGL (v : Bits 513 × Bits 256 × Bool) : Bits 770 :=
  Fin.append (Fin.append v.1 v.2.1) (fun _ : Fin 1 => v.2.2)

/-- Keeping the actual point and mask gives one bit of hardcore stretch. Both
probabilities below sample the same uniform scalar and independent mask. -/
theorem secpGLAdv_eq_experiments (T : BoolCircuit 770 1) :
    secpGLAdv T =
      |(𝔼 k, 𝔼 r, indicator (evalBool T (flattenSecpGL (secp256k1GLPRG (k,r))) 0)) -
       (𝔼 k : ZMod Secp256k1.n, 𝔼 r : Bits 256, 𝔼 b : Bool,
          indicator (evalBool T (flattenSecpGL (encodeSecpPoint (k • Secp256k1.gen),r,b)) 0))| := by
  simp only [secpGLAdv,secpKeyGap,bitGap,Finset.expect_sub_distrib,expectCoin]
  rfl

theorem secp256k1_gl_prg_fixed_key_predictor (T : BoolCircuit (513+256+1) 1)
    (k : ZMod Secp256k1.n) :
    ∃ D : BoolCircuit (513+256) 1, D.size ≤ T.size + 2 ∧
    1/2 + |secpKeyGap T k| ≤ 𝔼 r, indicator (decide
      (GoldreichLevin.secpHardCorePredictor D (k • Secp256k1.gen) r =
        GoldreichLevin.innerProdMod2 (encodeNat 256 k.val) r)) := by
  obtain ⟨b,neg,h⟩ := coinPredict (fun r => (secp256k1GLPRG (k,r)).2.2) (secpTest T k)
  let D := hardwireLast T b neg
  obtain ⟨hs,he⟩ := hardwireLast_spec T b neg
  refine ⟨D,hs,?_⟩
  simp only [D, GoldreichLevin.secpHardCorePredictor, he, secpKeyGap,
    secp256k1GLPRG]
  exact h


private theorem bitGap_bound {X : Type*} [Fintype X] [Nonempty X]
    (A : X → Bool) (T : X → Bool → Bool) : |bitGap A T| ≤ 1 := by
  apply (Finset.abs_expect_le _ _).trans
  apply Finset.expect_le univ_nonempty
  intro x _
  cases A x <;> cases T x false <;> cases T x true <;> norm_num [indicator]

/-- A uniform fraction at least ε/2 of the scalars have fixed-key advantage
at least ε/2. Each such scalar has a predictor with the stated accuracy. -/
theorem secp256k1_gl_prg_distinguisher_to_predictor (T : BoolCircuit (513+256+1) 1)
    {ε : ℝ} (hε : 0 < ε) (h : ε ≤ secpGLAdv T) :
    ε/2 ≤ (𝔼 k, indicator (decide (ε/2 ≤ |secpKeyGap T k|))) ∧
    ∀ k, ε/2 ≤ |secpKeyGap T k| → ∃ D : BoolCircuit (513+256) 1, D.size ≤ T.size + 2 ∧
      1/2 + ε/2 ≤ 𝔼 r, indicator (decide (GoldreichLevin.secpHardCorePredictor D
        (k • Secp256k1.gen) r = GoldreichLevin.innerProdMod2 (encodeNat 256 k.val) r)) := by
  constructor
  · have hu := h.trans (Finset.abs_expect_le univ (secpKeyGap T))
    have hv : (𝔼 k, |secpKeyGap T k|) ≤
        𝔼 k, (ε/2 + indicator (decide (ε/2 ≤ |secpKeyGap T k|))) := by
      apply Finset.expect_le_expect
      intro k _
      by_cases hk : ε/2 ≤ |secpKeyGap T k|
      · simp only [hk, decide_true, indicator, ite_true]
        have := bitGap_bound (fun r => (secp256k1GLPRG (k,r)).2.2) (secpTest T k)
        change |secpKeyGap T k| ≤ 1 at this
        linarith
      · simp [hk, indicator, le_of_lt (lt_of_not_ge hk)]
    rw [Finset.expect_add_distrib, Fintype.expect_const] at hv
    linarith
  · intro k hk
    obtain ⟨D,hs,ha⟩ := secp256k1_gl_prg_fixed_key_predictor T k
    exact ⟨D,hs,(add_le_add_right hk _).trans ha⟩

private theorem probPred {X : Type*} [Fintype X] (p : X → Prop) [DecidablePred p] :
    (𝔼 x, indicator (decide (p x))) = ((univ.filter p).card : ℝ) / Fintype.card X := by
  rw [Fintype.expect_eq_sum_div_card]
  congr 1
  simpa only [indicator, decide_eq_true_eq] using (Finset.sum_boole (R := ℝ) p univ)

/-- For advantage at least num/den, 2^t−1 subspace samples satisfying the displayed
bound suffice for at least half of all independent t-tuples to yield the verified
singleton encoding of the scalar. Each unfiltered list has at most 2^t entries. -/
theorem secp256k1_gl_prg_security_implies_ecdlp_recovery (T : BoolCircuit (513+256+1) 1)
    (k : ZMod Secp256k1.n) (t num den : ℕ) (ht : 1 ≤ t) (hd : 0 < den)
    (hg : (num : ℝ)/den ≤ |secpKeyGap T k|)
    (hs : 2 * 256 * den^2 ≤ 4 * num^2 * (2^t-1)) :
    ∃ D : BoolCircuit (513+256) 1, D.size ≤ T.size+2 ∧
      (∀ v : Fin t → Bits 256,
        (GoldreichLevin.glSubspaceCandidates D (k • Secp256k1.gen) v).card ≤ 2^t) ∧
      Fintype.card (Fin t → Bits 256) ≤ 2 * (univ.filter fun v : Fin t → Bits 256 =>
        GoldreichLevin.secpVerifyFilter (k • Secp256k1.gen)
          (GoldreichLevin.glSubspaceCandidates D (k • Secp256k1.gen) v) =
            {encodeNat 256 k.val}).card := by
  obtain ⟨D,hD,ha⟩ := secp256k1_gl_prg_fixed_key_predictor T k
  refine ⟨D,hD,fun v => GoldreichLevin.card_glSubspaceCandidates_le _ _ v,
    GoldreichLevin.secp256k1_gl_subspace_unique_recovery D k t num den ht hd ?_ hs⟩
  have hh := (add_le_add_right (a := (1:ℝ)/2) hg).trans ha
  rw [probPred] at hh
  simp only [
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
    GoldreichLevin.secpHardCorePredictor] at hh
  field_simp at hh
  push_cast at hh
  rw [mul_comm (2^255 : ℝ)] at hh
  exact_mod_cast hh

/-- Probability of rejecting every independent attempt is at most 2^(-reps)
when at least half of the individual attempts succeed. -/
private theorem repeatedFailure {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (good : Finset Ω)
    (h : Fintype.card Ω ≤ 2*good.card) (reps : ℕ) :
    2^reps * (univ.filter (fun v : Fin reps → Ω => ∀ j, v j ∉ good)).card ≤
      Fintype.card (Fin reps → Ω) := by
  classical
  have he : (univ.filter (fun v : Fin reps → Ω => ∀ j, v j ∉ good)) =
      Fintype.piFinset (fun _ : Fin reps => goodᶜ) := by
    ext v; simp [Fintype.mem_piFinset]
  rw [he,Fintype.card_piFinset_const,← mul_pow,Fintype.card_fun,Fintype.card_fin]
  exact Nat.pow_le_pow_left (by have := good.card_add_card_compl; omega) _

/-- Independent repetitions of the verified list decoder. Failure means that
every verified list missed the singleton, and has probability at most 2^(-reps). -/
theorem secp256k1_gl_prg_repeated_recovery (T : BoolCircuit (513+256+1) 1)
    (k : ZMod Secp256k1.n) (t num den reps : ℕ) (ht : 1 ≤ t) (hd : 0 < den)
    (hg : (num : ℝ)/den ≤ |secpKeyGap T k|)
    (hs : 2 * 256 * den^2 ≤ 4 * num^2 * (2^t-1)) :
    ∃ D : BoolCircuit (513+256) 1, D.size ≤ T.size+2 ∧
      2^reps * (univ.filter fun v : Fin reps → Fin t → Bits 256 => ∀ j,
        GoldreichLevin.secpVerifyFilter (k • Secp256k1.gen)
          (GoldreichLevin.glSubspaceCandidates D (k • Secp256k1.gen) (v j)) ≠
            {encodeNat 256 k.val}).card ≤ Fintype.card (Fin reps → Fin t → Bits 256) := by
  obtain ⟨D,hD,_,hp⟩ := secp256k1_gl_prg_security_implies_ecdlp_recovery T k t num den ht hd hg hs
  exact ⟨D,hD,by simpa only [mem_filter,mem_univ,true_and] using repeatedFailure _ hp reps⟩


/-- Every strictly positive fixed-key gap permits arbitrarily small failure
probability by choosing a subspace dimension and repeating the decoder. -/
theorem secp256k1_gl_prg_recovery_of_pos (T : BoolCircuit 770 1) (k : ZMod Secp256k1.n)
    (hg : 0 < |secpKeyGap T k|) (reps : ℕ) :
    ∃ (t : ℕ) (D : BoolCircuit 769 1), D.size ≤ T.size+2 ∧
      2^reps * (univ.filter fun v : Fin reps → Fin t → Bits 256 => ∀ j,
        GoldreichLevin.secpVerifyFilter (k • Secp256k1.gen)
          (GoldreichLevin.glSubspaceCandidates D (k • Secp256k1.gen) (v j)) ≠
            {encodeNat 256 k.val}).card ≤ Fintype.card (Fin reps → Fin t → Bits 256) := by
  obtain ⟨den,hd⟩ := exists_nat_gt (1 / |secpKeyGap T k|)
  have hd' : (0:ℝ) < den := lt_trans (by positivity) hd
  have hr : (1:ℝ)/den ≤ |secpKeyGap T k| :=
    (div_le_iff₀ hd').mpr (by have := (div_lt_iff₀ hg).mp hd; linarith only [this])
  let t := 512 * den^2 + 1
  have hn : t < 2^t := Nat.lt_two_pow_self
  exact ⟨t,secp256k1_gl_prg_repeated_recovery T k t 1 den reps (by dsimp [t]; omega)
    (by exact_mod_cast hd') (by simpa only [Nat.cast_one] using hr) (by dsimp [t] at *; omega)⟩

end RhoFloor.HardnessRandomnessFloor
