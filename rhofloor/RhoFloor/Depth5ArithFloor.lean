module
public import RhoFloor.InnerProdAlgFloor
-- Reuse the fixed-translation norm factorization and its multiplicity count.
import all RhoFloor.InnerProdAlgFloor
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Layered arithmetic circuits and shifted partial derivatives

The homogeneous circuit specification and its gate homogeneity proofs adapt
OpenAI's Problem335 modules `Basic` and `Homogeneity` (Apache-2.0,
https://www.apache.org/licenses/LICENSE-2.0), revision
`231fff3d84657fd4e36282e32c099d048bbe6b68`. Here the variables are arbitrary,
and the homogeneous circuit extends the same weighted DAG used for affine circuits.

Product fan-in counts repeated occurrences. The depth-five size bounds charge
both gates and wires. Over the Bitcoin field, the exact bounds concern scalar
or Boolean outputs evaluated at the affine coordinates of the public point.

The shifted-partial measure uses ordinary iterated derivatives and every monomial
shift through the specified degree. Its finite-dimensional results assume finitely
many variables and hold in positive characteristic. The two explicit families
give exponential top fan-in for depth three and for depth four with quadratic
factors, under the product-arity bounds in their respective statements.
-/
@[expose] public section
namespace RhoFloor.Depth5ArithFloor
noncomputable section

open scoped BigOperators
universe u v w

inductive D5Leaf (K : Type u) (V : Type v) where
  | scalar : K → D5Leaf K V
  | variable : V → D5Leaf K V

def d5LeafDegree {K : Type u} {V : Type v} : D5Leaf K V → ℕ
  | D5Leaf.scalar _ => 0
  | D5Leaf.variable _ => 1

structure InhomDepth5Circuit (K : Type u) [CommSemiring K] (V : Type v) where
  leafCount : ℕ
  leaves : Fin leafCount → D5Leaf K V
  bottomCount : ℕ
  bottomInputs : Fin bottomCount → List (K × Fin leafCount)
  lowerCount : ℕ
  lowerInputs : Fin lowerCount → List (Fin bottomCount)
  middleCount : ℕ
  middleInputs : Fin middleCount → List (K × Fin lowerCount)
  upperCount : ℕ
  upperInputs : Fin upperCount → List (Fin middleCount)
  outputInputs : List (K × Fin upperCount)

structure Depth5Circuit (K : Type u) [CommSemiring K] (V : Type v) extends InhomDepth5Circuit K V where
  bottomDegree : Fin bottomCount → ℕ
  bottomHomogeneous :
    ∀ i entry, entry ∈ bottomInputs i → d5LeafDegree (leaves entry.2) = bottomDegree i
  bottomEmpty :
    ∀ i, bottomInputs i = [] → bottomDegree i = 0
  middleDegree : Fin middleCount → ℕ
  middleHomogeneous :
    ∀ i entry, entry ∈ middleInputs i →
      ((lowerInputs entry.2).map bottomDegree).sum = middleDegree i
  middleEmpty :
    ∀ i, middleInputs i = [] → middleDegree i = 0
  outputDegree : ℕ
  outputHomogeneous :
    ∀ entry, entry ∈ outputInputs →
      ((upperInputs entry.2).map middleDegree).sum = outputDegree
  outputEmpty :
    outputInputs = [] → outputDegree = 0

def d5LeafValue {K : Type u} [CommSemiring K] {V : Type v}
    (x : D5Leaf K V) : MvPolynomial V K :=
  match x with
  | D5Leaf.scalar a => MvPolynomial.C a
  | D5Leaf.variable i => MvPolynomial.X i

def bottomValue {K : Type u} [CommSemiring K] {V : Type v}
    (c : InhomDepth5Circuit K V) (i : Fin c.bottomCount) :
    MvPolynomial V K := by
  classical
  exact ((c.bottomInputs i).map (fun entry =>
    MvPolynomial.C entry.1 * d5LeafValue (c.leaves entry.2))).sum

def lowerValue {K : Type u} [CommSemiring K] {V : Type v}
    (c : InhomDepth5Circuit K V) (i : Fin c.lowerCount) :
    MvPolynomial V K := by
  classical
  exact ((c.lowerInputs i).map (fun j => bottomValue c j)).prod

def middleValue {K : Type u} [CommSemiring K] {V : Type v}
    (c : InhomDepth5Circuit K V) (i : Fin c.middleCount) :
    MvPolynomial V K := by
  classical
  exact ((c.middleInputs i).map (fun entry =>
    MvPolynomial.C entry.1 * lowerValue c entry.2)).sum

def upperValue {K : Type u} [CommSemiring K] {V : Type v}
    (c : InhomDepth5Circuit K V) (i : Fin c.upperCount) :
    MvPolynomial V K := by
  classical
  exact ((c.upperInputs i).map (fun j => middleValue c j)).prod

def circuitValue {K : Type u} [CommSemiring K] {V : Type v}
    (c : InhomDepth5Circuit K V) : MvPolynomial V K := by
  classical
  exact (c.outputInputs.map (fun entry =>
    MvPolynomial.C entry.1 * upperValue c entry.2)).sum

def circuitSize {K : Type u} [CommSemiring K] {V : Type v}
    (c : InhomDepth5Circuit K V) : ℕ :=
  c.leafCount + c.bottomCount + c.lowerCount + c.middleCount + c.upperCount + 1



/-- Homogeneity is preserved by a list sum, including the empty sum. -/
theorem isHomogeneous_list_sum {K : Type u} [CommSemiring K]
    {σ : Type v} {ι : Type w} (l : List ι) (f : ι → MvPolynomial σ K) (d : ℕ)
    (h : ∀ i ∈ l, (f i).IsHomogeneous d) :
    (l.map f).sum.IsHomogeneous d := by
  induction l with
  | nil => simpa using MvPolynomial.isHomogeneous_zero σ K d
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih (fun i hi => h i (by simp [hi])))

/-- A product's formal degree is the sum of its factors' formal degrees. -/
theorem isHomogeneous_list_prod {K : Type u} [CommSemiring K]
    {σ : Type v} {ι : Type w} (l : List ι) (f : ι → MvPolynomial σ K) (d : ι → ℕ)
    (h : ∀ i ∈ l, (f i).IsHomogeneous (d i)) :
    (l.map f).prod.IsHomogeneous (l.map d).sum := by
  induction l with
  | nil => simpa using MvPolynomial.isHomogeneous_one (σ := σ) K
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (h a (by simp)).mul (ih (fun i hi => h i (by simp [hi])))

theorem d5LeafValue_isHomogeneous {K : Type u} [CommSemiring K] {V : Type v}
    (x : D5Leaf K V) : (d5LeafValue x).IsHomogeneous (d5LeafDegree x) := by
  cases x with
  | scalar a => exact MvPolynomial.isHomogeneous_C _ a
  | «variable» i => exact MvPolynomial.isHomogeneous_X K i

theorem bottomValue_isHomogeneous {K : Type u} [CommSemiring K] {V : Type v}
    (c : Depth5Circuit K V) (i : Fin c.bottomCount) :
    (bottomValue c.toInhomDepth5Circuit i).IsHomogeneous (c.bottomDegree i) := by
  unfold bottomValue
  apply isHomogeneous_list_sum
  intro entry hentry
  rw [← c.bottomHomogeneous i entry hentry]
  exact (d5LeafValue_isHomogeneous (c.leaves entry.2)).C_mul entry.1

theorem lowerValue_isHomogeneous {K : Type u} [CommSemiring K] {V : Type v}
    (c : Depth5Circuit K V) (i : Fin c.lowerCount) :
    (lowerValue c.toInhomDepth5Circuit i).IsHomogeneous ((c.lowerInputs i).map c.bottomDegree).sum := by
  unfold lowerValue
  apply isHomogeneous_list_prod
  intro j _
  exact bottomValue_isHomogeneous c j

theorem middleValue_isHomogeneous {K : Type u} [CommSemiring K] {V : Type v}
    (c : Depth5Circuit K V) (i : Fin c.middleCount) :
    (middleValue c.toInhomDepth5Circuit i).IsHomogeneous (c.middleDegree i) := by
  unfold middleValue
  apply isHomogeneous_list_sum
  intro entry hentry
  rw [← c.middleHomogeneous i entry hentry]
  exact (lowerValue_isHomogeneous c entry.2).C_mul entry.1

theorem upperValue_isHomogeneous {K : Type u} [CommSemiring K] {V : Type v}
    (c : Depth5Circuit K V) (i : Fin c.upperCount) :
    (upperValue c.toInhomDepth5Circuit i).IsHomogeneous ((c.upperInputs i).map c.middleDegree).sum := by
  unfold upperValue
  apply isHomogeneous_list_prod
  intro j _
  exact middleValue_isHomogeneous c j

theorem circuitValue_isHomogeneous {K : Type u} [CommSemiring K] {V : Type v}
    (c : Depth5Circuit K V) :
    (circuitValue c.toInhomDepth5Circuit).IsHomogeneous c.outputDegree := by
  unfold circuitValue
  apply isHomogeneous_list_sum
  intro entry hentry
  rw [← c.outputHomogeneous entry hentry]
  exact (upperValue_isHomogeneous c entry.2).C_mul entry.1

variable {K V : Type*} [CommSemiring K]

namespace InhomDepth5Circuit

abbrev eval (c : InhomDepth5Circuit K V) := circuitValue c

def topFanIn (c : InhomDepth5Circuit K V) := c.outputInputs.length
def bottomFanIn (c : InhomDepth5Circuit K V) :=
  Finset.univ.sup fun i => (c.bottomInputs i).length
def maxUpperFanIn (c : InhomDepth5Circuit K V) :=
  Finset.univ.sup fun i => (c.upperInputs i).length
def maxLowerFanIn (c : InhomDepth5Circuit K V) :=
  Finset.univ.sup fun i => (c.lowerInputs i).length
def maxProdFanIn (c : InhomDepth5Circuit K V) := max c.maxUpperFanIn c.maxLowerFanIn

/-- Parallel edges count once per occurrence. -/
def wireCount (c : InhomDepth5Circuit K V) :=
  c.topFanIn + (∑ i, (c.upperInputs i).length) + (∑ i, (c.middleInputs i).length) +
    (∑ i, (c.lowerInputs i).length) + (∑ i, (c.bottomInputs i).length)

def totalSize (c : InhomDepth5Circuit K V) := circuitSize c + c.wireCount

theorem maxProdFanIn_le_totalSize (c : InhomDepth5Circuit K V) : c.maxProdFanIn ≤ c.totalSize := by
  unfold maxProdFanIn
  apply max_le <;> apply Finset.sup_le <;> intro i _
  · have h := Finset.single_le_sum (f := fun i => (c.upperInputs i).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    unfold totalSize wireCount
    omega
  · have h := Finset.single_le_sum (f := fun i => (c.lowerInputs i).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    unfold totalSize wireCount
    omega

end InhomDepth5Circuit

private theorem sum_degrees_le {ι : Type*} (l : List ι) (f : ι → ℕ) (d : ℕ)
    (hf : ∀ i ∈ l, f i ≤ d) : (l.map f).sum ≤ l.length * d := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (hf i (by simp)) (ih fun j hj => hf j (by simp [hj]))).trans_eq
      (Nat.add_comm ..)

private theorem prod_degree_le {ι : Type*} (l : List ι) (f : ι → MvPolynomial V K) (d : ℕ)
    (hf : ∀ i ∈ l, (f i).totalDegree ≤ d) : (l.map f).prod.totalDegree ≤ l.length * d := by
  apply (MvPolynomial.totalDegree_list_prod _).trans
  simpa [List.map_map, Function.comp_def] using sum_degrees_le l (fun i => (f i).totalDegree) d hf

private theorem weighted_degree_le {ι : Type*} (l : List (K × ι))
    (f : ι → MvPolynomial V K) (d : ℕ) (hf : ∀ i, (f i).totalDegree ≤ d) :
    (l.map fun (e : K × ι) => MvPolynomial.C e.1 * f e.2).sum.totalDegree ≤ d := by
  induction l with
  | nil => simp
  | cons e l ih =>
    apply (MvPolynomial.totalDegree_add _ _).trans (max_le _ ih)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using hf e.2)

theorem InhomDepth5Circuit.totalDegree_le (c : InhomDepth5Circuit K V) :
    c.eval.totalDegree ≤ c.maxUpperFanIn * c.maxLowerFanIn := by
  apply weighted_degree_le
  intro i
  apply (prod_degree_le _ _ c.maxLowerFanIn ?_).trans
    (Nat.mul_le_mul_right _ (Finset.le_sup (f := fun i => (c.upperInputs i).length)
      (Finset.mem_univ i)))
  intro j _
  apply weighted_degree_le
  intro a
  apply (prod_degree_le _ _ 1 ?_).trans
    (by simpa [InhomDepth5Circuit.maxLowerFanIn] using Finset.le_sup (f := fun i => (c.lowerInputs i).length) (Finset.mem_univ a))
  intro b _
  apply weighted_degree_le _ (fun t => d5LeafValue (c.leaves t))
  intro t
  cases c.leaves t with
  | scalar a => simp [d5LeafValue]
  | «variable» v => exact (MvPolynomial.isHomogeneous_X K v).totalDegree_le

namespace Depth5Circuit

abbrev eval (c : Depth5Circuit K V) := circuitValue c.toInhomDepth5Circuit

theorem bottomDegree_le_one (c : Depth5Circuit K V) (i : Fin c.bottomCount) :
    c.bottomDegree i ≤ 1 := by
  by_cases h : c.bottomInputs i = []
  · simp [c.bottomEmpty i h]
  · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ h
    rw [← c.bottomHomogeneous i e he]
    cases c.leaves e.2 <;> simp [d5LeafDegree]

def lowerFanIn (c : Depth5Circuit K V) (i : Fin c.middleCount) :=
  ((c.middleInputs i).map fun e => (c.lowerInputs e.2).length).foldr max 0

private theorem le_fold_max {a : ℕ} {l : List ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact le_max_left ..
    · exact (ih hm).trans (le_max_right ..)

theorem middleDegree_le_lowerFanIn (c : Depth5Circuit K V) (i : Fin c.middleCount) :
    c.middleDegree i ≤ c.lowerFanIn i := by
  by_cases h : c.middleInputs i = []
  · simp [c.middleEmpty i h]
  · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ h
    rw [← c.middleHomogeneous i e he]
    have hdeg := sum_degrees_le (c.lowerInputs e.2) c.bottomDegree 1
      (fun j _ => c.bottomDegree_le_one j)
    rw [Nat.mul_one] at hdeg
    exact hdeg.trans (le_fold_max (List.mem_map.mpr ⟨e, he, rfl⟩))

theorem outputDegree_le (c : Depth5Circuit K V) :
    c.outputDegree ≤ c.maxUpperFanIn * c.maxLowerFanIn := by
  by_cases h : c.outputInputs = []
  · simp [c.outputEmpty h]
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ h
  rw [← c.outputHomogeneous e he]
  apply (sum_degrees_le _ _ c.maxLowerFanIn ?_).trans (Nat.mul_le_mul_right _
    (Finset.le_sup (f := fun i => (c.upperInputs i).length) (Finset.mem_univ e.2)))
  intro j _
  by_cases hm : c.middleInputs j = []
  · simp [c.middleEmpty j hm]
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ hm
  rw [← c.middleHomogeneous j f hf]
  have hd := sum_degrees_le (c.lowerInputs f.2) c.bottomDegree 1 (fun i _ => c.bottomDegree_le_one i)
  rw [Nat.mul_one] at hd
  exact hd.trans (Finset.le_sup (f := fun i => (c.lowerInputs i).length) (Finset.mem_univ f.2))

theorem totalDegree_le_outputDegree (c : Depth5Circuit K V) :
    c.eval.totalDegree ≤ c.outputDegree := (circuitValue_isHomogeneous c).totalDegree_le

theorem totalDegree_eq_outputDegree (c : Depth5Circuit K V) (hc : c.eval ≠ 0) :
    c.eval.totalDegree = c.outputDegree := (circuitValue_isHomogeneous c).totalDegree hc

end Depth5Circuit

/-- An affine bottom sum followed by exactly `k` product/sum layers.
Unfolding a layered DAG preserves the maximum product fan-in. -/
inductive LayeredCircuit (K V : Type*) [CommSemiring K] (m : ℕ) : ℕ → Type _
  | affine (P : MvPolynomial V K) (h : P.totalDegree ≤ 1) : LayeredCircuit K V m 0
  | layer {k : ℕ} (s : ℕ) (weight : Fin s → K) (arity : Fin s → ℕ)
      (bound : ∀ i, arity i ≤ m)
      (child : (i : Fin s) → Fin (arity i) → LayeredCircuit K V m k) : LayeredCircuit K V m (k+1)

def LayeredCircuit.eval {m k : ℕ} (c : LayeredCircuit K V m k) : MvPolynomial V K :=
  match c with
  | .affine P _ => P
  | .layer s w a _ child => ∑ i : Fin s, MvPolynomial.C (w i) *
      ∏ j : Fin (a i), (child i j).eval

theorem LayeredCircuit.totalDegree_le {m k : ℕ} (c : LayeredCircuit K V m k) :
    c.eval.totalDegree ≤ m ^ k := by
  induction c with
  | affine P h => simpa [eval] using h
  | @layer k s w a b f ih =>
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i _
    apply (MvPolynomial.totalDegree_mul _ _).trans
    simp only [MvPolynomial.totalDegree_C, zero_add]
    apply (MvPolynomial.totalDegree_finsetProd _ _).trans
    calc
      _ ≤ ∑ _j : Fin (a i), m ^ k := Finset.sum_le_sum fun j _ => ih i j
      _ ≤ m ^ (k+1) := by simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul_right (m^k) (b i)

theorem depth_2k_plus_1_size_lower_of_degree {m k e : ℕ} (c : LayeredCircuit K V m k)
    (h : 2 ^ e < c.eval.totalDegree) : 2 ^ (e / k) < m := by
  by_contra! hm
  have h₁ := Nat.pow_le_pow_left hm k
  rw [← pow_mul] at h₁
  have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self e k)
  exact (not_lt_of_ge (c.totalDegree_le.trans (h₁.trans h₂))) h

/-- Size of the unfolded expression, charging each occurrence of a product
input. The depth bound also applies to a shared DAG by taking its maximum
product fan-in as the parameter `m` instead of unfolding to count size. -/
def LayeredCircuit.totalSize {m k : ℕ} (c : LayeredCircuit K V m k) : ℕ :=
  match c with
  | .affine _ _ => 1
  | .layer s _ a _ f => 1 + ∑ i : Fin s, (1 + a i + ∑ j, (f i j).totalSize)

theorem LayeredCircuit.totalDegree_le_size_pow {m k : ℕ} (c : LayeredCircuit K V m k) :
    c.eval.totalDegree ≤ c.totalSize ^ k := by
  induction c with
  | affine P hp => simpa [eval] using hp
  | @layer k s w a h f ih =>
    let size := (LayeredCircuit.layer s w a h f).totalSize
    apply MvPolynomial.totalDegree_finsetSum_le
    intro i _
    have hi : 1 + a i + ∑ j, (f i j).totalSize ≤ size := by
      have ht := Finset.single_le_sum (f := fun i => 1 + a i + ∑ j, (f i j).totalSize)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      dsimp [size, totalSize]
      omega
    apply (MvPolynomial.totalDegree_mul ..).trans
    simp only [MvPolynomial.totalDegree_C, zero_add]
    apply (MvPolynomial.totalDegree_finsetProd ..).trans
    calc
      _ ≤ ∑ _ : Fin (a i), size^k := Finset.sum_le_sum fun j _ => (ih i j).trans
        (Nat.pow_le_pow_left (by
          have ht := Finset.single_le_sum (f := fun j => (f i j).totalSize)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega) _)
      _ ≤ size^(k+1) := by simpa [pow_succ, Nat.mul_comm] using
        Nat.mul_le_mul_right (size^k) (show a i ≤ size by omega)

theorem LayeredCircuit.size_lower_of_degree {m k e : ℕ} (c : LayeredCircuit K V m k)
    (h : 2^e < c.eval.totalDegree) : 2^(e/k) < c.totalSize := by
  by_contra! hs
  have hh := Nat.pow_le_pow_left hs k
  rw [← pow_mul] at hh
  exact (not_lt_of_ge (c.totalDegree_le_size_pow.trans (hh.trans
    (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self e k))))) h

open Secp256k1 AlgebraicFloor InnerProdAlgFloor RationalHalfFloor

/-- Fixed translation by the generator gives `n - 3` regular points where
the scalar increases by one. Its nonzero quotient norm has degree at most `6D`. -/
theorem exact_ecdlp_degree (P : MvPolynomial (Fin 2) (ZMod p))
    (hP : ∀ k, 1 ≤ k → k < n → PolyMatchesAt P k) : 2^252 < P.totalDegree := by
  have hn : 2 < n := by decide
  have hQ : reduceA (1 : MvPolynomial (Fin 2) (ZMod p)) ≠ 0 ∨
      reduceB (1 : MvPolynomial (Fin 2) (ZMod p)) ≠ 0 := by
    by_contra! h
    obtain ⟨_, _, _, hc⟩ := pt_spec (k := 1) (by decide) (by omega)
    have := eval_reduce_eq (1 : MvPolynomial (Fin 2) (ZMod p)) hc
    simp [h.1, h.2] at this
  obtain ⟨q, hfac, hq, hd⟩ := linShiftObs_norm_factor P 1 (s := 1) (c := 1)
    (by decide) (by omega) one_ne_zero hQ
  let A := Finset.Icc 2 (n-2)
  have sub : A ⊆ Finset.Icc 1 (n-1) := by
    intro k hk
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hx : ∀ k ∈ A, ptX k ≠ ptX 1 := by
    intro k hk he
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hk
    rcases eq_or_eq_sub_of_ptX_eq (k := k) (by omega) (by omega) (by decide) (by omega) he with h | h <;> omega
  have hcount := ce_vanishing_card_le_quot_natDegree _ _ _ _ hfac hq A sub hx (by
    intro k hk
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hk
    apply linShiftObs_eval_zero_of_diff P 1 (k : ZMod p) ((k : ZMod p) + 1) 1
      (fun t => decide (t ≠ k)) (by decide) (by omega) (by omega) (by omega) (hx k hk)
    · simpa [RatMatchesPredAt, boolEnc, PolyMatchesAt] using hP k (by omega) (by omega)
    · simpa [RatMatchesPredAt, boolEnc, PolyMatchesAt] using hP (k+1) (by omega) (by omega)
    · simp [boolEnc])
  simp [A, Nat.card_Icc] at hcount
  simp at hd
  have : 6 * 2^252 + 4 < n := by decide
  omega

private theorem fiber_card_le (P : MvPolynomial (Fin 2) (ZMod p)) (c : ZMod p)
    (hnc : ¬ ∀ k, 1 ≤ k → k < n → MvPolynomial.eval ![ptX k, ptY k] P = c)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 (n-1))
    (hm : ∀ k ∈ A, MvPolynomial.eval ![ptX k, ptY k] P = c) :
    A.card ≤ 3 * P.totalDegree := by
  let Q := P - MvPolynomial.C c
  let u : CurveElem := (reduceA Q, reduceB Q)
  have hu : reduceA Q ≠ 0 ∨ reduceB Q ≠ 0 := by
    by_contra! h
    apply hnc
    intro k hk hn
    obtain ⟨_, _, _, hc⟩ := pt_spec hk hn
    have he := eval_reduce_eq Q hc
    simpa [Q, h.1, h.2, sub_eq_zero] using he
  have hq := RationalFloor.curve_norm_ne_zero hu
  have bound := ce_vanishing_card_le_quot_natDegree u 0 0 (ceNorm u) (by simp) hq A hA (by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hA hk)
    exact secp256k1_x_ne_zero (pt_spec h1 (by omega)).choose_spec.2.2) (by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hA hk)
    rw [show ceEval u (ptX k) (ptY k) = MvPolynomial.eval ![ptX k, ptY k] Q from
      (eval_reduce_eq Q (pt_spec h1 (by omega)).choose_spec.2.2).symm]
    simp [Q, hm k hk])
  apply bound.trans
  have ha := two_mul_natDegree_reduceA_le Q
  have hdeg : Q.totalDegree ≤ P.totalDegree := (MvPolynomial.totalDegree_sub _ _).trans (by simp)
  unfold ceNorm
  apply (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · dsimp [u]
    rw [Polynomial.natDegree_pow]
    omega
  · change (RationalFloor.hP * reduceB Q ^ 2).natDegree ≤ _
    by_cases hb : reduceB Q = 0
    · simp [hb]
    have ht := RationalBitFloor.two_mul_natDegree_reduceB_add_three_le Q hb
    apply Polynomial.natDegree_mul_le.trans
    rw [InnerProdAlgFloor.hP_natDegree, Polynomial.natDegree_pow]
    omega

/-- Both output fibers of an exact nonconstant Boolean predicate are plane
sections of degree at most `D`, each with at most `3D` curve points. -/
theorem exact_gl_degree (r : Fin 256 → Bool) (hr : ∃ i, r i = true)
    (P : MvPolynomial (Fin 2) (ZMod p)) (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (hP : ∀ k, 1 ≤ k → k < n → PolyMatchesPredAt P c₀ c₁ (glBit r) k) :
    2^252 < P.totalDegree := by
  let S := Finset.Icc 1 (n-1)
  have hnc (c : ZMod p) : ¬ ∀ k, 1 ≤ k → k < n → MvPolynomial.eval ![ptX k, ptY k] P = c := by
    intro h
    have := secp256k1_gl_inner_prod_exact_poly_degree r hr (MvPolynomial.C c) c₀ c₁ hc (by
      intro k hk hn
      simpa [PolyMatchesPredAt, ← h k hk hn] using hP k hk hn)
    simp at this
  have fiber (b : Bool) : (S.filter fun k => glBit r k = b).card ≤ 3 * P.totalDegree := by
    apply fiber_card_le P (boolEnc c₀ c₁ b) (hnc _) _ (Finset.filter_subset ..)
    intro k hk
    obtain ⟨hk, hb⟩ := Finset.mem_filter.mp hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    simpa [PolyMatchesPredAt, hb] using hP k h1 (by omega)
  have h := Finset.card_filter_add_card_filter_not (s := S) (fun k => glBit r k = true)
  simp only [Bool.not_eq_true] at h
  have hs : S.card = n-1 := by simp [S, Nat.card_Icc]
  have := fiber true
  have := fiber false
  have : 6 * 2^252 + 1 < n := by decide
  omega

namespace InhomDepth5Circuit

theorem fanIn_and_size_lower {e a : ℕ} (C : InhomDepth5Circuit K V)
    (ha : 2*a ≤ e) (h : 2^e < C.eval.totalDegree) :
    2^e < C.maxUpperFanIn * C.maxLowerFanIn ∧ 2^a < C.maxProdFanIn ∧ 2^a < C.totalSize := by
  have hp := h.trans_le C.totalDegree_le
  have hf : 2^a < C.maxProdFanIn := by
    by_contra! hh
    obtain ⟨hu, hl⟩ := max_le_iff.mp hh
    have hh' := Nat.mul_le_mul hu hl
    rw [← pow_add] at hh'
    exact (not_lt_of_ge (hh'.trans (Nat.pow_le_pow_right (by decide) (by omega)))) hp
  exact ⟨hp, hf, hf.trans_le C.maxProdFanIn_le_totalSize⟩

theorem secp256k1_ecdlp_exact (C : InhomDepth5Circuit (ZMod p) (Fin 2))
    (h : ∀ k, 1 ≤ k → k < n → PolyMatchesAt C.eval k) :
    2^252 < C.maxUpperFanIn * C.maxLowerFanIn ∧ 2^126 < C.maxProdFanIn ∧ 2^126 < C.totalSize := by
  apply C.fanIn_and_size_lower (by decide)
  exact exact_ecdlp_degree C.eval h

theorem secp256k1_bit_exact (C : InhomDepth5Circuit (ZMod p) (Fin 2))
    (j : Fin 256) (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (h : ∀ k, 1 ≤ k → k < n → PolyMatchesPredAt C.eval c₀ c₁ (keyBit j) k) :
    2^252 < C.maxUpperFanIn * C.maxLowerFanIn ∧ 2^126 < C.maxProdFanIn ∧ 2^126 < C.totalSize := by
  apply C.fanIn_and_size_lower (by decide)
  exact secp256k1_all_bits_exact_poly_degree j C.eval c₀ c₁ hc h

theorem secp256k1_gl_exact (C : InhomDepth5Circuit (ZMod p) (Fin 2))
    (r : Fin 256 → Bool) (hr : ∃ i, r i = true) (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (h : ∀ k, 1 ≤ k → k < n → PolyMatchesPredAt C.eval c₀ c₁ (glBit r) k) :
    2^252 < C.maxUpperFanIn * C.maxLowerFanIn ∧ 2^126 < C.maxProdFanIn ∧ 2^126 < C.totalSize := by
  apply C.fanIn_and_size_lower (by decide)
  exact exact_gl_degree r hr C.eval c₀ c₁ hc h

theorem secp256k1_bit_bias (C : InhomDepth5Circuit (ZMod p) (Fin 2))
    (j : Fin 256) (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (hs : S ⊆ Finset.Icc 1 (n-1))
    (hm : ∀ k ∈ S, PolyMatchesPredAt C.eval c₀ c₁ (keyBit j) k)
    (h : (n-1)/2 + 2^191 ≤ S.card) :
    2^187 < C.maxUpperFanIn * C.maxLowerFanIn ∧ 2^93 < C.maxProdFanIn ∧ 2^93 < C.totalSize := by
  apply C.fanIn_and_size_lower (by decide)
  exact lt_trans (by decide : 2^187 < 2^188) (secp256k1_all_bits_tiny_adv_poly_degree j C.eval c₀ c₁ hc S hs hm h)

theorem secp256k1_gl_bias (C : InhomDepth5Circuit (ZMod p) (Fin 2))
    (r : Fin 256 → Bool) (hr : ∃ i, r i = true) (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (hs : S ⊆ Finset.Icc 1 (n-1))
    (hm : ∀ k ∈ S, PolyMatchesPredAt C.eval c₀ c₁ (glBit r) k)
    (h : (n-1)/2 + 2^191 ≤ S.card) :
    2^187 < C.maxUpperFanIn * C.maxLowerFanIn ∧ 2^93 < C.maxProdFanIn ∧ 2^93 < C.totalSize := by
  apply C.fanIn_and_size_lower (by decide)
  exact secp256k1_gl_inner_prod_tiny_adv_poly_degree r hr C.eval c₀ c₁ hc S hs hm h

theorem secp256k1_ecdlp_agreement (C : InhomDepth5Circuit (ZMod p) (Fin 2))
    (S : Finset ℕ) (hs : S ⊆ Finset.Icc 1 (n-1)) (hm : ∀ k ∈ S, PolyMatchesAt C.eval k)
    (hcard : 2 ≤ S.card) :
    S.card * (S.card-1) ≤ 2*(n-1)*(12*(C.maxUpperFanIn*C.maxLowerFanIn)+2) := by
  have h := secp256k1_lange_winterhof_rat_bound C.eval 1 S hs (by
    intro k hk
    simpa [RationalFloor.RatMatchesAt, PolyMatchesAt] using hm k hk) hcard
  simp only [MvPolynomial.totalDegree_one, Nat.max_zero] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ C.totalDegree_le) _))

end InhomDepth5Circuit

theorem LayeredCircuit.secp256k1_ecdlp_exact {m d : ℕ} (C : LayeredCircuit (ZMod p) (Fin 2) m d)
    (h : ∀ k, 1 ≤ k → k < n → PolyMatchesAt C.eval k) :
    2^(252/d) < m ∧ 2^(252/d) < C.totalSize := by
  have hd : 2^252 < C.eval.totalDegree := exact_ecdlp_degree C.eval h
  exact ⟨depth_2k_plus_1_size_lower_of_degree C hd, C.size_lower_of_degree hd⟩

theorem LayeredCircuit.secp256k1_bit_exact {m d : ℕ} (C : LayeredCircuit (ZMod p) (Fin 2) m d)
    (j : Fin 256) (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (h : ∀ k, 1 ≤ k → k < n → PolyMatchesPredAt C.eval c₀ c₁ (keyBit j) k) :
    2^(252/d) < m ∧ 2^(252/d) < C.totalSize := by
  have hd : 2^252 < C.eval.totalDegree := secp256k1_all_bits_exact_poly_degree j C.eval c₀ c₁ hc h
  exact ⟨depth_2k_plus_1_size_lower_of_degree C hd, C.size_lower_of_degree hd⟩

theorem LayeredCircuit.secp256k1_gl_exact {m d : ℕ} (C : LayeredCircuit (ZMod p) (Fin 2) m d)
    (r : Fin 256 → Bool) (hr : ∃ i, r i = true) (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (h : ∀ k, 1 ≤ k → k < n → PolyMatchesPredAt C.eval c₀ c₁ (glBit r) k) :
    2^(252/d) < m ∧ 2^(252/d) < C.totalSize := by
  have hd : 2^252 < C.eval.totalDegree := exact_gl_degree r hr C.eval c₀ c₁ hc h
  exact ⟨depth_2k_plus_1_size_lower_of_degree C hd, C.size_lower_of_degree hd⟩

theorem LayeredCircuit.secp256k1_bit_bias {m d : ℕ} (C : LayeredCircuit (ZMod p) (Fin 2) m d)
    (j : Fin 256) (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (hs : S ⊆ Finset.Icc 1 (n-1))
    (hm : ∀ k ∈ S, PolyMatchesPredAt C.eval c₀ c₁ (keyBit j) k)
    (h : (n-1)/2 + 2^191 ≤ S.card) :
    2^(187/d) < m ∧ 2^(187/d) < C.totalSize := by
  have hd : 2^187 < C.eval.totalDegree := lt_trans (by decide : 2^187 < 2^188) (secp256k1_all_bits_tiny_adv_poly_degree j C.eval c₀ c₁ hc S hs hm h)
  exact ⟨depth_2k_plus_1_size_lower_of_degree C hd, C.size_lower_of_degree hd⟩

theorem LayeredCircuit.secp256k1_gl_bias {m d : ℕ} (C : LayeredCircuit (ZMod p) (Fin 2) m d)
    (r : Fin 256 → Bool) (hr : ∃ i, r i = true) (c₀ c₁ : ZMod p) (hc : c₀ ≠ c₁)
    (S : Finset ℕ) (hs : S ⊆ Finset.Icc 1 (n-1))
    (hm : ∀ k ∈ S, PolyMatchesPredAt C.eval c₀ c₁ (glBit r) k)
    (h : (n-1)/2 + 2^191 ≤ S.card) :
    2^(187/d) < m ∧ 2^(187/d) < C.totalSize := by
  have hd : 2^187 < C.eval.totalDegree := secp256k1_gl_inner_prod_tiny_adv_poly_degree r hr C.eval c₀ c₁ hc S hs hm h
  exact ⟨depth_2k_plus_1_size_lower_of_degree C hd, C.size_lower_of_degree hd⟩

section SPD

open MvPolynomial
variable (F W : Type*) [Field F]

/-- Composition of ordinary partial derivatives; an exponent vector uses
each direction with the multiplicity recorded in its multiset. -/
def partials : List W → MvPolynomial W F →ₗ[F] MvPolynomial W F
  | [] => LinearMap.id
  | i :: l => (pderiv i).toLinearMap.comp (partials l)

def multiPartial (α : W →₀ ℕ) := partials F W α.toMultiset.toList

/-- A monomial of degree at most ℓ, indexed without duplication by padding
its multiset of variables with units up to cardinality ℓ. -/
def shiftMonomial {ℓ : ℕ} (m : Sym (Option W) ℓ) : MvPolynomial W F :=
  ((m : Multiset (Option W)).map (fun x => x.elim 1 X)).prod

def shifted {k ℓ : ℕ} (z : Sym W k × Sym (Option W) ℓ)
    (P : MvPolynomial W F) : MvPolynomial W F :=
  shiftMonomial F W z.2 * partials F W (z.1 : Multiset W).toList P

def spdSpace (k ℓ : ℕ) (P : MvPolynomial W F) : Submodule F (MvPolynomial W F) :=
  Submodule.span F (Set.range fun z => shifted F W (k := k) (ℓ := ℓ) z P)

instance [Fintype W] (k ℓ : ℕ) (P : MvPolynomial W F) : Module.Finite F (spdSpace F W k ℓ P) := by
  classical
  exact Module.Finite.span_of_finite _ (Set.finite_range _)

def spdDim [Fintype W] (k ℓ : ℕ) (P : MvPolynomial W F) :=
  Module.finrank F (spdSpace F W k ℓ P)

theorem multiPartial_shift_mem {k ℓ : ℕ} (P : MvPolynomial W F) (α : W →₀ ℕ)
    (hα : α.degree = k) (m : Sym (Option W) ℓ) :
    shiftMonomial F W m * multiPartial F W α P ∈ spdSpace F W k ℓ P :=
  Submodule.subset_span ⟨(⟨α.toMultiset, (Finsupp.card_toMultiset α).trans hα⟩, m), rfl⟩

variable [Fintype W]

theorem spdDim_add_le (k ℓ : ℕ) (P Q : MvPolynomial W F) :
    spdDim F W k ℓ (P+Q) ≤ spdDim F W k ℓ P + spdDim F W k ℓ Q := by
  apply (Submodule.finrank_mono (t := spdSpace F W k ℓ P ⊔ spdSpace F W k ℓ Q) ?_).trans
    (Submodule.finrank_add_le_finrank_add_finrank ..)
  apply Submodule.span_le.mpr
  rintro _ ⟨z, rfl⟩
  change shiftMonomial F W z.2 * partials F W _ (P + Q) ∈ _
  rw [map_add, mul_add]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨z, rfl⟩) (Submodule.subset_span ⟨z, rfl⟩)

@[simp] theorem spdDim_zero (k ℓ : ℕ) : spdDim F W k ℓ 0 = 0 := by
  have h : spdSpace F W k ℓ 0 = ⊥ := by
    apply le_bot_iff.mp (Submodule.span_le.mpr ?_)
    rintro _ ⟨z, rfl⟩
    simp [shifted]
  simp [spdDim, h]

theorem spdDim_sum_le {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial W F) (k ℓ : ℕ) :
    spdDim F W k ℓ (∑ i ∈ s, P i) ≤ ∑ i ∈ s, spdDim F W k ℓ (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (spdDim_add_le ..).trans (Nat.add_le_add_left ih _)

theorem spdDim_smul_le (k ℓ : ℕ) (c : F) (P : MvPolynomial W F) :
    spdDim F W k ℓ (c • P) ≤ spdDim F W k ℓ P := by
  apply Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨z, rfl⟩
  change shiftMonomial F W z.2 * partials F W _ (c • P) ∈ _
  rw [map_smul, mul_smul_comm]
  exact (spdSpace F W k ℓ P).smul_mem c (Submodule.subset_span ⟨z, rfl⟩)

def numMonomials (n ℓ : ℕ) := (n+ℓ).choose ℓ

omit [Fintype W] in
private theorem pderiv_affine {P : MvPolynomial W F} (h : P.totalDegree ≤ 1) (i : W) :
    pderiv i P = C ((pderiv i P).coeff 0) := by
  classical
  ext m
  by_cases hm : m = 0
  · simp [hm]
  rw [coeff_C_of_ne_zero hm, coeff_pderiv]
  have hpos : 0 < m.degree := Nat.pos_of_ne_zero (fun hz => hm ((Finsupp.degree_eq_zero_iff m).mp hz))
  have hd : P.totalDegree < (m + Finsupp.single i 1).degree := by
    rw [map_add, Finsupp.degree_single]
    omega
  rw [coeff_eq_zero_of_totalDegree_lt hd, zero_mul]

omit [Fintype W] in
private theorem derivative_prod {ι : Type*} [DecidableEq ι] (i : W) (s : Finset ι)
    (L : ι → MvPolynomial W F) :
    pderiv i (∏ j ∈ s, L j) = ∑ j ∈ s, pderiv i (L j) * ∏ a ∈ s.erase j, L a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul, ih, Finset.mul_sum, Finset.sum_insert ha,
      Finset.erase_insert ha]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hj ha).symm,
      Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ac_rfl

def residual {d : ℕ} (L : Fin d → MvPolynomial W F) (r : ℕ) :=
  fun s : {s : Finset (Fin d) // s.card = r} => ∏ i ∈ s.valᶜ, L i

omit [Fintype W] in
/-- Order-k derivatives are linear combinations of products with exactly
k distinct factors deleted. Empty index families give the zero subspace. -/
theorem partials_prod_linear_mem {d : ℕ} (L : Fin d → MvPolynomial W F)
    (h : ∀ i, (L i).totalDegree ≤ 1) (l : List W) :
    partials F W l (∏ i, L i) ∈ Submodule.span F (Set.range (residual F W L l.length)) := by
  classical
  induction l with
  | nil =>
    apply Submodule.subset_span
    exact ⟨⟨∅, rfl⟩, by simp [residual, partials]⟩
  | cons i l ih =>
    change pderiv i _ ∈ _
    generalize partials F W l (∏ i, L i) = x at ih ⊢
    induction ih using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨s, hs⟩, rfl⟩ := hx
      rw [residual, derivative_prod]
      apply Submodule.sum_mem
      intro j hj
      rw [pderiv_affine F W (h j) i, C_mul']
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨⟨insert j s, by simp [Finset.mem_compl.mp hj, hs]⟩, by simp [residual, Finset.compl_insert]⟩
    | zero => simp
    | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
    | smul a x _ hx => simpa using Submodule.smul_mem _ a hx

theorem spdDim_prod_linear_le {d : ℕ} (L : Fin d → MvPolynomial W F)
    (h : ∀ i, (L i).totalDegree ≤ 1) (k ℓ : ℕ) :
    spdDim F W k ℓ (∏ i, L i) ≤ d.choose k * numMonomials (Fintype.card W) ℓ := by
  classical
  let g := fun z : {s : Finset (Fin d) // s.card = k} × Sym (Option W) ℓ =>
    shiftMonomial F W z.2 * residual F W L k z.1
  let T := Submodule.span F (Set.range g)
  have : Module.Finite F T := Module.Finite.span_of_finite _ (Set.finite_range _)
  apply (Submodule.finrank_mono (t := T) (Submodule.span_le.mpr ?_)).trans
    ((finrank_range_le_card (R := F) g).trans_eq ?_)
  · rintro _ ⟨⟨u, m⟩, rfl⟩
    have hm := partials_prod_linear_mem F W L h (u : Multiset W).toList
    have hlen : (u : Multiset W).toList.length = k := (Multiset.length_toList _).trans u.property
    rw [hlen] at hm
    change shiftMonomial F W m * _ ∈ T
    generalize partials F W (u : Multiset W).toList (∏ i, L i) = x at hm ⊢
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      exact Submodule.subset_span ⟨(s,m), rfl⟩
    | zero => simp
    | add x y _ _ hx hy => simpa [mul_add] using T.add_mem hx hy
    | smul a x _ hx => simpa [mul_smul_comm] using T.smul_mem a hx
  · simp [Fintype.card_prod, Fintype.card_finset_len, Sym.card_sym_eq_choose, numMonomials,
      Nat.add_right_comm]

end SPD

section DepthThree

open MvPolynomial
variable (F W : Type*) [Field F] [Fintype W]

/-- Each product may have its own arity and scalar coefficient. -/
theorem spdDim_depth3_le {s d : ℕ} (a : Fin s → ℕ) (ha : ∀ i, a i ≤ d)
    (w : Fin s → F) (L : (i : Fin s) → Fin (a i) → MvPolynomial W F)
    (h : ∀ i j, (L i j).totalDegree ≤ 1) (k ℓ : ℕ) :
    spdDim F W k ℓ (∑ i, w i • ∏ j, L i j) ≤
      s * (d.choose k * numMonomials (Fintype.card W) ℓ) := by
  apply (spdDim_sum_le ..).trans
  calc
    _ ≤ ∑ _ : Fin s, d.choose k * numMonomials (Fintype.card W) ℓ := Finset.sum_le_sum fun i _ =>
      (spdDim_smul_le ..).trans ((spdDim_prod_linear_le _ _ _ (h i) _ _).trans
        (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (ha i))))
    _ = _ := by simp

theorem depth3_topFanIn_lower {s d : ℕ} (a : Fin s → ℕ) (ha : ∀ i, a i ≤ d)
    (w : Fin s → F) (L : (i : Fin s) → Fin (a i) → MvPolynomial W F)
    (h : ∀ i j, (L i j).totalDegree ≤ 1) (k ℓ : ℕ) :
    spdDim F W k ℓ (∑ i, w i • ∏ j, L i j) /
      (d.choose k * numMonomials (Fintype.card W) ℓ) ≤ s :=
  Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm s] using spdDim_depth3_le F W a ha w L h k ℓ)

end DepthThree

section Explicit

open MvPolynomial
variable (F : Type*) [Field F]

abbrev BlockVar (b : ℕ) := Fin b × Fin 8 × Bool

/-- A product of `b` disjoint inner products of width eight. -/
def blockQuad {b : ℕ} (i : Fin b) : MvPolynomial (BlockVar b) F :=
  ∑ a : Fin 8, X (i,a,false) * X (i,a,true)

def blockProduct (b : ℕ) : MvPolynomial (BlockVar b) F := ∏ i, blockQuad F i

private theorem derivative_block {b : ℕ} (i j : Fin b) (a : Fin 8) :
    pderiv (i,a,false) (blockQuad F j) = if j = i then X (i,a,true) else 0 := by
  classical
  simp only [blockQuad, map_sum, pderiv_mul, pderiv_X, Pi.single_apply]
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

private theorem partials_perm {W : Type*} {l m : List W} (hp : l.Perm m) (P : MvPolynomial W F) :
    partials F W l P = partials F W m P := by
  induction hp with
  | nil => rfl
  | cons a _ ih => exact congrArg (pderiv a) ih
  | swap a b l => exact pderiv_comm ..
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem block_derivatives {b : ℕ} (f : Fin b → Fin 8) (s : Finset (Fin b)) :
    ∃ l : List (BlockVar b), l.length = s.card ∧ partials F _ l (blockProduct F b) =
      ∏ i, if i ∈ s then X (i, f i, true) else blockQuad F i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp [partials, blockProduct]⟩
  | insert i s hi ih =>
    obtain ⟨l, hl, he⟩ := ih
    refine ⟨(i,f i,false) :: l, by simp [hl, hi], ?_⟩
    change pderiv (i,f i,false) (partials F _ l _) = _
    rw [he, derivative_prod]
    rw [Finset.sum_eq_single i]
    · simp only [hi, ↓reduceIte, derivative_block]
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin b =>
        if j ∈ insert i s then (X (j, f j, true) : MvPolynomial _ F) else blockQuad F j)
        (Finset.mem_univ i)]
      simp only [Finset.mem_insert_self, ↓reduceIte]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      simp [(Finset.mem_erase.mp hj).1]
    · intro j _ hji
      by_cases hj : j ∈ s <;> simp [hj, derivative_block, hji]
    · simp

private def blockExp {b : ℕ} (f : Fin b → Fin 8) : BlockVar b →₀ ℕ :=
  ∑ i, Finsupp.single (i, f i, true) 1

private theorem blockExp_injective (b : ℕ) : Function.Injective (@blockExp b) := by
  intro f g h
  funext i
  by_contra! hi
  have he := DFunLike.congr_fun h (i, f i, true)
  have hf (x : Fin b) : (x = i ∧ f x = f i) ↔ x = i := by grind
  have hg (x : Fin b) : ¬ (x = i ∧ g x = f i) := by grind
  simp [blockExp, Finsupp.single_apply, hf, hg] at he

/-- One independent monomial for each choice of a derivative in every block. -/
theorem blockProduct_spd_lower (b : ℕ) :
    8^b ≤ spdDim F (BlockVar b) b 0 (blockProduct F b) := by
  classical
  let W := BlockVar b
  let T := spdSpace F W b 0 (blockProduct F b)
  have hm (f : Fin b → Fin 8) : monomial (blockExp f) (1 : F) ∈ T := by
    obtain ⟨l, hl, he⟩ := block_derivatives F f Finset.univ
    have hl' : l.length = b := by simpa using hl
    let u : Sym W b := ⟨(l : Multiset W), by simpa using hl'⟩
    let m : Sym (Option W) 0 := ⟨0,rfl⟩
    have mem : shifted F W (u,m) (blockProduct F b) ∈ T := Submodule.subset_span ⟨(u,m), rfl⟩
    have hp : ((u : Multiset W).toList).Perm l :=
      Multiset.coe_eq_coe.mp (Multiset.coe_toList (l : Multiset W))
    change shiftMonomial F W m * partials F W _ _ ∈ T at mem
    have hone : shiftMonomial F W m = 1 := by change (Multiset.map _ (0 : Multiset (Option W))).prod = 1; simp
    rw [hone, one_mul, partials_perm F hp] at mem
    change partials F (BlockVar b) l _ ∈ T at mem
    rw [he] at mem
    simpa [blockExp, MvPolynomial.monomial_sum_one, MvPolynomial.X] using mem
  have hli := ((basisMonomials W F).linearIndependent.comp _ (blockExp_injective b))
  let v := fun f : Fin b → Fin 8 => (⟨monomial (blockExp f) 1, hm f⟩ : T)
  have hli' : LinearIndependent F v := LinearIndependent.of_comp T.subtype hli
  simpa [spdDim, T, W] using hli'.fintype_card_le_finrank

/-- Even over the Bitcoin prime field, formal product arity at most `2b`
requires at least `2^b` top summands in 16b variables. -/
theorem secp256k1_blockProduct_topFanIn {b s : ℕ}
    (a : Fin s → ℕ) (ha : ∀ i, a i ≤ 2*b) (w : Fin s → ZMod p)
    (L : (i : Fin s) → Fin (a i) → MvPolynomial (BlockVar b) (ZMod p))
    (h : ∀ i j, (L i j).totalDegree ≤ 1)
    (he : blockProduct (ZMod p) b = ∑ i, w i • ∏ j, L i j) : 2^b ≤ s := by
  have hl := blockProduct_spd_lower (ZMod p) b
  rw [he] at hl
  have hu := hl.trans (spdDim_depth3_le _ _ a ha w L h b 0)
  simp only [numMonomials, Nat.choose_zero_right, Nat.mul_one] at hu
  have hb := hu.trans (Nat.mul_le_mul_left s (Nat.choose_le_two_pow (2*b) b))
  rw [pow_mul] at hb
  have hh : 2^b * 4^b ≤ s * 4^b := by rwa [← mul_pow]
  exact Nat.le_of_mul_le_mul_right hh (by positivity)

end Explicit

section BoundedFactors

open MvPolynomial
variable (F W : Type*) [Field F]

private theorem shift_degree {B : ℕ} (m : Sym (Option W) B) :
    (shiftMonomial F W m).totalDegree ≤ B := by
  obtain ⟨s, rfl⟩ := m
  induction s using Multiset.induction with
  | empty => change ((Multiset.map _ (0 : Multiset (Option W))).prod : MvPolynomial W F).totalDegree ≤ 0; simp
  | cons a s ih =>
    change ((Multiset.map _ (a ::ₘ s)).prod : MvPolynomial W F).totalDegree ≤ _
    rw [Multiset.map_cons, Multiset.prod_cons]
    have ha : (a.elim 1 (X : W → MvPolynomial W F)).totalDegree ≤ 1 := by
      cases a <;> simp
    apply (totalDegree_mul ..).trans
    rw [Multiset.card_cons, Nat.add_comm _ 1]
    exact Nat.add_le_add ha ih

private theorem monomial_is_shift {B : ℕ} (e : W →₀ ℕ) (h : e.degree ≤ B) :
    ∃ m : Sym (Option W) B, shiftMonomial F W m = monomial e 1 := by
  classical
  have hc : e.toMultiset.card = e.degree := Finsupp.card_toMultiset e
  refine ⟨⟨(e.toMultiset.map some) + Multiset.replicate (B-e.degree) none, by simp [hc]; omega⟩, ?_⟩
  change ((e.toMultiset.map some + Multiset.replicate _ none).map _).prod = _
  simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Option.elim_none,
    Multiset.prod_replicate, one_pow, mul_one, Multiset.map_map]
  change (e.toMultiset.map (X : W → MvPolynomial W F)).prod = _
  clear h hc
  induction e using Finsupp.induction_linear with
  | zero => simp
  | add e f he hf =>
    rw [map_add, Multiset.map_add, Multiset.prod_add, he, hf, monomial_mul_monomial, one_mul]
  | single i n =>
    simp [Finsupp.toMultiset_single, Multiset.nsmul_singleton, X_pow_eq_monomial]

private theorem derivative_degree {B : ℕ} (P : MvPolynomial W F) (h : P.totalDegree ≤ B)
    (i : W) (hn : pderiv i P ≠ 0) : (pderiv i P).totalDegree + 1 ≤ B := by
  classical
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup _ ((pderiv i P).support_nonempty.mpr hn)
    (fun m => m.degree)
  have hcoeff := mem_support_iff.mp hm
  rw [coeff_pderiv] at hcoeff
  have hmem := mem_support_iff.mpr (left_ne_zero_of_mul hcoeff)
  have hdeg : (m + Finsupp.single i 1).degree ≤ B := (le_totalDegree hmem).trans h
  rw [map_add, Finsupp.degree_single] at hdeg
  change ((pderiv i P).support.sup fun m => m.degree) + 1 ≤ B
  rwa [he]

private def gateSpace {d : ℕ} (L : Fin d → MvPolynomial W F) (k B : ℕ) :=
  Submodule.span F (Set.range fun z : {s : Finset (Fin d) // s.card = k} × Sym (Option W) B =>
    shiftMonomial F W z.2 * residual F W L k z.1)

private theorem coeff_mul_mem {d k B : ℕ} (L : Fin d → MvPolynomial W F)
    (s : {s : Finset (Fin d) // s.card = k}) (Q : MvPolynomial W F) (hQ : Q.totalDegree ≤ B) :
    Q * residual F W L k s ∈ gateSpace F W L k B := by
  nth_rw 1 [Q.as_sum]
  rw [Finset.sum_mul]
  apply Submodule.sum_mem
  intro e he
  obtain ⟨m, hm⟩ := monomial_is_shift F W e ((le_totalDegree he).trans hQ)
  rw [show monomial e (Q.coeff e) = Q.coeff e • monomial e (1 : F) by simp [smul_monomial],
    smul_mul_assoc, ← hm]
  exact (gateSpace F W L k B).smul_mem _ (Submodule.subset_span ⟨(s,m),rfl⟩)

private theorem step_gateSpace {d r B t : ℕ} (L : Fin d → MvPolynomial W F)
    (h : ∀ i, (L i).totalDegree ≤ t) (hr : r < d) (v : W) {P : MvPolynomial W F}
    (hp : P ∈ gateSpace F W L r B) :
    pderiv v P ∈ gateSpace F W L (r+1) (B+(t-1)) := by
  classical
  induction hp using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
  | smul a x _ hx => simpa using Submodule.smul_mem _ a hx
  | mem x hx =>
    obtain ⟨⟨⟨s, hs⟩, m⟩, rfl⟩ := hx
    let Q := shiftMonomial F W m
    change pderiv v (Q * ∏ i ∈ sᶜ, L i) ∈ _
    rw [pderiv_mul, derivative_prod, Finset.mul_sum]
    apply Submodule.add_mem
    · by_cases hz : pderiv v Q = 0
      · simp [hz]
      have hd := derivative_degree F W Q (shift_degree F W m) v hz
      have hne : sᶜ.Nonempty := by
        rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin, hs]
        omega
      obtain ⟨j,hj⟩ := hne
      have hj' := Finset.mem_compl.mp hj
      rw [← Finset.mul_prod_erase sᶜ L hj, ← mul_assoc]
      simpa only [residual, Finset.compl_insert] using coeff_mul_mem F W L
        (⟨insert j s, by simp [hs, hj']⟩ : {s : Finset (Fin d) // s.card = r+1})
        (pderiv v Q * L j) ((totalDegree_mul ..).trans (by have := h j; omega) :
          (pderiv v Q * L j).totalDegree ≤ B + (t-1))
    · apply Submodule.sum_mem
      intro j hj
      by_cases hz : pderiv v (L j) = 0
      · simp [hz]
      have hd := derivative_degree F W _ (h j) v hz
      have hQ := shift_degree F W m
      have hj' := Finset.mem_compl.mp hj
      rw [← mul_assoc]
      simpa only [residual, Finset.compl_insert] using coeff_mul_mem F W L
        (⟨insert j s, by simp [hs, hj']⟩ : {s : Finset (Fin d) // s.card = r+1})
        (Q * pderiv v (L j)) ((totalDegree_mul ..).trans (Nat.add_le_add hQ (by omega)) :
          (Q * pderiv v (L j)).totalDegree ≤ B + (t-1))

private theorem partials_prod_bounded_mem {d t : ℕ} (L : Fin d → MvPolynomial W F)
    (h : ∀ i, (L i).totalDegree ≤ t) (l : List W) (hk : l.length ≤ d) :
    partials F W l (∏ i, L i) ∈ gateSpace F W L l.length (l.length*(t-1)) := by
  induction l with
  | nil =>
    simpa [partials, residual] using coeff_mul_mem F W L (⟨∅, rfl⟩ : {s // Finset.card (α := Fin d) s = 0})
      1 (B := 0) (by simp)
  | cons i l ih =>
    simpa [partials, Nat.succ_mul] using step_gateSpace F W L h
      (by simpa using hk : l.length < d) i (ih (by simp at hk; omega))

variable [Fintype W]

/-- For nonlinear factors the deletion argument needs at least k slots.
Shorter products may be padded with factors equal to one. -/
theorem spdDim_prod_bounded_le {d t : ℕ} (L : Fin d → MvPolynomial W F)
    (h : ∀ i, (L i).totalDegree ≤ t) (k ℓ : ℕ) (hk : k ≤ d) :
    spdDim F W k ℓ (∏ i, L i) ≤ d.choose k * numMonomials (Fintype.card W) (ℓ + k*(t-1)) := by
  classical
  let B := ℓ + k*(t-1)
  have : Module.Finite F (gateSpace F W L k B) := Module.Finite.span_of_finite _ (Set.finite_range _)
  apply (Submodule.finrank_mono (t := gateSpace F W L k B) (Submodule.span_le.mpr ?_)).trans
    ((finrank_range_le_card (R := F) _).trans_eq ?_)
  · rintro _ ⟨⟨u,m⟩,rfl⟩
    have hlen : (u : Multiset W).toList.length = k := (Multiset.length_toList _).trans u.property
    have hm := partials_prod_bounded_mem F W L h (u : Multiset W).toList (hlen.trans_le hk)
    rw [hlen] at hm
    change shiftMonomial F W m * _ ∈ _
    generalize partials F W (u : Multiset W).toList (∏ i, L i) = x at hm ⊢
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨s,n⟩,rfl⟩ := hx
      rw [← mul_assoc]
      exact coeff_mul_mem F W L s _ ((totalDegree_mul ..).trans
        (Nat.add_le_add (shift_degree F W m) (shift_degree F W n)))
    | zero => simp
    | add x y _ _ hx hy => simpa [mul_add] using Submodule.add_mem _ hx hy
    | smul a x _ hx => simpa [mul_smul_comm] using Submodule.smul_mem _ a hx
  · simp [B, Sym.card_sym_eq_choose, Fintype.card_finset_len, numMonomials]

theorem spdDim_depth4_le {s d t : ℕ} (w : Fin s → F) (L : Fin s → Fin d → MvPolynomial W F)
    (h : ∀ i j, (L i j).totalDegree ≤ t) (k ℓ : ℕ) (hk : k ≤ d) :
    spdDim F W k ℓ (∑ i, w i • ∏ j, L i j) ≤
      s * (d.choose k * numMonomials (Fintype.card W) (ℓ + k*(t-1))) := by
  apply (spdDim_sum_le ..).trans
  calc
    _ ≤ ∑ _ : Fin s, d.choose k * numMonomials (Fintype.card W) (ℓ + k*(t-1)) :=
      Finset.sum_le_sum fun i _ => (spdDim_smul_le ..).trans (spdDim_prod_bounded_le _ _ _ (h i) _ _ hk)
    _ = _ := by simp

/-- Padding with units gives a ceiling for all orders, including orders
above the original fan-in where a nonlinear factor can be hit twice. -/
theorem spdDim_depth4_arity_le {s d t : ℕ} (a : Fin s → ℕ) (ha : ∀ i, a i ≤ d)
    (w : Fin s → F) (L : (i : Fin s) → Fin (a i) → MvPolynomial W F)
    (h : ∀ i j, (L i j).totalDegree ≤ t) (k ℓ : ℕ) :
    spdDim F W k ℓ (∑ i, w i • ∏ j, L i j) ≤
      s * ((max d k).choose k * numMonomials (Fintype.card W) (ℓ+k*(t-1))) := by
  apply (spdDim_sum_le ..).trans
  apply le_trans (Finset.sum_le_sum (g := fun _ : Fin s =>
    (max d k).choose k * numMonomials (Fintype.card W) (ℓ+k*(t-1))) ?_) (by simp)
  intro i _
  apply (spdDim_smul_le ..).trans
  let n := max d k - a i
  have he : a i + n = max d k := by dsimp [n]; have := ha i; omega
  let padded : Fin (a i+n) → MvPolynomial W F := Fin.addCases (L i) (fun _ => 1)
  have hp (j) : (padded j).totalDegree ≤ t := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [padded] using h i j
    · simp [padded]
  have hb := spdDim_prod_bounded_le F W padded hp k ℓ (he ▸ le_max_right d k)
  rw [Fin.prod_univ_add] at hb
  simpa [padded, he] using hb

end BoundedFactors

section CubicBlocks

open MvPolynomial

abbrev Selector (b : ℕ) := Option (Fin b × Fin 256 × Fin 256)
abbrev CubicVar (b : ℕ) := Selector b ⊕ (Fin b × Fin 256 × Bool)

def address {b : ℕ} (i : Fin b) (a : Fin 256 × Fin 256) : CubicVar b :=
  .inl (some (i,a))
def marker {b : ℕ} (i : Fin b) (a : Fin 256) (side : Bool) : CubicVar b :=
  .inr (i,a,side)

variable (F : Type*) [Field F]

def cubicBlock {b : ℕ} (i : Fin b) : MvPolynomial (CubicVar b) F :=
  ∑ a : Fin 256 × Fin 256,
    X (address i a) * (X (marker i a.1 false) * X (marker i a.2 true))

def cubicProduct (b : ℕ) := ∏ i : Fin b, cubicBlock F i

private def selected {b : ℕ} (f : Fin b → Fin 256 × Fin 256) (i : Fin b) :
    MvPolynomial (CubicVar b) F := X (marker i (f i).1 false) * X (marker i (f i).2 true)

private theorem cubic_deriv {b : ℕ} (i j : Fin b) (f : Fin b → Fin 256 × Fin 256) :
    pderiv (address i (f i)) (cubicBlock F j) = if j = i then selected F f i else 0 := by
  classical
  simp only [cubicBlock, map_sum, pderiv_mul, address, marker, pderiv_X, Pi.single_apply]
  by_cases h : j = i
  · subst j
    simp [selected, marker]
  · simp [h]

private theorem cubic_select {b : ℕ} (f : Fin b → Fin 256 × Fin 256) (s : Finset (Fin b)) :
    ∃ l : List (CubicVar b), l.length = s.card ∧ partials F _ l (cubicProduct F b) =
      ∏ i, if i ∈ s then selected F f i else cubicBlock F i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp [partials, cubicProduct]⟩
  | insert i s hi ih =>
    obtain ⟨l, hl, he⟩ := ih
    refine ⟨address i (f i) :: l, by simp [hl, hi], ?_⟩
    change pderiv _ (partials F _ l _) = _
    rw [he, derivative_prod, Finset.sum_eq_single i]
    · simp only [hi, ↓reduceIte, cubic_deriv]
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin b =>
        if j ∈ insert i s then selected F f j else cubicBlock F j) (Finset.mem_univ i)]
      simp only [Finset.mem_insert_self, ↓reduceIte]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      simp [(Finset.mem_erase.mp hj).1]
    · intro j _ hji
      by_cases hj : j ∈ s
      · simp [hj, selected, marker, address]
      · simp [hj, cubic_deriv, hji]
    · simp

private def markerExp {b : ℕ} (f : Fin b → Fin 256 × Fin 256) : CubicVar b →₀ ℕ :=
  ∑ i, (Finsupp.single (marker i (f i).1 false) 1 + Finsupp.single (marker i (f i).2 true) 1)

private def shiftExp {b ℓ : ℕ} (u : Sym (Selector b) ℓ) : CubicVar b →₀ ℕ :=
  Finsupp.sumElim (Sym.equivNatSum _ _ u).val 0

private def cubicExp {b ℓ : ℕ} (z : (Fin b → Fin 256 × Fin 256) × Sym (Selector b) ℓ) :=
  shiftExp z.2 + markerExp z.1

private theorem cubicExp_injective (b ℓ : ℕ) : Function.Injective (@cubicExp b ℓ) := by
  classical
  rintro ⟨f,u⟩ ⟨g,v⟩ huv
  apply Prod.ext
  · funext i
    apply Prod.ext
    · by_contra! hn
      have he := DFunLike.congr_fun huv (marker i (f i).1 false)
      have hf (x : Fin b) : (x = i ∧ (f x).1 = (f i).1) ↔ x = i := by grind
      have hg (x : Fin b) : ¬ (x = i ∧ (g x).1 = (f i).1) := by grind
      simp [cubicExp, markerExp, shiftExp, marker, Finsupp.single_apply, hf, hg] at he
    · by_contra! hn
      have he := DFunLike.congr_fun huv (marker i (f i).2 true)
      have hf (x : Fin b) : (x = i ∧ (f x).2 = (f i).2) ↔ x = i := by grind
      have hg (x : Fin b) : ¬ (x = i ∧ (g x).2 = (f i).2) := by grind
      simp [cubicExp, markerExp, shiftExp, marker, Finsupp.single_apply, hf, hg] at he
  · apply (Sym.equivNatSum _ _).injective
    apply Subtype.ext
    ext x
    have he := DFunLike.congr_fun huv (.inl x)
    simpa [cubicExp, markerExp, shiftExp, marker, Finsupp.sumElim_inl, Finsupp.single_apply] using he

/-- Derivatives select independent pairs of markers. Shifts use the disjoint
selector variables, preserving independence for every shift degree. -/
theorem cubicProduct_spd_lower (b ℓ : ℕ) :
    65536^b * numMonomials (65536*b) ℓ ≤ spdDim F (CubicVar b) b ℓ (cubicProduct F b) := by
  classical
  let T := spdSpace F (CubicVar b) b ℓ (cubicProduct F b)
  have hm (z : (Fin b → Fin 256 × Fin 256) × Sym (Selector b) ℓ) : monomial (cubicExp z) (1 : F) ∈ T := by
    obtain ⟨l, hl, he⟩ := cubic_select F z.1 Finset.univ
    let u : Sym (CubicVar b) b := ⟨(l : Multiset _), by simpa using hl⟩
    have hd : (shiftExp z.2).degree ≤ ℓ := by
      rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
      simp only [shiftExp, Finsupp.sumElim_inr, Finsupp.zero_apply, Finset.sum_const_zero,
        add_zero, Finsupp.sumElim_inl, ← Finsupp.degree_eq_sum]
      exact (Sym.equivNatSum _ _ z.2).property.le
    obtain ⟨m,hm⟩ := monomial_is_shift F _ _ hd
    have mem : shifted F _ (u,m) (cubicProduct F b) ∈ T := Submodule.subset_span ⟨(u,m),rfl⟩
    change shiftMonomial F _ m * partials F _ _ _ ∈ T at mem
    have hp : ((u : Multiset _).toList).Perm l := Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
    rw [hm, partials_perm F hp, he] at mem
    simp only [Finset.mem_univ, ↓reduceIte] at mem
    have hmarker : monomial (markerExp z.1) 1 = ∏ i, selected F z.1 i := by
      simp only [markerExp, monomial_sum_one, selected, X, monomial_mul_monomial, one_mul]
    rw [← hmarker, monomial_mul_monomial, one_mul] at mem
    exact mem
  let v := fun z => (⟨monomial (cubicExp z) (1 : F), hm z⟩ : T)
  have li : LinearIndependent F v := LinearIndependent.of_comp T.subtype
    ((basisMonomials _ F).linearIndependent.comp _ (cubicExp_injective b ℓ))
  have hh := li.fintype_card_le_finrank
  simpa [Selector, T, spdDim, Fintype.card_prod, Sym.card_sym_eq_choose, numMonomials,
    Nat.add_right_comm, Nat.mul_comm, Nat.mul_assoc] using hh

end CubicBlocks

private theorem extra_variable_cost (b r : ℕ) :
    numMonomials (65536*b+r) (256*b) * 256^r ≤ numMonomials (65536*b) (256*b) * 257^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    let n := 65536*b+r
    let ℓ := 256*b
    have eq := Nat.choose_mul_succ_eq (n+ℓ) ℓ
    rw [show n + ℓ + 1 - ℓ = n+1 by omega, show n+ℓ+1 = n+1+ℓ by omega] at eq
    have hstep : numMonomials (n+1) ℓ * 256 ≤ numMonomials n ℓ * 257 := by
      apply Nat.le_of_mul_le_mul_right (c := n+1) _ (by omega)
      unfold numMonomials
      calc
        _ = (n+1+ℓ).choose ℓ * (n+1) * 256 := by ring
        _ = (n+ℓ).choose ℓ * ((n+ℓ+1)*256) := by rw [← eq]; ring
        _ ≤ (n+ℓ).choose ℓ * (257*(n+1)) := Nat.mul_le_mul_left _ (by dsimp [n,ℓ]; omega)
        _ = _ := by ring
    change numMonomials (n+1) ℓ * 256^(r+1) ≤ numMonomials (65536*b) ℓ * 257^(r+1)
    calc
      _ = (numMonomials (n+1) ℓ * 256) * 256^r := by ring
      _ ≤ (numMonomials n ℓ * 257) * 256^r := Nat.mul_le_mul_right _ hstep
      _ = numMonomials n ℓ * 256^r * 257 := by ring
      _ ≤ _ := by rw [pow_succ, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ ih

private theorem extra_degree_cost (b j : ℕ) :
    numMonomials (66049*b) (256*b+j) ≤ numMonomials (66049*b) (256*b) * 260^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    let n := 66049*b
    let l := 256*b+j
    have eq := Nat.add_one_mul_choose_eq (n+l) l
    have hstep : numMonomials n (l+1) ≤ numMonomials n l * 260 := by
      apply Nat.le_of_mul_le_mul_right (c := l+1) _ (by omega)
      unfold numMonomials
      rw [← Nat.add_assoc, ← eq, Nat.mul_comm (n+l+1), Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by dsimp [n,l]; omega)
    apply hstep.trans
    rw [pow_succ, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ih

set_option exponentiation.threshold 1024 in
private theorem variable_ratio : 257^513 ≤ 9*256^513 := by norm_num

/-- Width-256 selector blocks have degree three. A sum of products of at most
3b quadratic factors needs exponentially many summands. Shorter products can
be padded by constant ones. The family uses 66048b+1 variables. -/
theorem secp256k1_cubicProduct_depth4_topFanIn (b s : ℕ) (a : Fin s → ℕ) (ha : ∀ i, a i ≤ 3*b)
    (w : Fin s → ZMod p) (L : (i : Fin s) → Fin (a i) → MvPolynomial (CubicVar b) (ZMod p))
    (h : ∀ i j, (L i j).totalDegree ≤ 2)
    (he : cubicProduct (ZMod p) b = ∑ i, w i • ∏ j, L i j) : 2^b ≤ s := by
  have hlo := cubicProduct_spd_lower (ZMod p) b (256*b)
  rw [he] at hlo
  have hmain := hlo.trans (spdDim_depth4_arity_le _ _ a ha w L h b (256*b))
  rw [max_eq_left (by omega : b ≤ 3*b)] at hmain
  have hn : Fintype.card (CubicVar b) = 66048*b+1 := by
    simp [CubicVar, Selector, Fintype.card_prod, Fintype.card_sum]; ring
  rw [hn] at hmain
  cases Nat.eq_zero_or_pos b with
  | inl hb => simpa [hb, numMonomials] using hmain
  | inr hb =>
    let A := numMonomials (65536*b) (256*b)
    have hm := extra_variable_cost b (513*b)
    have hpow : 257^(513*b) ≤ 9^b * 256^(513*b) := by
      rw [pow_mul, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left variable_ratio _
    have hvc : numMonomials (66049*b) (256*b) ≤ A * 9^b := by
      apply Nat.le_of_mul_le_mul_right (c := 256^(513*b)) _ (by positivity)
      rw [show 66049*b = 65536*b + 513*b by omega, Nat.mul_assoc]
      exact hm.trans (Nat.mul_le_mul_left _ hpow)
    have hdc := extra_degree_cost b b
    have hn' : numMonomials (66048*b+1) (256*b+b) ≤ numMonomials (66049*b) (256*b+b) :=
      Nat.choose_le_choose _ (by omega)
    simp only [Nat.reduceSub, Nat.mul_one] at hmain
    have htop := hmain.trans (Nat.mul_le_mul_left s (Nat.mul_le_mul
      (Nat.choose_le_two_pow (3*b) b) (hn'.trans (hdc.trans (Nat.mul_le_mul_right _ hvc)))))
    change 65536^b * A ≤ _ at htop
    rw [pow_mul] at htop
    have hfinal : 65536^b * A ≤ (s * (8*9*260)^b) * A := htop.trans_eq (by simp only [mul_pow]; ring)
    have hA : 0 < A := Nat.choose_pos (by omega : 256*b ≤ 65536*b+256*b)
    have hh := Nat.le_of_mul_le_mul_right hfinal hA
    apply Nat.le_of_mul_le_mul_right (c := (8*9*260)^b) _ (by positivity)
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left (by decide : 2*(8*9*260) ≤ 65536) b).trans hh

/-- The order-two derivative of a single quadratic factor survives in the
Bitcoin prime field, whereas `Nat.choose 1 2 = 0`. -/
theorem secp256k1_quadratic_spd_pos :
    0 < spdDim (ZMod p) Unit 2 0 ((MvPolynomial.X ())^2) := by
  let F := ZMod p
  let P := (MvPolynomial.X () : MvPolynomial Unit F)^2
  let u : Sym Unit 2 := ⟨([(),()] : List Unit),rfl⟩
  let m : Sym (Option Unit) 0 := ⟨0,rfl⟩
  have hm : shifted F Unit (u,m) P ∈ spdSpace F Unit 2 0 P := Submodule.subset_span ⟨(u,m),rfl⟩
  have hp : ((u : Multiset Unit).toList).Perm [(),()] := Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
  have hone : shiftMonomial F Unit m = 1 := by
    change (Multiset.map _ (0 : Multiset (Option Unit))).prod = 1
    simp
  change shiftMonomial F Unit m * partials F Unit _ P ∈ _ at hm
  rw [hone, one_mul, partials_perm F hp] at hm
  have hd : partials F Unit [(),()] P = 1 + 1 := by simp [partials, P, pow_two]
  rw [hd] at hm
  apply Submodule.one_le_finrank_iff.mpr
  intro h
  change spdSpace F Unit 2 0 P = ⊥ at h
  change (1 + 1 : MvPolynomial Unit F) ∈ spdSpace F Unit 2 0 P at hm
  rw [h, Submodule.mem_bot] at hm
  have he := congrArg MvPolynomial.constantCoeff hm
  rw [map_add, map_one, map_zero, one_add_one_eq_two] at he
  have htwo : (2 : ZMod p) = 0 := he
  exact (by decide : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp htwo))

end
end RhoFloor.Depth5ArithFloor
