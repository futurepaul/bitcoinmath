import RhoFloor.Frontier.Track40Core
import RhoFloor.Frontier.Track40DivAlg

/-!
# Track 40: Exact Unrestricted Binary Multiplicative Complexity (`MC`) —
`CycMul₅`, `CycMul₃`, `GF(16)`, Division Algebras, Non-Bilinear Bent Tightness,
`2^k` Cyclic–Truncated Equivalence, and `det₃` Trace Slices

This top-level module imports the two verified Track 40 foundations:
- `RhoFloor.Frontier.Track40Core`: Polar-rank Weyl-squaring, full depth-1 `qMC` equivalence,
  `B₂ → MCCircuit` translation, Fourier-collapse laws, backward-expansion DP, 150-topology
  `h = 4` classification, and `bent8_mc_ge_d_add_4` / `bent8_slack4_rigidity`.
- `RhoFloor.Frontier.Track40DivAlg`: Pure-algebraic Klein-quadric dichotomy on `{pf₄ = 0}`,
  15-line rank-1 `H₈` contradiction, analytic `Type I × Type I` Plane Lemma + 3-plane kill,
  universal `MC(IsDivAlg4) ≥ 9` (`B2.nlCount ≥ 9`), exact `MC(GF(16)) = 9` for every
  irreducible quartic modulus over `𝔽₂`, and the non-bilinear 8-AND bent sharpness witness
  `nonbilin_bent4` with zero common 4D Lagrangians.

Here we establish:
1. **Linear-change-of-coordinates invariance (`mc_linCompose_le`, `qmc_linCompose_le`):**
   arbitrary input/output `𝔽₂`-linear maps preserve `MCCircuit.mcSize` and `HasDepth1QMC`.
2. **Exact Direct-Sum `AND` Splitting (`mc_and_directSum_ge`, `mc_and_directSum_le`,
   `b2_nl_and_directSum_ge`, `qmc_and_directSum_le`):**
   `MC((z₀ · z₁) ⊕ g) = 1 + MC(g)` unconditionally for arbitrary-depth circuits and full `B₂` circuits.
3. **General Odd-`n` CRT Splitting (`mc_cycMul_odd_ge`, `mc_cycMul_odd_le`, `qmc_cycMul_odd_le`):**
   `𝔽₂[x]/(x^{2k+1} - 1) ≅ 𝔽₂ × 𝔽₂[x]/(1 + x + ⋯ + x^{2k})` for every `k : ℕ`.
4. **Exact Unrestricted `MC(CycMul₅) = qMC(CycMul₅) = B2.nlCount(CycMul₅) = 10`**
   (`mc_cycMul5_ge_10`, `b2_nl_cycMul5_ge_10`, `not_qmc_cycMul5_9`, `mc_cycMul5_le_10`, `b2_nl_cycMul5_le_10`)
   and **Exact `MC(GF(4)) = qMC(GF(4)) = B2.nlCount(GF(4)) = 3`**,
   **`MC(CycMul₃) = qMC(CycMul₃) = B2.nlCount(CycMul₃) = 4`**
   (`mc_gf4_ge_3`, `mc_gf4_le_3`, `b2_nl_gf4_ge_3`, `b2_nl_gf4_le_3`,
    `mc_cycMul3_ge_4`, `b2_nl_cycMul3_ge_4`, `mc_cycMul3_le_4`, `b2_nl_cycMul3_le_4`).
5. **General `2^k` Cyclic–Truncated Ring Isomorphism (`mc_cycMul_pow2_iff_truncMul`,
   `qmc_cycMul_pow2_iff_truncMul`):**
   via the involutive binomial/Pascal matrix `P_{i,j} = C(j, i) mod 2` (`x ↦ y + 1`),
   `CycMul_{2^k}` and `TruncMul_{2^k}` have identical exact `MC` and `qMC` for ALL `k : ℕ`.
6. **Explicit 7-AND Circuits for Both Trace Hyperplanes of `det₃`**
   (`mc_det3_rk3_tr1_le_7`, `mc_det3_tr0_le_7`), matching the Track 15 upper bound on `tr = 0`
   and closing the affine `tr = 1` hyperplane to `MC ≤ 7`.
-/

namespace RhoFloor.Frontier.Track40

open RhoFloor.Frontier.Track40Core
open RhoFloor.Frontier.Track40DivAlg

/-! ## Section 7A: Linear-Map Invariance for `MCCircuit` and `HasDepth1QMC` -/

/-- Pull back an affine form on `n + g` wires along an input linear map `M : Fin n × Fin n' → 𝔽₂`
while keeping all `g` gate wires fixed. -/
def mcAffineSubstLin {n n' g : ℕ} (M : Matrix (Fin n) (Fin n') (ZMod 2))
    (a : MCAffine (n + g)) : MCAffine (n' + g) where
  const := a.const
  mask := fun k =>
    if h : k.val < n' then
      ∑ i : Fin n, a.mask (Fin.castAdd g i) * M i ⟨k.val, h⟩
    else
      a.mask (Fin.natAdd n ⟨k.val - n', by have := k.isLt; omega⟩)

lemma fin_sum_add_split {α : Type*} [AddCommMonoid α] (n g : ℕ) (f : Fin (n + g) → α) :
    (∑ k : Fin (n + g), f k) =
    (∑ i : Fin n, f (Fin.castAdd g i)) + (∑ u : Fin g, f (Fin.natAdd n u)) := by
  have h := Fin.sum_univ_add (a := n) (b := g) f
  exact h

lemma eval_mcAffineSubstLin {n n' g : ℕ} (M : Matrix (Fin n) (Fin n') (ZMod 2))
    (a : MCAffine (n + g)) (x' : Vec n') (gw : Fin g → ZMod 2) :
    (mcAffineSubstLin M a).eval (Fin.append x' gw) = a.eval (Fin.append (M.mulVec x') gw) := by
  unfold MCAffine.eval
  rw [fin_sum_add_split n' g, fin_sum_add_split n g]
  congr 1
  have h1 : (∑ i' : Fin n', (mcAffineSubstLin M a).mask (Fin.castAdd g i') * Fin.append x' gw (Fin.castAdd g i')) =
      ∑ i : Fin n, a.mask (Fin.castAdd g i) * Fin.append (M.mulVec x') gw (Fin.castAdd g i) := by
    simp only [Fin.append_left, mcAffineSubstLin, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte,
      Matrix.mulVec, dotProduct]
    calc ∑ i' : Fin n', (∑ i : Fin n, a.mask (Fin.castAdd g i) * M i i') * x' i'
        = ∑ i' : Fin n', ∑ i : Fin n, a.mask (Fin.castAdd g i) * (M i i' * x' i') :=
            Finset.sum_congr rfl fun i' _ => by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      _ = ∑ i : Fin n, ∑ i' : Fin n', a.mask (Fin.castAdd g i) * (M i i' * x' i') := Finset.sum_comm
      _ = ∑ i : Fin n, a.mask (Fin.castAdd g i) * ∑ i' : Fin n', M i i' * x' i' :=
            Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have h2 : (∑ u : Fin g, (mcAffineSubstLin M a).mask (Fin.natAdd n' u) * Fin.append x' gw (Fin.natAdd n' u)) =
      ∑ u : Fin g, a.mask (Fin.natAdd n u) * Fin.append (M.mulVec x') gw (Fin.natAdd n u) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    have hnot : ¬ (Fin.natAdd n' u).val < n' := by simp [Fin.natAdd]
    have hsub : (⟨(Fin.natAdd n' u).val - n', by have := (Fin.natAdd n' u).isLt; omega⟩ : Fin g) = u := by
      ext; simp [Fin.natAdd]
    simp only [Fin.append_right, mcAffineSubstLin, hnot, ↓reduceDIte, hsub]
  rw [h1, h2]

/-- Substitute an input linear map `M` into an entire `MCProgram`. -/
def mcProgramSubstLin {n n' : ℕ} (M : Matrix (Fin n) (Fin n') (ZMod 2)) :
    ∀ {g : ℕ}, MCProgram n g → MCProgram n' g
  | 0, .empty => .empty
  | _ + 1, .gate prev line =>
      .gate (mcProgramSubstLin M prev) { lhs := mcAffineSubstLin M line.lhs, rhs := mcAffineSubstLin M line.rhs }

/-- Helper: appending a single element to `Fin.append x gw` equals `Fin.append x (Fin.snoc gw v)`. -/
private lemma fin_snoc_append {n g : ℕ} (x : Fin n → ZMod 2) (gw : Fin g → ZMod 2) (v : ZMod 2) :
    Fin.snoc (α := fun _ => ZMod 2) (Fin.append x gw) v = Fin.append x (Fin.snoc gw v) := by
  ext k
  by_cases hlast : k.val = n + g
  · have hk1 : k = Fin.last (n + g) := Fin.ext hlast
    have hk2 : k = Fin.natAdd n (Fin.last g) := Fin.ext (by simp [Fin.natAdd, Fin.last, hlast])
    rw [hk1, Fin.snoc_last]
    have h2 : Fin.last (n + g) = Fin.natAdd n (Fin.last g) :=
      Fin.ext (by simp [Fin.natAdd, Fin.last])
    rw [h2, Fin.append_right, Fin.snoc_last]
  · have hlt : k.val < n + g := by have := k.isLt; omega
    let i : Fin (n + g) := ⟨k.val, hlt⟩
    have hk : k = i.castSucc := Fin.ext rfl
    rw [hk, Fin.snoc_castSucc]
    by_cases hi : i.val < n
    · have hi2 : i.castSucc = Fin.castAdd (g + 1) ⟨i.val, hi⟩ := Fin.ext rfl
      have hi1 : i = Fin.castAdd g ⟨i.val, hi⟩ := Fin.ext rfl
      rw [hi2, Fin.append_left]
      conv_lhs => rw [hi1]
      rw [Fin.append_left]
    · have hi2 : i.castSucc = Fin.natAdd n (⟨i.val - n, by omega⟩ : Fin g).castSucc :=
        Fin.ext (by simp [Fin.natAdd]; omega)
      have hi1 : i = Fin.natAdd n ⟨i.val - n, by omega⟩ :=
        Fin.ext (by simp [Fin.natAdd]; omega)
      rw [hi2, Fin.append_right, Fin.snoc_castSucc]
      conv_lhs => rw [hi1]
      rw [Fin.append_right]

lemma allWires_mcProgramSubstLin {n n' : ℕ} (M : Matrix (Fin n) (Fin n') (ZMod 2)) :
    ∀ {g : ℕ} (P : MCProgram n g) (x' : Vec n'),
      ∃ gw : Fin g → ZMod 2,
        P.allWires (M.mulVec x') = Fin.append (M.mulVec x') gw ∧
        (mcProgramSubstLin M P).allWires x' = Fin.append x' gw
  | 0, .empty, x' =>
      ⟨Fin.elim0,
        (by ext k; have hk : k = Fin.castAdd 0 ⟨k.val, k.isLt⟩ := Fin.ext rfl; rw [hk, Fin.append_left]; rfl),
        (by ext k; have hk : k = Fin.castAdd 0 ⟨k.val, k.isLt⟩ := Fin.ext rfl; rw [hk, Fin.append_left]; rfl)⟩
  | g + 1, .gate prev line, x' => by
      rcases allWires_mcProgramSubstLin M prev x' with ⟨gw, hp1, hp2⟩
      have hlhs : (mcAffineSubstLin M line.lhs).eval ((mcProgramSubstLin M prev).allWires x') =
          line.lhs.eval (prev.allWires (M.mulVec x')) := by
        rw [hp1, hp2, eval_mcAffineSubstLin]
      have hrhs : (mcAffineSubstLin M line.rhs).eval ((mcProgramSubstLin M prev).allWires x') =
          line.rhs.eval (prev.allWires (M.mulVec x')) := by
        rw [hp1, hp2, eval_mcAffineSubstLin]
      let gval := line.lhs.eval (prev.allWires (M.mulVec x')) * line.rhs.eval (prev.allWires (M.mulVec x'))
      refine ⟨Fin.snoc gw gval, ?_, ?_⟩
      · change Fin.snoc (prev.allWires (M.mulVec x')) gval = Fin.append (M.mulVec x') (Fin.snoc gw gval)
        rw [hp1]
        exact fin_snoc_append (M.mulVec x') gw gval
      · change Fin.snoc ((mcProgramSubstLin M prev).allWires x')
            ((mcAffineSubstLin M line.lhs).eval ((mcProgramSubstLin M prev).allWires x') *
             (mcAffineSubstLin M line.rhs).eval ((mcProgramSubstLin M prev).allWires x')) =
          Fin.append x' (Fin.snoc gw gval)
        rw [hlhs, hrhs, hp2]
        exact fin_snoc_append x' gw gval

lemma isDepth1_mcProgramSubstLin {n n' : ℕ} (M : Matrix (Fin n) (Fin n') (ZMod 2)) :
    ∀ {g : ℕ} {P : MCProgram n g}, IsDepth1Program P → IsDepth1Program (mcProgramSubstLin M P)
  | 0, .empty, _ => trivial
  | _ + 1, .gate prev line, h => by
      rcases h with ⟨hprev, hline⟩
      refine ⟨isDepth1_mcProgramSubstLin M hprev, fun u => ?_⟩
      have hnot : ¬ (Fin.natAdd n' u).val < n' := by simp [Fin.natAdd]
      have hsub : (⟨(Fin.natAdd n' u).val - n', by have := (Fin.natAdd n' u).isLt; omega⟩ : Fin _) = u := by
        ext; simp [Fin.natAdd]
      simp only [mcAffineSubstLin, hnot, ↓reduceDIte, hsub]
      exact hline u

/-- Linear combination of `m` affine forms with coefficient mask `c : Fin m → ZMod 2`. -/
def mcAffineLinComb {k m : ℕ} (c : Fin m → ZMod 2) (a : Fin m → MCAffine k) : MCAffine k where
  const := ∑ j : Fin m, c j * (a j).const
  mask := fun i => ∑ j : Fin m, c j * (a j).mask i

lemma eval_mcAffineLinComb {k m : ℕ} (c : Fin m → ZMod 2) (a : Fin m → MCAffine k)
    (v : Fin k → ZMod 2) :
    (mcAffineLinComb c a).eval v = ∑ j : Fin m, c j * (a j).eval v := by
  unfold MCAffine.eval mcAffineLinComb
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  calc ∑ i : Fin k, (∑ j : Fin m, c j * (a j).mask i) * v i
      = ∑ i : Fin k, ∑ j : Fin m, c j * ((a j).mask i * v i) :=
          Finset.sum_congr rfl fun i _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    _ = ∑ j : Fin m, ∑ i : Fin k, c j * ((a j).mask i * v i) := Finset.sum_comm
    _ = ∑ j : Fin m, c j * ∑ i : Fin k, (a j).mask i * v i :=
          Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

/-- Compose a Boolean map `F : Fin m → BFun n` with an input linear map `M` and output linear map `O`. -/
def linCompose {n n' m m' : ℕ} (M : Matrix (Fin n) (Fin n') (ZMod 2))
    (O : Matrix (Fin m') (Fin m) (ZMod 2)) (F : Fin m → BFun n) : Fin m' → BFun n' :=
  fun j' x' => ∑ j : Fin m, O j' j * F j (M.mulVec x')

/-- **Linear-Map Monotonicity for Arbitrary-Depth `MCCircuit`:**
Applying any input linear map `M` and output linear map `O` never increases `mcSize`. -/
theorem mc_linCompose_le {n n' m m' : ℕ} (M : Matrix (Fin n) (Fin n') (ZMod 2))
    (O : Matrix (Fin m') (Fin m) (ZMod 2)) {F : Fin m → BFun n}
    (C : MCCircuit n m) (hC : C.computes F) :
    ∃ C' : MCCircuit n' m', C'.mcSize = C.mcSize ∧ C'.computes (linCompose M O F) := by
  refine ⟨⟨C.mcSize, mcProgramSubstLin M C.program,
    fun j' => mcAffineLinComb (O j') (fun j => mcAffineSubstLin M (C.outputs j))⟩, rfl, fun x' j' => ?_⟩
  rcases allWires_mcProgramSubstLin M C.program x' with ⟨gw, hp1, hp2⟩
  change (mcAffineLinComb (O j') (fun j => mcAffineSubstLin M (C.outputs j))).eval
      ((mcProgramSubstLin M C.program).allWires x') =
    ∑ j : Fin m, O j' j * F j (M.mulVec x')
  rw [eval_mcAffineLinComb, hp2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mcAffineSubstLin, ← hp1]
  have hj := hC (M.mulVec x') j
  exact congr_arg (O j' j * ·) hj

/-- **Linear-Map Monotonicity for Depth-1 `HasDepth1QMC`:** -/
theorem qmc_linCompose_le {n n' m m' : ℕ} (M : Matrix (Fin n) (Fin n') (ZMod 2))
    (O : Matrix (Fin m') (Fin m) (ZMod 2)) {F : Fin m → BFun n} {k : ℕ}
    (hF : HasDepth1QMC F k) :
    HasDepth1QMC (linCompose M O F) k := by
  rcases hF with ⟨C, hk, hd1, hC⟩
  refine ⟨⟨C.mcSize, mcProgramSubstLin M C.program,
    fun j' => mcAffineLinComb (O j') (fun j => mcAffineSubstLin M (C.outputs j))⟩,
    hk, isDepth1_mcProgramSubstLin M hd1, fun x' j' => ?_⟩
  rcases allWires_mcProgramSubstLin M C.program x' with ⟨gw, hp1, hp2⟩
  change (mcAffineLinComb (O j') (fun j => mcAffineSubstLin M (C.outputs j))).eval
      ((mcProgramSubstLin M C.program).allWires x') =
    ∑ j : Fin m, O j' j * F j (M.mulVec x')
  rw [eval_mcAffineLinComb, hp2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mcAffineSubstLin, ← hp1]
  exact congr_arg (O j' j * ·) (hC (M.mulVec x') j)

/-! ## Section 7B: Exact Direct-Sum `AND` Splitting (`MC((z₀ · z₁) ⊕ g) = 1 + MC(g)`) -/

/-- Drop the first two coordinates `(z 0, z 1)` of a vector in `Vec (n + 2)`. -/
def tail2 {n : ℕ} (z : Vec (n + 2)) : Vec n :=
  fun i => z ⟨i.val + 2, by have := i.isLt; omega⟩

/-- Prepend two bits `(b0, b1)` to `x : Vec n` to form a vector in `Vec (n + 2)`. -/
def cons2 {n : ℕ} (b0 b1 : ZMod 2) (x : Vec n) : Vec (n + 2) :=
  fun i =>
    if h0 : i.val = 0 then b0
    else if h1 : i.val = 1 then b1
    else x ⟨i.val - 2, by have := i.isLt; omega⟩

lemma tail2_cons2 {n : ℕ} (b0 b1 : ZMod 2) (x : Vec n) : tail2 (cons2 b0 b1 x) = x := by
  ext i; simp [tail2, cons2]

lemma cons2_zero {n : ℕ} (b0 b1 : ZMod 2) (x : Vec n) :
    cons2 b0 b1 x ⟨0, by omega⟩ = b0 := by simp [cons2]

lemma cons2_one {n : ℕ} (b0 b1 : ZMod 2) (x : Vec n) :
    cons2 b0 b1 x ⟨1, by omega⟩ = b1 := by simp [cons2]

/-- Direct sum of one isolated `AND` gate `z 0 * z 1` with an arbitrary `m`-output Boolean map `g`. -/
def andDirectSum {n m : ℕ} (g : Fin m → BFun n) : Fin (m + 1) → BFun (n + 2) :=
  Fin.cases (fun z => z ⟨0, by omega⟩ * z ⟨1, by omega⟩) (fun j z => g j (tail2 z))

/-- Compose an affine form `a : MCAffine k` with wire representations `repr : Fin k → MCAffine r`. -/
def mcAffineCompose {k r : ℕ} (a : MCAffine k) (repr : Fin k → MCAffine r) : MCAffine r where
  const := a.const + ∑ i : Fin k, a.mask i * (repr i).const
  mask := fun u => ∑ i : Fin k, a.mask i * (repr i).mask u

lemma eval_mcAffineCompose {k r : ℕ} (a : MCAffine k) (repr : Fin k → MCAffine r)
    (v : Fin r → ZMod 2) :
    (mcAffineCompose a repr).eval v = a.eval (fun i => (repr i).eval v) := by
  unfold MCAffine.eval mcAffineCompose
  simp only [mul_add, Finset.sum_add_distrib, add_assoc]
  congr 2
  calc ∑ u : Fin r, (∑ i : Fin k, a.mask i * (repr i).mask u) * v u
      = ∑ u : Fin r, ∑ i : Fin k, a.mask i * ((repr i).mask u * v u) :=
          Finset.sum_congr rfl fun u _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    _ = ∑ i : Fin k, ∑ u : Fin r, a.mask i * ((repr i).mask u * v u) := Finset.sum_comm
    _ = ∑ i : Fin k, a.mask i * ∑ u : Fin r, (repr i).mask u * v u :=
          Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

/-- Restrict an affine form `a : MCAffine ((n + 2) + g)` by dropping the first two input wires `0, 1`. -/
def mcAffineDropFirst2 {n g : ℕ} (a : MCAffine (n + 2 + g)) : MCAffine (n + g) where
  const := a.const
  mask := fun k => a.mask ⟨k.val + 2, by have := k.isLt; omega⟩

lemma eval_mcAffineDropFirst2 {n g : ℕ} (a : MCAffine (n + 2 + g))
    (b0 b1 : ZMod 2) (x : Vec n) (gw : Fin g → ZMod 2) :
    a.eval (Fin.append (cons2 b0 b1 x) gw) =
    a.mask ⟨0, by omega⟩ * b0 + a.mask ⟨1, by omega⟩ * b1 +
    (mcAffineDropFirst2 a).eval (Fin.append x gw) := by
  have hsum : ∑ k : Fin (n + 2 + g), a.mask k * Fin.append (cons2 b0 b1 x) gw k =
      a.mask ⟨0, by omega⟩ * b0 + a.mask ⟨1, by omega⟩ * b1 +
      ∑ k : Fin (n + g), a.mask ⟨k.val + 2, by have := k.isLt; omega⟩ * Fin.append x gw k := by
    let e : Fin (n + 2 + g) ≃ Fin (2 + (n + g)) :=
      finCongr (by omega)
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_add (a := 2) (b := n + g)]
    congr 1
    · rw [Fin.sum_univ_two]
      have h0 : e.symm (Fin.castAdd (n + g) 0) = Fin.castAdd g (⟨0, by omega⟩ : Fin (n + 2)) :=
        Fin.ext rfl
      have h1 : e.symm (Fin.castAdd (n + g) 1) = Fin.castAdd g (⟨1, by omega⟩ : Fin (n + 2)) :=
        Fin.ext rfl
      rw [h0, h1, Fin.append_left, Fin.append_left, cons2_zero, cons2_one]
      rfl
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hk : e.symm (Fin.natAdd 2 k) = ⟨k.val + 2, by have := k.isLt; omega⟩ := by
        ext; simp [e, Fin.natAdd]; omega
      rw [hk]
      congr 1
      by_cases hkn : k.val < n
      · have hL : (⟨k.val + 2, by have := k.isLt; omega⟩ : Fin (n + 2 + g)) =
            Fin.castAdd g ⟨k.val + 2, by omega⟩ := Fin.ext rfl
        have hR : k = Fin.castAdd g ⟨k.val, hkn⟩ := Fin.ext rfl
        rw [hL, Fin.append_left]
        conv_rhs => rw [hR]
        rw [Fin.append_left]
        simp [cons2]
      · have hL : (⟨k.val + 2, by have := k.isLt; omega⟩ : Fin (n + 2 + g)) =
            Fin.natAdd (n + 2) ⟨k.val - n, by have := k.isLt; omega⟩ :=
          Fin.ext (by simp [Fin.natAdd]; omega)
        have hR : k = Fin.natAdd n ⟨k.val - n, by have := k.isLt; omega⟩ :=
          Fin.ext (by simp [Fin.natAdd]; omega)
        rw [hL, Fin.append_right]
        conv_rhs => rw [hR]
        rw [Fin.append_right]
  unfold MCAffine.eval mcAffineDropFirst2
  rw [hsum]; ring

/-- Wire-killing dichotomy on `MCProgram (n + 2) g`:
either NO gate touches inputs `0, 1` (so every gate depends solely on `tail2 z`),
OR we kill the FIRST gate touching inputs `0, 1` by substituting one of `{z 0, z 1}` as an affine
combination of `tail2 z` and earlier gates and setting the other to `0`, reducing `mcSize` by `1`! -/
lemma mcProgram_kill_first2 {n : ℕ} :
    ∀ {g : ℕ} (P : MCProgram (n + 2) g),
      (∃ Q : MCProgram n g, ∀ (b0 b1 : ZMod 2) (x : Vec n),
        ∃ gw : Fin g → ZMod 2,
          P.allWires (cons2 b0 b1 x) = Fin.append (cons2 b0 b1 x) gw ∧
          Q.allWires x = Fin.append x gw) ∨
      (∃ (g' : ℕ) (_ : g' + 1 = g) (Q : MCProgram n g') (s0 s1 : Vec n → ZMod 2)
        (repr : Fin (n + 2 + g) → MCAffine (n + g')),
        ∀ (x : Vec n) (i : Fin (n + 2 + g)),
          (repr i).eval (Q.allWires x) = P.allWires (cons2 (s0 x) (s1 x) x) i)
  | 0, .empty =>
      Or.inl ⟨.empty, fun b0 b1 x => ⟨Fin.elim0,
        (by ext k; have hk : k = Fin.castAdd 0 ⟨k.val, k.isLt⟩ := Fin.ext rfl; rw [hk, Fin.append_left]; rfl),
        (by ext k; have hk : k = Fin.castAdd 0 ⟨k.val, k.isLt⟩ := Fin.ext rfl; rw [hk, Fin.append_left]; rfl)⟩⟩
  | g + 1, .gate prev line => by
      rcases mcProgram_kill_first2 prev with ⟨Q, hQ⟩ | ⟨g', hg', Q, s0, s1, repr, hrepr⟩
      · -- Check if `line` touches inputs 0 or 1!
        by_cases hclean :
            line.lhs.mask ⟨0, by omega⟩ = 0 ∧ line.lhs.mask ⟨1, by omega⟩ = 0 ∧
            line.rhs.mask ⟨0, by omega⟩ = 0 ∧ line.rhs.mask ⟨1, by omega⟩ = 0
        · -- Still Case 0: append restricted gate to Q!
          left
          let Q' : MCProgram n (g + 1) :=
            .gate Q { lhs := mcAffineDropFirst2 line.lhs, rhs := mcAffineDropFirst2 line.rhs }
          refine ⟨Q', fun b0 b1 x => ?_⟩
          rcases hQ b0 b1 x with ⟨gw, hp1, hp2⟩
          have hl : line.lhs.eval (prev.allWires (cons2 b0 b1 x)) =
              (mcAffineDropFirst2 line.lhs).eval (Q.allWires x) := by
            rw [hp1, hp2, eval_mcAffineDropFirst2, hclean.1, hclean.2.1]; simp
          have hr : line.rhs.eval (prev.allWires (cons2 b0 b1 x)) =
              (mcAffineDropFirst2 line.rhs).eval (Q.allWires x) := by
            rw [hp1, hp2, eval_mcAffineDropFirst2, hclean.2.2.1, hclean.2.2.2]; simp
          let gval := (mcAffineDropFirst2 line.lhs).eval (Q.allWires x) *
            (mcAffineDropFirst2 line.rhs).eval (Q.allWires x)
          refine ⟨Fin.snoc gw gval, ?_, ?_⟩
          · change Fin.snoc (prev.allWires (cons2 b0 b1 x))
                (line.lhs.eval (prev.allWires (cons2 b0 b1 x)) *
                 line.rhs.eval (prev.allWires (cons2 b0 b1 x))) =
              Fin.append (cons2 b0 b1 x) (Fin.snoc gw gval)
            rw [hl, hr, hp1]
            exact fin_snoc_append (cons2 b0 b1 x) gw gval
          · change Fin.snoc (Q.allWires x) gval = Fin.append x (Fin.snoc gw gval)
            rw [hp2]
            exact fin_snoc_append x gw gval
        · -- First gate touching inputs 0 or 1: KILL IT by substituting one of z₀, z₁!
          right
          have hkill : ∃ (a0 a1 : MCAffine (n + g)),
              ∀ x : Vec n,
                line.lhs.eval (prev.allWires (cons2 (a0.eval (Q.allWires x)) (a1.eval (Q.allWires x)) x)) *
                line.rhs.eval (prev.allWires (cons2 (a0.eval (Q.allWires x)) (a1.eval (Q.allWires x)) x)) = 0 := by
            have hmake : ∀ L : MCAffine (n + 2 + g),
                (L.mask ⟨0, by omega⟩ ≠ 0 ∨ L.mask ⟨1, by omega⟩ ≠ 0) →
                ∃ (a0 a1 : MCAffine (n + g)), ∀ x : Vec n,
                  L.eval (prev.allWires (cons2 (a0.eval (Q.allWires x)) (a1.eval (Q.allWires x)) x)) = 0 := by
              intro L hL
              rcases hL with h0 | h1
              · have hm0 : L.mask ⟨0, by omega⟩ = 1 := by
                  rcases zmod2_eq_zero_or_one (L.mask ⟨0, by omega⟩) with hz | ho
                  · exact (h0 hz).elim
                  · exact ho
                refine ⟨mcAffineDropFirst2 L, ⟨0, 0⟩, fun x => ?_⟩
                rcases hQ ((mcAffineDropFirst2 L).eval (Q.allWires x))
                    ((⟨0, 0⟩ : MCAffine (n + g)).eval (Q.allWires x)) x with ⟨gw, hp1, hp2⟩
                rw [hp1, eval_mcAffineDropFirst2, hm0, one_mul, ← hp2]
                have hzero : (⟨0, 0⟩ : MCAffine (n + g)).eval (Q.allWires x) = 0 := by
                  simp [MCAffine.eval]
                rw [hzero, mul_zero, add_zero, zmod2_add_self]
              · have hm1 : L.mask ⟨1, by omega⟩ = 1 := by
                  rcases zmod2_eq_zero_or_one (L.mask ⟨1, by omega⟩) with hz | ho
                  · exact (h1 hz).elim
                  · exact ho
                refine ⟨⟨0, 0⟩, mcAffineDropFirst2 L, fun x => ?_⟩
                rcases hQ ((⟨0, 0⟩ : MCAffine (n + g)).eval (Q.allWires x))
                    ((mcAffineDropFirst2 L).eval (Q.allWires x)) x with ⟨gw, hp1, hp2⟩
                rw [hp1, eval_mcAffineDropFirst2, hm1, one_mul, ← hp2]
                have hzero : (⟨0, 0⟩ : MCAffine (n + g)).eval (Q.allWires x) = 0 := by
                  simp [MCAffine.eval]
                rw [hzero, mul_zero, zero_add, zmod2_add_self]
            have hne : line.lhs.mask ⟨0, by omega⟩ ≠ 0 ∨ line.lhs.mask ⟨1, by omega⟩ ≠ 0 ∨
                line.rhs.mask ⟨0, by omega⟩ ≠ 0 ∨ line.rhs.mask ⟨1, by omega⟩ ≠ 0 := by
              by_contra h; push Not at h; exact hclean h
            rcases hne with h | h | h | h
            · rcases hmake line.lhs (Or.inl h) with ⟨a0, a1, ha⟩
              exact ⟨a0, a1, fun x => by rw [ha x, zero_mul]⟩
            · rcases hmake line.lhs (Or.inr h) with ⟨a0, a1, ha⟩
              exact ⟨a0, a1, fun x => by rw [ha x, zero_mul]⟩
            · rcases hmake line.rhs (Or.inl h) with ⟨a0, a1, ha⟩
              exact ⟨a0, a1, fun x => by rw [ha x, mul_zero]⟩
            · rcases hmake line.rhs (Or.inr h) with ⟨a0, a1, ha⟩
              exact ⟨a0, a1, fun x => by rw [ha x, mul_zero]⟩
          rcases hkill with ⟨a0, a1, hkill_eq⟩
          let s0 : Vec n → ZMod 2 := fun x => a0.eval (Q.allWires x)
          let s1 : Vec n → ZMod 2 := fun x => a1.eval (Q.allWires x)
          let prevRepr : Fin (n + 2 + g) → MCAffine (n + g) := fun i =>
            if h0 : i.val = 0 then a0
            else if h1 : i.val = 1 then a1
            else MCAffine.var ⟨i.val - 2, by have := i.isLt; omega⟩
          let repr : Fin (n + 2 + (g + 1)) → MCAffine (n + g) :=
            Fin.snoc prevRepr ⟨0, 0⟩
          refine ⟨g, rfl, Q, s0, s1, repr, fun x i => ?_⟩
          refine Fin.lastCases ?_ ?_ i
          · simp only [repr, Fin.snoc_last, MCProgram.allWires]
            have hzero : (⟨0, 0⟩ : MCAffine (n + g)).eval (Q.allWires x) = 0 := by
              simp [MCAffine.eval]
            rw [hzero, hkill_eq x]
          · intro u
            have hult : u.val < n + 2 + g := u.isLt
            simp only [repr, Fin.snoc_castSucc, MCProgram.allWires]
            rcases hQ (s0 x) (s1 x) x with ⟨gw, hp1, hp2⟩
            rw [hp1]
            by_cases hu0 : u.val = 0
            · have hu' : u = Fin.castAdd g ⟨0, by omega⟩ := Fin.ext (by dsimp [Fin.castAdd]; exact hu0)
              simp only [prevRepr, hu0, ↓reduceDIte]
              rw [hu', Fin.append_left, cons2_zero]
            · by_cases hu1 : u.val = 1
              · have hu' : u = Fin.castAdd g ⟨1, by omega⟩ := Fin.ext (by dsimp [Fin.castAdd]; exact hu1)
                simp only [prevRepr, hu1, one_ne_zero, ↓reduceDIte]
                rw [hu', Fin.append_left, cons2_one]
              · simp only [prevRepr, hu0, hu1, ↓reduceDIte, MCAffine.eval_var, hp2]
                by_cases hun : u.val < n + 2
                · have hL : (⟨u.val - 2, by omega⟩ : Fin (n + g)) =
                      Fin.castAdd g ⟨u.val - 2, by omega⟩ := Fin.ext rfl
                  have hR : u = Fin.castAdd g ⟨u.val, hun⟩ := Fin.ext rfl
                  rw [hL, Fin.append_left]
                  conv_rhs => rw [hR]
                  rw [Fin.append_left]
                  simp [cons2, hu0, hu1]
                · have hL : (⟨u.val - 2, by omega⟩ : Fin (n + g)) =
                      Fin.natAdd n ⟨u.val - (n + 2), by omega⟩ :=
                    Fin.ext (by simp [Fin.natAdd]; omega)
                  have hR : u = Fin.natAdd (n + 2) ⟨u.val - (n + 2), by omega⟩ :=
                    Fin.ext (by simp [Fin.natAdd]; omega)
                  rw [hL, Fin.append_right]
                  conv_rhs => rw [hR]
                  rw [Fin.append_right]
      · -- Already in Case 1: append composed gate to Q!
        right
        let Q' : MCProgram n (g' + 1) :=
          .gate Q { lhs := mcAffineCompose line.lhs repr, rhs := mcAffineCompose line.rhs repr }
        let repr' : Fin (n + 2 + (g + 1)) → MCAffine (n + (g' + 1)) :=
          Fin.snoc (fun i => (repr i).liftCastSucc) (MCAffine.var (Fin.last (n + g')))
        refine ⟨g' + 1, by omega, Q', s0, s1, repr', fun x i => ?_⟩
        refine Fin.lastCases ?_ ?_ i
        · simp only [repr', Fin.snoc_last, MCAffine.eval_var, MCProgram.allWires]
          have hsnoc : Q'.allWires x (Fin.last (n + g')) =
              (mcAffineCompose line.lhs repr).eval (Q.allWires x) *
              (mcAffineCompose line.rhs repr).eval (Q.allWires x) :=
            Fin.snoc_last (α := fun _ => ZMod 2) _ (Q.allWires x)
          rw [hsnoc, eval_mcAffineCompose, eval_mcAffineCompose]
          have hfun : (fun u : Fin (n + 2 + g) => (repr u).eval (Q.allWires x)) =
              prev.allWires (cons2 (s0 x) (s1 x) x) := funext fun u => hrepr x u
          rw [hfun]
        · intro u
          simp only [repr', Fin.snoc_castSucc, Q', MCProgram.allWires, MCAffine.eval_liftCastSucc]
          exact hrepr x u

/-- **Exact Direct-Sum `AND` Splitting Lower Bound (Unrestricted Arbitrary-Depth `MCCircuit`):**
Any circuit computing `(z₀ · z₁) ⊕ g` uses at least `1 + MC(g)` `AND` gates! -/
theorem mc_and_directSum_ge {n m : ℕ} {g : Fin m → BFun n}
    (C : MCCircuit (n + 2) (m + 1)) (hC : C.computes (andDirectSum g)) :
    ∃ C' : MCCircuit n m, C'.mcSize + 1 ≤ C.mcSize ∧ C'.computes g := by
  rcases mcProgram_kill_first2 C.program with ⟨Q, hQ⟩ | ⟨g', hg', Q, s0, s1, repr, hrepr⟩
  · -- Case 0 is impossible: output 0 would be affine in (z₀, z₁), contradicting z₀ · z₁!
    exfalso
    let x0 : Vec n := 0
    have hev : ∀ b0 b1 : ZMod 2, b0 * b1 =
        (C.outputs 0).mask ⟨0, by omega⟩ * b0 + (C.outputs 0).mask ⟨1, by omega⟩ * b1 +
        (mcAffineDropFirst2 (C.outputs 0)).eval (Q.allWires x0) := fun b0 b1 => by
      have h0 := hC (cons2 b0 b1 x0) 0
      simp only [andDirectSum, Fin.cases_zero, cons2_zero, cons2_one, MCCircuit.eval] at h0
      rcases hQ b0 b1 x0 with ⟨gw, hp1, hp2⟩
      rw [← h0, hp1, eval_mcAffineDropFirst2, ← hp2]
    have h00 := hev 0 0
    have h10 := hev 1 0
    have h01 := hev 0 1
    have h11 := hev 1 1
    simp only [mul_zero, add_zero, zero_add, mul_one] at h00 h10 h01 h11
    rw [← h00, add_zero] at h10 h01 h11
    rw [← h10, ← h01, add_zero] at h11
    exact one_ne_zero h11
  · -- Case 1: construct C' of size g' = C.mcSize - 1 computing g!
    refine ⟨⟨g', Q, fun j => mcAffineCompose (C.outputs j.succ) repr⟩, by dsimp; omega, fun x j => ?_⟩
    change (mcAffineCompose (C.outputs j.succ) repr).eval (Q.allWires x) = g j x
    rw [eval_mcAffineCompose]
    have hfun : (fun i : Fin (n + 2 + C.mcSize) => (repr i).eval (Q.allWires x)) =
        C.program.allWires (cons2 (s0 x) (s1 x) x) := funext fun i => hrepr x i
    rw [hfun]
    have hj := hC (cons2 (s0 x) (s1 x) x) j.succ
    simpa [MCCircuit.eval, andDirectSum, tail2_cons2] using hj

/-- **Full 16-Gate `B₂` Direct-Sum `AND` Splitting Lower Bound:** -/
theorem b2_nl_and_directSum_ge {n m : ℕ} {g : Fin m → BFun n}
    (C : B2Circuit (n + 2) (m + 1)) (hC : C.computes (andDirectSum g)) :
    ∃ C' : MCCircuit n m, C'.mcSize + 1 ≤ C.nlCount ∧ C'.computes g := by
  rcases b2Circuit_to_mcCircuit C hC with ⟨C1, hsz, hC1⟩
  rcases mc_and_directSum_ge C1 hC1 with ⟨C', hle, hC'⟩
  exact ⟨C', by omega, hC'⟩

/-- **Matching `+1` Direct-Sum Upper Bound (`MCCircuit` and `HasDepth1QMC`):**
Any circuit of size `k` computing `g` extends to size `k + 1` computing `(z₀ · z₁) ⊕ g`,
preserving depth-1 structure. -/
theorem mc_and_directSum_le {n m : ℕ} {g : Fin m → BFun n}
    (C : MCCircuit n m) (hC : C.computes g) :
    ∃ C' : MCCircuit (n + 2) (m + 1),
      C'.mcSize = C.mcSize + 1 ∧
      (IsDepth1Program C.program → IsDepth1Program C'.program) ∧
      C'.computes (andDirectSum g) := by
  -- Input projection matrix M : (Fin n) × (Fin (n+2)) mapping z ↦ tail2 z!
  let M : Matrix (Fin n) (Fin (n + 2)) (ZMod 2) :=
    fun i j => if j.val = i.val + 2 then 1 else 0
  have hM : ∀ z : Vec (n + 2), M.mulVec z = tail2 z := fun z => by
    ext i
    simp only [Matrix.mulVec, dotProduct, M, tail2]
    rw [Finset.sum_eq_single (⟨i.val + 2, by have := i.isLt; omega⟩ : Fin (n + 2))]
    · simp
    · intro j _ hj
      have : j.val ≠ i.val + 2 := fun h => hj (Fin.ext h)
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  let P1 : MCProgram (n + 2) C.mcSize := mcProgramSubstLin M C.program
  let andGate : MCGate (n + 2) C.mcSize :=
    { lhs := MCAffine.var ⟨0, by omega⟩
      rhs := MCAffine.var ⟨1, by omega⟩ }
  let P2 : MCProgram (n + 2) (C.mcSize + 1) := .gate P1 andGate
  let outs : Fin (m + 1) → MCAffine (n + 2 + (C.mcSize + 1)) :=
    Fin.cases (MCAffine.var (Fin.last (n + 2 + C.mcSize)))
      (fun j => (mcAffineSubstLin M (C.outputs j)).liftCastSucc)
  refine ⟨⟨C.mcSize + 1, P2, outs⟩, rfl, ?_, fun z j => ?_⟩
  · intro hd1
    refine ⟨isDepth1_mcProgramSubstLin M hd1, fun u => ?_⟩
    have h0 : (Fin.natAdd (n + 2) u : Fin (n + 2 + C.mcSize)) ≠ ⟨0, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; simp [Fin.natAdd] at this
    have h1 : (Fin.natAdd (n + 2) u : Fin (n + 2 + C.mcSize)) ≠ ⟨1, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; simp [Fin.natAdd] at this; omega
    constructor
    · exact Pi.single_eq_of_ne (M := fun _ => ZMod 2) h0 (1 : ZMod 2)
    · exact Pi.single_eq_of_ne (M := fun _ => ZMod 2) h1 (1 : ZMod 2)
  · rcases allWires_mcProgramSubstLin M C.program z with ⟨gw, hp1, hp2⟩
    refine Fin.cases ?_ ?_ j
    · change (MCAffine.var (Fin.last (n + 2 + C.mcSize))).eval (P2.allWires z) =
        z ⟨0, by omega⟩ * z ⟨1, by omega⟩
      rw [MCAffine.eval_var]
      have hsnoc : P2.allWires z (Fin.last (n + 2 + C.mcSize)) =
          andGate.lhs.eval (P1.allWires z) * andGate.rhs.eval (P1.allWires z) :=
        Fin.snoc_last (α := fun _ => ZMod 2) _ (P1.allWires z)
      rw [hsnoc]
      simp only [andGate, MCAffine.eval_var, P1, hp2]
      have h0 : (⟨0, by omega⟩ : Fin (n + 2 + C.mcSize)) = Fin.castAdd C.mcSize ⟨0, by omega⟩ := Fin.ext rfl
      have h1 : (⟨1, by omega⟩ : Fin (n + 2 + C.mcSize)) = Fin.castAdd C.mcSize ⟨1, by omega⟩ := Fin.ext rfl
      rw [h0, h1, Fin.append_left, Fin.append_left]
    · intro k
      change ((mcAffineSubstLin M (C.outputs k)).liftCastSucc).eval (P2.allWires z) = g k (tail2 z)
      simp only [P2, MCProgram.allWires, MCAffine.eval_liftCastSucc, P1]
      rw [hp2, eval_mcAffineSubstLin, ← hp1, hM z]
      exact hC (tail2 z) k

theorem qmc_and_directSum_le {n m k : ℕ} {g : Fin m → BFun n} (hg : HasDepth1QMC g k) :
    HasDepth1QMC (andDirectSum g) (k + 1) := by
  rcases hg with ⟨C, rfl, hd1, hC⟩
  rcases mc_and_directSum_le C hC with ⟨C', hsz, hd1', hC'⟩
  exact ⟨C', hsz, hd1' hd1, hC'⟩

/-! ## Section 7C: Cyclic Multiplication, Odd-`n` CRT Splitting, and Exact `MC(CycMul₅) = 10`, `MC(CycMul₃) = 4` -/

/-- Cyclic convolution `𝔽₂[x]/(x^n - 1)` multiplication on `2n` input bits `(a₀..a_{n-1}, b₀..b_{n-1})`. -/
def cycMul (n : ℕ) : Fin n → BFun (2 * n) := fun k z =>
  ∑ i : Fin n, ∑ j : Fin n,
    if (i.val + j.val) % n = k.val then
      z ⟨i.val, by have := i.isLt; omega⟩ * z ⟨n + j.val, by have := j.isLt; omega⟩
    else 0

/-- Truncated polynomial multiplication `𝔽₂[x]/(x^n)` on `2n` input bits `(a₀..a_{n-1}, b₀..b_{n-1})`. -/
def truncMul (n : ℕ) : Fin n → BFun (2 * n) := fun k z =>
  ∑ i : Fin n, ∑ j : Fin n,
    if i.val + j.val = k.val then
      z ⟨i.val, by have := i.isLt; omega⟩ * z ⟨n + j.val, by have := j.isLt; omega⟩
    else 0

/-- Multiplication in the cyclotomic quotient `𝔽₂[x]/(1 + x + ⋯ + x^m)` on `2m` input bits.
Since `x^{m+1} ≡ 1` and `x^m ≡ 1 + x + ⋯ + x^{m-1}`, monomial `x^{i+j}` contributes to output `k`
iff `(i + j) % (m + 1) = k` or `(i + j) % (m + 1) = m`. -/
def cycQuotMul (m : ℕ) : Fin m → BFun (2 * m) := fun k z =>
  ∑ i : Fin m, ∑ j : Fin m,
    if (i.val + j.val) % (m + 1) = k.val ∨ (i.val + j.val) % (m + 1) = m then
      z ⟨i.val, by have := i.isLt; omega⟩ * z ⟨m + j.val, by have := j.isLt; omega⟩
    else 0

/-- CRT input-lift matrix `M_crt : (2*(2k+1)) × (2*(2k)+2)` mapping `(u_a, u_b, v_a, v_b)` to `(a, b)`
via `a_{2k} = u_a + ∑ v_a`, `a_i = v_{a,i} + a_{2k}` (and symmetrically for `b`). -/
def crtLiftMat (k : ℕ) : Matrix (Fin (2 * (2 * k + 1))) (Fin (2 * (2 * k) + 2)) (ZMod 2) :=
  fun r c =>
    let m := 2 * k
    let n := m + 1
    if r.val < n then
      if r.val = m then
        if c.val = 0 ∨ (2 ≤ c.val ∧ c.val < 2 + m) then 1 else 0
      else
        if c.val = 0 ∨ (2 ≤ c.val ∧ c.val < 2 + m ∧ c.val ≠ 2 + r.val) then 1 else 0
    else
      let r' := r.val - n
      if r' = m then
        if c.val = 1 ∨ (2 + m ≤ c.val ∧ c.val < 2 + 2 * m) then 1 else 0
      else
        if c.val = 1 ∨ (2 + m ≤ c.val ∧ c.val < 2 + 2 * m ∧ c.val ≠ 2 + m + r') then 1 else 0

/-- CRT output-projection matrix `O_crt : (2k+1) × (2k+1)` mapping `c ∈ 𝔽₂[x]/(x^{2k+1}-1)`
to `(∑ c_i ; c_0 + c_{2k}, ..., c_{2k-1} + c_{2k})`. -/
def crtProjOutMat (k : ℕ) : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) (ZMod 2) :=
  fun r c =>
    if r.val = 0 then 1
    else if c.val = r.val - 1 ∨ c.val = 2 * k then 1 else 0

/-- Inverse CRT input matrix `M_crt_inv : (2*(2k)+2) × (2*(2k+1))` mapping `(a, b)` to `(u_a, u_b, v_a, v_b)`. -/
def crtProjInMat (k : ℕ) : Matrix (Fin (2 * (2 * k) + 2)) (Fin (2 * (2 * k + 1))) (ZMod 2) :=
  fun r c =>
    let m := 2 * k
    let n := m + 1
    if r.val = 0 then if c.val < n then 1 else 0
    else if r.val = 1 then if n ≤ c.val then 1 else 0
    else if r.val < 2 + m then
      let i := r.val - 2
      if c.val = i ∨ c.val = m then 1 else 0
    else
      let j := r.val - (2 + m)
      if c.val = n + j ∨ c.val = n + m then 1 else 0

/-- Inverse CRT output matrix `O_crt_inv : (2k+1) × (2k+1)` mapping `(u; w_0..w_{2k-1})` back to `c`. -/
def crtLiftOutMat (k : ℕ) : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) (ZMod 2) :=
  fun r c =>
    if r.val = 2 * k then 1
    else if c.val = r.val + 1 then 0 else 1

private lemma sum_zmod2_const_even (k : ℕ) (x : ZMod 2) :
    (∑ _i : Fin (2 * k), x) = 0 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : (2 : ZMod 2) = 0 := rfl
  push_cast; rw [h2, zero_mul, zero_mul]

private lemma crt_mul_ring_identity (k : ℕ) (a b : Fin (2 * k + 1) → ZMod 2) :
    let m := 2 * k
    let n := m + 1
    let ua := ∑ i : Fin n, a i
    let ub := ∑ j : Fin n, b j
    let va : Fin m → ZMod 2 := fun i => a ⟨i.val, by have := i.isLt; omega⟩ + a ⟨m, by omega⟩
    let vb : Fin m → ZMod 2 := fun j => b ⟨j.val, by have := j.isLt; omega⟩ + b ⟨m, by omega⟩
    let prod : Fin n → ZMod 2 := fun r =>
      ∑ i : Fin n, ∑ j : Fin n, if (i.val + j.val) % n = r.val then a i * b j else 0
    (∑ r : Fin n, prod r) = ua * ub ∧
    ∀ r : Fin m, prod ⟨r.val, by have := r.isLt; omega⟩ + prod ⟨m, by omega⟩ =
      ∑ i : Fin m, ∑ j : Fin m,
        if (i.val + j.val) % n = r.val ∨ (i.val + j.val) % n = m then va i * vb j else 0 := by
  intro m n ua ub va vb prod
  constructor
  · -- (a * b)(1) = a(1) * b(1):
    calc ∑ r : Fin n, prod r
        = ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n,
            if (i.val + j.val) % n = r.val then a i * b j else 0 := by
            simp only [prod]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, a i * b j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single (⟨(i.val + j.val) % n, Nat.mod_lt _ (by omega)⟩ : Fin n)]
            · simp
            · intro r _ hr
              have : (i.val + j.val) % n ≠ r.val := fun h => hr (Fin.ext h.symm)
              simp [this]
            · intro h; exact (h (Finset.mem_univ _)).elim
      _ = ua * ub := by
            simp only [ua, ub, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_comm
  · -- (a * b) mod (1 + x + ... + x^m) = (a mod Φ) * (b mod Φ) mod Φ:
    intro r
    -- Indicator χ(t) = 1 iff t % n = r.val ∨ t % n = m:
    let ind : ℕ → ZMod 2 := fun t => if t % n = r.val ∨ t % n = m then 1 else 0
    have hind_add : ∀ t : ℕ, (if t % n = r.val then (1 : ZMod 2) else 0) +
        (if t % n = m then (1 : ZMod 2) else 0) = ind t := fun t => by
      have hne : r.val ≠ m := by have := r.isLt; omega
      simp only [ind]
      by_cases h1 : t % n = r.val <;> by_cases h2 : t % n = m
      · omega
      · simp [h1, hne]
      · simp [h2, hne.symm]
      · simp [h1, h2]
    have hlhs : prod ⟨r.val, by have := r.isLt; omega⟩ + prod ⟨m, by omega⟩ =
        ∑ i : Fin n, ∑ j : Fin n, ind (i.val + j.val) * (a i * b j) := by
      simp only [prod, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have h1 := hind_add (i.val + j.val)
      have := congr_arg (· * (a i * b j)) h1
      simpa [add_mul] using this
    -- Key fact: for any fixed s : Fin n, ∑ j : Fin n, ind (s + j) = 0 (exactly TWO hits: r-s and m-s mod n)!
    have hind_sum_row : ∀ s : ℕ, ∑ j : Fin n, ind (s + j.val) = 0 := fun s => by
      have hsplit : ∀ j : Fin n, ind (s + j.val) =
          (if (s + j.val) % n = r.val then (1 : ZMod 2) else 0) +
          (if (s + j.val) % n = m then (1 : ZMod 2) else 0) := fun j => (hind_add (s + j.val)).symm
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      have hhit : ∀ t : Fin n, ∑ j : Fin n, (if (s + j.val) % n = t.val then (1 : ZMod 2) else 0) = 1 := by
        intro t
        let j0 : Fin n := ⟨(t.val + n - s % n) % n, Nat.mod_lt _ (by omega)⟩
        have hj0 : (s + j0.val) % n = t.val := by
          have hs : s % n < n := Nat.mod_lt _ (by omega)
          have ht : t.val < n := t.isLt
          dsimp only [j0]
          rw [Nat.add_mod, Nat.mod_mod]
          have : s % n + (t.val + n - s % n) = t.val + n := by omega
          by_cases hle : s % n ≤ t.val
          · have h1 : (t.val + n - s % n) % n = t.val - s % n := by
              have : t.val + n - s % n = (t.val - s % n) + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1, show s % n + (t.val - s % n) = t.val by omega, Nat.mod_eq_of_lt ht]
          · have h1 : (t.val + n - s % n) % n = t.val + n - s % n := Nat.mod_eq_of_lt (by omega)
            rw [h1, this, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
        rw [Finset.sum_eq_single j0]
        · simp [hj0]
        · intro j _ hjne
          have hneq : (s + j.val) % n ≠ t.val := by
            intro heq
            apply hjne
            have h1 : (s + j.val) % n = (s + j0.val) % n := heq.trans hj0.symm
            have h2 : (s % n + j.val) % n = (s % n + j0.val) % n := by
              simpa [Nat.add_mod] using h1
            have hjlt := j.isLt; have hj0lt := j0.isLt; have hslt := Nat.mod_lt s (show 0 < n by omega)
            have hmod : ∀ x : ℕ, n ≤ x → x < 2 * n → x % n = x - n := fun x hle hlt => by
              conv_lhs => rw [← Nat.sub_add_cancel hle]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            ext
            by_cases ha : s % n + j.val < n <;> by_cases hb : s % n + j0.val < n
            · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2; omega
            · rw [Nat.mod_eq_of_lt ha, hmod (s % n + j0.val) (by omega) (by omega)] at h2; omega
            · rw [hmod (s % n + j.val) (by omega) (by omega), Nat.mod_eq_of_lt hb] at h2; omega
            · rw [hmod (s % n + j.val) (by omega) (by omega),
                  hmod (s % n + j0.val) (by omega) (by omega)] at h2; omega
          simp [hneq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hhit ⟨r.val, by have := r.isLt; omega⟩, hhit ⟨m, by omega⟩, zmod2_add_self]
    -- Extend va, vb to Fin n by setting index m to 0:
    let a' : Fin n → ZMod 2 := fun i => a i + a ⟨m, by omega⟩
    let b' : Fin n → ZMod 2 := fun j => b j + b ⟨m, by omega⟩
    have ha'_m : a' ⟨m, by omega⟩ = 0 := zmod2_add_self _
    have hb'_m : b' ⟨m, by omega⟩ = 0 := zmod2_add_self _
    have hshift : ∑ i : Fin n, ∑ j : Fin n, ind (i.val + j.val) * (a' i * b' j) =
        ∑ i : Fin n, ∑ j : Fin n, ind (i.val + j.val) * (a i * b j) := by
      have hexp : ∀ i j : Fin n, ind (i.val + j.val) * (a' i * b' j) =
          ind (i.val + j.val) * (a i * b j) +
          a i * b ⟨m, by omega⟩ * ind (i.val + j.val) +
          a ⟨m, by omega⟩ * b j * ind (i.val + j.val) +
          a ⟨m, by omega⟩ * b ⟨m, by omega⟩ * ind (i.val + j.val) := fun i j => by
        simp only [a', b']; ring
      simp_rw [hexp, Finset.sum_add_distrib]
      have hz1 : (∑ i : Fin n, ∑ j : Fin n, a i * b ⟨m, by omega⟩ * ind (i.val + j.val)) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, hind_sum_row i.val, mul_zero]
      have hz2 : (∑ i : Fin n, ∑ j : Fin n, a ⟨m, by omega⟩ * b j * ind (i.val + j.val)) = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun j _ => by
          have : ∀ i : Fin n, a ⟨m, by omega⟩ * b j * ind (i.val + j.val) =
              a ⟨m, by omega⟩ * b j * ind (j.val + i.val) := fun i => by rw [add_comm i.val j.val]
          simp_rw [this]; rw [← Finset.mul_sum, hind_sum_row j.val, mul_zero]
      have hz3 : (∑ i : Fin n, ∑ j : Fin n, a ⟨m, by omega⟩ * b ⟨m, by omega⟩ * ind (i.val + j.val)) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, hind_sum_row i.val, mul_zero]
      rw [hz1, hz2, hz3, add_zero, add_zero, add_zero]
    rw [hlhs, ← hshift]
    -- Drop the zero index m from both sums!
    have hdrop : ∀ f : Fin n → ZMod 2, f ⟨m, by omega⟩ = 0 →
        ∑ i : Fin n, f i = ∑ i : Fin m, f ⟨i.val, by have := i.isLt; omega⟩ := fun f hfm => by
      rw [Fin.sum_univ_castSucc]
      have hlast : Fin.last m = ⟨m, by omega⟩ := Fin.ext rfl
      rw [hlast, hfm, add_zero]
      rfl
    rw [hdrop _ (by simp [ha'_m])]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdrop _ (by simp [hb'_m])]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ind, a', b', va, vb]
    split_ifs <;> simp

private lemma crt_lift_and_proj (k : ℕ) (z : Vec (2 * (2 * k) + 2)) :
    let m := 2 * k
    let n := m + 1
    let w := (crtLiftMat k).mulVec z
    (∀ i : Fin m, w ⟨i.val, by have := i.isLt; omega⟩ + w ⟨m, by omega⟩ =
      z ⟨2 + i.val, by have := i.isLt; omega⟩) ∧
    (∑ i : Fin n, w ⟨i.val, by have := i.isLt; omega⟩) = z ⟨0, by omega⟩ ∧
    (∀ j : Fin m, w ⟨n + j.val, by have := j.isLt; omega⟩ + w ⟨n + m, by omega⟩ =
      z ⟨2 + m + j.val, by have := j.isLt; omega⟩) ∧
    (∑ j : Fin n, w ⟨n + j.val, by have := j.isLt; omega⟩) = z ⟨1, by omega⟩ := by
  intro m n w
  have ha_m : w ⟨m, by omega⟩ =
      z ⟨0, by omega⟩ + ∑ t : Fin m, z ⟨2 + t.val, by have := t.isLt; omega⟩ := by
    simp only [w, Matrix.mulVec, dotProduct, crtLiftMat, m]
    have hm_lt : 2 * k < 2 * k + 1 := by omega
    let e : Fin (2 * (2 * k) + 2) ≃ Fin (2 + (2 * k + 2 * k)) := finCongr (by omega)
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_add (a := 2), Fin.sum_univ_two, Fin.sum_univ_add (a := 2 * k)]
    have h0 : (e.symm (Fin.castAdd (2 * k + 2 * k) 0)).val = 0 := rfl
    have h1 : (e.symm (Fin.castAdd (2 * k + 2 * k) 1)).val = 1 := rfl
    have h0eq : e.symm (Fin.castAdd (2 * k + 2 * k) 0) = ⟨0, by omega⟩ := Fin.ext rfl
    simp only [hm_lt, ↓reduceIte]
    rw [h0, h1]
    have hA : (if (0 : ℕ) = 0 ∨ 2 ≤ 0 ∧ 0 < 2 + 2 * k then (1 : ZMod 2) else 0) = 1 := by simp
    have hB : (if (1 : ℕ) = 0 ∨ 2 ≤ 1 ∧ 1 < 2 + 2 * k then (1 : ZMod 2) else 0) = 0 := by simp
    rw [hA, hB, one_mul, zero_mul, add_zero, h0eq]
    have htail0 : ∑ t : Fin (2 * k),
        (if (e.symm (Fin.natAdd 2 (Fin.natAdd (2 * k) t))).val = 0 ∨
            2 ≤ (e.symm (Fin.natAdd 2 (Fin.natAdd (2 * k) t))).val ∧
              (e.symm (Fin.natAdd 2 (Fin.natAdd (2 * k) t))).val < 2 + 2 * k
          then (1 : ZMod 2) else 0) * z (e.symm (Fin.natAdd 2 (Fin.natAdd (2 * k) t))) = 0 :=
      Finset.sum_eq_zero fun t _ => by
        have hv : (e.symm (Fin.natAdd 2 (Fin.natAdd (2 * k) t))).val = 2 + 2 * k + t.val := by
          simp [e, Fin.natAdd]; omega
        have hnot : ¬ (2 + 2 * k + t.val = 0 ∨ 2 ≤ 2 + 2 * k + t.val ∧ 2 + 2 * k + t.val < 2 + 2 * k) := by omega
        rw [hv]; simp only [hnot, ↓reduceIte, zero_mul]
    rw [htail0, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have hv : (e.symm (Fin.natAdd 2 (Fin.castAdd (2 * k) t))).val = 2 + t.val := by
      simp [e, Fin.natAdd]
    have hlt := t.isLt
    have heq : e.symm (Fin.natAdd 2 (Fin.castAdd (2 * k) t)) = ⟨2 + t.val, by omega⟩ := Fin.ext hv
    rw [heq]; simp [hlt]
  have ha_i : ∀ i : Fin m, w ⟨i.val, by have := i.isLt; omega⟩ =
      z ⟨2 + i.val, by have := i.isLt; omega⟩ + w ⟨m, by omega⟩ := fun i => by
    rw [ha_m]
    have hi_lt : i.val < 2 * k + 1 := by have := i.isLt; omega
    have hi_ne : i.val ≠ 2 * k := by have := i.isLt; omega
    simp only [w, Matrix.mulVec, dotProduct, crtLiftMat, m]
    let e : Fin (2 * (2 * k) + 2) ≃ Fin (2 + (2 * k + 2 * k)) := finCongr (by omega)
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_add (a := 2), Fin.sum_univ_two, Fin.sum_univ_add (a := 2 * k)]
    have h0 : (e.symm (Fin.castAdd (2 * k + 2 * k) 0)).val = 0 := rfl
    have h1 : (e.symm (Fin.castAdd (2 * k + 2 * k) 1)).val = 1 := rfl
    have h0eq : e.symm (Fin.castAdd (2 * k + 2 * k) 0) = ⟨0, by omega⟩ := Fin.ext rfl
    simp only [hi_lt, hi_ne, ↓reduceIte]
    rw [h0, h1]
    have hA : (if (0 : ℕ) = 0 ∨ 2 ≤ 0 ∧ 0 < 2 + 2 * k ∧ 0 ≠ 2 + i.val then (1 : ZMod 2) else 0) = 1 := by simp
    have hB : (if (1 : ℕ) = 0 ∨ 2 ≤ 1 ∧ 1 < 2 + 2 * k ∧ 1 ≠ 2 + i.val then (1 : ZMod 2) else 0) = 0 := by simp
    rw [hA, hB, one_mul, zero_mul, add_zero, h0eq]
    have htail0 : ∑ t : Fin (2 * k),
        (if (e.symm (Fin.natAdd 2 (Fin.natAdd (2 * k) t))).val = 0 ∨
            2 ≤ (e.symm (Fin.natAdd 2 (Fin.natAdd (2 * k) t))).val ∧
              (e.symm (Fin.natAdd 2 (Fin.natAdd (2 * k) t))).val < 2 + 2 * k ∧
              (e.symm (Fin.natAdd 2 (Fin.natAdd (2 * k) t))).val ≠ 2 + i.val
          then (1 : ZMod 2) else 0) * z (e.symm (Fin.natAdd 2 (Fin.natAdd (2 * k) t))) = 0 :=
      Finset.sum_eq_zero fun t _ => by
        have hv : (e.symm (Fin.natAdd 2 (Fin.natAdd (2 * k) t))).val = 2 + 2 * k + t.val := by
          simp [e, Fin.natAdd]; omega
        have hnot : ¬ (2 + 2 * k + t.val = 0 ∨ 2 ≤ 2 + 2 * k + t.val ∧
            2 + 2 * k + t.val < 2 + 2 * k ∧ 2 + 2 * k + t.val ≠ 2 + i.val) := by omega
        rw [hv]; simp only [hnot, ↓reduceIte, zero_mul]
    rw [htail0, add_zero]
    have hmid : ∑ t : Fin (2 * k),
        (if (e.symm (Fin.natAdd 2 (Fin.castAdd (2 * k) t))).val = 0 ∨
            2 ≤ (e.symm (Fin.natAdd 2 (Fin.castAdd (2 * k) t))).val ∧
              (e.symm (Fin.natAdd 2 (Fin.castAdd (2 * k) t))).val < 2 + 2 * k ∧
              (e.symm (Fin.natAdd 2 (Fin.castAdd (2 * k) t))).val ≠ 2 + i.val
          then (1 : ZMod 2) else 0) * z (e.symm (Fin.natAdd 2 (Fin.castAdd (2 * k) t))) =
        z ⟨2 + i.val, by have := i.isLt; omega⟩ +
        ∑ t : Fin (2 * k), z ⟨2 + t.val, by have := t.isLt; omega⟩ := by
      have hterm : ∀ t : Fin (2 * k),
          (if (e.symm (Fin.natAdd 2 (Fin.castAdd (2 * k) t))).val = 0 ∨
              2 ≤ (e.symm (Fin.natAdd 2 (Fin.castAdd (2 * k) t))).val ∧
                (e.symm (Fin.natAdd 2 (Fin.castAdd (2 * k) t))).val < 2 + 2 * k ∧
                (e.symm (Fin.natAdd 2 (Fin.castAdd (2 * k) t))).val ≠ 2 + i.val
            then (1 : ZMod 2) else 0) * z (e.symm (Fin.natAdd 2 (Fin.castAdd (2 * k) t))) =
          z ⟨2 + t.val, by have := t.isLt; omega⟩ +
          if t = i then z ⟨2 + i.val, by have := i.isLt; omega⟩ else 0 := fun t => by
        have hv : (e.symm (Fin.natAdd 2 (Fin.castAdd (2 * k) t))).val = 2 + t.val := by
          simp [e, Fin.natAdd]
        have heq : e.symm (Fin.natAdd 2 (Fin.castAdd (2 * k) t)) = ⟨2 + t.val, by have := t.isLt; omega⟩ := Fin.ext hv
        rw [heq]
        by_cases hti : t = i
        · subst hti; simp [zmod2_add_self]
        · have hne : t.val ≠ i.val := fun h => hti (Fin.ext h)
          have hcond : 2 ≤ 2 + t.val ∧ 2 + t.val < 2 + 2 * k := by have := t.isLt; omega
          simp [hti, hne, hcond.1, hcond.2]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i]
      simp only [Finset.mem_univ, ↓reduceIte, add_comm]
    rw [hmid]; ring
  have hb_m : w ⟨n + m, by omega⟩ =
      z ⟨1, by omega⟩ + ∑ t : Fin m, z ⟨2 + m + t.val, by have := t.isLt; omega⟩ := by
    simp only [w, Matrix.mulVec, dotProduct, crtLiftMat, m, n]
    have hge : ¬ (2 * k + 1 + 2 * k < 2 * k + 1) := by omega
    have hsub : 2 * k + 1 + 2 * k - (2 * k + 1) = 2 * k := by omega
    let e : Fin (2 * (2 * k) + 2) ≃ Fin (2 + (2 * k + 2 * k)) := finCongr (by omega)
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_add (a := 2), Fin.sum_univ_two, Fin.sum_univ_add (a := 2 * k)]
    have h0 : (e.symm (Fin.castAdd (2 * k + 2 * k) 0)).val = 0 := rfl
    have h1 : (e.symm (Fin.castAdd (2 * k + 2 * k) 1)).val = 1 := rfl
    have h1eq : e.symm (Fin.castAdd (2 * k + 2 * k) 1) = ⟨1, by omega⟩ := Fin.ext rfl
    simp only [hge, hsub, ↓reduceIte]
    rw [h0, h1]
    have hA : (if (0 : ℕ) = 1 ∨ 2 + 2 * k ≤ 0 ∧ 0 < 2 + 2 * (2 * k) then (1 : ZMod 2) else 0) = 0 := by simp
    have hB : (if (1 : ℕ) = 1 ∨ 2 + 2 * k ≤ 1 ∧ 1 < 2 + 2 * (2 * k) then (1 : ZMod 2) else 0) = 1 := by simp
    rw [hA, hB, zero_mul, one_mul, zero_add, h1eq]
    have hmid0 : ∑ t : Fin (2 * k),
        (if (e.symm (Fin.natAdd 2 (Fin.castAdd (2 * k) t))).val = 1 ∨
            2 + 2 * k ≤ (e.symm (Fin.natAdd 2 (Fin.castAdd (2 * k) t))).val ∧
              (e.symm (Fin.natAdd 2 (Fin.castAdd (2 * k) t))).val < 2 + 2 * (2 * k)
          then (1 : ZMod 2) else 0) * z (e.symm (Fin.natAdd 2 (Fin.castAdd (2 * k) t))) = 0 :=
      Finset.sum_eq_zero fun t _ => by
        have hv : (e.symm (Fin.natAdd 2 (Fin.castAdd (2 * k) t))).val = 2 + t.val := by
          simp [e, Fin.natAdd]
        have htlt := t.isLt
        have hnot : ¬ (2 + t.val = 1 ∨ 2 + 2 * k ≤ 2 + t.val ∧ 2 + t.val < 2 + 2 * (2 * k)) := by omega
        rw [hv]; simp only [hnot, ↓reduceIte, zero_mul]
    rw [hmid0, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have hv : (e.symm (Fin.natAdd 2 (Fin.natAdd (2 * k) t))).val = 2 + 2 * k + t.val := by
      simp [e, Fin.natAdd]; omega
    have hlt := t.isLt
    have heq : e.symm (Fin.natAdd 2 (Fin.natAdd (2 * k) t)) = ⟨2 + 2 * k + t.val, by omega⟩ := Fin.ext hv
    rw [heq]; simp [show 2 + 2 * k + t.val < 2 + 2 * (2 * k) by omega]
  have hb_j : ∀ j : Fin m, w ⟨n + j.val, by have := j.isLt; omega⟩ =
      z ⟨2 + m + j.val, by have := j.isLt; omega⟩ + w ⟨n + m, by omega⟩ := fun j => by
    rw [hb_m]
    have hge : ¬ (2 * k + 1 + j.val < 2 * k + 1) := by omega
    have hsub : 2 * k + 1 + j.val - (2 * k + 1) = j.val := by omega
    have hj_ne : j.val ≠ 2 * k := by have := j.isLt; omega
    simp only [w, Matrix.mulVec, dotProduct, crtLiftMat, m, n]
    let e : Fin (2 * (2 * k) + 2) ≃ Fin (2 + (2 * k + 2 * k)) := finCongr (by omega)
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_add (a := 2), Fin.sum_univ_two, Fin.sum_univ_add (a := 2 * k)]
    have h0 : (e.symm (Fin.castAdd (2 * k + 2 * k) 0)).val = 0 := rfl
    have h1 : (e.symm (Fin.castAdd (2 * k + 2 * k) 1)).val = 1 := rfl
    have h1eq : e.symm (Fin.castAdd (2 * k + 2 * k) 1) = ⟨1, by omega⟩ := Fin.ext rfl
    simp only [hge, hsub, hj_ne, ↓reduceIte]
    rw [h0, h1]
    have hA : (if (0 : ℕ) = 1 ∨ 2 + 2 * k ≤ 0 ∧ 0 < 2 + 2 * (2 * k) ∧ 0 ≠ 2 + 2 * k + j.val
        then (1 : ZMod 2) else 0) = 0 := by simp
    have hB : (if (1 : ℕ) = 1 ∨ 2 + 2 * k ≤ 1 ∧ 1 < 2 + 2 * (2 * k) ∧ 1 ≠ 2 + 2 * k + j.val
        then (1 : ZMod 2) else 0) = 1 := by simp
    rw [hA, hB, zero_mul, one_mul, zero_add, h1eq]
    have hmid0 : ∑ t : Fin (2 * k),
        (if (e.symm (Fin.natAdd 2 (Fin.castAdd (2 * k) t))).val = 1 ∨
            2 + 2 * k ≤ (e.symm (Fin.natAdd 2 (Fin.castAdd (2 * k) t))).val ∧
              (e.symm (Fin.natAdd 2 (Fin.castAdd (2 * k) t))).val < 2 + 2 * (2 * k) ∧
              (e.symm (Fin.natAdd 2 (Fin.castAdd (2 * k) t))).val ≠ 2 + 2 * k + j.val
          then (1 : ZMod 2) else 0) * z (e.symm (Fin.natAdd 2 (Fin.castAdd (2 * k) t))) = 0 :=
      Finset.sum_eq_zero fun t _ => by
        have hv : (e.symm (Fin.natAdd 2 (Fin.castAdd (2 * k) t))).val = 2 + t.val := by
          simp [e, Fin.natAdd]
        have htlt := t.isLt
        have hnot : ¬ (2 + t.val = 1 ∨ 2 + 2 * k ≤ 2 + t.val ∧ 2 + t.val < 2 + 2 * (2 * k) ∧
            2 + t.val ≠ 2 + 2 * k + j.val) := by omega
        rw [hv]; simp only [hnot, ↓reduceIte, zero_mul]
    rw [hmid0, zero_add]
    have htail : ∑ t : Fin (2 * k),
        (if (e.symm (Fin.natAdd 2 (Fin.natAdd (2 * k) t))).val = 1 ∨
            2 + 2 * k ≤ (e.symm (Fin.natAdd 2 (Fin.natAdd (2 * k) t))).val ∧
              (e.symm (Fin.natAdd 2 (Fin.natAdd (2 * k) t))).val < 2 + 2 * (2 * k) ∧
              (e.symm (Fin.natAdd 2 (Fin.natAdd (2 * k) t))).val ≠ 2 + 2 * k + j.val
          then (1 : ZMod 2) else 0) * z (e.symm (Fin.natAdd 2 (Fin.natAdd (2 * k) t))) =
        z ⟨2 + 2 * k + j.val, by have := j.isLt; omega⟩ +
        ∑ t : Fin (2 * k), z ⟨2 + 2 * k + t.val, by have := t.isLt; omega⟩ := by
      have hterm : ∀ t : Fin (2 * k),
          (if (e.symm (Fin.natAdd 2 (Fin.natAdd (2 * k) t))).val = 1 ∨
              2 + 2 * k ≤ (e.symm (Fin.natAdd 2 (Fin.natAdd (2 * k) t))).val ∧
                (e.symm (Fin.natAdd 2 (Fin.natAdd (2 * k) t))).val < 2 + 2 * (2 * k) ∧
                (e.symm (Fin.natAdd 2 (Fin.natAdd (2 * k) t))).val ≠ 2 + 2 * k + j.val
            then (1 : ZMod 2) else 0) * z (e.symm (Fin.natAdd 2 (Fin.natAdd (2 * k) t))) =
          z ⟨2 + 2 * k + t.val, by have := t.isLt; omega⟩ +
          if t = j then z ⟨2 + 2 * k + j.val, by have := j.isLt; omega⟩ else 0 := fun t => by
        have hv : (e.symm (Fin.natAdd 2 (Fin.natAdd (2 * k) t))).val = 2 + 2 * k + t.val := by
          simp [e, Fin.natAdd]; omega
        have heq : e.symm (Fin.natAdd 2 (Fin.natAdd (2 * k) t)) = ⟨2 + 2 * k + t.val, by have := t.isLt; omega⟩ := Fin.ext hv
        rw [heq]
        by_cases htj : t = j
        · subst htj
          have hne1 : 2 + 2 * k + t.val ≠ 1 := by omega
          simp [hne1, zmod2_add_self]
        · have hne : t.val ≠ j.val := fun h => htj (Fin.ext h)
          have hcond : 2 + 2 * k ≤ 2 + 2 * k + t.val ∧ 2 + 2 * k + t.val < 2 + 2 * (2 * k) := by
            have := t.isLt; omega
          simp [htj, hne, hcond.1, hcond.2]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j]
      simp only [Finset.mem_univ, ↓reduceIte, add_comm]
    rw [htail]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; rw [ha_i i, add_assoc, zmod2_add_self, add_zero]
  · rw [Fin.sum_univ_castSucc]
    have hlast : (⟨(Fin.last m).val, by omega⟩ : Fin (2 * n)) = ⟨m, by omega⟩ := Fin.ext rfl
    rw [hlast]
    have hsum_i : ∑ i : Fin m, w ⟨i.val, by have := i.isLt; omega⟩ =
        ∑ i : Fin m, z ⟨2 + i.val, by have := i.isLt; omega⟩ := by
      calc ∑ i : Fin m, w ⟨i.val, by have := i.isLt; omega⟩
          = ∑ i : Fin m, (z ⟨2 + i.val, by have := i.isLt; omega⟩ + w ⟨m, by omega⟩) :=
              Finset.sum_congr rfl fun i _ => ha_i i
        _ = (∑ i : Fin m, z ⟨2 + i.val, by have := i.isLt; omega⟩) + ∑ _i : Fin m, w ⟨m, by omega⟩ :=
              Finset.sum_add_distrib
        _ = ∑ i : Fin m, z ⟨2 + i.val, by have := i.isLt; omega⟩ := by
              rw [sum_zmod2_const_even k, add_zero]
    change (∑ i : Fin m, w ⟨i.val, by have := i.isLt; omega⟩) + w ⟨m, by omega⟩ = z ⟨0, by omega⟩
    rw [hsum_i, ha_m]
    calc (∑ t : Fin m, z ⟨2 + t.val, by have := t.isLt; omega⟩) +
          (z ⟨0, by omega⟩ + ∑ t : Fin m, z ⟨2 + t.val, by have := t.isLt; omega⟩)
        = z ⟨0, by omega⟩ + ((∑ t : Fin m, z ⟨2 + t.val, by have := t.isLt; omega⟩) +
            ∑ t : Fin m, z ⟨2 + t.val, by have := t.isLt; omega⟩) := by ring
      _ = z ⟨0, by omega⟩ := by rw [zmod2_add_self, add_zero]
  · intro j; rw [hb_j j, add_assoc, zmod2_add_self, add_zero]
  · rw [Fin.sum_univ_castSucc]
    have hlast : (⟨n + (Fin.last m).val, by omega⟩ : Fin (2 * n)) = ⟨n + m, by omega⟩ := Fin.ext rfl
    rw [hlast]
    have hsum_j : ∑ j : Fin m, w ⟨n + j.val, by have := j.isLt; omega⟩ =
        ∑ j : Fin m, z ⟨2 + m + j.val, by have := j.isLt; omega⟩ := by
      calc ∑ j : Fin m, w ⟨n + j.val, by have := j.isLt; omega⟩
          = ∑ j : Fin m, (z ⟨2 + m + j.val, by have := j.isLt; omega⟩ + w ⟨n + m, by omega⟩) :=
              Finset.sum_congr rfl fun j _ => hb_j j
        _ = (∑ j : Fin m, z ⟨2 + m + j.val, by have := j.isLt; omega⟩) + ∑ _j : Fin m, w ⟨n + m, by omega⟩ :=
              Finset.sum_add_distrib
        _ = ∑ j : Fin m, z ⟨2 + m + j.val, by have := j.isLt; omega⟩ := by
              rw [sum_zmod2_const_even k, add_zero]
    change (∑ j : Fin m, w ⟨n + j.val, by have := j.isLt; omega⟩) + w ⟨n + m, by omega⟩ = z ⟨1, by omega⟩
    rw [hsum_j, hb_m]
    calc (∑ t : Fin m, z ⟨2 + m + t.val, by have := t.isLt; omega⟩) +
          (z ⟨1, by omega⟩ + ∑ t : Fin m, z ⟨2 + m + t.val, by have := t.isLt; omega⟩)
        = z ⟨1, by omega⟩ + ((∑ t : Fin m, z ⟨2 + m + t.val, by have := t.isLt; omega⟩) +
            ∑ t : Fin m, z ⟨2 + m + t.val, by have := t.isLt; omega⟩) := by ring
      _ = z ⟨1, by omega⟩ := by rw [zmod2_add_self, add_zero]

lemma crt_forward_eq_andDirectSum (k : ℕ) :
    linCompose (crtLiftMat k) (crtProjOutMat k) (cycMul (2 * k + 1)) =
    andDirectSum (cycQuotMul (2 * k)) := by
  funext r z
  let m := 2 * k
  let n := m + 1
  let w := (crtLiftMat k).mulVec z
  let a : Fin n → ZMod 2 := fun i => w ⟨i.val, by have := i.isLt; omega⟩
  let b : Fin n → ZMod 2 := fun j => w ⟨n + j.val, by have := j.isLt; omega⟩
  rcases crt_lift_and_proj k z with ⟨hva, hua, hvb, hub⟩
  rcases crt_mul_ring_identity k a b with ⟨hprod0, hprodr⟩
  refine Fin.cases ?_ ?_ r
  · -- r = 0:
    change ∑ c : Fin n, crtProjOutMat k 0 c * cycMul n c w = z ⟨0, by omega⟩ * z ⟨1, by omega⟩
    have h1 : ∀ c : Fin n, crtProjOutMat k 0 c = 1 := fun c => by simp [crtProjOutMat]
    simp_rw [h1, one_mul]
    exact hprod0.trans (by rw [hua, hub])
  · -- r = j.succ:
    intro j
    change ∑ c : Fin n, crtProjOutMat k j.succ c * cycMul n c w = cycQuotMul m j (tail2 z)
    have hsum2 : ∑ c : Fin n, crtProjOutMat k j.succ c * cycMul n c w =
        cycMul n ⟨j.val, by have := j.isLt; omega⟩ w + cycMul n ⟨m, by omega⟩ w := by
      have hterm : ∀ c : Fin n, crtProjOutMat k j.succ c * cycMul n c w =
          (if c = ⟨j.val, by have := j.isLt; omega⟩ then cycMul n c w else 0) +
          (if c = ⟨m, by omega⟩ then cycMul n c w else 0) := fun c => by
        have hne : j.val ≠ m := by have := j.isLt; omega
        simp only [crtProjOutMat, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        by_cases h1 : c = ⟨j.val, by have := j.isLt; omega⟩
        · subst h1; simp [m, hne]
        · by_cases h2 : c = ⟨m, by omega⟩
          · subst h2; simp [m, hne.symm]
          · have hc1 : c.val ≠ j.val := fun h => h1 (Fin.ext h)
            have hc2 : c.val ≠ 2 * k := fun h => h2 (Fin.ext h)
            simp [h1, h2, hc1, hc2]
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum2]
    have hr := hprodr j
    have hlhs_eq : cycMul n ⟨j.val, by have := j.isLt; omega⟩ w + cycMul n ⟨m, by omega⟩ w =
        (∑ i : Fin n, ∑ t : Fin n, if (i.val + t.val) % n = j.val then a i * b t else 0) +
        (∑ i : Fin n, ∑ t : Fin n, if (i.val + t.val) % n = m then a i * b t else 0) := rfl
    rw [hlhs_eq, hr]
    unfold cycQuotMul
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
    split_ifs
    · dsimp only [a, b, w, m, n]
      rw [hva i, hvb t]
      simp only [tail2]
      congr 1
      · congr 1; ext; dsimp; omega
      · congr 1; ext; dsimp; omega
    · rfl

lemma crt_backward_eq_cycMul (k : ℕ) :
    linCompose (crtProjInMat k) (crtLiftOutMat k) (andDirectSum (cycQuotMul (2 * k))) =
    cycMul (2 * k + 1) := by
  funext r z
  let m := 2 * k
  let n := m + 1
  let a : Fin n → ZMod 2 := fun i => z ⟨i.val, by have := i.isLt; omega⟩
  let b : Fin n → ZMod 2 := fun j => z ⟨n + j.val, by have := j.isLt; omega⟩
  let w := (crtProjInMat k).mulVec z
  have hw0 : w ⟨0, by omega⟩ = ∑ i : Fin n, a i := by
    simp only [w, Matrix.mulVec, dotProduct, crtProjInMat, m, n]
    let e : Fin (2 * (2 * k + 1)) ≃ Fin ((2 * k + 1) + (2 * k + 1)) := finCongr (by omega)
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_add (a := 2 * k + 1)]
    have hr0 : ∑ j : Fin (2 * k + 1),
        (if (e.symm (Fin.natAdd (2 * k + 1) j)).val < 2 * k + 1 then (1 : ZMod 2) else 0) *
        z (e.symm (Fin.natAdd (2 * k + 1) j)) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have hv : (e.symm (Fin.natAdd (2 * k + 1) j)).val = 2 * k + 1 + j.val := by simp [e, Fin.natAdd]
        have hnot : ¬ (2 * k + 1 + j.val < 2 * k + 1) := by omega
        rw [hv]; simp [hnot]
    simp only [↓reduceIte, hr0, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hv : (e.symm (Fin.castAdd (2 * k + 1) i)).val = i.val := rfl
    have hilt := i.isLt
    have heq : e.symm (Fin.castAdd (2 * k + 1) i) = ⟨i.val, by omega⟩ := Fin.ext hv
    rw [heq]; simp [hilt, a]
  have hw1 : w ⟨1, by omega⟩ = ∑ j : Fin n, b j := by
    simp only [w, Matrix.mulVec, dotProduct, crtProjInMat, m, n]
    let e : Fin (2 * (2 * k + 1)) ≃ Fin ((2 * k + 1) + (2 * k + 1)) := finCongr (by omega)
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_add (a := 2 * k + 1)]
    have hl0 : ∑ i : Fin (2 * k + 1),
        (if 2 * k + 1 ≤ (e.symm (Fin.castAdd (2 * k + 1) i)).val then (1 : ZMod 2) else 0) *
        z (e.symm (Fin.castAdd (2 * k + 1) i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have hv : (e.symm (Fin.castAdd (2 * k + 1) i)).val = i.val := rfl
        have hnot : ¬ (2 * k + 1 ≤ i.val) := by have := i.isLt; omega
        rw [hv]; simp [hnot]
    simp only [one_ne_zero, ↓reduceIte, hl0, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hv : (e.symm (Fin.natAdd (2 * k + 1) j)).val = 2 * k + 1 + j.val := by simp [e, Fin.natAdd]
    have heq : e.symm (Fin.natAdd (2 * k + 1) j) = ⟨2 * k + 1 + j.val, by have := j.isLt; omega⟩ := Fin.ext hv
    rw [heq]; simp [b, m, n]
  have hwa : ∀ i : Fin m, w ⟨2 + i.val, by have := i.isLt; omega⟩ =
      a ⟨i.val, by have := i.isLt; omega⟩ + a ⟨m, by omega⟩ := fun i => by
    simp only [w, Matrix.mulVec, dotProduct, crtProjInMat, m, n]
    have h0 : 2 + i.val ≠ 0 := by omega
    have h1 : 2 + i.val ≠ 1 := by omega
    have hlt : 2 + i.val < 2 + 2 * k := by have := i.isLt; omega
    have hsub : 2 + i.val - 2 = i.val := by omega
    simp only [h0, h1, hlt, hsub, ↓reduceIte]
    have hne : i.val ≠ 2 * k := by have := i.isLt; omega
    have hterm : ∀ c : Fin (2 * (2 * k + 1)),
        (if c.val = i.val ∨ c.val = 2 * k then (1 : ZMod 2) else 0) * z c =
        (if c = ⟨i.val, by have := i.isLt; omega⟩ then z c else 0) +
        (if c = ⟨2 * k, by omega⟩ then z c else 0) := fun c => by
      by_cases h1 : c = ⟨i.val, by have := i.isLt; omega⟩
      · subst h1; simp [hne]
      · by_cases h2 : c = ⟨2 * k, by omega⟩
        · subst h2; simp [hne.symm]
        · have hc1 : c.val ≠ i.val := fun h => h1 (Fin.ext h)
          have hc2 : c.val ≠ 2 * k := fun h => h2 (Fin.ext h)
          simp [h1, h2, hc1, hc2]
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
  have hwb : ∀ j : Fin m, w ⟨2 + m + j.val, by have := j.isLt; omega⟩ =
      b ⟨j.val, by have := j.isLt; omega⟩ + b ⟨m, by omega⟩ := fun j => by
    simp only [w, Matrix.mulVec, dotProduct, crtProjInMat, m, n]
    have h0 : 2 + 2 * k + j.val ≠ 0 := by omega
    have h1 : 2 + 2 * k + j.val ≠ 1 := by omega
    have hnot : ¬ (2 + 2 * k + j.val < 2 + 2 * k) := by omega
    have hsub : 2 + 2 * k + j.val - (2 + 2 * k) = j.val := by omega
    simp only [h0, h1, hnot, hsub, ↓reduceIte]
    have hne : j.val ≠ 2 * k := by have := j.isLt; omega
    have hterm : ∀ c : Fin (2 * (2 * k + 1)),
        (if c.val = 2 * k + 1 + j.val ∨ c.val = 2 * k + 1 + 2 * k then (1 : ZMod 2) else 0) * z c =
        (if c = ⟨2 * k + 1 + j.val, by have := j.isLt; omega⟩ then z c else 0) +
        (if c = ⟨2 * k + 1 + 2 * k, by omega⟩ then z c else 0) := fun c => by
      by_cases h1 : c = ⟨2 * k + 1 + j.val, by have := j.isLt; omega⟩
      · subst h1; simp [hne]
      · by_cases h2 : c = ⟨2 * k + 1 + 2 * k, by omega⟩
        · subst h2; simp [hne.symm]
        · have hc1 : c.val ≠ 2 * k + 1 + j.val := fun h => h1 (Fin.ext h)
          have hc2 : c.val ≠ 2 * k + 1 + 2 * k := fun h => h2 (Fin.ext h)
          simp [h1, h2, hc1, hc2]
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
  rcases crt_mul_ring_identity k a b with ⟨hprod0, hprodr⟩
  have hds0 : andDirectSum (cycQuotMul m) 0 w = ∑ c : Fin n, cycMul n c z := by
    change w ⟨0, by omega⟩ * w ⟨1, by omega⟩ = _
    rw [hw0, hw1, ← hprod0]; rfl
  have hdsj : ∀ j : Fin m, andDirectSum (cycQuotMul m) j.succ w =
      cycMul n ⟨j.val, by have := j.isLt; omega⟩ z + cycMul n ⟨m, by omega⟩ z := fun j => by
    change cycQuotMul m j (tail2 w) =
      (∑ i : Fin n, ∑ t : Fin n, if (i.val + t.val) % n = j.val then a i * b t else 0) +
      (∑ i : Fin n, ∑ t : Fin n, if (i.val + t.val) % n = m then a i * b t else 0)
    rw [hprodr j]
    unfold cycQuotMul
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
    split_ifs
    · have hi : tail2 w ⟨i.val, by have := i.isLt; omega⟩ = a ⟨i.val, by have := i.isLt; omega⟩ + a ⟨m, by omega⟩ := by
        simpa [tail2, add_comm] using hwa i
      have ht : tail2 w ⟨m + t.val, by have := t.isLt; omega⟩ = b ⟨t.val, by have := t.isLt; omega⟩ + b ⟨m, by omega⟩ := by
        simpa [tail2, add_comm, add_left_comm] using hwb t
      rw [hi, ht]
    · rfl
  -- Evaluate output r via crtLiftOutMat:
  change ∑ c : Fin n, crtLiftOutMat k r c * andDirectSum (cycQuotMul m) c w = cycMul n r z
  have hsum_all : ∑ c : Fin n, andDirectSum (cycQuotMul m) c w = cycMul n ⟨m, by omega⟩ z := by
    rw [Fin.sum_univ_succ, hds0]
    simp_rw [hdsj]
    rw [Finset.sum_add_distrib, sum_zmod2_const_even k, add_zero]
    rw [Fin.sum_univ_castSucc]
    have hlast : Fin.last m = ⟨m, by omega⟩ := Fin.ext rfl
    rw [hlast]
    set S := ∑ j : Fin m, cycMul n ⟨j.val, by have := j.isLt; omega⟩ z
    calc (S + cycMul n ⟨m, by omega⟩ z) + S
        = cycMul n ⟨m, by omega⟩ z + (S + S) := by ring
      _ = cycMul n ⟨m, by omega⟩ z := by rw [zmod2_add_self, add_zero]
  by_cases hrm : r.val = m
  · have hrm' : r = ⟨m, by omega⟩ := Fin.ext hrm
    rw [hrm']
    have h1 : ∀ c : Fin n, crtLiftOutMat k ⟨m, by omega⟩ c = 1 := fun c => by simp [crtLiftOutMat, m]
    simp_rw [h1, one_mul]
    exact hsum_all
  · have hr_lt : r.val < m := by have := r.isLt; omega
    let r' : Fin m := ⟨r.val, hr_lt⟩
    have hterm : ∀ c : Fin n, crtLiftOutMat k r c * andDirectSum (cycQuotMul m) c w =
        andDirectSum (cycQuotMul m) c w +
        if c = r'.succ then andDirectSum (cycQuotMul m) r'.succ w else 0 := fun c => by
      simp only [crtLiftOutMat, show r.val ≠ 2 * k from hrm, ↓reduceIte]
      by_cases hc : c = r'.succ
      · subst hc; simp [r', zmod2_add_self]
      · have hcv : c.val ≠ r.val + 1 := fun h => hc (Fin.ext (by simp [r', h]))
        simp [hc, hcv]
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum_all, hdsj r']
    have hr_eq : (⟨r'.val, by omega⟩ : Fin n) = r := Fin.ext rfl
    rw [hr_eq]
    calc cycMul n ⟨m, by omega⟩ z + (cycMul n r z + cycMul n ⟨m, by omega⟩ z)
        = cycMul n r z + (cycMul n ⟨m, by omega⟩ z + cycMul n ⟨m, by omega⟩ z) := by ring
      _ = cycMul n r z := by rw [zmod2_add_self, add_zero]

/-- **Headline Theorem 4A (General Odd-`n` CRT Splitting Lower Bound):**
For ALL `k : ℕ`, any unrestricted circuit computing `CycMul_{2k+1}` yields a circuit of size
at most `mcSize - 1` computing `cycQuotMul (2*k)`! -/
theorem mc_cycMul_odd_ge (k : ℕ) (C : MCCircuit (2 * (2 * k + 1)) (2 * k + 1))
    (hC : C.computes (cycMul (2 * k + 1))) :
    ∃ C' : MCCircuit (2 * (2 * k)) (2 * k),
      C'.mcSize + 1 ≤ C.mcSize ∧ C'.computes (cycQuotMul (2 * k)) := by
  rcases mc_linCompose_le (crtLiftMat k) (crtProjOutMat k) C hC with ⟨C1, hsz1, hC1⟩
  rw [crt_forward_eq_andDirectSum k] at hC1
  rcases mc_and_directSum_ge C1 hC1 with ⟨C', hle, hC'⟩
  exact ⟨C', by omega, hC'⟩

/-- **General Odd-`n` CRT Splitting Upper Bound (`MCCircuit` and `HasDepth1QMC`):** -/
theorem mc_cycMul_odd_le (k : ℕ) (C : MCCircuit (2 * (2 * k)) (2 * k))
    (hC : C.computes (cycQuotMul (2 * k))) :
    ∃ C' : MCCircuit (2 * (2 * k + 1)) (2 * k + 1),
      C'.mcSize = C.mcSize + 1 ∧ C'.computes (cycMul (2 * k + 1)) := by
  rcases mc_and_directSum_le C hC with ⟨C1, hsz1, _, hC1⟩
  rcases mc_linCompose_le (crtProjInMat k) (crtLiftOutMat k) C1 hC1 with ⟨C', hsz', hC'⟩
  rw [crt_backward_eq_cycMul k] at hC'
  exact ⟨C', by omega, hC'⟩

theorem qmc_cycMul_odd_le (k s : ℕ) (h : HasDepth1QMC (cycQuotMul (2 * k)) s) :
    HasDepth1QMC (cycMul (2 * k + 1)) (s + 1) := by
  have h1 := qmc_and_directSum_le h
  have h2 := qmc_linCompose_le (crtProjInMat k) (crtLiftOutMat k) h1
  rwa [crt_backward_eq_cycMul k] at h2

/-- `cycQuotMul 4` coincides identically with `polyMul4 ![1, 1, 1, 1]` (i.e. `𝔽₂[x]/(x⁴+x³+x²+x+1)`). -/
lemma cycQuotMul_four_eq_polyMul4 : cycQuotMul 4 = polyMul4 ![1, 1, 1, 1] := by
  funext k z
  unfold cycQuotMul polyMul4 bilinMap bilinForm polyMulMat4
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, splitLeft, splitRight]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hcoeff : polyPow4 ![1, 1, 1, 1] (i.val + j.val) k =
      if (i.val + j.val) % 5 = k.val ∨ (i.val + j.val) % 5 = 4 then 1 else 0 := by
    revert i j k; decide
  rw [hcoeff]
  have hL : z ⟨i.val, by have := i.isLt; omega⟩ = z (Fin.castAdd 4 i) := rfl
  have hR : z ⟨4 + j.val, by have := j.isLt; omega⟩ = z (Fin.natAdd 4 j) := rfl
  rw [hL, hR]
  split_ifs <;> ring

/-- **Headline Theorem 5 (Exact Unrestricted Binary `MC(CycMul₅) = 10`):**
1. Every unrestricted arbitrary-depth XOR–AND circuit computing `CycMul₅` uses at least `10` `AND` gates.
2. Every full 16-gate `B₂` circuit computing `CycMul₅` uses at least `10` nonlinear gates.
3. No depth-1 quadratic circuit of size `9` computes `CycMul₅`.
4. There exists an explicit depth-1 quadratic circuit of size `10` computing `CycMul₅`. -/
theorem mc_cycMul5_ge_10 (C : MCCircuit 10 5) (hC : C.computes (cycMul 5)) :
    10 ≤ C.mcSize := by
  rcases mc_cycMul_odd_ge 2 C hC with ⟨C', hle, hC'⟩
  rw [cycQuotMul_four_eq_polyMul4] at hC'
  have h9 := mc_gf16_poly_ge_9 ![1, 1, 1, 1] isIrred4_allOnes C' hC'
  omega

theorem b2_nl_cycMul5_ge_10 (C : B2Circuit 10 5) (hC : C.computes (cycMul 5)) :
    10 ≤ C.nlCount := by
  rcases b2Circuit_to_mcCircuit C hC with ⟨C', hsz, hC'⟩
  have h10 := mc_cycMul5_ge_10 C' hC'
  omega

theorem not_qmc_cycMul5_9 : ¬ HasDepth1QMC (cycMul 5) 9 := by
  rintro ⟨C, hsz, _, hC⟩
  have h10 := mc_cycMul5_ge_10 C hC
  omega

theorem mc_cycMul5_le_10 : HasDepth1QMC (cycMul 5) 10 := by
  have h9 : HasDepth1QMC (cycQuotMul 4) 9 := by
    rw [cycQuotMul_four_eq_polyMul4]
    exact mc_gf16_poly_le_9 ![1, 1, 1, 1]
  exact qmc_cycMul_odd_le 2 9 h9

theorem b2_nl_cycMul5_le_10 :
    ∃ C : B2Circuit 10 5, C.nlCount = 10 ∧ C.computes (cycMul 5) := by
  rcases mc_cycMul5_le_10 with ⟨C, hsz, _, hC⟩
  rcases mcCircuit_to_b2Circuit (by omega : 0 < 10) C hC with ⟨C', hnl, hC'⟩
  exact ⟨C', hnl.trans hsz, hC'⟩

/-! ### Exact `MC(GF(4)) = 3` and Exact `MC(CycMul₃) = qMC(CycMul₃) = B2.nlCount(CycMul₃) = 4` -/

private lemma cycQuotMul2_all_rk4 (c : Fin 2 → ZMod 2) (hc : c ≠ 0) :
    quadRank (linComb c (cycQuotMul 2)) = 4 := by
  unfold quadRank
  rw [rank_eq_full_iff_mulVec_inj]
  have hdec : ∀ (cm : Fin 4) (vm : Fin 16),
      cm.val ≠ 0 →
      (∀ i : Fin 4, ∑ j : Fin 4,
        polarMat (linComb (natToVec 2 cm.val) (cycQuotMul 2)) i j * natToVec 4 vm.val j = 0) →
      vm.val = 0 := by
    decide
  intro v hv
  let cm : Fin 4 := ⟨vecToNat c, vecToNat_lt c⟩
  let vm : Fin 16 := ⟨vecToNat v, vecToNat_lt v⟩
  have hc_eq : natToVec 2 cm.val = c := natToVec_vecToNat c
  have hv_eq : natToVec 4 vm.val = v := natToVec_vecToNat v
  have hcm_ne : cm.val ≠ 0 := mt (vecToNat_eq_zero_iff c).mp hc
  have hvm0 : vm.val = 0 := hdec cm vm hcm_ne fun i => by
    have hi := congr_fun hv i
    simpa [hc_eq, hv_eq, Matrix.mulVec, dotProduct] using hi
  exact (vecToNat_eq_zero_iff v).mp hvm0

private lemma polarMat_aff_zero {n : ℕ} (c : ZMod 2) (u : Vec n) :
    polarMat (fun x : Vec n => c + dotProduct u x) = 0 := by
  ext i j
  unfold polarMat polarForm
  simp only [Matrix.zero_apply, dotProduct_zero, dotProduct_add, add_zero]
  have h2 : (2 : ZMod 2) = 0 := rfl
  calc c + (dotProduct u (Pi.single i 1) + dotProduct u (Pi.single j 1)) +
        (c + dotProduct u (Pi.single i 1)) +
        (c + dotProduct u (Pi.single j 1)) + c
      = 2 * (2 * c + dotProduct u (Pi.single i 1) + dotProduct u (Pi.single j 1)) := by ring
    _ = 0 := by rw [h2, zero_mul]

private lemma rank_wedgeMat_le_two {n : ℕ} (u v : Vec n) : (wedgeMat u v).rank ≤ 2 := by
  have heq : wedgeMat u v = outerMat u v + outerMat v u := by ext i j; rfl
  rw [heq]
  exact (rank_add_le _ _).trans (Nat.add_le_add (rank_outerMat_le_one u v) (rank_outerMat_le_one v u))

/-- **Exact Unrestricted Lower Bound `MC(GF(4)) ≥ 3` (`cycQuotMul 2`):**
In any `≤ 2`-gate circuit with `2` outputs, some nonzero linear combination of the `2` outputs
eliminates the second gate, leaving an affine + at-most-1-product function of polar rank `≤ 2 < 4`! -/
theorem mc_gf4_ge_3 (C : MCCircuit 4 2) (hC : C.computes (cycQuotMul 2)) :
    3 ≤ C.mcSize := by
  by_contra hlt
  -- Helper: any function `f = aff + β * (aff1 * aff2)` has `quadRank f ≤ 2`!
  have hrk_le2 : ∀ (c0 c1 c2 β : ZMod 2) (u0 u1 u2 : Vec 4),
      quadRank (fun x : Vec 4 => c0 + dotProduct u0 x + β * ((c1 + dotProduct u1 x) * (c2 + dotProduct u2 x))) ≤ 2 := by
    intro c0 c1 c2 β u0 u1 u2
    unfold quadRank
    have hpm : polarMat (fun x : Vec 4 => c0 + dotProduct u0 x + β * ((c1 + dotProduct u1 x) * (c2 + dotProduct u2 x))) =
        β • wedgeMat u1 u2 := by
      have h1 : (fun x : Vec 4 => c0 + dotProduct u0 x + β * ((c1 + dotProduct u1 x) * (c2 + dotProduct u2 x))) =
          (fun x => c0 + dotProduct u0 x) + β • (fun x => (c1 + dotProduct u1 x) * (c2 + dotProduct u2 x)) := rfl
      rw [h1, polarMat_add, polarMat_aff_zero c0 u0, zero_add, polarMat_smul, polarMat_aff_mul]
    rw [hpm]
    rcases zmod2_eq_zero_or_one β with rfl | rfl
    · simp
    · rw [one_smul]; exact rank_wedgeMat_le_two u1 u2
  -- Extract a nonzero combination `c : Fin 2 → ZMod 2` using at most 1 gate!
  rcases C with ⟨s, P, outs⟩
  dsimp only [MCCircuit.mcSize] at hlt
  match s, P, outs, hC, hlt with
  | 0, .empty, outs, hC, _ =>
      have h0 : linComb ![1, 0] (cycQuotMul 2) =
          fun x : Vec 4 => (outs 0).const + dotProduct (outs 0).mask x +
            0 * ((0 + dotProduct 0 x) * (0 + dotProduct 0 x)) := by
        ext x
        have hx := hC x 0
        simp only [linComb, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, zero_mul, add_zero, ← hx,
          MCCircuit.eval, MCProgram.allWires, MCAffine.eval, dotProduct]
      have h4 := cycQuotMul2_all_rk4 ![1, 0] (by decide)
      rw [h0] at h4
      have h2 := hrk_le2 (outs 0).const 0 0 0 (outs 0).mask 0 0
      omega
  | 1, .gate .empty g0, outs, hC, _ =>
      have h0 : linComb ![1, 0] (cycQuotMul 2) =
          fun x : Vec 4 => (outs 0).const + dotProduct (fun i : Fin 4 => (outs 0).mask i.castSucc) x +
            (outs 0).mask (Fin.last 4) * ((g0.lhs.const + dotProduct g0.lhs.mask x) *
              (g0.rhs.const + dotProduct g0.rhs.mask x)) := by
        ext x
        have hx := hC x 0
        have hlc : linComb ![1, 0] (cycQuotMul 2) x = cycQuotMul 2 0 x := by
          simp [linComb, Fin.sum_univ_two]
        rw [hlc, ← hx]
        simp only [MCCircuit.eval, MCProgram.allWires, MCAffine.eval, Fin.sum_univ_castSucc,
          Fin.snoc_castSucc, Fin.snoc_last, dotProduct]
        ring
      have h4 := cycQuotMul2_all_rk4 ![1, 0] (by decide)
      rw [h0] at h4
      have h2 := hrk_le2 (outs 0).const g0.lhs.const g0.rhs.const ((outs 0).mask (Fin.last 4))
        (fun i => (outs 0).mask i.castSucc) g0.lhs.mask g0.rhs.mask
      omega
  | 2, .gate (.gate .empty g0) g1, outs, hC, _ =>
      -- Pigeonhole on the 2 last-gate bits (outs 0).mask (Fin.last 5) and (outs 1).mask (Fin.last 5)!
      let m0 := (outs 0).mask (Fin.last 5)
      let m1 := (outs 1).mask (Fin.last 5)
      have hex_c : ∃ c : Fin 2 → ZMod 2, c ≠ 0 ∧ c 0 * m0 + c 1 * m1 = 0 := by
        rcases zmod2_eq_zero_or_one m0 with h0 | h0 <;> rcases zmod2_eq_zero_or_one m1 with h1 | h1
        · exact ⟨![1, 0], by decide, by simp [h0]⟩
        · exact ⟨![1, 0], by decide, by simp [h0]⟩
        · exact ⟨![0, 1], by decide, by simp [h1]⟩
        · exact ⟨![1, 1], by decide, by simp [h0, h1, zmod2_add_self]⟩
      rcases hex_c with ⟨c, hc_ne, hc_kill⟩
      let combOut : MCAffine 6 := mcAffineLinComb c outs
      have hlast0 : combOut.mask (Fin.last 5) = 0 := by
        simp only [combOut, mcAffineLinComb, Fin.sum_univ_two]; exact hc_kill
      have hcomb : linComb c (cycQuotMul 2) =
          fun x : Vec 4 => combOut.const + dotProduct (fun i : Fin 4 => combOut.mask i.castSucc.castSucc) x +
            combOut.mask (Fin.last 4).castSucc * ((g0.lhs.const + dotProduct g0.lhs.mask x) *
              (g0.rhs.const + dotProduct g0.rhs.mask x)) := by
        ext x
        have hev : linComb c (cycQuotMul 2) x = combOut.eval ((MCProgram.gate (.gate .empty g0) g1).allWires x) := by
          rw [eval_mcAffineLinComb]
          simp only [linComb, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [← hC x 0, ← hC x 1]; rfl
        rw [hev]
        simp only [MCAffine.eval, Fin.sum_univ_castSucc, hlast0, zero_mul, add_zero,
          MCProgram.allWires, Fin.snoc_castSucc, Fin.snoc_last, dotProduct]
        ring
      have h4 := cycQuotMul2_all_rk4 c hc_ne
      rw [hcomb] at h4
      have h2 := hrk_le2 combOut.const g0.lhs.const g0.rhs.const (combOut.mask (Fin.last 4).castSucc)
        (fun i => combOut.mask i.castSucc.castSucc) g0.lhs.mask g0.rhs.mask
      omega
  | _ + 3, _, _, _, hlt => exact (hlt (by omega)).elim

/-- **Exact 3-AND Karatsuba Upper Bound for `GF(4)` (`cycQuotMul 2`):** -/
theorem mc_gf4_le_3 : HasDepth1QMC (cycQuotMul 2) 3 := by
  let g0 : MCGate 4 0 := { lhs := MCAffine.var 0, rhs := MCAffine.var 2 }
  let g1 : MCGate 4 1 := { lhs := MCAffine.var 1, rhs := MCAffine.var 3 }
  let g2 : MCGate 4 2 :=
    { lhs := (MCAffine.var 0).add (MCAffine.var 1)
      rhs := (MCAffine.var 2).add (MCAffine.var 3) }
  let P : MCProgram 4 3 := .gate (.gate (.gate .empty g0) g1) g2
  let out0 : MCAffine 7 := (MCAffine.var 4).add (MCAffine.var 5)
  let out1 : MCAffine 7 := (MCAffine.var 4).add (MCAffine.var 6)
  refine ⟨⟨3, P, ![out0, out1]⟩, rfl, ?_, fun x j => ?_⟩
  · refine ⟨⟨⟨trivial, fun u => Fin.elim0 u⟩, fun u => by fin_cases u; simp [g1, MCAffine.var]⟩,
      fun u => by fin_cases u <;> simp [g2, MCAffine.add, MCAffine.var]⟩
  · have hcheck : ∀ (xm : Fin 16) (j : Fin 2),
        (⟨3, P, ![out0, out1]⟩ : MCCircuit 4 2).eval (natToVec 4 xm.val) j =
        cycQuotMul 2 j (natToVec 4 xm.val) := by decide
    have hx := hcheck ⟨vecToNat x, vecToNat_lt x⟩ j
    rwa [natToVec_vecToNat x] at hx

theorem b2_nl_gf4_ge_3 (C : B2Circuit 4 2) (hC : C.computes (cycQuotMul 2)) :
    3 ≤ C.nlCount := by
  rcases b2Circuit_to_mcCircuit C hC with ⟨C', hsz, hC'⟩
  have h3 := mc_gf4_ge_3 C' hC'
  omega

theorem b2_nl_gf4_le_3 :
    ∃ C : B2Circuit 4 2, C.nlCount = 3 ∧ C.computes (cycQuotMul 2) := by
  rcases mc_gf4_le_3 with ⟨C, hsz, _, hC⟩
  rcases mcCircuit_to_b2Circuit (by omega : 0 < 4) C hC with ⟨C', hnl, hC'⟩
  exact ⟨C', hnl.trans hsz, hC'⟩

/-- **Headline Theorem 6 (Exact Unrestricted Binary `MC(CycMul₃) = qMC(CycMul₃) = B2.nlCount(CycMul₃) = 4`):** -/
theorem mc_cycMul3_ge_4 (C : MCCircuit 6 3) (hC : C.computes (cycMul 3)) :
    4 ≤ C.mcSize := by
  rcases mc_cycMul_odd_ge 1 C hC with ⟨C', hle, hC'⟩
  have h3 := mc_gf4_ge_3 C' hC'
  omega

theorem b2_nl_cycMul3_ge_4 (C : B2Circuit 6 3) (hC : C.computes (cycMul 3)) :
    4 ≤ C.nlCount := by
  rcases b2Circuit_to_mcCircuit C hC with ⟨C', hsz, hC'⟩
  have h4 := mc_cycMul3_ge_4 C' hC'
  omega

theorem mc_cycMul3_le_4 : HasDepth1QMC (cycMul 3) 4 :=
  qmc_cycMul_odd_le 1 3 mc_gf4_le_3

theorem b2_nl_cycMul3_le_4 :
    ∃ C : B2Circuit 6 3, C.nlCount = 4 ∧ C.computes (cycMul 3) := by
  rcases mc_cycMul3_le_4 with ⟨C, hsz, _, hC⟩
  rcases mcCircuit_to_b2Circuit (by omega : 0 < 6) C hC with ⟨C', hnl, hC'⟩
  exact ⟨C', hnl.trans hsz, hC'⟩

/-! ## Section 7D: General `2^k` Cyclic–Truncated Ring Isomorphism (`CycMul_{2^k} ≅ TruncMul_{2^k}`) -/

/-- Upper-triangular binary Pascal matrix `P_{i, j} = C(j, i) mod 2` for `i, j : Fin (2^k)`,
implementing the involutive ring automorphism `x ↦ y + 1` of `𝔽₂[x]/(x^{2^k} - 1) ≅ 𝔽₂[y]/(y^{2^k})`. -/
def pascalMat (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (ZMod 2) :=
  fun i j => ((Nat.choose j.val i.val : ℕ) : ZMod 2)

/-- Vandermonde's binomial convolution identity:
`C(m + n, r) = ∑_{i=0}^{r} C(m, i) * C(n, r - i)`. -/
lemma nat_choose_add_eq (m : ℕ) :
    ∀ n r : ℕ, Nat.choose (m + n) r = ∑ i ∈ Finset.range (r + 1), Nat.choose m i * Nat.choose n (r - i)
  | 0, r => by
      rw [add_zero, Finset.sum_eq_single r]
      · simp
      · intro i hi hne
        have hilt : i < r := by rw [Finset.mem_range] at hi; omega
        have hsub : r - i ≠ 0 := by omega
        obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hsub
        rw [ht, Nat.choose_zero_succ, mul_zero]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self r))).elim
  | n + 1, 0 => by simp
  | n + 1, r + 1 => by
      rw [← add_assoc, Nat.choose_succ_succ, nat_choose_add_eq m n r, nat_choose_add_eq m n (r + 1)]
      rw [Finset.sum_range_succ (fun i => Nat.choose m i * Nat.choose n (r + 1 - i)) (r + 1)]
      rw [Finset.sum_range_succ (fun i => Nat.choose m i * Nat.choose (n + 1) (r + 1 - i)) (r + 1)]
      simp only [Nat.sub_self, Nat.choose_zero_right, mul_one]
      have hmid :
          (∑ i ∈ Finset.range (r + 1), Nat.choose m i * Nat.choose n (r - i)) +
          (∑ i ∈ Finset.range (r + 1), Nat.choose m i * Nat.choose n (r + 1 - i)) =
          ∑ i ∈ Finset.range (r + 1), Nat.choose m i * Nat.choose (n + 1) (r + 1 - i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hilt : i ≤ r := by rw [Finset.mem_range] at hi; omega
        have hsub : r + 1 - i = (r - i) + 1 := by omega
        rw [hsub, Nat.choose_succ_succ, mul_add]
      omega

/-- Every interior binomial coefficient `C(2^k, s)` (`0 < s < 2^k`) vanishes in `ZMod 2`. -/
lemma choose_two_pow_eq_zero :
    ∀ (k s : ℕ), 0 < s → s < 2 ^ k → ((Nat.choose (2 ^ k) s : ℕ) : ZMod 2) = 0
  | 0, s, hpos, hlt => by simp at hlt; omega
  | k + 1, s, hpos, hlt => by
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      rw [hpow, nat_choose_add_eq (2 ^ k) (2 ^ k) s]
      push_cast
      by_cases hmid : s = 2 ^ k
      · subst hmid
        rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_right, Nat.choose_self]
        rw [Finset.sum_eq_single 0]
        · simp [zmod2_add_self]
        · intro i hi hne
          have h1 : 0 < i := Nat.pos_of_ne_zero hne
          have h2 : i < 2 ^ k := Finset.mem_range.mp hi
          rw [choose_two_pow_eq_zero k i h1 h2, zero_mul]
        · intro h; exact (h (Finset.mem_range.mpr (by positivity))).elim
      · refine Finset.sum_eq_zero fun i hi => ?_
        have hile : i ≤ s := by have := Finset.mem_range.mp hi; omega
        by_cases hi0 : i = 0
        · subst hi0; simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul]
          by_cases hs : s < 2 ^ k
          · exact choose_two_pow_eq_zero k s hpos hs
          · have hgt : 2 ^ k < s := by omega
            rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero]
        · by_cases hilt : i < 2 ^ k
          · rw [choose_two_pow_eq_zero k i (Nat.pos_of_ne_zero hi0) hilt, zero_mul]
          · by_cases hieq : i = 2 ^ k
            · subst hieq
              have hs1 : 0 < s - 2 ^ k := by omega
              have hs2 : s - 2 ^ k < 2 ^ k := by omega
              rw [choose_two_pow_eq_zero k (s - 2 ^ k) hs1 hs2, mul_zero]
            · have hgt : 2 ^ k < i := by omega
              rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul]

/-- Periodicity of binary binomial coefficients modulo `2^k`: for `r < 2^k`,
`C(n, r) ≡ C(n % 2^k, r) (mod 2)`. -/
lemma choose_mod_two_pow_eq (k n r : ℕ) (hr : r < 2 ^ k) :
    ((Nat.choose n r : ℕ) : ZMod 2) = ((Nat.choose (n % 2 ^ k) r : ℕ) : ZMod 2) := by
  have hstep : ∀ m : ℕ, ((Nat.choose (m + 2 ^ k) r : ℕ) : ZMod 2) = ((Nat.choose m r : ℕ) : ZMod 2) := by
    intro m
    rw [nat_choose_add_eq m (2 ^ k) r]
    push_cast
    rw [Finset.sum_eq_single r]
    · simp
    · intro i hi hne
      have hilt : i < r := by have := Finset.mem_range.mp hi; omega
      have h1 : 0 < r - i := by omega
      have h2 : r - i < 2 ^ k := by omega
      rw [choose_two_pow_eq_zero k (r - i) h1 h2, mul_zero]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self r))).elim
  have hmul : ∀ q m : ℕ, ((Nat.choose (m + 2 ^ k * q) r : ℕ) : ZMod 2) = ((Nat.choose m r : ℕ) : ZMod 2) := by
    intro q; induction q with
    | zero => intro m; simp
    | succ q ih =>
        intro m
        rw [show m + 2 ^ k * (q + 1) = (m + 2 ^ k * q) + 2 ^ k by ring, hstep, ih]
  have hdiv : n = n % 2 ^ k + 2 ^ k * (n / 2 ^ k) := (Nat.mod_add_div n (2 ^ k)).symm
  conv_lhs => rw [hdiv]
  exact hmul (n / 2 ^ k) (n % 2 ^ k)

/-- **Involutive Pascal Matrix (`P * P = I`):**
`pascalMat k` is its own inverse over `𝔽₂` for EVERY `k : ℕ`! -/
theorem pascalMat_sq_eq_one (k : ℕ) : pascalMat k * pascalMat k = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp [pascalMat]
    · intro r _ hne
      simp only [pascalMat]
      by_cases hlt : r.val < i.val
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
      · have hgt : i.val < r.val := by
          have : r.val ≠ i.val := fun h => hne (Fin.ext h)
          omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hij, ↓reduceIte]
    by_cases hlt : j.val < i.val
    · refine Finset.sum_eq_zero fun r _ => ?_
      simp only [pascalMat]
      by_cases h1 : r.val < i.val
      · rw [Nat.choose_eq_zero_of_lt h1, Nat.cast_zero, zero_mul]
      · have h2 : j.val < r.val := by omega
        rw [Nat.choose_eq_zero_of_lt h2, Nat.cast_zero, mul_zero]
    · have hilt : i.val < j.val := by
        have : i.val ≠ j.val := fun h => hij (Fin.ext h)
        omega
      -- Reindex via t = r - i ∈ [0, j - i]: ∑_{t=0}^{j-i} C(j, i) * C(j - i, t) = C(j, i) * 2^{j - i} = 0!
      have hterm : ∀ r : Fin (2 ^ k),
          pascalMat k i r * pascalMat k r j =
          if i.val ≤ r.val ∧ r.val ≤ j.val then
            ((Nat.choose j.val i.val * Nat.choose (j.val - i.val) (r.val - i.val) : ℕ) : ZMod 2)
          else 0 := fun r => by
        simp only [pascalMat]
        split_ifs with h
        · rw [← Nat.cast_mul, mul_comm (Nat.choose r.val i.val), Nat.choose_mul h.1]
        · push Not at h
          by_cases h1 : i.val ≤ r.val
          · have h2 : j.val < r.val := h h1
            rw [Nat.choose_eq_zero_of_lt h2, Nat.cast_zero, mul_zero]
          · rw [Nat.choose_eq_zero_of_lt (by omega : r.val < i.val), Nat.cast_zero, zero_mul]
      simp_rw [hterm]
      have hsum_range :
          ∑ r : Fin (2 ^ k),
            (if i.val ≤ r.val ∧ r.val ≤ j.val then
              ((Nat.choose j.val i.val * Nat.choose (j.val - i.val) (r.val - i.val) : ℕ) : ZMod 2)
            else 0) =
          ∑ t ∈ Finset.range (j.val - i.val + 1),
            ((Nat.choose j.val i.val * Nat.choose (j.val - i.val) t : ℕ) : ZMod 2) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij (fun r => r.val - i.val) ?_ ?_ ?_ ?_
        · intro r hr
          have h := (Finset.mem_filter.mp hr).2
          exact Finset.mem_range.mpr (by omega)
        · intro r1 hr1 r2 hr2 heq
          have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr1)).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr2)).2
          dsimp at heq
          exact Fin.ext (by omega)
        · intro t ht
          have htlt : t ≤ j.val - i.val := by have := Finset.mem_range.mp (Finset.mem_coe.mp ht); omega
          have hjlt := j.isLt
          refine ⟨⟨i.val + t, by omega⟩, Finset.mem_coe.mpr ?_, by dsimp; omega⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro r _; rfl
      rw [hsum_range]
      push_cast
      rw [← Finset.mul_sum, ← Nat.cast_sum, Nat.sum_range_choose]
      have h2pow : ((2 ^ (j.val - i.val) : ℕ) : ZMod 2) = 0 := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show j.val - i.val ≠ 0 by omega)
        rw [hd, pow_succ]
        have h2 : (2 : ZMod 2) = 0 := rfl
        push_cast; rw [h2, mul_zero]
      rw [h2pow, mul_zero]

/-- Block-diagonal `(2 * 2^k) × (2 * 2^k)` involutive Pascal matrix `diag(P_k, P_k)` acting on `(a, b)`. -/
def pascalPairMat (k : ℕ) : Matrix (Fin (2 * 2 ^ k)) (Fin (2 * 2 ^ k)) (ZMod 2) :=
  fun r c =>
    let N := 2 ^ k
    if hr : r.val < N then
      if hc : c.val < N then pascalMat k ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
    else
      if hc : c.val < N then 0
      else pascalMat k ⟨r.val - N, by have := r.isLt; omega⟩ ⟨c.val - N, by have := c.isLt; omega⟩

private lemma pascalPairMat_lt_lt {k : ℕ} {r c : Fin (2 * 2 ^ k)} (hr : r.val < 2 ^ k) (hc : c.val < 2 ^ k) :
    pascalPairMat k r c = pascalMat k ⟨r.val, hr⟩ ⟨c.val, hc⟩ := by
  simp only [pascalPairMat, hr, hc, ↓reduceDIte]

private lemma pascalPairMat_lt_ge {k : ℕ} {r c : Fin (2 * 2 ^ k)} (hr : r.val < 2 ^ k) (hc : ¬ c.val < 2 ^ k) :
    pascalPairMat k r c = 0 := by
  simp only [pascalPairMat, hr, hc, ↓reduceDIte]

private lemma pascalPairMat_ge_lt {k : ℕ} {r c : Fin (2 * 2 ^ k)} (hr : ¬ r.val < 2 ^ k) (hc : c.val < 2 ^ k) :
    pascalPairMat k r c = 0 := by
  simp only [pascalPairMat, hr, hc, ↓reduceDIte]

private lemma pascalPairMat_ge_ge {k : ℕ} {r c : Fin (2 * 2 ^ k)} (hr : ¬ r.val < 2 ^ k) (hc : ¬ c.val < 2 ^ k) :
    pascalPairMat k r c = pascalMat k ⟨r.val - 2 ^ k, by have := r.isLt; omega⟩
      ⟨c.val - 2 ^ k, by have := c.isLt; omega⟩ := by
  simp only [pascalPairMat, hr, hc, ↓reduceDIte]

lemma pascal_cycMul_eq_truncMul (k : ℕ) :
    linCompose (pascalPairMat k) (pascalMat k) (cycMul (2 ^ k)) = truncMul (2 ^ k) := by
  let N := 2 ^ k
  have hhom : ∀ (x y : Vec N) (r : Fin N),
      ∑ s : Fin N, pascalMat k r s *
        (∑ u : Fin N, ∑ v : Fin N, if (u.val + v.val) % N = s.val then x u * y v else 0) =
      ∑ p : Fin N, ∑ q : Fin N,
        if p.val + q.val = r.val then (pascalMat k).mulVec x p * (pascalMat k).mulVec y q else 0 := by
    intro x y r
    have hL : ∑ s : Fin N, pascalMat k r s *
          (∑ u : Fin N, ∑ v : Fin N, if (u.val + v.val) % N = s.val then x u * y v else 0) =
        ∑ u : Fin N, ∑ v : Fin N, ((Nat.choose ((u.val + v.val) % N) r.val : ℕ) : ZMod 2) * (x u * y v) := by
      calc ∑ s : Fin N, pascalMat k r s *
              (∑ u : Fin N, ∑ v : Fin N, if (u.val + v.val) % N = s.val then x u * y v else 0)
          = ∑ s : Fin N, ∑ u : Fin N, ∑ v : Fin N,
              if (u.val + v.val) % N = s.val then pascalMat k r s * (x u * y v) else 0 := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
        _ = ∑ u : Fin N, ∑ v : Fin N, ∑ s : Fin N,
              if (u.val + v.val) % N = s.val then pascalMat k r s * (x u * y v) else 0 := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_eq_single (⟨(u.val + v.val) % N, Nat.mod_lt _ (by positivity)⟩ : Fin N)]
              · simp [pascalMat]
              · intro s _ hne
                have : (u.val + v.val) % N ≠ s.val := fun h => hne (Fin.ext h.symm)
                simp [this]
              · intro h; exact (h (Finset.mem_univ _)).elim
    have hR : ∑ p : Fin N, ∑ q : Fin N,
          (if p.val + q.val = r.val then (pascalMat k).mulVec x p * (pascalMat k).mulVec y q else 0) =
        ∑ u : Fin N, ∑ v : Fin N, ((Nat.choose (u.val + v.val) r.val : ℕ) : ZMod 2) * (x u * y v) := by
      have hexp : ∀ p q : Fin N,
          (if p.val + q.val = r.val then (pascalMat k).mulVec x p * (pascalMat k).mulVec y q else 0) =
          ∑ u : Fin N, ∑ v : Fin N,
            (if p.val + q.val = r.val then pascalMat k p u * pascalMat k q v else 0) * (x u * y v) := fun p q => by
        by_cases h : p.val + q.val = r.val
        · simp only [h, ↓reduceIte, Matrix.mulVec, dotProduct]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by ring
        · simp [h]
      simp_rw [hexp]
      calc ∑ p : Fin N, ∑ q : Fin N, ∑ u : Fin N, ∑ v : Fin N,
              (if p.val + q.val = r.val then pascalMat k p u * pascalMat k q v else 0) * (x u * y v)
          = ∑ u : Fin N, ∑ p : Fin N, ∑ q : Fin N, ∑ v : Fin N,
              (if p.val + q.val = r.val then pascalMat k p u * pascalMat k q v else 0) * (x u * y v) := by
              conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
        _ = ∑ u : Fin N, ∑ v : Fin N, ∑ p : Fin N, ∑ q : Fin N,
              (if p.val + q.val = r.val then pascalMat k p u * pascalMat k q v else 0) * (x u * y v) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
        _ = ∑ u : Fin N, ∑ v : Fin N, (∑ p : Fin N, ∑ q : Fin N,
              if p.val + q.val = r.val then pascalMat k p u * pascalMat k q v else 0) * (x u * y v) := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => (Finset.sum_mul _ _ _).symm
        _ = _ := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              congr 1
              rw [nat_choose_add_eq u.val v.val r.val]
              push_cast
              have hsum_pq : ∑ p : Fin N, ∑ q : Fin N,
                  (if p.val + q.val = r.val then pascalMat k p u * pascalMat k q v else 0) =
                  ∑ p : Fin N, if p.val ≤ r.val then
                    ((Nat.choose u.val p.val : ℕ) : ZMod 2) * ((Nat.choose v.val (r.val - p.val) : ℕ) : ZMod 2)
                  else 0 := by
                refine Finset.sum_congr rfl fun p _ => ?_
                by_cases hle : p.val ≤ r.val
                · have hlt : r.val - p.val < N := by have := r.isLt; omega
                  simp only [hle, ↓reduceIte]
                  rw [Finset.sum_eq_single (⟨r.val - p.val, hlt⟩ : Fin N)]
                  · simp [pascalMat, show p.val + (r.val - p.val) = r.val by omega]
                  · intro q _ hq
                    have : p.val + q.val ≠ r.val := fun h => hq (Fin.ext (by dsimp; omega))
                    simp [this]
                  · intro h; exact (h (Finset.mem_univ _)).elim
                · simp only [hle, ↓reduceIte]
                  refine Finset.sum_eq_zero fun q _ => ?_
                  have : p.val + q.val ≠ r.val := by omega
                  simp [this]
              rw [hsum_pq, ← Finset.sum_filter]
              refine Finset.sum_nbij (fun p => p.val) ?_ ?_ ?_ ?_
              · intro p hp; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp).2; omega)
              · intro p1 _ p2 _ heq; exact Fin.ext heq
              · intro t ht
                have htr : t ≤ r.val := by have := Finset.mem_range.mp (Finset.mem_coe.mp ht); omega
                have hrlt := r.isLt
                refine ⟨⟨t, by omega⟩, Finset.mem_coe.mpr ?_, rfl⟩
                rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, htr⟩
              · intro p _; rfl
    rw [hL, hR]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [choose_mod_two_pow_eq k (u.val + v.val) r.val r.isLt]
  funext r z
  let a : Vec N := fun i => z ⟨i.val, by have := i.isLt; omega⟩
  let b : Vec N := fun j => z ⟨N + j.val, by have := j.isLt; omega⟩
  have hL_vec : ∀ i : Fin N, ((pascalPairMat k).mulVec z) ⟨i.val, by have := i.isLt; omega⟩ =
      ((pascalMat k).mulVec a) i := fun i => by
    simp only [Matrix.mulVec, dotProduct]
    let e : Fin (2 * N) ≃ Fin (N + N) := finCongr (by omega)
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_add (a := N)]
    have hR0 : ∑ j : Fin N,
        pascalPairMat k ⟨i.val, by have := i.isLt; omega⟩ (e.symm (Fin.natAdd N j)) *
          z (e.symm (Fin.natAdd N j)) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have hv : (e.symm (Fin.natAdd N j)).val = 2 ^ k + j.val := by simp [e, Fin.natAdd, N]
        rw [pascalPairMat_lt_ge i.isLt (by rw [hv]; omega), zero_mul]
    rw [hR0, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hv : (e.symm (Fin.castAdd N j)).val = j.val := rfl
    have heq : e.symm (Fin.castAdd N j) = ⟨j.val, by have := j.isLt; omega⟩ := Fin.ext hv
    rw [heq, pascalPairMat_lt_lt i.isLt j.isLt]
  have hR_vec : ∀ j : Fin N, ((pascalPairMat k).mulVec z) ⟨N + j.val, by have := j.isLt; omega⟩ =
      ((pascalMat k).mulVec b) j := fun j => by
    simp only [Matrix.mulVec, dotProduct]
    let e : Fin (2 * N) ≃ Fin (N + N) := finCongr (by omega)
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_add (a := N)]
    have hL0 : ∑ i : Fin N,
        pascalPairMat k ⟨N + j.val, by have := j.isLt; omega⟩ (e.symm (Fin.castAdd N i)) *
          z (e.symm (Fin.castAdd N i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have hv : (e.symm (Fin.castAdd N i)).val = i.val := rfl
        rw [pascalPairMat_ge_lt (by dsimp [N]; omega) (by rw [hv]; exact i.isLt), zero_mul]
    rw [hL0, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hv : (e.symm (Fin.natAdd N i)).val = 2 ^ k + i.val := by simp [e, Fin.natAdd, N]
    have heq : e.symm (Fin.natAdd N i) = ⟨2 ^ k + i.val, by have := i.isLt; omega⟩ := Fin.ext hv
    rw [heq, pascalPairMat_ge_ge (by dsimp [N]; omega) (by dsimp; omega)]
    have hj_eq : (⟨N + j.val - 2 ^ k, by have := j.isLt; dsimp [N]; omega⟩ : Fin (2 ^ k)) = j :=
      Fin.ext (by dsimp [N]; omega)
    have hi_eq : (⟨2 ^ k + i.val - 2 ^ k, by have := i.isLt; omega⟩ : Fin (2 ^ k)) = i :=
      Fin.ext (by dsimp; omega)
    rw [hj_eq, hi_eq]
  change ∑ s : Fin N, pascalMat k r s * cycMul N s ((pascalPairMat k).mulVec z) = truncMul N r z
  have hcyc : ∀ s : Fin N, cycMul N s ((pascalPairMat k).mulVec z) =
      ∑ u : Fin N, ∑ v : Fin N,
        if (u.val + v.val) % N = s.val then
          ((pascalMat k).mulVec a) u * ((pascalMat k).mulVec b) v
        else 0 := fun s => by
    unfold cycMul
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · rw [hL_vec u, hR_vec v]
    · rfl
  simp_rw [hcyc]
  rw [hhom ((pascalMat k).mulVec a) ((pascalMat k).mulVec b) r]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, pascalMat_sq_eq_one k, Matrix.one_mulVec, Matrix.one_mulVec]
  rfl

lemma pascal_truncMul_eq_cycMul (k : ℕ) :
    linCompose (pascalPairMat k) (pascalMat k) (truncMul (2 ^ k)) = cycMul (2 ^ k) := by
  have hP2 : pascalPairMat k * pascalPairMat k = 1 := by
    let N := 2 ^ k
    have hsq := pascalMat_sq_eq_one k
    ext r c
    rw [Matrix.mul_apply, Matrix.one_apply]
    let e : Fin (2 * N) ≃ Fin (N + N) := finCongr (by omega)
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_add (a := N)]
    by_cases hr : r.val < 2 ^ k <;> by_cases hc : c.val < 2 ^ k
    · have hR0 : ∑ j : Fin N, pascalPairMat k r (e.symm (Fin.natAdd N j)) *
          pascalPairMat k (e.symm (Fin.natAdd N j)) c = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have hv : (e.symm (Fin.natAdd N j)).val = 2 ^ k + j.val := by simp [e, Fin.natAdd, N]
          rw [pascalPairMat_lt_ge hr (by rw [hv]; omega), zero_mul]
      rw [hR0, add_zero]
      have hL : ∑ i : Fin N, pascalPairMat k r (e.symm (Fin.castAdd N i)) *
          pascalPairMat k (e.symm (Fin.castAdd N i)) c =
          (pascalMat k * pascalMat k) ⟨r.val, hr⟩ ⟨c.val, hc⟩ := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hv : (e.symm (Fin.castAdd N i)).val = i.val := rfl
        have hi : (e.symm (Fin.castAdd N i)).val < 2 ^ k := by rw [hv]; exact i.isLt
        rw [pascalPairMat_lt_lt hr hi, pascalPairMat_lt_lt hi hc]
        have hi_eq : (⟨(e.symm (Fin.castAdd N i)).val, hi⟩ : Fin (2 ^ k)) = i := Fin.ext hv
        rw [hi_eq]
      rw [hL, hsq, Matrix.one_apply]
      by_cases hrc : r = c
      · subst hrc; simp
      · have hne : (⟨r.val, hr⟩ : Fin (2 ^ k)) ≠ ⟨c.val, hc⟩ := fun h =>
          hrc (Fin.ext (by have := congr_arg Fin.val h; exact this))
        simp [hrc, hne]
    · have hne : r ≠ c := fun h => hc (h ▸ hr)
      simp only [hne, ↓reduceIte]
      have hL0 : ∑ i : Fin N, pascalPairMat k r (e.symm (Fin.castAdd N i)) *
          pascalPairMat k (e.symm (Fin.castAdd N i)) c = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have hi : (e.symm (Fin.castAdd N i)).val < 2 ^ k := i.isLt
          rw [pascalPairMat_lt_ge hi hc, mul_zero]
      have hR0 : ∑ j : Fin N, pascalPairMat k r (e.symm (Fin.natAdd N j)) *
          pascalPairMat k (e.symm (Fin.natAdd N j)) c = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have hv : (e.symm (Fin.natAdd N j)).val = 2 ^ k + j.val := by simp [e, Fin.natAdd, N]
          rw [pascalPairMat_lt_ge hr (by rw [hv]; omega), zero_mul]
      rw [hL0, hR0, add_zero]
    · have hne : r ≠ c := fun h => hr (h.symm ▸ hc)
      simp only [hne, ↓reduceIte]
      have hL0 : ∑ i : Fin N, pascalPairMat k r (e.symm (Fin.castAdd N i)) *
          pascalPairMat k (e.symm (Fin.castAdd N i)) c = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have hi : (e.symm (Fin.castAdd N i)).val < 2 ^ k := i.isLt
          rw [pascalPairMat_ge_lt hr hi, zero_mul]
      have hR0 : ∑ j : Fin N, pascalPairMat k r (e.symm (Fin.natAdd N j)) *
          pascalPairMat k (e.symm (Fin.natAdd N j)) c = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have hv : (e.symm (Fin.natAdd N j)).val = 2 ^ k + j.val := by simp [e, Fin.natAdd, N]
          rw [pascalPairMat_ge_lt (by rw [hv]; omega) hc, mul_zero]
      rw [hL0, hR0, add_zero]
    · have hL0 : ∑ i : Fin N, pascalPairMat k r (e.symm (Fin.castAdd N i)) *
          pascalPairMat k (e.symm (Fin.castAdd N i)) c = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have hi : (e.symm (Fin.castAdd N i)).val < 2 ^ k := i.isLt
          rw [pascalPairMat_ge_lt hr hi, zero_mul]
      rw [hL0, zero_add]
      have hR : ∑ j : Fin N, pascalPairMat k r (e.symm (Fin.natAdd N j)) *
          pascalPairMat k (e.symm (Fin.natAdd N j)) c =
          (pascalMat k * pascalMat k) ⟨r.val - 2 ^ k, by have := r.isLt; omega⟩
            ⟨c.val - 2 ^ k, by have := c.isLt; omega⟩ := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hv : (e.symm (Fin.natAdd N j)).val = 2 ^ k + j.val := by simp [e, Fin.natAdd, N]
        have hj : ¬ (e.symm (Fin.natAdd N j)).val < 2 ^ k := by rw [hv]; omega
        rw [pascalPairMat_ge_ge hr hj, pascalPairMat_ge_ge hj hc]
        have hj_eq : (⟨(e.symm (Fin.natAdd N j)).val - 2 ^ k, by have := (e.symm (Fin.natAdd N j)).isLt; omega⟩ :
            Fin (2 ^ k)) = j := Fin.ext (by dsimp; rw [hv]; omega)
        rw [hj_eq]
      rw [hR, hsq, Matrix.one_apply]
      by_cases hrc : r = c
      · subst hrc; simp
      · have hne : (⟨r.val - 2 ^ k, by have := r.isLt; omega⟩ : Fin (2 ^ k)) ≠
            ⟨c.val - 2 ^ k, by have := c.isLt; omega⟩ := fun h =>
          hrc (Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
        simp [hrc, hne]
  funext r z
  rw [← pascal_cycMul_eq_truncMul k]
  unfold linCompose
  calc ∑ j : Fin (2 ^ k), pascalMat k r j *
          ∑ s : Fin (2 ^ k), pascalMat k j s * cycMul (2 ^ k) s ((pascalPairMat k).mulVec ((pascalPairMat k).mulVec z))
      = ∑ s : Fin (2 ^ k), (∑ j : Fin (2 ^ k), pascalMat k r j * pascalMat k j s) *
          cycMul (2 ^ k) s ((pascalPairMat k * pascalPairMat k).mulVec z) := by
          rw [Matrix.mulVec_mulVec]
          conv_lhs => arg 2; ext j; rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
    _ = ∑ s : Fin (2 ^ k), (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (ZMod 2)) r s * cycMul (2 ^ k) s z := by
          rw [hP2, Matrix.one_mulVec]
          refine Finset.sum_congr rfl fun s _ => ?_
          have h := congr_fun (congr_fun (pascalMat_sq_eq_one k) r) s
          rw [Matrix.mul_apply] at h; rw [h]
    _ = cycMul (2 ^ k) r z := by
          rw [Finset.sum_eq_single r]
          · simp
          · intro s _ hne; simp [Ne.symm hne]
          · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Headline Theorem 7 (General `2^k` Cyclic–Truncated Equivalence for ALL `k : ℕ`):**
Unrestricted arbitrary-depth `MC(CycMul_{2^k}) = MC(TruncMul_{2^k})` AND depth-1
`qMC(CycMul_{2^k}) = qMC(TruncMul_{2^k})` identically for EVERY `k : ℕ`! -/
theorem mc_cycMul_pow2_iff_truncMul (k s : ℕ) :
    (∃ C : MCCircuit (2 * 2 ^ k) (2 ^ k), C.mcSize = s ∧ C.computes (cycMul (2 ^ k))) ↔
    (∃ C : MCCircuit (2 * 2 ^ k) (2 ^ k), C.mcSize = s ∧ C.computes (truncMul (2 ^ k))) := by
  constructor
  · rintro ⟨C, rfl, hC⟩
    rcases mc_linCompose_le (pascalPairMat k) (pascalMat k) C hC with ⟨C', hsz, hC'⟩
    rw [pascal_cycMul_eq_truncMul k] at hC'
    exact ⟨C', hsz, hC'⟩
  · rintro ⟨C, rfl, hC⟩
    rcases mc_linCompose_le (pascalPairMat k) (pascalMat k) C hC with ⟨C', hsz, hC'⟩
    rw [pascal_truncMul_eq_cycMul k] at hC'
    exact ⟨C', hsz, hC'⟩

theorem qmc_cycMul_pow2_iff_truncMul (k s : ℕ) :
    HasDepth1QMC (cycMul (2 ^ k)) s ↔ HasDepth1QMC (truncMul (2 ^ k)) s := by
  constructor
  · intro h
    have h' := qmc_linCompose_le (pascalPairMat k) (pascalMat k) h
    rwa [pascal_cycMul_eq_truncMul k] at h'
  · intro h
    have h' := qmc_linCompose_le (pascalPairMat k) (pascalMat k) h
    rwa [pascal_truncMul_eq_cycMul k] at h'

/-! ## Section 8: Explicit 7-AND Circuits for Both Trace Hyperplanes of `det₃` -/

/-- `3×3` determinant over `𝔽₂` restricted to the affine trace-1 hyperplane `tr(A) = 1`
(substituting `i = a + e + 1`, with inputs `x 0..7 = a, b, c, d, e, f, g, h`). -/
def det3_tr1 : Fin 1 → BFun 8 := fun _ x =>
  let a := x 0; let b := x 1; let c := x 2
  let d := x 3; let e := x 4; let f := x 5
  let g := x 6; let h := x 7
  let i := a + e + 1
  a * (e * i + f * h) + b * (d * i + f * g) + c * (d * h + e * g)

/-- `3×3` determinant over `𝔽₂` restricted to the linear trace-0 hyperplane `tr(A) = 0`
(substituting `i = a + e`, with inputs `x 0..7 = a, b, c, d, e, f, g, h`). -/
def det3_tr0 : Fin 1 → BFun 8 := fun _ x =>
  let a := x 0; let b := x 1; let c := x 2
  let d := x 3; let e := x 4; let f := x 5
  let g := x 6; let h := x 7
  let i := a + e
  a * (e * i + f * h) + b * (d * i + f * g) + c * (d * h + e * g)

/-- Explicit 7-AND circuit for `det₃|_{tr=1}`:
- `g0 = b * d`
- `g1 = c * (d + e + f)`
- `g2 = (b + c) * (d + f)`
- `g3 = (a + b + c) * f`
- `g4 = g * (g0 + g1 + g2)`
- `g5 = h * (g0 + g2 + g3)`
- `g6 = (a + e + 1) * (g0 + a)`
- `out = g4 + g5 + g6` -/
def det3Tr1Circuit : MCCircuit 8 1 :=
  let g0 : MCGate 8 0 := { lhs := MCAffine.var 1, rhs := MCAffine.var 3 }
  let g1 : MCGate 8 1 :=
    { lhs := MCAffine.var 2
      rhs := ((MCAffine.var 3).add (MCAffine.var 4)).add (MCAffine.var 5) }
  let g2 : MCGate 8 2 :=
    { lhs := (MCAffine.var 1).add (MCAffine.var 2)
      rhs := (MCAffine.var 3).add (MCAffine.var 5) }
  let g3 : MCGate 8 3 :=
    { lhs := ((MCAffine.var 0).add (MCAffine.var 1)).add (MCAffine.var 2)
      rhs := MCAffine.var 5 }
  let g4 : MCGate 8 4 :=
    { lhs := MCAffine.var 6
      rhs := ((MCAffine.var 8).add (MCAffine.var 9)).add (MCAffine.var 10) }
  let g5 : MCGate 8 5 :=
    { lhs := MCAffine.var 7
      rhs := ((MCAffine.var 8).add (MCAffine.var 10)).add (MCAffine.var 11) }
  let g6 : MCGate 8 6 :=
    { lhs := ((MCAffine.var 0).add (MCAffine.var 4)).addConst 1
      rhs := (MCAffine.var 8).add (MCAffine.var 0) }
  let P : MCProgram 8 7 :=
    .gate (.gate (.gate (.gate (.gate (.gate (.gate .empty g0) g1) g2) g3) g4) g5) g6
  let out : MCAffine 15 := ((MCAffine.var 12).add (MCAffine.var 13)).add (MCAffine.var 14)
  { mcSize := 7, program := P, outputs := fun _ => out }

/-- Explicit 7-AND circuit for `det₃|_{tr=0}` (same `g0..g5`, with `g6 = (a + e) * g0`). -/
def det3Tr0Circuit : MCCircuit 8 1 :=
  let g0 : MCGate 8 0 := { lhs := MCAffine.var 1, rhs := MCAffine.var 3 }
  let g1 : MCGate 8 1 :=
    { lhs := MCAffine.var 2
      rhs := ((MCAffine.var 3).add (MCAffine.var 4)).add (MCAffine.var 5) }
  let g2 : MCGate 8 2 :=
    { lhs := (MCAffine.var 1).add (MCAffine.var 2)
      rhs := (MCAffine.var 3).add (MCAffine.var 5) }
  let g3 : MCGate 8 3 :=
    { lhs := ((MCAffine.var 0).add (MCAffine.var 1)).add (MCAffine.var 2)
      rhs := MCAffine.var 5 }
  let g4 : MCGate 8 4 :=
    { lhs := MCAffine.var 6
      rhs := ((MCAffine.var 8).add (MCAffine.var 9)).add (MCAffine.var 10) }
  let g5 : MCGate 8 5 :=
    { lhs := MCAffine.var 7
      rhs := ((MCAffine.var 8).add (MCAffine.var 10)).add (MCAffine.var 11) }
  let g6 : MCGate 8 6 :=
    { lhs := (MCAffine.var 0).add (MCAffine.var 4)
      rhs := MCAffine.var 8 }
  let P : MCProgram 8 7 :=
    .gate (.gate (.gate (.gate (.gate (.gate (.gate .empty g0) g1) g2) g3) g4) g5) g6
  let out : MCAffine 15 := ((MCAffine.var 12).add (MCAffine.var 13)).add (MCAffine.var 14)
  { mcSize := 7, program := P, outputs := fun _ => out }

/-- **Headline Theorem 8A (Explicit 7-AND Circuit for `det₃|_{tr=1}`):**
The affine trace-1 hyperplane of `det₃` has `MC(det₃|_{tr=1}) ≤ 7`. -/
theorem mc_det3_rk3_tr1_le_7 :
    det3Tr1Circuit.mcSize = 7 ∧ det3Tr1Circuit.computes det3_tr1 := by
  refine ⟨rfl, fun x j => ?_⟩
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  set a := x 0; set b := x 1; set c := x 2; set d := x 3
  set e := x 4; set f := x 5; set g := x 6; set h := x 7
  have heval : det3Tr1Circuit.eval x 0 =
      g * (b * d + c * (d + e + f) + (b + c) * (d + f)) +
      h * (b * d + (b + c) * (d + f) + (a + b + c) * f) +
      (1 + (a + e)) * (b * d + a) := by
    simp only [det3Tr1Circuit, MCCircuit.eval, MCProgram.allWires,
      MCAffine.eval_add, MCAffine.eval_addConst, MCAffine.eval_var]
    rfl
  rw [heval]
  change g * (b * d + c * (d + e + f) + (b + c) * (d + f)) +
      h * (b * d + (b + c) * (d + f) + (a + b + c) * f) +
      (1 + (a + e)) * (b * d + a) =
      a * (e * (a + e + 1) + f * h) + b * (d * (a + e + 1) + f * g) + c * (d * h + e * g)
  have h2 : (2 : ZMod 2) = 0 := rfl
  have ha2 : a * a = a := zmod2_mul_self a
  have he2 : e * e = e := zmod2_mul_self e
  calc g * (b * d + c * (d + e + f) + (b + c) * (d + f)) +
        h * (b * d + (b + c) * (d + f) + (a + b + c) * f) +
        (1 + (a + e)) * (b * d + a)
      = a * (e * (a + e + 1) + f * h) + b * (d * (a + e + 1) + f * g) + c * (d * h + e * g) +
        (a * a + a) - e * (a * a + a) - a * (e * e + e) +
        2 * (b * d * g + b * d * h + c * d * g + c * f * g + b * f * h + c * f * h + a * e) := by ring
    _ = a * (e * (a + e + 1) + f * h) + b * (d * (a + e + 1) + f * g) + c * (d * h + e * g) := by
        rw [ha2, he2, zmod2_add_self, zmod2_add_self, h2]
        simp only [mul_zero, zero_mul, add_zero, sub_zero]

/-- **Headline Theorem 8B (Explicit 7-AND Circuit for `det₃|_{tr=0}`):**
The linear trace-0 hyperplane of `det₃` has `MC(det₃|_{tr=0}) ≤ 7`. -/
theorem mc_det3_tr0_le_7 :
    det3Tr0Circuit.mcSize = 7 ∧ det3Tr0Circuit.computes det3_tr0 := by
  refine ⟨rfl, fun x j => ?_⟩
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  set a := x 0; set b := x 1; set c := x 2; set d := x 3
  set e := x 4; set f := x 5; set g := x 6; set h := x 7
  have heval : det3Tr0Circuit.eval x 0 =
      g * (b * d + c * (d + e + f) + (b + c) * (d + f)) +
      h * (b * d + (b + c) * (d + f) + (a + b + c) * f) +
      (a + e) * (b * d) := by
    simp only [det3Tr0Circuit, MCCircuit.eval, MCProgram.allWires,
      MCAffine.eval_add, MCAffine.eval_var]
    rfl
  rw [heval]
  change g * (b * d + c * (d + e + f) + (b + c) * (d + f)) +
      h * (b * d + (b + c) * (d + f) + (a + b + c) * f) +
      (a + e) * (b * d) =
      a * (e * (a + e) + f * h) + b * (d * (a + e) + f * g) + c * (d * h + e * g)
  have h2 : (2 : ZMod 2) = 0 := rfl
  have ha2 : a * a = a := zmod2_mul_self a
  have he2 : e * e = e := zmod2_mul_self e
  calc g * (b * d + c * (d + e + f) + (b + c) * (d + f)) +
        h * (b * d + (b + c) * (d + f) + (a + b + c) * f) +
        (a + e) * (b * d)
      = a * (e * (a + e) + f * h) + b * (d * (a + e) + f * g) + c * (d * h + e * g) -
        e * (a * a + a) - a * (e * e + e) +
        2 * (b * d * g + b * d * h + c * d * g + c * f * g + b * f * h + c * f * h + a * e) := by ring
    _ = a * (e * (a + e) + f * h) + b * (d * (a + e) + f * g) + c * (d * h + e * g) := by
        rw [ha2, he2, zmod2_add_self, zmod2_add_self, h2]
        simp only [mul_zero, zero_mul, add_zero, sub_zero]

/-! ## Section 9: Unified Track 40 Summary Package -/

/-- **Unified Track 40 Headline Package:**
Collects the exact unrestricted `MC`, depth-1 `qMC`, and full 16-gate `B₂.nlCount` theorems proved
across `Track40Core`, `Track40DivAlg`, and `Track40` (each conjunct matches its corresponding bullet 1-to-1):
1. Universal `MC(IsDivAlg4) ≥ 9` and `B2.nlCount(IsDivAlg4) ≥ 9` for EVERY 4D binary division algebra.
2. Exact `MC = qMC = B2.nlCount = 9` for `GF(16)` under ALL THREE standard irreducible quartics over `𝔽₂`:
   `x⁴ + x + 1`, `x⁴ + x³ + 1`, and `x⁴ + x³ + x² + x + 1`.
3. Sharp non-bilinear bent tightness for `nonbilin_bent4`: full polar rank `8` on all 15 nonzero
   linear combinations, exact `MC = qMC = B2.nlCount = 8`, and zero common 4D Lagrangian subspaces.
4. Exact `MC(CycMul₅) = qMC(CycMul₅) = B2.nlCount(CycMul₅) = 10`.
5. Exact `MC(CycMul₃) = qMC(CycMul₃) = B2.nlCount(CycMul₃) = 4`.
6. General `2^k` cyclic–truncated equivalence `MC(CycMul_{2^k}) = MC(TruncMul_{2^k})` and
   `qMC(CycMul_{2^k}) = qMC(TruncMul_{2^k})` for ALL `k : ℕ`.
7. Explicit 7-AND circuits for both trace hyperplanes `det₃|_{tr=1}` and `det₃|_{tr=0}`. -/
theorem track40_master_summary :
    ((∀ (M : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod 2)), IsDivAlg4 M →
        ∀ C : MCCircuit 8 4, C.computes (bilinMap M) → 9 ≤ C.mcSize) ∧
      (∀ (M : Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod 2)), IsDivAlg4 M →
        ∀ C : B2Circuit 8 4, C.computes (bilinMap M) → 9 ≤ C.nlCount)) ∧
    ((HasDepth1QMC (polyMul4 ![1, 1, 0, 0]) 9 ∧
        (∀ C : MCCircuit 8 4, C.computes (polyMul4 ![1, 1, 0, 0]) → 9 ≤ C.mcSize) ∧
        (∃ C : B2Circuit 8 4, C.nlCount = 9 ∧ C.computes (polyMul4 ![1, 1, 0, 0])) ∧
        (∀ C : B2Circuit 8 4, C.computes (polyMul4 ![1, 1, 0, 0]) → 9 ≤ C.nlCount)) ∧
      (HasDepth1QMC (polyMul4 ![1, 0, 0, 1]) 9 ∧
        (∀ C : MCCircuit 8 4, C.computes (polyMul4 ![1, 0, 0, 1]) → 9 ≤ C.mcSize) ∧
        (∃ C : B2Circuit 8 4, C.nlCount = 9 ∧ C.computes (polyMul4 ![1, 0, 0, 1])) ∧
        (∀ C : B2Circuit 8 4, C.computes (polyMul4 ![1, 0, 0, 1]) → 9 ≤ C.nlCount)) ∧
      (HasDepth1QMC (polyMul4 ![1, 1, 1, 1]) 9 ∧
        (∀ C : MCCircuit 8 4, C.computes (polyMul4 ![1, 1, 1, 1]) → 9 ≤ C.mcSize) ∧
        (∃ C : B2Circuit 8 4, C.nlCount = 9 ∧ C.computes (polyMul4 ![1, 1, 1, 1])) ∧
        (∀ C : B2Circuit 8 4, C.computes (polyMul4 ![1, 1, 1, 1]) → 9 ≤ C.nlCount))) ∧
    ((∀ c : Fin 4 → ZMod 2, c ≠ 0 → quadRank (linComb c nonbilin_bent4) = 8) ∧
      HasDepth1QMC nonbilin_bent4 8 ∧
      (∀ C : MCCircuit 8 4, C.computes nonbilin_bent4 → 8 ≤ C.mcSize) ∧
      (∃ C : B2Circuit 8 4, C.nlCount = 8 ∧ C.computes nonbilin_bent4) ∧
      (∀ C : B2Circuit 8 4, C.computes nonbilin_bent4 → 8 ≤ C.nlCount) ∧
      (∀ L : Submodule (ZMod 2) (Vec 8), Module.finrank (ZMod 2) L = 4 →
        (∀ j : Fin 4, ∀ x ∈ L, ∀ y ∈ L, dotProduct x ((polarMat (nonbilin_bent4 j)).mulVec y) = 0) →
        False)) ∧
    (HasDepth1QMC (cycMul 5) 10 ∧
      (∀ C : MCCircuit 10 5, C.computes (cycMul 5) → 10 ≤ C.mcSize) ∧
      (∃ C : B2Circuit 10 5, C.nlCount = 10 ∧ C.computes (cycMul 5)) ∧
      (∀ C : B2Circuit 10 5, C.computes (cycMul 5) → 10 ≤ C.nlCount)) ∧
    (HasDepth1QMC (cycMul 3) 4 ∧
      (∀ C : MCCircuit 6 3, C.computes (cycMul 3) → 4 ≤ C.mcSize) ∧
      (∃ C : B2Circuit 6 3, C.nlCount = 4 ∧ C.computes (cycMul 3)) ∧
      (∀ C : B2Circuit 6 3, C.computes (cycMul 3) → 4 ≤ C.nlCount)) ∧
    ((∀ k s : ℕ,
        (∃ C : MCCircuit (2 * 2 ^ k) (2 ^ k), C.mcSize = s ∧ C.computes (cycMul (2 ^ k))) ↔
        (∃ C : MCCircuit (2 * 2 ^ k) (2 ^ k), C.mcSize = s ∧ C.computes (truncMul (2 ^ k)))) ∧
      (∀ k s : ℕ, HasDepth1QMC (cycMul (2 ^ k)) s ↔ HasDepth1QMC (truncMul (2 ^ k)) s)) ∧
    ((det3Tr1Circuit.mcSize = 7 ∧ det3Tr1Circuit.computes det3_tr1) ∧
      (det3Tr0Circuit.mcSize = 7 ∧ det3Tr0Circuit.computes det3_tr0)) :=
  ⟨⟨fun _ hM C hC => mc_divAlg4_ge_9 hM C hC, fun _ hM C hC => b2_nl_divAlg4_ge_9 hM C hC⟩,
   ⟨mc_gf16_x4_x_1_exact, mc_gf16_x4_x3_1_exact, mc_gf16_allOnes_exact⟩,
   ⟨nonbilin_bent4_all_rk8, nonbilin_bent4_qmc_le_8, nonbilin_bent4_mc_ge_8,
    nonbilin_bent4_b2_nl_le_8, nonbilin_bent4_b2_nl_ge_8, nonbilin_bent4_no_lagrangian⟩,
   ⟨mc_cycMul5_le_10, mc_cycMul5_ge_10, b2_nl_cycMul5_le_10, b2_nl_cycMul5_ge_10⟩,
   ⟨mc_cycMul3_le_4, mc_cycMul3_ge_4, b2_nl_cycMul3_le_4, b2_nl_cycMul3_ge_4⟩,
   ⟨mc_cycMul_pow2_iff_truncMul, qmc_cycMul_pow2_iff_truncMul⟩,
   ⟨mc_det3_rk3_tr1_le_7, mc_det3_tr0_le_7⟩⟩

end RhoFloor.Frontier.Track40
